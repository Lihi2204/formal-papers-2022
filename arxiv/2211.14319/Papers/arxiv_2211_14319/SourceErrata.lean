module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleonora Svanberg, "Theories with
   higher-order time derivatives and the Ostrogradsky ghost", arXiv:2211.14319 (v1),
   https://arxiv.org/abs/2211.14319. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_14319.GeneralisedAnalysis

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Compiled-Source Discrepancy Counterexamples and Sharp Repairs

Formalization under standard Lean axioms of compiling counterexamples and sharp mathematical
repairs for all four genuine discrepancies in compiled `text.tex`
(`arXiv:2211.14319v1`).

## Main declarations

- **Erratum 1 (Section 3.1, Eq. `(E1.2b)`)**: `exampleE1Potential`, `erratumE1Lagrangian`,
  `erratum_E1_lagrangianResidual_repair`, `erratum_E1_lagrangianResidual_sign`.
- **Erratum 2 (Section 3.2, Eq. `(4.18a)`)**:
  `erratum_primary_totalHamiltonian_productRule_repair`,
  `erratum_primary_totalHamiltonian_productRule_sign`.
- **Erratum 3 (Section 4.1, Eqs. `\eqref{eq:L2}` & `\eqref{eq:H2}`)**:
  `exampleSec4QuarticCurve`, `erratum_sec4_1_secondOrderEL_sign`,
  `erratum_sec4_1_secondOrderEL_repair`, `sec41LegendreTotalHam`, `sec41PaperH2RHS`,
  `erratum_sec4_1_H2_repair`, `erratum_sec4_1_H2_omitted_L`.
- **Erratum 4 (Section 5, Eq. (5.5))**: `paperSec5TotalHamiltonian`,
  `erratum_sec5_totalHamiltonian_multiplier_repair`,
  `erratum_sec5_totalHamiltonian_multiplier_sign`.

## Source correspondence

1. **Section 3.1, Example E1, Eq. `(E1.2b)` (lines 300–303)**: for
   $L(q, \dot{q}) = \frac{1}{2}(\dot{q}^1 - \dot{q}^2)^2 - V(q^1, q^2)$, the Lagrangian residual
   vector satisfies $M_i = -\partial_{q^i} V$, whereas Eq. `(E1.2b)` writes $+\partial_{q^i} V$.
2. **Section 3.2, Eq. `(4.18a)` (line 418)**: expanding $\partial_{p_i}(H + \mu^s \psi_s)$ via the
   product rule gives $\partial_{p_i} H + \mu^s \partial_{p_i} \psi_s =
   \partial_{p_i}(H + \mu^s \psi_s) - (\partial_{p_i}\mu^s)\psi_s$, whereas Eq. `(4.18a)` writes
   $+(\partial_{p_i}\mu^s)\psi_s$.
3. **Section 4.1, Eqs. `\eqref{eq:L2}` (line 519) & `\eqref{eq:H2}` (line 542)**:
   - Eq. `\eqref{eq:L2}` writes $+\frac{\mathrm{d}}{\mathrm{d}t}(\partial_{\ddot{\phi}} L)$ inside
     the curly brackets of $\partial_\phi L - \frac{\mathrm{d}}{\mathrm{d}t}\{\cdots\} = 0$
     instead of $-\frac{\mathrm{d}}{\mathrm{d}t}(\partial_{\ddot{\phi}} L)$, flipping the sign of
     the fourth-derivative term.
   - Eq. `\eqref{eq:H2}` omits $-L(\dot{q}, q, \phi)$ from the simplified total Hamiltonian
     $P_\phi q + p\dot{q} + (\dot{\lambda}+\mu)\Lambda + (\dot{\phi}-q+\nu)\psi$.
4. **Section 5, Eq. (5.5) (line 839)**: subtracting
   $\widetilde{L} = L + \sum_k \lambda^k(\dot{x}_k - x_{k+1})$ in the Legendre transform gives
   $-\sum_{k=0}^{n-2} \lambda^k(\dot{x}_k - x_{k+1})$ in $H_T$, whereas Eq. (5.5) writes
   $+\sum_{k=0}^{n-2} \lambda^k(\dot{x}_k - x_{k+1})$, failing to eliminate
   $\dot{x}_0, \dots, \dot{x}_{n-2}$ on the primary constraint surface.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff Matrix Topology
open Dynamics

namespace Papers.arxiv_2211_14319

private lemma iterDeriv_two_eq (φ : ℝ → ℝ) : iteratedDeriv 2 φ = deriv (deriv φ) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]

private lemma deriv_linear (a b x : ℝ) : deriv (fun s : ℝ ↦ a * s + b) x = a := by
  rw [deriv_add_const, deriv_const_mul_field, deriv_id'']; ring

private lemma deriv_half_sq (x : ℝ) : deriv (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2) x = x := by
  have heq : (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2) = fun s : ℝ ↦ (1 / 2 : ℝ) * (s * s) :=
    funext fun s ↦ by ring
  have hd : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * (s * s))
      ((1 / 2 : ℝ) * (1 * x + x * 1)) x :=
    ((hasDerivAt_id x).mul (hasDerivAt_id x)).const_mul (1 / 2 : ℝ)
  rw [heq, hd.deriv]; ring

private lemma deriv_const_mul_pow (c : ℝ) (n : ℕ) (x : ℝ) :
    deriv (fun s : ℝ ↦ c * s ^ n) x = c * ((n : ℝ) * x ^ (n - 1)) :=
  ((hasDerivAt_pow n x).const_mul c).deriv

private lemma contDiffAt_iteratedDeriv_real {m k r : ℕ} {f : ℝ → ℝ} {t : ℝ}
    (hf : ContDiffAt ℝ r f t) (hmkr : m + k ≤ r) :
    ContDiffAt ℝ m (iteratedDeriv k f) t := by
  rw [iteratedDeriv_eq_equiv_comp]
  exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k)
    ℝ).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp t
      (hf.iteratedFDeriv_right (i := k) (m := m) (by exact_mod_cast hmkr))

private noncomputable def errataStrongDualRealEquiv : StrongDual ℝ ℝ ≃L[ℝ] ℝ where
  toFun f := f 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c := c • ContinuousLinearMap.id ℝ ℝ
  left_inv f := ContinuousLinearMap.ext fun y ↦ by
    change (f 1 • ContinuousLinearMap.id ℝ ℝ) y = f y
    have hy : y = y • (1 : ℝ) := by simp
    conv_rhs => rw [hy, map_smul, smul_eq_mul, mul_comm]
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
  right_inv c := by simp
  continuous_toFun := continuous_eval_const 1
  continuous_invFun := continuous_id.smul continuous_const

private lemma contDiffAt_scalarJetPartial_jetProlongation2 {L : (Fin 3 → ℝ) → ℝ}
    {φ : ℝ → ℝ} {t : ℝ} (hL : ContDiffAt ℝ 3 L (jetProlongation 2 φ t))
    (hφ : ContDiffAt ℝ 4 φ t) (k : Fin 3) :
    ContDiffAt ℝ 2 (fun s ↦ scalarJetPartial L (jetProlongation 2 φ s) k) t := by
  have hupd : ContDiff ℝ 3 (fun p : (Fin 3 → ℝ) × ℝ ↦ Function.update p.1 k p.2) := by
    rw [contDiff_pi]; intro i
    by_cases hik : i = k
    · subst hik
      rw [show (fun p : (Fin 3 → ℝ) × ℝ ↦ Function.update p.1 i p.2 i) = Prod.snd from
        funext fun p ↦ Function.update_self i p.2 p.1]
      exact contDiff_snd (𝕜 := ℝ) (E := Fin 3 → ℝ) (F := ℝ)
    · rw [show (fun p : (Fin 3 → ℝ) × ℝ ↦ Function.update p.1 k p.2 i) =
        (fun j' : Fin 3 → ℝ ↦ j' i) ∘ Prod.fst from
        funext fun p ↦ Function.update_of_ne hik p.2 p.1]
      exact (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) i).comp
        (contDiff_fst (𝕜 := ℝ) (E := Fin 3 → ℝ) (F := ℝ))
  have hcomp : ContDiffAt ℝ (2 + 1)
      (Function.uncurry fun (j' : Fin 3 → ℝ) (v : ℝ) ↦ L (Function.update j' k v))
      (jetProlongation 2 φ t, jetProlongation 2 φ t k) := by
    have hL' : ContDiffAt ℝ (2 + 1) L
        ((fun p : (Fin 3 → ℝ) × ℝ ↦ Function.update p.1 k p.2)
          (jetProlongation 2 φ t, jetProlongation 2 φ t k)) := by
      dsimp only; rw [Function.update_eq_self]
      exact hL.of_le (by norm_num)
    exact hL'.comp (jetProlongation 2 φ t, jetProlongation 2 φ t k) hupd.contDiffAt
  have hslot : ContDiffAt ℝ 2 (fun j' ↦ jetSlotDeriv L j' k) (jetProlongation 2 φ t) := by
    have hfd := ContDiffAt.fderiv (m := 2) (n := 3)
      (f := fun (j' : Fin 3 → ℝ) (v : ℝ) ↦ L (Function.update j' k v))
      (hcomp.of_le (by norm_num)) (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) k).contDiffAt
      (by norm_num)
    have hderiv_eq : (fun j' : Fin 3 → ℝ ↦
          fderiv ℝ (fun v : ℝ ↦ L (Function.update j' k v)) (j' k)) =
        fun j' ↦ jetSlotDeriv L j' k := by
      ext j'; simp [jetSlotDeriv_apply]
    change ContDiffAt ℝ 2 (fun j' ↦ jetSlotDeriv L j' k) (jetProlongation 2 φ t)
    simpa only [hderiv_eq] using hfd
  have hjet : ContDiffAt ℝ 2 (jetProlongation 2 φ) t := by
    rw [show jetProlongation 2 φ = fun s r ↦ iteratedDeriv r.1 φ s from
      funext fun s ↦ funext fun r ↦ jetProlongation_apply 2 φ s r]
    exact contDiffAt_pi.2 fun r ↦
      contDiffAt_iteratedDeriv_real (m := 2) (k := r.1) (r := 4) hφ (by have := r.2; omega)
  have hdual : ContDiffAt ℝ 2
      (fun s ↦ errataStrongDualRealEquiv (jetSlotDeriv L (jetProlongation 2 φ s) k)) t :=
    errataStrongDualRealEquiv.toContinuousLinearEquiv.contDiff.contDiffAt.comp t
      (hslot.comp t hjet)
  have heq : (fun s ↦ errataStrongDualRealEquiv (jetSlotDeriv L (jetProlongation 2 φ s) k)) =
      fun s ↦ scalarJetPartial L (jetProlongation 2 φ s) k := funext fun s ↦ by
    change jetSlotDeriv L (jetProlongation 2 φ s) k 1 = scalarJetPartial L (jetProlongation 2 φ s) k
    rw [← jetSlotDeriv_real_apply_one]
  simpa only [heq] using hdual

/-- Quadratic two-coordinate potential $V(q^1, q^2) = \frac{1}{2}((q^1)^2 + (q^2)^2)$ for
Example E1. -/
noncomputable def exampleE1Potential (q : Fin 2 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (q 0 ^ 2 + q 1 ^ 2)

/-- Degenerate two-coordinate Lagrangian
$L(q, \dot{q}) = \frac{1}{2}(\dot{q}^1 - \dot{q}^2)^2 - V(q^1, q^2)$ from Example E1. -/
noncomputable def erratumE1Lagrangian (V : (Fin 2 → ℝ) → ℝ)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : ℝ :=
  (1 / 2 : ℝ) * (z.2 0 - z.2 1) ^ 2 - V z.1

/-- **Erratum 1 (sharp repair):** for $L(q, \dot{q}) = \frac{1}{2}(\dot{q}^1 - \dot{q}^2)^2 - V(q)$,
the Lagrangian residual vector $M_i$ equals $-\partial_{q^i} V(q)$ identically. -/
theorem erratum_E1_lagrangianResidual_repair (V : (Fin 2 → ℝ) → ℝ)
    (q v : Fin 2 → ℝ) (i : Fin 2) :
    lagrangianResidual (erratumE1Lagrangian V) (q, v) i =
      -deriv (fun s ↦ V (Function.update q i s)) (q i) := by
  rw [lagrangianResidual_apply, coordPosPartial_apply]
  have hpos : (fun s : ℝ ↦ erratumE1Lagrangian V (Function.update q i s, v)) =
      fun s : ℝ ↦ (1 / 2 : ℝ) * (v 0 - v 1) ^ 2 + (-V (Function.update q i s)) :=
    funext fun s ↦ by simp [erratumE1Lagrangian, sub_eq_add_neg]
  have hmix : ∀ j : Fin 2, coordPosPartial j (coordVelPartial i (erratumE1Lagrangian V)) (q, v) =
      0 := fun j ↦ by
    rw [coordPosPartial_apply]
    have hconst : (fun s : ℝ ↦ coordVelPartial i (erratumE1Lagrangian V)
          (Function.update q j s, v)) =
        fun _ ↦ coordVelPartial i (erratumE1Lagrangian V) (q, v) := by
      ext s; simp only [coordVelPartial_apply, erratumE1Lagrangian]
      have h1 : (fun t : ℝ ↦ (1 / 2 : ℝ) *
            (Function.update v i t 0 - Function.update v i t 1) ^ 2 -
            V (Function.update q j s)) =
          fun t : ℝ ↦ (-V (Function.update q j s)) +
            (1 / 2 : ℝ) * (Function.update v i t 0 - Function.update v i t 1) ^ 2 :=
        funext fun t ↦ by ring
      have h2 : (fun t : ℝ ↦ (1 / 2 : ℝ) *
            (Function.update v i t 0 - Function.update v i t 1) ^ 2 - V q) =
          fun t : ℝ ↦ (-V q) +
            (1 / 2 : ℝ) * (Function.update v i t 0 - Function.update v i t 1) ^ 2 :=
        funext fun t ↦ by ring
      rw [h1, h2, deriv_const_add, deriv_const_add]
    rw [hconst, deriv_const]
  rw [hpos, deriv_const_add, deriv.fun_neg,
    Finset.sum_eq_zero fun j _ ↦ by rw [hmix j, zero_mul], sub_zero]

/-- **Erratum 1 (counterexample to Eq. `(E1.2b)`):** for $V(q) = \frac{1}{2}((q^1)^2 + (q^2)^2)$,
`lagrangianResidual L (q, v) i = -q i`, which differs from $+\partial_{q^i} V(q) = q i$ whenever
$q^i \neq 0$. -/
theorem erratum_E1_lagrangianResidual_sign (q v : Fin 2 → ℝ) (i : Fin 2) :
    lagrangianResidual (erratumE1Lagrangian exampleE1Potential) (q, v) i = -q i ∧
      (q i ≠ 0 →
        lagrangianResidual (erratumE1Lagrangian exampleE1Potential) (q, v) i ≠
          deriv (fun s ↦ exampleE1Potential (Function.update q i s)) (q i)) := by
  have hdV : deriv (fun s ↦ exampleE1Potential (Function.update q i s)) (q i) = q i := by
    fin_cases i
    · change deriv (fun s ↦ exampleE1Potential (Function.update q 0 s)) (q 0) = q 0
      have hfun : (fun s : ℝ ↦ exampleE1Potential (Function.update q 0 s)) =
          fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2 + (1 / 2 : ℝ) * q 1 ^ 2 :=
        funext fun s ↦ by simp [exampleE1Potential]; ring
      rw [hfun, deriv_add_const, deriv_half_sq]
    · change deriv (fun s ↦ exampleE1Potential (Function.update q 1 s)) (q 1) = q 1
      have hfun : (fun s : ℝ ↦ exampleE1Potential (Function.update q 1 s)) =
          fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2 + (1 / 2 : ℝ) * q 0 ^ 2 :=
        funext fun s ↦ by simp [exampleE1Potential]; ring
      rw [hfun, deriv_add_const, deriv_half_sq]
  have hres : lagrangianResidual (erratumE1Lagrangian exampleE1Potential) (q, v) i = -q i := by
    rw [erratum_E1_lagrangianResidual_repair, hdV]
  refine ⟨hres, fun hqi heq ↦ hqi ?_⟩
  rw [hres, hdV] at heq; linarith

/-- **Erratum 2 (sharp repair):** expanding $\partial_{p_i}(H + \sum_s \mu^s \psi_s)$ via the
product rule yields $\partial_{p_i} H + \sum_s \mu^s \partial_{p_i} \psi_s =
\partial_{p_i}(H + \sum_s \mu^s \psi_s) - \sum_s (\partial_{p_i}\mu^s)\psi_s$. -/
theorem erratum_primary_totalHamiltonian_productRule_repair {m k : ℕ}
    {H : (Fin m → ℝ) × (Fin m → ℝ) → ℝ}
    {μ ψ : Fin k → (Fin m → ℝ) × (Fin m → ℝ) → ℝ} {z : (Fin m → ℝ) × (Fin m → ℝ)}
    (hH : DifferentiableAt ℝ H z)
    (hμ : ∀ s : Fin k, DifferentiableAt ℝ (μ s) z)
    (hψ : ∀ s : Fin k, DifferentiableAt ℝ (ψ s) z) (i : Fin m) :
    coordVelPartial i H z + ∑ s : Fin k, μ s z * coordVelPartial i (ψ s) z =
      coordVelPartial i (diracTotalHamiltonian H μ ψ) z -
        ∑ s : Fin k, coordVelPartial i (μ s) z * ψ s z := by
  rw [show diracTotalHamiltonian H μ ψ = fun w ↦ H w + ∑ s : Fin k, μ s w * ψ s w from rfl,
    coordVelPartial_add i hH (DifferentiableAt.fun_sum fun s _ ↦ (hμ s).fun_mul (hψ s)),
    coordVelPartial_finset_sum Finset.univ i fun s _ ↦ (hμ s).fun_mul (hψ s)]
  have hsum : (∑ s : Fin k, coordVelPartial i (fun w ↦ μ s w * ψ s w) z) =
      (∑ s : Fin k, coordVelPartial i (μ s) z * ψ s z) +
        ∑ s : Fin k, μ s z * coordVelPartial i (ψ s) z := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ coordVelPartial_mul i (hμ s) (hψ s)
  linarith

/-- **Erratum 2 (counterexample to Eq. `(4.18a)`):** for $H(q, p) = 0$, $\mu(q, p) = p_0$, and
$\psi(q, p) = p_0$ on 1-DOF phase space at $z = (0, 1)$, $\partial_{p_0} H + \mu\,\partial_{p_0}\psi
= 1 \neq 3 = \partial_{p_0}(H + \mu\psi) + (\partial_{p_0}\mu)\psi$. -/
theorem erratum_primary_totalHamiltonian_productRule_sign :
    let H : (Fin 1 → ℝ) × (Fin 1 → ℝ) → ℝ := fun _ ↦ 0
    let μ : (Fin 1 → ℝ) × (Fin 1 → ℝ) → ℝ := fun w ↦ w.2 0
    let ψ : (Fin 1 → ℝ) × (Fin 1 → ℝ) → ℝ := fun w ↦ w.2 0
    let z : (Fin 1 → ℝ) × (Fin 1 → ℝ) := (0, fun _ ↦ 1)
    coordVelPartial 0 H z + μ z * coordVelPartial 0 ψ z = 1 ∧
      coordVelPartial 0 (fun w ↦ H w + μ w * ψ w) z + coordVelPartial 0 μ z * ψ z = 3 ∧
      coordVelPartial 0 H z + μ z * coordVelPartial 0 ψ z ≠
        coordVelPartial 0 (fun w ↦ H w + μ w * ψ w) z + coordVelPartial 0 μ z * ψ z := by
  intro H μ ψ z
  have hH0 : coordVelPartial 0 H z = 0 := coordVelPartial_const 0 0 z
  have hμ0 : coordVelPartial 0 μ z = 1 := by simp [μ]
  have hψ0 : coordVelPartial 0 ψ z = 1 := by simp [ψ]
  have htot : coordVelPartial 0 (fun w ↦ H w + μ w * ψ w) z = 2 := by
    rw [coordVelPartial_apply]
    have hfun : (fun s : ℝ ↦
          H (z.1, Function.update z.2 0 s) + μ (z.1, Function.update z.2 0 s) *
            ψ (z.1, Function.update z.2 0 s)) =
        fun s : ℝ ↦ 2 * ((1 / 2 : ℝ) * s ^ 2) := funext fun s ↦ by simp [H, μ, ψ]; ring
    rw [hfun, deriv_const_mul_field, deriv_half_sq]
    change 2 * (1 : ℝ) = 2; ring
  have hlhs : coordVelPartial 0 H z + μ z * coordVelPartial 0 ψ z = 1 := by
    rw [hH0, hψ0]; simp [μ, z]
  have hrhs : coordVelPartial 0 (fun w ↦ H w + μ w * ψ w) z + coordVelPartial 0 μ z * ψ z = 3 := by
    rw [htot, hμ0]; simp [ψ, z]; norm_num
  refine ⟨hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]; norm_num

/-- Quartic test trajectory $\phi(t) = t^4$ for Section 4.1 Eq. `\eqref{eq:L2}`. -/
noncomputable def exampleSec4QuarticCurve (t : ℝ) : ℝ := t ^ 4

/-- **Erratum 3a (counterexample to Eq. `\eqref{eq:L2}`):** for $L(j) = \frac{1}{2} j_2^2$ and
$\phi(t) = t^4$ at $t = 0$, the sign-flipped expression evaluates to $-24$, whereas
$\mathcal{E}_2(L)(\phi)(0) = 24$. -/
theorem erratum_sec4_1_secondOrderEL_sign :
    let L : (Fin 3 → ℝ) → ℝ := fun j ↦ (1 / 2 : ℝ) * (j 2) ^ 2
    scalarJetPartial L (jetProlongation 2 exampleSec4QuarticCurve 0) 0 -
      deriv (fun s ↦ scalarJetPartial L (jetProlongation 2 exampleSec4QuarticCurve s) 1 +
        deriv (fun u ↦ scalarJetPartial L (jetProlongation 2 exampleSec4QuarticCurve u) 2) s) 0 =
      -24 ∧
    scalarHigherEulerLagrange L exampleSec4QuarticCurve 0 = 24 ∧
    scalarJetPartial L (jetProlongation 2 exampleSec4QuarticCurve 0) 0 -
      deriv (fun s ↦ scalarJetPartial L (jetProlongation 2 exampleSec4QuarticCurve s) 1 +
        deriv (fun u ↦ scalarJetPartial L (jetProlongation 2 exampleSec4QuarticCurve u) 2) s) 0 ≠
      scalarHigherEulerLagrange L exampleSec4QuarticCurve 0 := by
  intro L
  have hL0 : ∀ j : Fin 3 → ℝ, scalarJetPartial L j 0 = 0 := fun j ↦ by
    simp [L, scalarJetPartial_apply]
  have hL1 : ∀ j : Fin 3 → ℝ, scalarJetPartial L j 1 = 0 := fun j ↦ by
    simp [L, scalarJetPartial_apply]
  have hL2 : ∀ j : Fin 3 → ℝ, scalarJetPartial L j 2 = j 2 := fun j ↦ by
    simp only [L, scalarJetPartial_apply]
    have hfun : (fun v : ℝ ↦ (1 / 2 : ℝ) * (Function.update j 2 v 2) ^ 2) =
        fun v : ℝ ↦ (1 / 2 : ℝ) * v ^ 2 := funext fun v ↦ by simp
    rw [hfun, deriv_half_sq]
  have hd1 : deriv exampleSec4QuarticCurve = fun s : ℝ ↦ 4 * s ^ 3 :=
    funext fun s ↦ by
      have hd := (hasDerivAt_pow 4 s).deriv
      change deriv (fun t : ℝ ↦ t ^ 4) s = _; rw [hd]; norm_num
  have hd2 : iteratedDeriv 2 exampleSec4QuarticCurve = fun s : ℝ ↦ 12 * s ^ 2 :=
    funext fun s ↦ by rw [iterDeriv_two_eq, hd1, deriv_const_mul_pow]; ring
  have hd3 : deriv (iteratedDeriv 2 exampleSec4QuarticCurve) = fun s : ℝ ↦ 24 * s :=
    funext fun s ↦ by rw [hd2, deriv_const_mul_pow]; ring
  have hjet2 : (fun u : ℝ ↦ scalarJetPartial L (jetProlongation 2 exampleSec4QuarticCurve u) 2) =
      iteratedDeriv 2 exampleSec4QuarticCurve :=
    funext fun u ↦ by rw [hL2, jetProlongation_apply]; rfl
  have hpaper : scalarJetPartial L (jetProlongation 2 exampleSec4QuarticCurve 0) 0 -
      deriv (fun s ↦ scalarJetPartial L (jetProlongation 2 exampleSec4QuarticCurve s) 1 +
        deriv (fun u ↦ scalarJetPartial L (jetProlongation 2 exampleSec4QuarticCurve u) 2) s) 0 =
      -24 := by
    have hinner : (fun s : ℝ ↦ scalarJetPartial L (jetProlongation 2 exampleSec4QuarticCurve s) 1 +
        deriv (fun u ↦ scalarJetPartial L (jetProlongation 2 exampleSec4QuarticCurve u) 2) s) =
        fun s : ℝ ↦ 24 * s + 0 :=
      funext fun s ↦ by rw [hL1, zero_add, hjet2, hd3, add_zero]
    rw [hL0, hinner, deriv_linear]; norm_num
  have htrue : scalarHigherEulerLagrange L exampleSec4QuarticCurve 0 = 24 := by
    rw [scalarHigherEulerLagrange_fin_three]
    simp only [hL0, hL1, deriv_const, sub_zero, zero_add]
    rw [hjet2, iterDeriv_two_eq, hd3]
    have hlin : (fun s : ℝ ↦ 24 * s) = fun s : ℝ ↦ 24 * s + 0 := funext fun s ↦ by ring
    rw [hlin, deriv_linear]
  refine ⟨hpaper, htrue, ?_⟩
  rw [hpaper, htrue]; norm_num

/-- **Erratum 3a (sharp repair):** subtracting $\frac{\mathrm{d}}{\mathrm{d}t}\partial_{\ddot{\phi}}
L$ inside the braces recovers `scalarHigherEulerLagrange L φ t` identically. -/
theorem erratum_sec4_1_secondOrderEL_repair {L : (Fin 3 → ℝ) → ℝ} {φ : ℝ → ℝ} {t : ℝ}
    (hL : ContDiffAt ℝ 3 L (jetProlongation 2 φ t)) (hφ : ContDiffAt ℝ 4 φ t) :
    scalarJetPartial L (jetProlongation 2 φ t) 0 -
      deriv (fun s ↦ scalarJetPartial L (jetProlongation 2 φ s) 1 -
        deriv (fun u ↦ scalarJetPartial L (jetProlongation 2 φ u) 2) s) t =
      scalarHigherEulerLagrange L φ t := by
  have hf1 : DifferentiableAt ℝ (fun s ↦ scalarJetPartial L (jetProlongation 2 φ s) 1) t :=
    (contDiffAt_scalarJetPartial_jetProlongation2 hL hφ 1).differentiableAt (by norm_num)
  have hf2 : DifferentiableAt ℝ
      (deriv (fun u ↦ scalarJetPartial L (jetProlongation 2 φ u) 2)) t := by
    have hcd : ContDiffAt ℝ 1 (deriv (fun u ↦ scalarJetPartial L (jetProlongation 2 φ u) 2)) t := by
      rw [← iteratedDeriv_one]
      exact contDiffAt_iteratedDeriv_real (m := 1) (k := 1) (r := 2)
        (contDiffAt_scalarJetPartial_jetProlongation2 hL hφ 2) (by omega)
    exact hcd.differentiableAt one_ne_zero
  rw [deriv_fun_sub hf1 hf2, ← iterDeriv_two_eq, scalarHigherEulerLagrange_fin_three]; ring

/-- Legendre-transformed total Hamiltonian in Section 4.1 before simplifying $\psi = P_\phi -
\lambda$ and $\Lambda = P_\lambda$. -/
def sec41LegendreTotalHam (L : ℝ × ℝ × ℝ → ℝ)
    (P_φ p P_lam φ q lam v_φ v_q v_lam μ ν : ℝ) : ℝ :=
  P_φ * v_φ + p * v_q + P_lam * v_lam - L (v_q, q, φ) - lam * (v_φ - q) +
    μ * P_lam + ν * (P_φ - lam)

/-- The right-hand side written in Eq. `\eqref{eq:H2}` (line 542), which omits
$-L(\dot{q}, q, \phi)$. -/
def sec41PaperH2RHS (P_φ p P_lam q lam v_φ v_q v_lam μ ν : ℝ) : ℝ :=
  P_φ * q + p * v_q + (v_lam + μ) * P_lam + (v_φ - q + ν) * (P_φ - lam)

/-- **Erratum 3b (sharp repair):** restoring $-L(\dot{q}, q, \phi)$ in Eq. `\eqref{eq:H2}` gives
an exact algebraic identity. -/
theorem erratum_sec4_1_H2_repair (L : ℝ × ℝ × ℝ → ℝ)
    (P_φ p P_lam φ q lam v_φ v_q v_lam μ ν : ℝ) :
    sec41LegendreTotalHam L P_φ p P_lam φ q lam v_φ v_q v_lam μ ν =
      P_φ * q + p * v_q - L (v_q, q, φ) + (v_lam + μ) * P_lam + (v_φ - q + ν) * (P_φ - lam) := by
  rw [sec41LegendreTotalHam]; ring

/-- **Erratum 3b (counterexample to Eq. `\eqref{eq:H2}`):** the Legendre total Hamiltonian differs
from Eq. `\eqref{eq:H2}` by $-L(\dot{q}, q, \phi)$ everywhere, disagreeing whenever
$L(\dot{q}, q, \phi) \neq 0$ (e.g. $-\frac{1}{2} \neq 0$ for $\frac{1}{2}(\dot{q}^2 + \phi^2)$
at $\phi = 1, \dot{q} = 0$). -/
theorem erratum_sec4_1_H2_omitted_L (L : ℝ × ℝ × ℝ → ℝ)
    (P_φ p P_lam φ q lam v_φ v_q v_lam μ ν : ℝ) :
    sec41LegendreTotalHam L P_φ p P_lam φ q lam v_φ v_q v_lam μ ν -
      sec41PaperH2RHS P_φ p P_lam q lam v_φ v_q v_lam μ ν = -L (v_q, q, φ) ∧
    (L (v_q, q, φ) ≠ 0 →
      sec41LegendreTotalHam L P_φ p P_lam φ q lam v_φ v_q v_lam μ ν ≠
        sec41PaperH2RHS P_φ p P_lam q lam v_φ v_q v_lam μ ν) ∧
    (let L_ex : ℝ × ℝ × ℝ → ℝ := fun u ↦ (1 / 2 : ℝ) * u.1 ^ 2 + (1 / 2 : ℝ) * u.2.2 ^ 2
     sec41LegendreTotalHam L_ex 0 0 0 1 0 0 0 0 0 0 0 = -(1 / 2 : ℝ) ∧
       sec41PaperH2RHS 0 0 0 0 0 0 0 0 0 0 = 0 ∧
       sec41LegendreTotalHam L_ex 0 0 0 1 0 0 0 0 0 0 0 ≠
         sec41PaperH2RHS 0 0 0 0 0 0 0 0 0 0) := by
  have hdiff : sec41LegendreTotalHam L P_φ p P_lam φ q lam v_φ v_q v_lam μ ν -
      sec41PaperH2RHS P_φ p P_lam q lam v_φ v_q v_lam μ ν = -L (v_q, q, φ) := by
    rw [sec41LegendreTotalHam, sec41PaperH2RHS]; ring
  refine ⟨hdiff, fun hL heq ↦ hL (by linarith), ?_⟩
  dsimp only; rw [sec41LegendreTotalHam, sec41PaperH2RHS]; norm_num

/-- The total Hamiltonian formula printed in Eq. (5.5) (line 839), which has $+\lambda^k(\dot{x}_k
- x_{k+1})$ instead of $-\lambda^k(\dot{x}_k - x_{k+1})$. -/
noncomputable def paperSec5TotalHamiltonian {m : ℕ} (L : (Fin (m + 2) → ℝ) → ℝ)
    (v_m : (Fin (m + 1) → ℝ) → ℝ → ℝ) (μ ν : Fin m → ℝ)
    (x p : Fin (m + 1) → ℝ) (lam p_lam : Fin m → ℝ)
    (v_x : Fin (m + 1) → ℝ) (v_lam : Fin m → ℝ) : ℝ :=
  (∑ k : Fin m, p k.castSucc * v_x k.castSucc) + p (Fin.last m) * v_m x (p (Fin.last m)) +
    (∑ k : Fin m, p_lam k * v_lam k) - L (Fin.snoc x (v_m x (p (Fin.last m)))) +
    ∑ k : Fin m, (lam k * (v_x k.castSucc - x k.succ) + μ k * (p k.castSucc - lam k) +
      ν k * p_lam k)

/-- **Erratum 4 (sharp repair):** `genTotalHamiltonian` with $-\lambda^k(\dot{x}_k - x_{k+1})$
eliminates $\dot{x}_0, \dots, \dot{x}_{m-1}$ and $\dot{\lambda}_0, \dots, \dot{\lambda}_{m-1}$
identically and equals `scalarOstrogradskyHamiltonian L v_m (x, p)` on the primary constraint
surface. -/
theorem erratum_sec5_totalHamiltonian_multiplier_repair {m : ℕ}
    (L : (Fin (m + 2) → ℝ) → ℝ) (v_m : (Fin (m + 1) → ℝ) → ℝ → ℝ)
    (μ ν : Fin m → ℝ) (x p : Fin (m + 1) → ℝ) (lam p_lam : Fin m → ℝ)
    (v_x : Fin (m + 1) → ℝ) (v_lam : Fin m → ℝ)
    (hpsi : ∀ k : Fin m, p k.castSucc = lam k) (hpi : ∀ k : Fin m, p_lam k = 0) :
    genTotalHamiltonian L v_m μ ν x p lam p_lam v_x v_lam =
      scalarOstrogradskyHamiltonian L v_m (x, p) :=
  genTotalHamiltonian_on_constraintSurface L v_m μ ν x p lam p_lam v_x v_lam hpsi hpi

/-- **Erratum 4 (counterexample to Eq. (5.5)):** for $n = 2$ ($m = 1$) and
$L(\dot{x}_1, x_1, x_0) = \frac{1}{2}\dot{x}_1^2$ at $p_0 = \lambda_0 = 1$, $\dot{x}_0 = 1$,
$x_1 = 0$, Eq. (5.5) evaluates to $2 \neq 0 = H_{\mathrm{Ostro}}$, failing to eliminate
$\dot{x}_0$ on $\psi_0 = p_0 - \lambda_0 = 0$. -/
theorem erratum_sec5_totalHamiltonian_multiplier_sign :
    let x : Fin 2 → ℝ := 0
    let p : Fin 2 → ℝ := ![1, 0]
    let lam : Fin 1 → ℝ := ![1]
    let p_lam : Fin 1 → ℝ := 0
    let v_x : Fin 2 → ℝ := ![1, 0]
    let v_lam : Fin 1 → ℝ := 0
    (∀ k : Fin 1, p k.castSucc = lam k) ∧
      (∀ k : Fin 1, p_lam k = 0) ∧
      paperSec5TotalHamiltonian quadraticSecondOrderLagrangian quadraticSecondOrderInverse
        0 0 x p lam p_lam v_x v_lam = 2 ∧
      scalarOstrogradskyHamiltonian quadraticSecondOrderLagrangian quadraticSecondOrderInverse
        (x, p) = 0 ∧
      paperSec5TotalHamiltonian quadraticSecondOrderLagrangian quadraticSecondOrderInverse
        0 0 x p lam p_lam v_x v_lam ≠
        scalarOstrogradskyHamiltonian quadraticSecondOrderLagrangian quadraticSecondOrderInverse
          (x, p) := by
  intro x p lam p_lam v_x v_lam
  have hpsi : ∀ k : Fin 1, p k.castSucc = lam k := fun k ↦ by fin_cases k; rfl
  have hpi : ∀ k : Fin 1, p_lam k = 0 := fun _ ↦ rfl
  have hpaper : paperSec5TotalHamiltonian quadraticSecondOrderLagrangian
      quadraticSecondOrderInverse 0 0 x p lam p_lam v_x v_lam = 2 := by
    simp only [paperSec5TotalHamiltonian, Fin.sum_univ_one, Fin.castSucc_zero,
      Fin.succ_zero_eq_one, quadraticSecondOrderInverse_apply,
      quadraticSecondOrderLagrangian_apply]
    have hlast : (Fin.last 1 : Fin 2) = 1 := rfl
    have hsnoc : (Fin.snoc x (p 1) : Fin 3 → ℝ) 2 = p 1 := rfl
    rw [hlast, hsnoc]
    simp [x, p, lam, p_lam, v_x, v_lam]
    norm_num
  have hostro : scalarOstrogradskyHamiltonian quadraticSecondOrderLagrangian
      quadraticSecondOrderInverse (x, p) = 0 := by
    rw [scalarOstrogradskyHamiltonian_quadraticSecondOrder]
    simp [x, p]
  refine ⟨hpsi, hpi, hpaper, hostro, ?_⟩
  rw [hpaper, hostro]; norm_num

end Papers.arxiv_2211_14319
