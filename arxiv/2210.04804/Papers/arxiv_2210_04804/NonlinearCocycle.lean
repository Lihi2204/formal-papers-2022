module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Backes, Davor Dragicevic, Wenmeng
   Zhang, "Smooth linearization of nonautonomous dynamics under polynomial behaviour",
   arXiv:2210.04804, https://arxiv.org/abs/2210.04804. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_04804.Defs
public import PaperLib.Analysis.Calculus.GlobalInverse.Basic
public import Mathlib.Data.PNat.Interval

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Discrete Gronwall Inequalities and Polynomial Nonlinear Cocycles

Discrete forward and backward Gronwall inequalities, harmonic-logarithmic sum estimates, the
polynomial `C^{1,1}` perturbation class, global `C^1`-diffeomorphism step maps, two-parameter
nonlinear cocycles, variation-of-constants formulas, Fréchet derivative growth and Lipschitz
bounds, quadratic remainder estimates, and dyadic block perturbations for Section 3 of Backes,
Dragičević, and Zhang, *Smooth linearization of nonautonomous dynamics under polynomial behaviour*
(`arXiv:2210.04804v1`).

## Main declarations

* `Papers.arxiv_2210_04804.discrete_gronwall_nat`,
  `Papers.arxiv_2210_04804.discrete_gronwall_pnat`,
  `Papers.arxiv_2210_04804.discrete_gronwall_nat_backward`,
  `Papers.arxiv_2210_04804.sum_inv_succ_le_log_div`: discrete Gronwall inequalities and
  harmonic-logarithmic sum bounds (`main.tex:790`).
* `Papers.arxiv_2210_04804.IsPolyC11Perturbation`: polynomial `C^{1,1}` perturbation class
  (`\eqref{zero}`–`\eqref{non2}`).
* `Papers.arxiv_2210_04804.polyStepDiffeo`,
  `Papers.arxiv_2210_04804.polyNonlinearCocycle`,
  `Papers.arxiv_2210_04804.dyadicNonlinearPerturbation`: global `C^1` step diffeomorphisms,
  two-parameter nonlinear cocycle `𝒢(m, n)`, Duhamel formulas (`\eqref{G}`, `\eqref{DG}`), norm
  and Lipschitz-derivative estimates (`\eqref{204}`, `\eqref{175}`), and dyadic block
  perturbations (`main.tex:860-891`).

## Source correspondence

* `main.tex` (`arXiv:2210.04804v1`):
  * Equations `\eqref{zero}`–`\eqref{non2}` (`main.tex:713-724`): `IsPolyC11Perturbation`.
  * Lemma `\label{lm-G}` (`main.tex:775-785`) and `main.tex:790`: `discrete_gronwall_nat`,
    `discrete_gronwall_pnat`, `discrete_gronwall_nat_backward`, `sum_inv_succ_le_log_div`.
  * Equations `\eqref{G}`–`\eqref{175}` and `main.tex:860-891, 1036-1068`: `polyStepDiffeo`,
    `polyNonlinearCocycle`, `dyadicNonlinearPerturbation`, and associated norm bounds.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_04804

open Dynamics Filter Function Set
open scoped NNReal Topology

/-! ### 1. Discrete Gronwall inequalities and harmonic-logarithmic estimates -/

section DiscreteGronwall

/-- Discrete Gronwall inequality on `ℕ` (`\label{lm-G}`, `main.tex:775-785`): if nonnegative
sequences `u, z : ℕ → ℝ` satisfy `u m ≤ K * (u₀ + ∑ j ∈ Finset.Ico n m, z j * u j)` for all
`m ≥ n` with `K ≥ 0` and `u₀ ≥ 0`, then `u m ≤ K * u₀ * Real.exp (∑ j ∈ Finset.Ico n m, K * z j)`
for all `m ≥ n`. -/
theorem discrete_gronwall_nat {n : ℕ} {K u₀ : ℝ} {u z : ℕ → ℝ} (hK : 0 ≤ K) (hu₀ : 0 ≤ u₀)
    (hu : ∀ m ≥ n, 0 ≤ u m) (hz : ∀ m ≥ n, 0 ≤ z m)
    (hle : ∀ m ≥ n, u m ≤ K * (u₀ + ∑ j ∈ Finset.Ico n m, z j * u j)) :
    ∀ m ≥ n, u m ≤ K * u₀ * Real.exp (∑ j ∈ Finset.Ico n m, K * z j) := by
  let S : ℕ → ℝ := fun m ↦ u₀ + ∑ j ∈ Finset.Ico n m, z j * u j
  have hS_nn : ∀ m ≥ n, 0 ≤ S m := fun m _ ↦ add_nonneg hu₀ (Finset.sum_nonneg fun j hj ↦
    mul_nonneg (hz j (Finset.mem_Ico.mp hj).1) (hu j (Finset.mem_Ico.mp hj).1))
  have hS_bd : ∀ d : ℕ, S (n + d) ≤ u₀ * Real.exp (∑ j ∈ Finset.Ico n (n + d), K * z j) := by
    intro d; induction d with
    | zero => simp [S]
    | succ d ih =>
      have hm : n ≤ n + d := Nat.le_add_right n d
      calc S (n + (d + 1)) = S (n + d) + z (n + d) * u (n + d) := by
            dsimp only [S]; rw [← Nat.add_assoc, Finset.sum_Ico_succ_top hm, add_assoc]
        _ ≤ S (n + d) + z (n + d) * (K * S (n + d)) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left (hle (n + d) hm) (hz (n + d) hm))
        _ = (K * z (n + d) + 1) * S (n + d) := by ring
        _ ≤ Real.exp (K * z (n + d)) * S (n + d) :=
            mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (hS_nn (n + d) hm)
        _ ≤ Real.exp (K * z (n + d)) * (u₀ * Real.exp (∑ j ∈ Finset.Ico n (n + d), K * z j)) :=
            mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
        _ = u₀ * Real.exp (∑ j ∈ Finset.Ico n (n + (d + 1)), K * z j) := by
            rw [← Nat.add_assoc, Finset.sum_Ico_succ_top hm, Real.exp_add]; ring
  intro m hm; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  exact (hle (n + d) hm).trans ((mul_le_mul_of_nonneg_left (hS_bd d) hK).trans_eq (by ring))

private lemma pnat_le_induction {n : ℕ+} {P : ℕ+ → Prop} (h0 : P n)
    (hstep : ∀ r : ℕ+, n ≤ r → P r → P (r + 1)) {m : ℕ+} (hnm : n ≤ m) : P m := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show (n : ℕ) ≤ (m : ℕ) from hnm)
  suffices ∀ k : ℕ, P (Nat.toPNat ((n : ℕ) + k) (by positivity)) by
    simpa [show m = Nat.toPNat ((n : ℕ) + d) (by positivity) from Subtype.ext hd] using this d
  intro k; induction k with
  | zero =>
    simpa [show Nat.toPNat ((n : ℕ) + 0) (by positivity) = n from Subtype.ext (Nat.add_zero n)]
  | succ k ih =>
    have hsucc : Nat.toPNat ((n : ℕ) + (k + 1)) (by positivity) =
        Nat.toPNat ((n : ℕ) + k) (by positivity) + 1 :=
      Subtype.ext (Nat.add_assoc (n : ℕ) k 1).symm
    rw [hsucc]; exact hstep _ (Nat.le_add_right (n : ℕ) k) ih

private lemma pnat_sum_Ico_succ_top {M : Type*} [AddCommMonoid M] {n m : ℕ+} (hm : n ≤ m)
    (f : ℕ+ → M) : ∑ j ∈ Finset.Ico n (m + 1), f j = (∑ j ∈ Finset.Ico n m, f j) + f m := by
  have hIco : Finset.Ico n (m + 1) = insert m (Finset.Ico n m) := by
    ext j; simp only [Finset.mem_Ico, Finset.mem_insert, ← PNat.coe_le_coe, ← PNat.coe_lt_coe,
      ← PNat.coe_inj, PNat.add_coe, PNat.val_ofNat]
    have hnm : (n : ℕ) ≤ (m : ℕ) := hm; omega
  rw [hIco, Finset.sum_insert (by simp), add_comm]

private lemma pnat_sum_Ico_eq_nat {M : Type*} [AddCommMonoid M] {n m : ℕ+} (hnm : n ≤ m)
    (f : ℕ → M) : ∑ j ∈ Finset.Ico n m, f (j : ℕ) = ∑ j ∈ Finset.Ico (n : ℕ) (m : ℕ), f j := by
  refine pnat_le_induction (P := fun r ↦ ∑ j ∈ Finset.Ico n r, f (j : ℕ) =
    ∑ j ∈ Finset.Ico (n : ℕ) (r : ℕ), f j) (by simp) (fun r hr ih ↦ ?_) hnm
  rw [pnat_sum_Ico_succ_top hr, ih, PNat.add_coe, PNat.val_ofNat]
  exact (Finset.sum_Ico_succ_top hr f).symm

/-- `ℕ+`-indexed discrete Gronwall inequality (`\label{lm-G}`, `main.tex:775-785`). -/
theorem discrete_gronwall_pnat {n : ℕ+} {K u₀ : ℝ} {u z : ℕ+ → ℝ} (hK : 0 ≤ K) (hu₀ : 0 ≤ u₀)
    (hu : ∀ m : ℕ+, n ≤ m → 0 ≤ u m) (hz : ∀ m : ℕ+, n ≤ m → 0 ≤ z m)
    (hle : ∀ m : ℕ+, n ≤ m → u m ≤ K * (u₀ + ∑ j ∈ Finset.Ico n m, z j * u j)) :
    ∀ m : ℕ+, n ≤ m → u m ≤ K * u₀ * Real.exp (∑ j ∈ Finset.Ico n m, K * z j) := by
  let u' : ℕ → ℝ := fun k ↦ if hk : 0 < k then u (Nat.toPNat k hk) else 0
  let z' : ℕ → ℝ := fun k ↦ if hk : 0 < k then z (Nat.toPNat k hk) else 0
  have hgron := discrete_gronwall_nat (n := (n : ℕ)) (u := u') (z := z') hK hu₀
    (fun k hk ↦ by have hp := n.pos.trans_le hk; simp [u', hp, hu (Nat.toPNat k hp) hk])
    (fun k hk ↦ by have hp := n.pos.trans_le hk; simp [z', hp, hz (Nat.toPNat k hp) hk])
    (fun k hk ↦ by
      have hp := n.pos.trans_le hk
      let r : ℕ+ := Nat.toPNat k hp
      have hr : n ≤ r := hk
      have hu'k : u' k = u r := by simp [u', hp, r]
      have hsum : ∑ j ∈ Finset.Ico (n : ℕ) k, z' j * u' j = ∑ j ∈ Finset.Ico n r, z j * u j := by
        rw [show k = (r : ℕ) from rfl, ← pnat_sum_Ico_eq_nat hr]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp [u', z', j.pos, show Nat.toPNat (j : ℕ) j.pos = j from Subtype.ext rfl]
      rw [hu'k, hsum]; exact hle r hr)
  intro m hm
  have h := hgron (m : ℕ) hm
  have hu'm : u' (m : ℕ) = u m := by
    simp [u', m.pos, show Nat.toPNat (m : ℕ) m.pos = m from Subtype.ext rfl]
  have hsum : ∑ j ∈ Finset.Ico (n : ℕ) (m : ℕ), K * z' j = ∑ j ∈ Finset.Ico n m, K * z j := by
    rw [← pnat_sum_Ico_eq_nat hm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [z', j.pos, show Nat.toPNat (j : ℕ) j.pos = j from Subtype.ext rfl]
  rwa [hu'm, hsum] at h

/-- Backward discrete Gronwall inequality on `ℕ` over `Finset.Ico m k`: if `v, w : ℕ → ℝ` are
nonnegative on `{j | j ≤ k}`, `K * w j ≤ 1 / 2` for all `j < k`, and
`v m ≤ K * (v₀ + ∑ j ∈ Finset.Ico m k, w j * v j)` for all `m ≤ k`, then
`v m ≤ K * v₀ * Real.exp (∑ j ∈ Finset.Ico m k, 2 * K * w j)` for all `m ≤ k`. -/
theorem discrete_gronwall_nat_backward {k : ℕ} {K v₀ : ℝ} {v w : ℕ → ℝ} (hK : 0 ≤ K)
    (hv₀ : 0 ≤ v₀) (hv : ∀ j ≤ k, 0 ≤ v j) (hw : ∀ j ≤ k, 0 ≤ w j)
    (hw_small : ∀ j < k, K * w j ≤ 1 / 2)
    (hle : ∀ m ≤ k, v m ≤ K * (v₀ + ∑ j ∈ Finset.Ico m k, w j * v j)) :
    ∀ m ≤ k, v m ≤ K * v₀ * Real.exp (∑ j ∈ Finset.Ico m k, 2 * K * w j) := by
  let R : ℕ → ℝ := fun m ↦ v₀ + ∑ j ∈ Finset.Ico m k, w j * v j
  have hR_nn : ∀ m ≤ k, 0 ≤ R m := fun m _ ↦ add_nonneg hv₀ (Finset.sum_nonneg fun j hj ↦
    mul_nonneg (hw j (Finset.mem_Ico.mp hj).2.le) (hv j (Finset.mem_Ico.mp hj).2.le))
  have hR_bd : ∀ d ≤ k, R (k - d) ≤ v₀ * Real.exp (∑ j ∈ Finset.Ico (k - d) k, 2 * K * w j) := by
    intro d; induction d with
    | zero => intro _; simp [R]
    | succ d ih =>
      intro hd
      let m := k - (d + 1)
      have hmk : m < k := by omega
      have hR_step : R m = w m * v m + R (m + 1) := by
        dsimp only [R]; rw [Finset.sum_eq_sum_Ico_succ_bot hmk]; ring
      have h1 : (1 - K * w m) * R m ≤ R (m + 1) := by
        linarith [mul_le_mul_of_nonneg_left (hle m hmk.le) (hw m hmk.le)]
      let t := K * w m
      have ht0 : 0 ≤ t := mul_nonneg hK (hw m hmk.le)
      have ht_half : t ≤ 1 / 2 := hw_small m hmk
      calc R m ≤ ((1 + 2 * t) * (1 - t)) * R m :=
            le_mul_of_one_le_left (hR_nn m hmk.le) (by nlinarith)
        _ = (1 + 2 * t) * ((1 - K * w m) * R m) := by dsimp [t]; ring
        _ ≤ (1 + 2 * t) * R (m + 1) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ Real.exp (2 * t) * R (m + 1) :=
            mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (2 * t)]) (hR_nn _ hmk)
        _ ≤ Real.exp (2 * t) * (v₀ * Real.exp (∑ j ∈ Finset.Ico (m + 1) k, 2 * K * w j)) := by
            rw [show m + 1 = k - d by omega]
            exact mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hd)) (Real.exp_pos _).le
        _ = v₀ * Real.exp (∑ j ∈ Finset.Ico m k, 2 * K * w j) := by
            rw [show 2 * t = 2 * K * w m by dsimp [t]; ring,
              Finset.sum_eq_sum_Ico_succ_bot hmk, Real.exp_add]; ring
  intro m hm
  have hm_eq : k - (k - m) = m := Nat.sub_sub_self hm
  refine (hle m hm).trans ?_
  rw [← hm_eq]
  exact (mul_le_mul_of_nonneg_left (hR_bd (k - m) (Nat.sub_le k m)) hK).trans_eq (by ring)

/-- Harmonic-logarithmic upper bound (`main.tex:790`): for `1 ≤ n` and `n ≤ m`,
`∑ j ∈ Finset.Ico n m, 1 / (j + 1) ≤ log m - log n`. -/
theorem sum_inv_succ_le_log_div {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    ∑ j ∈ Finset.Ico n m, (1 : ℝ) / ((j : ℝ) + 1) ≤ Real.log (m : ℝ) - Real.log (n : ℝ) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  induction d with
  | zero => simp
  | succ d ih =>
    have hnd : n ≤ n + d := Nat.le_add_right n d
    let j := n + d
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
    have hstep : (1 : ℝ) / ((j : ℝ) + 1) ≤ Real.log ((j : ℝ) + 1) - Real.log (j : ℝ) := by
      have hlog := Real.one_sub_inv_le_log_of_pos (x := ((j : ℝ) + 1) / (j : ℝ)) (by positivity)
      rw [inv_div, Real.log_div (by positivity) hj_pos.ne'] at hlog
      have hsub : 1 - (j : ℝ) / ((j : ℝ) + 1) = 1 / ((j : ℝ) + 1) := by
        field_simp [(by positivity : (j : ℝ) + 1 ≠ 0)]; linarith
      rwa [hsub] at hlog
    rw [← Nat.add_assoc, Finset.sum_Ico_succ_top hnd,
      show (((n + d + 1 : ℕ) : ℝ)) = (j : ℝ) + 1 by simp [j, Nat.cast_add, add_assoc]]
    linarith [ih hnd]

/-- Exponential of `B` times the harmonic tail is bounded by `(m / n) ^ B` (`main.tex:788-794`). -/
theorem exp_mul_sum_inv_succ_le_rpow {n m : ℕ} {B : ℝ} (hn : 1 ≤ n) (hnm : n ≤ m) (hB : 0 ≤ B) :
    Real.exp (B * ∑ j ∈ Finset.Ico n m, (1 : ℝ) / ((j : ℝ) + 1)) ≤ ((m : ℝ) / (n : ℝ)) ^ B := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hm_pos : (0 : ℝ) < (m : ℝ) := hn_pos.trans_le (by exact_mod_cast hnm)
  rw [Real.rpow_def_of_pos (div_pos hm_pos hn_pos), Real.log_div hm_pos.ne' hn_pos.ne',
    mul_comm _ B]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sum_inv_succ_le_log_div hn hnm) hB)

/-- `ℕ+`-indexed harmonic-logarithmic sum estimate (`main.tex:790`). -/
theorem sum_pnat_inv_succ_le_log_div {n m : ℕ+} (hnm : n ≤ m) :
    ∑ j ∈ Finset.Ico n m, (1 : ℝ) / ((j : ℝ) + 1) ≤ Real.log (m : ℝ) - Real.log (n : ℝ) := by
  rw [pnat_sum_Ico_eq_nat hnm (fun j : ℕ ↦ (1 : ℝ) / ((j : ℝ) + 1))]
  exact sum_inv_succ_le_log_div n.pos hnm

/-- `ℕ+`-indexed exponential harmonic-tail power bound (`main.tex:788-794`). -/
theorem exp_mul_sum_pnat_inv_succ_le_rpow {n m : ℕ+} {B : ℝ} (hnm : n ≤ m) (hB : 0 ≤ B) :
    Real.exp (B * ∑ j ∈ Finset.Ico n m, (1 : ℝ) / ((j : ℝ) + 1)) ≤ ((m : ℝ) / (n : ℝ)) ^ B := by
  rw [pnat_sum_Ico_eq_nat hnm (fun j : ℕ ↦ (1 : ℝ) / ((j : ℝ) + 1))]
  exact exp_mul_sum_inv_succ_le_rpow n.pos hnm hB

end DiscreteGronwall

/-! ### 2. Polynomial `C^{1,1}` perturbations -/

section PolyC11Perturbation

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Polynomial `C^{1,1}` perturbation sequence `(g_n)_{n ∈ ℕ+}` on `X` with parameters `ε`, `c > 0`,
and `L > 0` (`\eqref{zero}`–`\eqref{non2}`, `main.tex:710-725`). -/
def IsPolyC11Perturbation (ε c L : ℝ) (g : ℕ+ → X → X) : Prop :=
  0 < c ∧ 0 < L ∧ (∀ n : ℕ+, ContDiff ℝ 1 (g n)) ∧
    (∀ n : ℕ+, g n 0 = 0 ∧ fderiv ℝ (g n) 0 = 0) ∧
    (∀ (n : ℕ+) (x : X), ‖fderiv ℝ (g n) x‖ ≤ c / ((n : ℝ) + 1) ^ (1 + 2 * ε)) ∧
    (∀ (n : ℕ+) (x y : X),
      ‖fderiv ℝ (g n) x - fderiv ℝ (g n) y‖ ≤ (L / ((n : ℝ) + 1) ^ (1 + 2 * ε)) * ‖x - y‖)

lemma isPolyC11Perturbation_def (ε c L : ℝ) (g : ℕ+ → X → X) :
    IsPolyC11Perturbation ε c L g =
      (0 < c ∧ 0 < L ∧ (∀ n : ℕ+, ContDiff ℝ 1 (g n)) ∧
        (∀ n : ℕ+, g n 0 = 0 ∧ fderiv ℝ (g n) 0 = 0) ∧
        (∀ (n : ℕ+) (x : X), ‖fderiv ℝ (g n) x‖ ≤ c / ((n : ℝ) + 1) ^ (1 + 2 * ε)) ∧
        (∀ (n : ℕ+) (x y : X),
          ‖fderiv ℝ (g n) x - fderiv ℝ (g n) y‖ ≤
            (L / ((n : ℝ) + 1) ^ (1 + 2 * ε)) * ‖x - y‖)) := by rfl

@[simp] lemma isPolyC11Perturbation_iff {ε c L : ℝ} {g : ℕ+ → X → X} :
    IsPolyC11Perturbation ε c L g ↔
      0 < c ∧ 0 < L ∧ (∀ n : ℕ+, ContDiff ℝ 1 (g n)) ∧
        (∀ n : ℕ+, g n 0 = 0 ∧ fderiv ℝ (g n) 0 = 0) ∧
        (∀ (n : ℕ+) (x : X), ‖fderiv ℝ (g n) x‖ ≤ c / ((n : ℝ) + 1) ^ (1 + 2 * ε)) ∧
        (∀ (n : ℕ+) (x y : X),
          ‖fderiv ℝ (g n) x - fderiv ℝ (g n) y‖ ≤
            (L / ((n : ℝ) + 1) ^ (1 + 2 * ε)) * ‖x - y‖) := by rfl

/-- Mean-value Lipschitz estimate for `g n` from `\eqref{non1}`. -/
theorem IsPolyC11Perturbation.norm_sub_le {ε c L : ℝ} {g : ℕ+ → X → X}
    (hg : IsPolyC11Perturbation ε c L g) (n : ℕ+) (x y : X) :
    ‖g n x - g n y‖ ≤ (c / ((n : ℝ) + 1) ^ (1 + 2 * ε)) * ‖x - y‖ := by
  obtain ⟨_, _, hcd, _, hdf, _⟩ := isPolyC11Perturbation_iff.mp hg
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ ↦ (hcd n).differentiable one_ne_zero z) (fun z _ ↦ hdf n z) (mem_univ y) (mem_univ x)

/-- `LipschitzWith` packaging of `IsPolyC11Perturbation.norm_sub_le`. -/
theorem IsPolyC11Perturbation.lipschitzWith {ε c L : ℝ} {g : ℕ+ → X → X}
    (hg : IsPolyC11Perturbation ε c L g) (n : ℕ+) :
    LipschitzWith ⟨c / ((n : ℝ) + 1) ^ (1 + 2 * ε),
      div_nonneg (isPolyC11Perturbation_iff.mp hg).1.le
        (Real.rpow_pos_of_pos (by positivity) _).le⟩ (g n) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm]; exact hg.norm_sub_le n x y

/-- Quadratic bound at `0` from `g_n(0) = 0`, `Dg_n(0) = 0`, and `\eqref{non2}`
(`main.tex:1050-1051`). -/
theorem IsPolyC11Perturbation.norm_apply_le_sq {ε c L : ℝ} {g : ℕ+ → X → X}
    (hg : IsPolyC11Perturbation ε c L g) (n : ℕ+) (x : X) :
    ‖g n x‖ ≤ (L / ((n : ℝ) + 1) ^ (1 + 2 * ε)) * ‖x‖ ^ 2 := by
  obtain ⟨_, hL, hcd, h0, _, hlip⟩ := isPolyC11Perturbation_iff.mp hg
  have hL_nn : 0 ≤ L / ((n : ℝ) + 1) ^ (1 + 2 * ε) :=
    div_nonneg hL.le (Real.rpow_pos_of_pos (by positivity) _).le
  have hfderiv : ∀ z ∈ segment ℝ (0 : X) x,
      ‖fderiv ℝ (g n) z‖ ≤ (L / ((n : ℝ) + 1) ^ (1 + 2 * ε)) * ‖x‖ := by
    rintro z ⟨a, b, _, hb, hab, rfl⟩
    rw [show a • (0 : X) + b • x = b • x by simp]
    have hb_le : b ≤ 1 := by linarith
    calc ‖fderiv ℝ (g n) (b • x)‖ = ‖fderiv ℝ (g n) (b • x) - fderiv ℝ (g n) 0‖ := by
          rw [(h0 n).2, sub_zero]
      _ ≤ (L / ((n : ℝ) + 1) ^ (1 + 2 * ε)) * ‖b • x - 0‖ := hlip n (b • x) 0
      _ = (L / ((n : ℝ) + 1) ^ (1 + 2 * ε)) * (b * ‖x‖) := by
          rw [sub_zero, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb]
      _ ≤ (L / ((n : ℝ) + 1) ^ (1 + 2 * ε)) * (1 * ‖x‖) := by gcongr
      _ = (L / ((n : ℝ) + 1) ^ (1 + 2 * ε)) * ‖x‖ := by ring
  simpa [(h0 n).1, sq, mul_assoc] using
    (convex_segment (0 : X) x).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ (hcd n).differentiable one_ne_zero z) hfderiv
      (left_mem_segment ℝ 0 x) (right_mem_segment ℝ 0 x)

end PolyC11Perturbation

/-! ### 3. Global `C^1`-diffeomorphism step maps and two-parameter nonlinear cocycle -/

section DiffeoCocycleAux

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma pnat_coe_add_one_real (n : ℕ+) : (((n + 1 : ℕ+) : ℕ) : ℝ) = (n : ℝ) + 1 := by
  rw [PNat.add_coe, PNat.val_ofNat, Nat.cast_add, Nat.cast_one]

private lemma pnat_add_one_le_of_lt {j k : ℕ+} (hjk : j < k) : j + 1 ≤ k := by
  rw [← PNat.coe_le_coe, PNat.add_coe, PNat.val_ofNat]
  have hlt : (j : ℕ) < (k : ℕ) := hjk; omega

private lemma rpow_two_eps_div_one_add (ε : ℝ) (n : ℕ+) :
    ((n : ℝ) + 1) ^ (2 * ε) / ((n : ℝ) + 1) ^ (1 + 2 * ε) = 1 / ((n : ℝ) + 1) := by
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [Real.rpow_add hpos 1 (2 * ε), Real.rpow_one]
  field_simp [hpos.ne', (Real.rpow_pos_of_pos hpos (2 * ε)).ne']

private lemma div_rpow_mul_div_rpow {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (p : ℝ) :
    (a / b) ^ p * (b / c) ^ p = (a / c) ^ p := by
  rw [← Real.mul_rpow (div_pos ha hb).le (div_pos hb hc).le, div_mul_div_cancel₀ hb.ne']

private lemma div_rpow_mul_inv_eq_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (p : ℝ) :
    (a / b) ^ p * (b / a) ^ p = 1 := by
  rw [div_rpow_mul_div_rpow ha hb ha p, div_self ha.ne', Real.one_rpow]

private lemma rpow_div_succ_le (k j : ℕ+) {a : ℝ} (ha : 0 ≤ a) :
    ((k : ℝ) / (((j + 1 : ℕ+) : ℕ) : ℝ)) ^ a ≤ ((k : ℝ) / (j : ℝ)) ^ a := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr k.pos
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr j.pos
  rw [pnat_coe_add_one_real]
  exact Real.rpow_le_rpow (by positivity)
    (div_le_div_of_nonneg_left hk_pos.le hj_pos (by linarith)) ha

private lemma sum_pnat_inv_succ_le_sub_one {m k : ℕ+} (hmk : m ≤ k) :
    ∑ j ∈ Finset.Ico m k, (1 : ℝ) / ((j : ℝ) + 1) ≤ (k : ℝ) / (m : ℝ) - 1 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr m.pos
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr k.pos
  have h1 := sum_pnat_inv_succ_le_log_div hmk
  rw [← Real.log_div hk_pos.ne' hm_pos.ne'] at h1
  exact h1.trans (Real.log_le_sub_one_of_pos (div_pos hk_pos hm_pos))

private lemma isEquivToNorm_of_polyBounds {S : ℕ+ → ModuleNorm ℝ X} {C ε : ℝ} (hC : 0 < C)
    (hS : ∀ (n : ℕ+) (x : X), ‖x‖ ≤ S n x ∧ S n x ≤ C * (n : ℝ) ^ (2 * ε) * ‖x‖) (n : ℕ+) :
    (S n).IsEquivToNorm :=
  ⟨1, zero_lt_one, C * (n : ℝ) ^ (2 * ε),
    mul_pos hC (Real.rpow_pos_of_pos (Nat.cast_pos.mpr n.pos) _),
    fun x ↦ ⟨by simpa using (hS n x).1, (hS n x).2⟩⟩

private lemma moduleNorm_sum_le {ι : Type*} (ν : ModuleNorm ℝ X) (s : Finset ι) (f : ι → X) :
    ν (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ν (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ν.apply_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (ν.apply_add_le _ _).trans (add_le_add le_rfl ih)

private lemma moduleNorm_apply_one_le_of_hasDerivAt {ν : ModuleNorm ℝ X} (hν : ν.IsEquivToNorm)
    {g g' : ℝ → X} {B : ℝ} (hg0 : g 0 = 0) (hg : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' t) t)
    (hbound : ∀ t ∈ Ico (0 : ℝ) 1, ν (g' t) ≤ B) : ν (g 1) ≤ B := by
  have hcont_ν : Continuous ν := hν.continuous
  obtain ⟨_, _, c₂, hc₂, hupper⟩ := hν
  have hcont_νg : ContinuousOn (fun t ↦ ν (g t)) (Icc 0 1) :=
    hcont_ν.comp_continuousOn fun t ht ↦ (hg t ht).continuousAt.continuousWithinAt
  have h_fenc := image_le_of_liminf_slope_right_le_deriv_boundary
    (f := fun t ↦ ν (g t)) (B := fun t ↦ B * t) (B' := fun _ ↦ B) (a := 0) (b := 1)
    hcont_νg (by simp [hg0]) (continuous_const.mul continuous_id).continuousOn
    (fun t _ ↦ by simpa using (hasDerivWithinAt_id t (Ici t)).const_mul B)
    (fun t ht r hr ↦ ?_)
  · simpa using h_fenc (right_mem_Icc.mpr zero_le_one)
  · have hε : 0 < (r - B) / c₂ := div_pos (sub_pos.mpr hr) hc₂
    have hslope : Tendsto (slope g t) (𝓝[>] t) (𝓝 (g' t)) :=
      (hasDerivAt_iff_tendsto_slope.mp (hg t (Ico_subset_Icc_self ht))).mono_left
        (nhdsWithin_mono t fun _ hz ↦ ne_of_gt hz)
    have hev₁ : ∀ᶠ z in 𝓝[>] t, ‖slope g t z - g' t‖ < (r - B) / c₂ := by
      simpa only [dist_eq_norm] using (Metric.tendsto_nhds.mp hslope) _ hε
    refine (hev₁.and (eventually_nhdsWithin_of_forall fun _ hz ↦ hz)).frequently.mono
      fun z ⟨hz_dist, htz⟩ ↦ ?_
    calc slope (fun s ↦ ν (g s)) t z = (z - t)⁻¹ * (ν (g z) - ν (g t)) := by
          simp only [slope_def_field, div_eq_inv_mul]
      _ ≤ (z - t)⁻¹ * ν (g z - g t) :=
          mul_le_mul_of_nonneg_left ((le_abs_self _).trans (ν.abs_sub_apply_le _ _))
            (inv_nonneg.mpr (sub_pos.mpr htz).le)
      _ = ν (g' t + (slope g t z - g' t)) := by
          rw [add_sub_cancel, slope_def_module, ν.apply_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr (sub_pos.mpr htz))]
      _ ≤ B + c₂ * ‖slope g t z - g' t‖ :=
          (ν.apply_add_le _ _).trans (add_le_add (hbound t ht) (hupper _).2)
      _ < B + c₂ * ((r - B) / c₂) := by gcongr
      _ = r := by rw [mul_div_cancel₀ _ hc₂.ne']; ring

private lemma moduleNorm_sub_le_of_fderiv_le {ν : ModuleNorm ℝ X} (hν : ν.IsEquivToNorm)
    {F : X → X} {B : ℝ} (hF : Differentiable ℝ F) (x y : X)
    (hbound : ∀ z : X, ν (fderiv ℝ F z (x - y)) ≤ B) : ν (F x - F y) ≤ B := by
  let γ : ℝ → X := fun s ↦ F (y + s • (x - y)) - F y
  have hγ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt γ (fderiv ℝ F (y + t • (x - y)) (x - y)) t :=
    fun t _ ↦ (HasFDerivAt.comp_hasDerivAt t (hF (y + t • (x - y))).hasFDerivAt
      (by simpa using ((hasDerivAt_id t).smul_const (x - y)).const_add y)).sub_const (F y)
  simpa [γ] using moduleNorm_apply_one_le_of_hasDerivAt hν (by simp [γ]) hγ fun _ _ ↦ hbound _

private lemma norm_symm_le_of_polyGrowth {S : ℕ+ → ModuleNorm ℝ X} {A : ℕ+ → (X ≃L[ℝ] X)}
    {C ε K' a : ℝ}
    (hS : ∀ (n : ℕ+) (x : X), ‖x‖ ≤ S n x ∧ S n x ≤ C * (n : ℝ) ^ (2 * ε) * ‖x‖)
    (hbg : HasPNatPolyGrowthWith S A K' a) (hC : 0 < C) (n : ℕ+) :
    ‖((A n).symm : X →L[ℝ] X)‖ ≤ K' * (2 : ℝ) ^ a * C * ((n : ℝ) + 1) ^ (2 * ε) := by
  obtain ⟨hK', ha, hgrowth⟩ := hasPNatPolyGrowthWith_iff.mp hbg
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast n.pos
  have hstep : (A n).symm x = pnatCocycle A n (n + 1) x := by
    rw [← pnatCocycle_symm A (n + 1) n, pnatCocycle_add_one_self]
  have hrpow : ((((n + 1 : ℕ+) : ℕ) : ℝ) / (n : ℝ)) ^ a ≤ (2 : ℝ) ^ a := by
    refine Real.rpow_le_rpow (by positivity) ?_ ha.le
    rw [pnat_coe_add_one_real, div_le_iff₀ hn_pos]; linarith
  have h3 : S (n + 1) x ≤ C * ((n : ℝ) + 1) ^ (2 * ε) * ‖x‖ := by
    simpa [pnat_coe_add_one_real] using (hS (n + 1) x).2
  calc ‖(A n).symm x‖ ≤ S n (pnatCocycle A n (n + 1) x) := by rw [← hstep]; exact (hS n _).1
    _ ≤ K' * ((((n + 1 : ℕ+) : ℕ) : ℝ) / (n : ℝ)) ^ a * S (n + 1) x :=
        (hgrowth (n + 1) n (by simp [← PNat.coe_le_coe])).2 x
    _ ≤ K' * (2 : ℝ) ^ a * (C * ((n : ℝ) + 1) ^ (2 * ε) * ‖x‖) :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow hK'.le)
          ((S (n + 1)).apply_nonneg x)).trans (mul_le_mul_of_nonneg_left h3 (by positivity))
    _ = K' * (2 : ℝ) ^ a * C * ((n : ℝ) + 1) ^ (2 * ε) * ‖x‖ := by ring

private lemma polyStep_lip_mul_symm_lt_one {S : ℕ+ → ModuleNorm ℝ X} {A : ℕ+ → (X ≃L[ℝ] X)}
    {g : ℕ+ → X → X} {C ε K' a c L : ℝ} (hC : 0 < C)
    (hS : ∀ (n : ℕ+) (x : X), ‖x‖ ≤ S n x ∧ S n x ≤ C * (n : ℝ) ^ (2 * ε) * ‖x‖)
    (hbg : HasPNatPolyGrowthWith S A K' a) (hg : IsPolyC11Perturbation ε c L g)
    (hc_small : c * C * K' * (2 : ℝ) ^ a ≤ 1 / 2) (n : ℕ+) :
    (c / ((n : ℝ) + 1) ^ (1 + 2 * ε)) * ‖((A n).symm : X →L[ℝ] X)‖ < 1 := by
  have hc_pos : 0 < c := (isPolyC11Perturbation_iff.mp hg).1
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast n.pos
  calc (c / ((n : ℝ) + 1) ^ (1 + 2 * ε)) * ‖((A n).symm : X →L[ℝ] X)‖
      ≤ (c / ((n : ℝ) + 1) ^ (1 + 2 * ε)) * (K' * (2 : ℝ) ^ a * C * ((n : ℝ) + 1) ^ (2 * ε)) :=
        mul_le_mul_of_nonneg_left (norm_symm_le_of_polyGrowth hS hbg hC n)
          (div_nonneg hc_pos.le (by positivity))
    _ = (c * C * K' * (2 : ℝ) ^ a) *
          (((n : ℝ) + 1) ^ (2 * ε) / ((n : ℝ) + 1) ^ (1 + 2 * ε)) := by ring
    _ = (c * C * K' * (2 : ℝ) ^ a) / ((n : ℝ) + 1) := by
        rw [rpow_two_eps_div_one_add, mul_one_div]
    _ ≤ (1 / 2) / 2 := div_le_div₀ (by norm_num) hc_small (by norm_num) (by linarith)
    _ < 1 := by norm_num

private lemma polyPerturb_fderiv_apply_le {S : ℕ+ → ModuleNorm ℝ X} {g : ℕ+ → X → X}
    {C ε c L : ℝ} (hC : 0 < C)
    (hS : ∀ (n : ℕ+) (x : X), ‖x‖ ≤ S n x ∧ S n x ≤ C * (n : ℝ) ^ (2 * ε) * ‖x‖)
    (hg : IsPolyC11Perturbation ε c L g) (j : ℕ+) (x v : X) :
    S (j + 1) (fderiv ℝ (g j) x v) ≤ (c * C / ((j : ℝ) + 1)) * S j v := by
  obtain ⟨hc, _, _, _, hdf, _⟩ := isPolyC11Perturbation_iff.mp hg
  have h1 : S (j + 1) (fderiv ℝ (g j) x v) ≤ C * ((j : ℝ) + 1) ^ (2 * ε) * ‖fderiv ℝ (g j) x v‖ :=
    by simpa [pnat_coe_add_one_real] using (hS (j + 1) (fderiv ℝ (g j) x v)).2
  have h2 : ‖fderiv ℝ (g j) x v‖ ≤ (c / ((j : ℝ) + 1) ^ (1 + 2 * ε)) * ‖v‖ :=
    ((fderiv ℝ (g j) x).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hdf j x) (norm_nonneg v))
  calc S (j + 1) (fderiv ℝ (g j) x v)
      ≤ C * ((j : ℝ) + 1) ^ (2 * ε) * ((c / ((j : ℝ) + 1) ^ (1 + 2 * ε)) * ‖v‖) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    _ = (c * C / ((j : ℝ) + 1)) * ‖v‖ := by
        rw [show C * ((j : ℝ) + 1) ^ (2 * ε) * ((c / ((j : ℝ) + 1) ^ (1 + 2 * ε)) * ‖v‖) =
          (c * C) * (((j : ℝ) + 1) ^ (2 * ε) / ((j : ℝ) + 1) ^ (1 + 2 * ε)) * ‖v‖ by ring,
          rpow_two_eps_div_one_add]; ring
    _ ≤ (c * C / ((j : ℝ) + 1)) * S j v := mul_le_mul_of_nonneg_left (hS j v).1 (by positivity)

private lemma polyPerturb_fderiv_sub_apply_le {S : ℕ+ → ModuleNorm ℝ X} {g : ℕ+ → X → X}
    {C ε c L : ℝ} (hC : 0 < C)
    (hS : ∀ (n : ℕ+) (x : X), ‖x‖ ≤ S n x ∧ S n x ≤ C * (n : ℝ) ^ (2 * ε) * ‖x‖)
    (hg : IsPolyC11Perturbation ε c L g) (j : ℕ+) (x y v : X) :
    S (j + 1) ((fderiv ℝ (g j) x - fderiv ℝ (g j) y) v) ≤
      (L * C / ((j : ℝ) + 1)) * S j (x - y) * S j v := by
  obtain ⟨_, hL, _, _, _, hlip⟩ := isPolyC11Perturbation_iff.mp hg
  have h1 : S (j + 1) ((fderiv ℝ (g j) x - fderiv ℝ (g j) y) v) ≤
      C * ((j : ℝ) + 1) ^ (2 * ε) * ‖(fderiv ℝ (g j) x - fderiv ℝ (g j) y) v‖ := by
    simpa [pnat_coe_add_one_real] using (hS (j + 1) _).2
  have h2 : ‖(fderiv ℝ (g j) x - fderiv ℝ (g j) y) v‖ ≤
      ((L / ((j : ℝ) + 1) ^ (1 + 2 * ε)) * ‖x - y‖) * ‖v‖ :=
    ((fderiv ℝ (g j) x - fderiv ℝ (g j) y).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hlip j x y) (norm_nonneg v))
  have hv : ‖x - y‖ * ‖v‖ ≤ S j (x - y) * S j v :=
    mul_le_mul (hS j (x - y)).1 (hS j v).1 (norm_nonneg v) ((S j).apply_nonneg _)
  calc S (j + 1) ((fderiv ℝ (g j) x - fderiv ℝ (g j) y) v)
      ≤ C * ((j : ℝ) + 1) ^ (2 * ε) * (((L / ((j : ℝ) + 1) ^ (1 + 2 * ε)) * ‖x - y‖) * ‖v‖) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    _ = (L * C / ((j : ℝ) + 1)) * (‖x - y‖ * ‖v‖) := by
        rw [show C * ((j : ℝ) + 1) ^ (2 * ε) *
            (((L / ((j : ℝ) + 1) ^ (1 + 2 * ε)) * ‖x - y‖) * ‖v‖) =
          (L * C) * (((j : ℝ) + 1) ^ (2 * ε) / ((j : ℝ) + 1) ^ (1 + 2 * ε)) *
            (‖x - y‖ * ‖v‖) by ring, rpow_two_eps_div_one_add]; ring
    _ ≤ (L * C / ((j : ℝ) + 1)) * (S j (x - y) * S j v) :=
        mul_le_mul_of_nonneg_left hv (by positivity)
    _ = (L * C / ((j : ℝ) + 1)) * S j (x - y) * S j v := by ring

private lemma polyPerturb_apply_sq_le {S : ℕ+ → ModuleNorm ℝ X} {g : ℕ+ → X → X}
    {C ε c L : ℝ} (hC : 0 < C)
    (hS : ∀ (n : ℕ+) (x : X), ‖x‖ ≤ S n x ∧ S n x ≤ C * (n : ℝ) ^ (2 * ε) * ‖x‖)
    (hg : IsPolyC11Perturbation ε c L g) (j : ℕ+) (x : X) :
    S (j + 1) (g j x) ≤ (L * C / ((j : ℝ) + 1)) * (S j x) ^ 2 := by
  have hL : 0 < L := (isPolyC11Perturbation_iff.mp hg).2.1
  have h1 : S (j + 1) (g j x) ≤ C * ((j : ℝ) + 1) ^ (2 * ε) * ‖g j x‖ := by
    simpa [pnat_coe_add_one_real] using (hS (j + 1) (g j x)).2
  calc S (j + 1) (g j x)
      ≤ C * ((j : ℝ) + 1) ^ (2 * ε) * ((L / ((j : ℝ) + 1) ^ (1 + 2 * ε)) * ‖x‖ ^ 2) :=
        h1.trans (mul_le_mul_of_nonneg_left (hg.norm_apply_le_sq j x) (by positivity))
    _ = (L * C / ((j : ℝ) + 1)) * ‖x‖ ^ 2 := by
        rw [show C * ((j : ℝ) + 1) ^ (2 * ε) * ((L / ((j : ℝ) + 1) ^ (1 + 2 * ε)) * ‖x‖ ^ 2) =
          (L * C) * (((j : ℝ) + 1) ^ (2 * ε) / ((j : ℝ) + 1) ^ (1 + 2 * ε)) * ‖x‖ ^ 2 by ring,
          rpow_two_eps_div_one_add]; ring
    _ ≤ (L * C / ((j : ℝ) + 1)) * (S j x) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg x) (hS j x).1 2) (by positivity)

private noncomputable def intDiffeoFwd (G : ℤ → ContDiffDiffeomorph ℝ 1 X X) (n : ℤ) :
    ℕ → ContDiffDiffeomorph ℝ 1 X X
  | 0 => ContDiffDiffeomorph.refl ℝ 1 X
  | k + 1 => (intDiffeoFwd G n k).trans (G (n + k))

private lemma intDiffeoFwd_add (G : ℤ → ContDiffDiffeomorph ℝ 1 X X) (n : ℤ) (a b : ℕ) :
    intDiffeoFwd G n (a + b) = (intDiffeoFwd G n a).trans (intDiffeoFwd G (n + a) b) := by
  induction b with
  | zero => ext x; simp [intDiffeoFwd]
  | succ b ih =>
    change (intDiffeoFwd G n (a + b)).trans (G (n + ↑(a + b))) =
      (intDiffeoFwd G n a).trans ((intDiffeoFwd G (n + ↑a) b).trans (G ((n + ↑a) + ↑b)))
    rw [ih, show n + ↑(a + b) = (n + ↑a) + ↑b by omega]; ext x; rfl

private noncomputable def intDiffeoCocycle (G : ℤ → ContDiffDiffeomorph ℝ 1 X X) (m n : ℤ) :
    ContDiffDiffeomorph ℝ 1 X X :=
  if n ≤ m then intDiffeoFwd G n (m - n).toNat else (intDiffeoFwd G m (n - m).toNat).symm

private lemma intDiffeoCocycle_self (G : ℤ → ContDiffDiffeomorph ℝ 1 X X) (n : ℤ) :
    intDiffeoCocycle G n n = ContDiffDiffeomorph.refl ℝ 1 X := by
  simp [intDiffeoCocycle, intDiffeoFwd]

private lemma intDiffeoCocycle_symm (G : ℤ → ContDiffDiffeomorph ℝ 1 X X) (m n : ℤ) :
    (intDiffeoCocycle G m n).symm = intDiffeoCocycle G n m := by
  rcases lt_trichotomy m n with hmn | rfl | hnm
  · simp [intDiffeoCocycle, show ¬ n ≤ m by omega, hmn.le, ContDiffDiffeomorph.symm_symm]
  · simp [intDiffeoCocycle_self, ContDiffDiffeomorph.symm_refl]
  · simp [intDiffeoCocycle, hnm.le, show ¬ m ≤ n by omega]

private lemma intDiffeoCocycle_add_one_left (G : ℤ → ContDiffDiffeomorph ℝ 1 X X) (m n : ℤ) :
    intDiffeoCocycle G (m + 1) n = (intDiffeoCocycle G m n).trans (G m) := by
  by_cases hnm : n ≤ m
  · simp only [intDiffeoCocycle, show n ≤ m + 1 by omega, hnm, ↓reduceIte,
      show (m + 1 - n).toNat = (m - n).toNat + 1 by omega, intDiffeoFwd,
      show n + ↑(m - n).toNat = m by omega]
  · rcases eq_or_lt_of_le (show m + 1 ≤ n by omega) with rfl | h_lt
    · rw [intDiffeoCocycle_self]
      simp only [intDiffeoCocycle, hnm, ↓reduceIte, show (m + 1 - m).toNat = 0 + 1 by omega,
        intDiffeoFwd, Nat.cast_zero, add_zero]
      ext x; simp [ContDiffDiffeomorph.apply_symm_apply]
    · simp only [intDiffeoCocycle, show ¬ n ≤ m + 1 by omega, hnm, ↓reduceIte,
        show (n - m).toNat = 1 + (n - (m + 1)).toNat by omega, intDiffeoFwd_add, Nat.cast_one]
      rw [show intDiffeoFwd G m 1 = G m by ext z; simp [intDiffeoFwd]]
      ext x; simp [ContDiffDiffeomorph.symm_trans_apply, ContDiffDiffeomorph.apply_symm_apply]

private lemma intDiffeoCocycle_comp (G : ℤ → ContDiffDiffeomorph ℝ 1 X X) (m k n : ℤ) :
    (intDiffeoCocycle G k n).trans (intDiffeoCocycle G m k) = intDiffeoCocycle G m n := by
  have hsub : ∀ p q : ℤ,
      intDiffeoCocycle G (p - 1) q = (intDiffeoCocycle G p q).trans (G (p - 1)).symm := fun p q ↦ by
    have h := intDiffeoCocycle_add_one_left G (p - 1) q; rw [sub_add_cancel] at h
    ext x; rw [h]; simp [ContDiffDiffeomorph.symm_apply_apply]
  suffices ∀ d : ℤ, (intDiffeoCocycle G k n).trans (intDiffeoCocycle G (k + d) k) =
      intDiffeoCocycle G (k + d) n by simpa [add_sub_cancel] using this (m - k)
  intro d; induction d using Int.induction_on with
  | zero => ext x; simp [intDiffeoCocycle_self]
  | succ i ih =>
    rw [show k + (↑i + 1) = (k + ↑i) + 1 by omega, intDiffeoCocycle_add_one_left,
      intDiffeoCocycle_add_one_left]; ext x
    simpa using DFunLike.congr_fun (congrArg (fun e ↦ e.trans (G (k + ↑i))) ih) x
  | pred i ih =>
    rw [show k + (-↑i - 1) = (k + -↑i) - 1 by omega, hsub, hsub]; ext x
    simpa using DFunLike.congr_fun (congrArg (fun e ↦ e.trans (G (k + -↑i - 1)).symm) ih) x

private noncomputable def intExtendDiffeo (G : ℕ+ → ContDiffDiffeomorph ℝ 1 X X) (k : ℤ) :
    ContDiffDiffeomorph ℝ 1 X X :=
  if hk : 1 ≤ k then G (Nat.toPNat k.toNat (by omega)) else ContDiffDiffeomorph.refl ℝ 1 X

private lemma intExtendDiffeo_coe (G : ℕ+ → ContDiffDiffeomorph ℝ 1 X X) (n : ℕ+) :
    intExtendDiffeo G (n : ℤ) = G n := by
  simp only [intExtendDiffeo, Nat.one_le_cast.mpr n.pos, ↓reduceDIte]
  exact congrArg G (Subtype.ext (Int.toNat_natCast n))

end DiffeoCocycleAux

section PolyNonlinearCocycle

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {S : ℕ+ → ModuleNorm ℝ X} {A : ℕ+ → (X ≃L[ℝ] X)} {g : ℕ+ → X → X} {C ε K' a c L : ℝ}
  (hC : 0 < C)
  (hS : ∀ (n : ℕ+) (x : X), ‖x‖ ≤ S n x ∧ S n x ≤ C * (n : ℝ) ^ (2 * ε) * ‖x‖)
  (hbg : HasPNatPolyGrowthWith S A K' a)
  (hg : IsPolyC11Perturbation ε c L g)
  (hc_small : c * C * K' * (2 : ℝ) ^ a ≤ 1 / 2)

/-- Global `C^1` diffeomorphism `G_n(x) = A_n x + g_n(x)` at step `n ∈ ℕ+` (`main.tex:740`),
obtained via `ContinuousLinearEquiv.isContDiffDiffeomorph_add_lipschitz` when
`c * C * K' * 2 ^ a ≤ 1 / 2`. -/
noncomputable def polyStepDiffeo (n : ℕ+) : ContDiffDiffeomorph ℝ 1 X X :=
  ((A n).isContDiffDiffeomorph_add_lipschitz (n := 1) le_rfl (hg.lipschitzWith n)
    ((isPolyC11Perturbation_iff.mp hg).2.2.1 n)
    (polyStep_lip_mul_symm_lt_one hC hS hbg hg hc_small n)).toContDiffDiffeomorph

@[simp] lemma polyStepDiffeo_apply (n : ℕ+) (x : X) :
    polyStepDiffeo hC hS hbg hg hc_small n x = A n x + g n x :=
  IsContDiffDiffeomorph.toContDiffDiffeomorph_apply _ x

lemma polyStepDiffeo_zero (n : ℕ+) :
    polyStepDiffeo hC hS hbg hg hc_small n 0 = 0 := by
  simp [(isPolyC11Perturbation_iff.mp hg).2.2.2.1 n]

/-- Two-parameter invertible `C^1` nonlinear cocycle `𝒢(m, n)` generated by `A_n + g_n`
(`main.tex:740-748`). -/
noncomputable def polyNonlinearCocycle (m n : ℕ+) : ContDiffDiffeomorph ℝ 1 X X :=
  intDiffeoCocycle (intExtendDiffeo (polyStepDiffeo hC hS hbg hg hc_small)) (m : ℤ) (n : ℤ)

@[simp] lemma polyNonlinearCocycle_self (n : ℕ+) :
    polyNonlinearCocycle hC hS hbg hg hc_small n n = ContDiffDiffeomorph.refl ℝ 1 X :=
  intDiffeoCocycle_self _ _

@[simp] lemma polyNonlinearCocycle_symm (m n : ℕ+) :
    (polyNonlinearCocycle hC hS hbg hg hc_small m n).symm =
      polyNonlinearCocycle hC hS hbg hg hc_small n m :=
  intDiffeoCocycle_symm _ _ _

lemma polyNonlinearCocycle_add_one_left (m n : ℕ+) (x : X) :
    polyNonlinearCocycle hC hS hbg hg hc_small (m + 1) n x =
      A m (polyNonlinearCocycle hC hS hbg hg hc_small m n x) +
        g m (polyNonlinearCocycle hC hS hbg hg hc_small m n x) := by
  have hcast : (((m + 1 : ℕ+) : ℕ) : ℤ) = ((m : ℕ) : ℤ) + 1 := by
    rw [PNat.add_coe, PNat.val_ofNat, Nat.cast_add, Nat.cast_one]
  change intDiffeoCocycle _ (((m + 1 : ℕ+) : ℕ) : ℤ) (n : ℤ) x = _
  rw [hcast, intDiffeoCocycle_add_one_left, intExtendDiffeo_coe]; rfl

@[simp] lemma polyNonlinearCocycle_add_one_self (n : ℕ+) :
    polyNonlinearCocycle hC hS hbg hg hc_small (n + 1) n =
      polyStepDiffeo hC hS hbg hg hc_small n := by
  ext x; simp [polyNonlinearCocycle_add_one_left]

/-- Two-parameter cocycle composition law for `polyNonlinearCocycle`. -/
theorem polyNonlinearCocycle_comp (m k n : ℕ+) :
    (polyNonlinearCocycle hC hS hbg hg hc_small k n).trans
      (polyNonlinearCocycle hC hS hbg hg hc_small m k) =
        polyNonlinearCocycle hC hS hbg hg hc_small m n :=
  intDiffeoCocycle_comp _ _ _ _

@[simp] lemma polyNonlinearCocycle_comp_apply (m k n : ℕ+) (x : X) :
    polyNonlinearCocycle hC hS hbg hg hc_small m k
      (polyNonlinearCocycle hC hS hbg hg hc_small k n x) =
        polyNonlinearCocycle hC hS hbg hg hc_small m n x :=
  DFunLike.congr_fun (polyNonlinearCocycle_comp hC hS hbg hg hc_small m k n) x

/-- Every transition of `polyNonlinearCocycle` fixes `0`. -/
@[simp] theorem polyNonlinearCocycle_zero (m n : ℕ+) :
    polyNonlinearCocycle hC hS hbg hg hc_small m n 0 = 0 := by
  have hfwd : ∀ {q p : ℕ+}, p ≤ q → polyNonlinearCocycle hC hS hbg hg hc_small q p 0 = 0 :=
    fun {q p} hpq ↦ pnat_le_induction
      (P := fun r ↦ polyNonlinearCocycle hC hS hbg hg hc_small r p 0 = 0) (by simp)
      (fun r _ ih ↦ by rw [polyNonlinearCocycle_add_one_left, ih, map_zero,
        ((isPolyC11Perturbation_iff.mp hg).2.2.2.1 r).1, add_zero]) hpq
  rcases le_total n m with hnm | hmn
  · exact hfwd hnm
  · apply (polyNonlinearCocycle hC hS hbg hg hc_small n m).injective
    rw [polyNonlinearCocycle_comp_apply, polyNonlinearCocycle_self, ContDiffDiffeomorph.refl_apply,
      hfwd hmn]

/-- Forward variation-of-constants (Duhamel) formula (`\eqref{G}`, `main.tex:751`): for `n ≤ m`,
`𝒢(m, n)(x) = \cA(m, n) x + ∑ j ∈ Finset.Ico n m, \cA(m, j + 1) g_j(𝒢(j, n)(x))`. -/
theorem polyNonlinearCocycle_duhamel_forward {m n : ℕ+} (hnm : n ≤ m) (x : X) :
    polyNonlinearCocycle hC hS hbg hg hc_small m n x =
      pnatCocycle A m n x + ∑ j ∈ Finset.Ico n m,
        pnatCocycle A m (j + 1) (g j (polyNonlinearCocycle hC hS hbg hg hc_small j n x)) := by
  let 𝒢 := polyNonlinearCocycle hC hS hbg hg hc_small
  refine pnat_le_induction (P := fun r ↦ 𝒢 r n x = pnatCocycle A r n x +
    ∑ j ∈ Finset.Ico n r, pnatCocycle A r (j + 1) (g j (𝒢 j n x))) (by simp [𝒢])
    (fun r hr ih ↦ ?_) hnm
  calc 𝒢 (r + 1) n x = A r (𝒢 r n x) + g r (𝒢 r n x) :=
        polyNonlinearCocycle_add_one_left _ _ _ _ _ r n x
    _ = A r (pnatCocycle A r n x +
          ∑ j ∈ Finset.Ico n r, pnatCocycle A r (j + 1) (g j (𝒢 j n x))) + g r (𝒢 r n x) := by
        rw [ih]
    _ = pnatCocycle A (r + 1) n x + ∑ j ∈ Finset.Ico n (r + 1),
          pnatCocycle A (r + 1) (j + 1) (g j (𝒢 j n x)) := by
        rw [map_add, map_sum, ← pnatCocycle_add_one_left, pnat_sum_Ico_succ_top hr, add_assoc]
        congr 2
        · exact Finset.sum_congr rfl fun j _ ↦ (pnatCocycle_add_one_left A r (j + 1) _).symm
        · simp

/-- Backward variation-of-constants (Duhamel) formula: for `m ≤ k`,
`𝒢(m, k)(x) = \cA(m, k) x - ∑ j ∈ Finset.Ico m k, \cA(m, j + 1) g_j(𝒢(j, k)(x))`. -/
theorem polyNonlinearCocycle_duhamel_backward {m k : ℕ+} (hmk : m ≤ k) (x : X) :
    polyNonlinearCocycle hC hS hbg hg hc_small m k x =
      pnatCocycle A m k x - ∑ j ∈ Finset.Ico m k,
        pnatCocycle A m (j + 1) (g j (polyNonlinearCocycle hC hS hbg hg hc_small j k x)) := by
  let 𝒢 := polyNonlinearCocycle hC hS hbg hg hc_small
  revert x
  refine pnat_le_induction (P := fun r ↦ ∀ z : X, 𝒢 m r z = pnatCocycle A m r z -
    ∑ j ∈ Finset.Ico m r, pnatCocycle A m (j + 1) (g j (𝒢 j r z))) (fun z ↦ by simp [𝒢])
    (fun r hr ih z ↦ ?_) hmk
  let y : X := 𝒢 r (r + 1) z
  have hz_eq : z = A r y + g r y := by
    have h1 : 𝒢 (r + 1) r y = z := by dsimp [y, 𝒢]; rw [polyNonlinearCocycle_comp_apply]; simp
    rw [polyNonlinearCocycle_add_one_left] at h1; simpa [𝒢] using h1.symm
  have hj_eq : ∀ j : ℕ+, 𝒢 j (r + 1) z = 𝒢 j r y := fun j ↦ by
    dsimp [y, 𝒢]; rw [polyNonlinearCocycle_comp_apply]
  have hlin : pnatCocycle A m (r + 1) z =
      pnatCocycle A m r y + pnatCocycle A m (r + 1) (g r y) := by
    rw [hz_eq, map_add, ← pnatCocycle_add_one_self A r, pnatCocycle_comp_apply]
  have hsum : (∑ j ∈ Finset.Ico m r, pnatCocycle A m (j + 1) (g j (𝒢 j r y))) =
      ∑ j ∈ Finset.Ico m r, pnatCocycle A m (j + 1) (g j (𝒢 j (r + 1) z)) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [hj_eq j]
  rw [hj_eq m, ih y, hsum, pnat_sum_Ico_succ_top hr, show 𝒢 r (r + 1) z = y by simp [hj_eq r, 𝒢],
    hlin]
  abel

private lemma hasFDerivAt_duhamel_sum (s : Finset ℕ+) (m p : ℕ+) (x : X) :
    HasFDerivAt
      (fun y ↦ ∑ j ∈ s, pnatCocycle A m (j + 1)
        (g j (polyNonlinearCocycle hC hS hbg hg hc_small j p y)))
      (∑ j ∈ s, (pnatCocycle A m (j + 1) : X →L[ℝ] X).comp
        ((fderiv ℝ (g j) (polyNonlinearCocycle hC hS hbg hg hc_small j p x)).comp
          (fderiv ℝ (polyNonlinearCocycle hC hS hbg hg hc_small j p) x))) x :=
  HasFDerivAt.fun_sum fun j _ ↦ (pnatCocycle A m (j + 1) : X →L[ℝ] X).hasFDerivAt.comp x
    ((((isPolyC11Perturbation_iff.mp hg).2.2.1 j).differentiable one_ne_zero _).hasFDerivAt.comp x
      (((polyNonlinearCocycle hC hS hbg hg hc_small j p).differentiable le_rfl x).hasFDerivAt))

/-- Fréchet derivative of the forward Duhamel formula (`\eqref{DG}`, `main.tex:755`): for `n ≤ m`,
`D𝒢(m, n)(x) v = \cA(m, n) v + ∑ j ∈ Finset.Ico n m, \cA(m, j+1) Dg_j(𝒢(j, n)(x)) D𝒢(j, n)(x) v`.
-/
theorem fderiv_polyNonlinearCocycle_forward {m n : ℕ+} (hnm : n ≤ m) (x v : X) :
    fderiv ℝ (polyNonlinearCocycle hC hS hbg hg hc_small m n) x v =
      pnatCocycle A m n v + ∑ j ∈ Finset.Ico n m, pnatCocycle A m (j + 1)
        (fderiv ℝ (g j) (polyNonlinearCocycle hC hS hbg hg hc_small j n x)
          (fderiv ℝ (polyNonlinearCocycle hC hS hbg hg hc_small j n) x v)) := by
  have hfun := funext (polyNonlinearCocycle_duhamel_forward hC hS hbg hg hc_small hnm)
  have hfd : fderiv ℝ (polyNonlinearCocycle hC hS hbg hg hc_small m n) x =
      (pnatCocycle A m n : X →L[ℝ] X) + ∑ j ∈ Finset.Ico n m,
        (pnatCocycle A m (j + 1) : X →L[ℝ] X).comp
          ((fderiv ℝ (g j) (polyNonlinearCocycle hC hS hbg hg hc_small j n x)).comp
            (fderiv ℝ (polyNonlinearCocycle hC hS hbg hg hc_small j n) x)) := by
    rw [hfun]; exact ((pnatCocycle A m n : X →L[ℝ] X).hasFDerivAt.add
      (hasFDerivAt_duhamel_sum hC hS hbg hg hc_small (Finset.Ico n m) m n x)).fderiv
  rw [hfd, add_apply, FunLike.coe_sum, Finset.sum_apply]; rfl

/-- Fréchet derivative of the backward Duhamel formula: for `m ≤ k`,
`D𝒢(m, k)(x) v = \cA(m, k) v - ∑ j ∈ Finset.Ico m k, \cA(m, j+1) Dg_j(𝒢(j, k)(x)) D𝒢(j, k)(x) v`.
-/
theorem fderiv_polyNonlinearCocycle_backward {m k : ℕ+} (hmk : m ≤ k) (x v : X) :
    fderiv ℝ (polyNonlinearCocycle hC hS hbg hg hc_small m k) x v =
      pnatCocycle A m k v - ∑ j ∈ Finset.Ico m k, pnatCocycle A m (j + 1)
        (fderiv ℝ (g j) (polyNonlinearCocycle hC hS hbg hg hc_small j k x)
          (fderiv ℝ (polyNonlinearCocycle hC hS hbg hg hc_small j k) x v)) := by
  have hfun := funext (polyNonlinearCocycle_duhamel_backward hC hS hbg hg hc_small hmk)
  have hfd : fderiv ℝ (polyNonlinearCocycle hC hS hbg hg hc_small m k) x =
      (pnatCocycle A m k : X →L[ℝ] X) - ∑ j ∈ Finset.Ico m k,
        (pnatCocycle A m (j + 1) : X →L[ℝ] X).comp
          ((fderiv ℝ (g j) (polyNonlinearCocycle hC hS hbg hg hc_small j k x)).comp
            (fderiv ℝ (polyNonlinearCocycle hC hS hbg hg hc_small j k) x)) := by
    rw [hfun]; exact ((pnatCocycle A m k : X →L[ℝ] X).hasFDerivAt.sub
      (hasFDerivAt_duhamel_sum hC hS hbg hg hc_small (Finset.Ico m k) m k x)).fderiv
  rw [hfd, sub_apply, FunLike.coe_sum, Finset.sum_apply]; rfl

/-- At `0`, the Fréchet derivative of `polyNonlinearCocycle` coincides with `pnatCocycle A`. -/
@[simp] theorem fderiv_polyNonlinearCocycle_zero (m n : ℕ+) :
    fderiv ℝ (polyNonlinearCocycle hC hS hbg hg hc_small m n) 0 =
      (pnatCocycle A m n : X →L[ℝ] X) := by
  have hzero_term : ∀ (p : ℕ+) (j : ℕ+) (v : X), pnatCocycle A m (j + 1)
      (fderiv ℝ (g j) (polyNonlinearCocycle hC hS hbg hg hc_small j p 0)
        (fderiv ℝ (polyNonlinearCocycle hC hS hbg hg hc_small j p) 0 v)) = 0 := fun p j v ↦ by
    rw [polyNonlinearCocycle_zero, ((isPolyC11Perturbation_iff.mp hg).2.2.2.1 j).2,
      zero_apply, map_zero]
  ext v; rcases le_total n m with hnm | hmn
  · rw [fderiv_polyNonlinearCocycle_forward hC hS hbg hg hc_small hnm 0 v,
      Finset.sum_eq_zero fun j _ ↦ hzero_term n j v, add_zero]; rfl
  · rw [fderiv_polyNonlinearCocycle_backward hC hS hbg hg hc_small hmn 0 v,
      Finset.sum_eq_zero fun j _ ↦ hzero_term n j v, sub_zero]; rfl

/-- Forward Fréchet derivative growth bound (`\eqref{204}`, `main.tex:792-795`): for `n ≤ m`,
`S m (D𝒢(m, n)(x) v) ≤ K' * (m / n) ^ (a + c * C * K') * S n v`. -/
theorem fderiv_polyNonlinearCocycle_apply_le {m n : ℕ+} (hnm : n ≤ m) (x v : X) :
    S m (fderiv ℝ (polyNonlinearCocycle hC hS hbg hg hc_small m n) x v) ≤
      K' * ((m : ℝ) / (n : ℝ)) ^ (a + c * C * K') * S n v := by
  let 𝒢 := polyNonlinearCocycle hC hS hbg hg hc_small
  obtain ⟨hK', ha, hgrowth⟩ := hasPNatPolyGrowthWith_iff.mp hbg
  have hc_pos : 0 < c := (isPolyC11Perturbation_iff.mp hg).1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr m.pos
  let u : ℕ+ → ℝ := fun j ↦ ((n : ℝ) / (j : ℝ)) ^ a * S j (fderiv ℝ (𝒢 j n) x v)
  let z : ℕ+ → ℝ := fun j ↦ c * C / ((j : ℝ) + 1)
  have hu_step : ∀ k : ℕ+, n ≤ k → u k ≤ K' * (S n v + ∑ j ∈ Finset.Ico n k, z j * u j) := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr k.pos
    have htri : S k (fderiv ℝ (𝒢 k n) x v) ≤ S k (pnatCocycle A k n v) +
        ∑ j ∈ Finset.Ico n k,
          S k (pnatCocycle A k (j + 1) (fderiv ℝ (g j) (𝒢 j n x) (fderiv ℝ (𝒢 j n) x v))) := by
      rw [fderiv_polyNonlinearCocycle_forward hC hS hbg hg hc_small hk x v]
      exact ((S k).apply_add_le _ _).trans (add_le_add le_rfl (moduleNorm_sum_le _ _ _))
    have hsum_le : ∑ j ∈ Finset.Ico n k,
        S k (pnatCocycle A k (j + 1) (fderiv ℝ (g j) (𝒢 j n x) (fderiv ℝ (𝒢 j n) x v))) ≤
          ∑ j ∈ Finset.Ico n k,
            K' * ((k : ℝ) / (j : ℝ)) ^ a * (z j * S j (fderiv ℝ (𝒢 j n) x v)) := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hA := (hgrowth k (j + 1) (pnat_add_one_le_of_lt (Finset.mem_Ico.mp hj).2)).1
        (fderiv ℝ (g j) (𝒢 j n x) (fderiv ℝ (𝒢 j n) x v))
      have hg_bd := polyPerturb_fderiv_apply_le hC hS hg j (𝒢 j n x) (fderiv ℝ (𝒢 j n) x v)
      exact (hA.trans (mul_le_mul_of_nonneg_left hg_bd (by positivity))).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (rpow_div_succ_le k j ha.le) hK'.le)
          (mul_nonneg (by positivity) ((S j).apply_nonneg _)))
    have hmul := mul_le_mul_of_nonneg_left (htri.trans (add_le_add ((hgrowth k n hk).1 v) hsum_le))
      (Real.rpow_pos_of_pos (div_pos hn_pos hk_pos) a).le
    refine hmul.trans_eq ?_
    rw [mul_add, show ((n : ℝ) / (k : ℝ)) ^ a * (K' * ((k : ℝ) / (n : ℝ)) ^ a * S n v) =
      K' * (((n : ℝ) / (k : ℝ)) ^ a * ((k : ℝ) / (n : ℝ)) ^ a) * S n v by ring,
      div_rpow_mul_inv_eq_one hn_pos hk_pos, mul_one, Finset.mul_sum, mul_add, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [u]
    rw [show ((n : ℝ) / (k : ℝ)) ^ a *
        (K' * ((k : ℝ) / (j : ℝ)) ^ a * (z j * S j (fderiv ℝ (𝒢 j n) x v))) =
      K' * z j * ((((n : ℝ) / (k : ℝ)) ^ a * ((k : ℝ) / (j : ℝ)) ^ a) *
        S j (fderiv ℝ (𝒢 j n) x v)) by ring,
      div_rpow_mul_div_rpow hn_pos hk_pos (Nat.cast_pos.mpr j.pos)]; ring
  have hgron := discrete_gronwall_pnat hK'.le ((S n).apply_nonneg v)
    (fun k _ ↦ mul_nonneg (by positivity) ((S k).apply_nonneg _))
    (fun _ _ ↦ by dsimp [z]; positivity) hu_step m hnm
  have hexp : Real.exp (∑ j ∈ Finset.Ico n m, K' * z j) ≤ ((m : ℝ) / (n : ℝ)) ^ (c * C * K') := by
    rw [show (∑ j ∈ Finset.Ico n m, K' * z j) =
      (c * C * K') * ∑ j ∈ Finset.Ico n m, (1 : ℝ) / ((j : ℝ) + 1) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by dsimp [z]; ring]
    exact exp_mul_sum_pnat_inv_succ_le_rpow hnm (by positivity)
  have hu_m := hgron.trans (mul_le_mul_of_nonneg_left hexp
    (mul_nonneg hK'.le ((S n).apply_nonneg v)))
  calc S m (fderiv ℝ (𝒢 m n) x v) = ((m : ℝ) / (n : ℝ)) ^ a * u m := by
        dsimp [u]; rw [← mul_assoc, div_rpow_mul_inv_eq_one hm_pos hn_pos, one_mul]
    _ ≤ ((m : ℝ) / (n : ℝ)) ^ a * (K' * S n v * ((m : ℝ) / (n : ℝ)) ^ (c * C * K')) :=
        mul_le_mul_of_nonneg_left hu_m (by positivity)
    _ = K' * ((m : ℝ) / (n : ℝ)) ^ (a + c * C * K') * S n v := by
        rw [Real.rpow_add (div_pos hm_pos hn_pos)]; ring

/-- Forward `S`-norm Lipschitz estimate for `polyNonlinearCocycle` (`n ≤ m`). -/
theorem polyNonlinearCocycle_sub_le {m n : ℕ+} (hnm : n ≤ m) (x y : X) :
    S m (polyNonlinearCocycle hC hS hbg hg hc_small m n x -
        polyNonlinearCocycle hC hS hbg hg hc_small m n y) ≤
      K' * ((m : ℝ) / (n : ℝ)) ^ (a + c * C * K') * S n (x - y) :=
  moduleNorm_sub_le_of_fderiv_le (isEquivToNorm_of_polyBounds hC hS m)
    ((polyNonlinearCocycle hC hS hbg hg hc_small m n).differentiable le_rfl) x y
    fun z ↦ fderiv_polyNonlinearCocycle_apply_le hC hS hbg hg hc_small hnm z (x - y)

/-- Forward `S`-norm growth bound at `0` for `polyNonlinearCocycle` (`n ≤ m`). -/
theorem polyNonlinearCocycle_apply_le {m n : ℕ+} (hnm : n ≤ m) (x : X) :
    S m (polyNonlinearCocycle hC hS hbg hg hc_small m n x) ≤
      K' * ((m : ℝ) / (n : ℝ)) ^ (a + c * C * K') * S n x := by
  simpa using polyNonlinearCocycle_sub_le hC hS hbg hg hc_small hnm x 0

/-- Backward Fréchet derivative growth bound: for `m ≤ k`,
`S m (D𝒢(m, k)(x) v) ≤ K' * (k / m) ^ (a + 2 * c * C * K' * 2 ^ a) * S k v`. -/
theorem fderiv_polyNonlinearCocycle_backward_apply_le {m k : ℕ+} (hmk : m ≤ k) (x v : X) :
    S m (fderiv ℝ (polyNonlinearCocycle hC hS hbg hg hc_small m k) x v) ≤
      K' * ((k : ℝ) / (m : ℝ)) ^ (a + 2 * c * C * K' * (2 : ℝ) ^ a) * S k v := by
  let 𝒢 := polyNonlinearCocycle hC hS hbg hg hc_small
  obtain ⟨hK', ha, hgrowth⟩ := hasPNatPolyGrowthWith_iff.mp hbg
  have hc_pos : 0 < c := (isPolyC11Perturbation_iff.mp hg).1
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr m.pos
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr k.pos
  let v_seq : ℕ → ℝ := fun q ↦
    if hq : 0 < q then
      ((q : ℝ) / (k : ℝ)) ^ a * S (Nat.toPNat q hq) (fderiv ℝ (𝒢 (Nat.toPNat q hq) k) x v)
    else 0
  let w_seq : ℕ → ℝ := fun q ↦ if 1 ≤ q then c * C * (2 : ℝ) ^ a / ((q : ℝ) + 1) else 0
  have hw_nn : ∀ q ≤ (k : ℕ), 0 ≤ w_seq q := fun q _ ↦ by dsimp [w_seq]; split_ifs <;> positivity
  have hw_sm : ∀ q < (k : ℕ), K' * w_seq q ≤ 1 / 2 := fun q _ ↦ by
    dsimp [w_seq]; split_ifs with hq1
    · have hq_real : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
      calc K' * (c * C * (2 : ℝ) ^ a / ((q : ℝ) + 1))
          = (c * C * K' * (2 : ℝ) ^ a) / ((q : ℝ) + 1) := by ring
        _ ≤ (1 / 2) / 2 := div_le_div₀ (by norm_num) hc_small (by norm_num) (by linarith)
        _ ≤ 1 / 2 := by norm_num
    · linarith
  have hv_nn : ∀ q ≤ (k : ℕ), 0 ≤ v_seq q := fun q _ ↦ by
    dsimp only [v_seq]; split_ifs with hq
    · exact mul_nonneg (by positivity) ((S _).apply_nonneg _)
    · exact le_rfl
  have hv_step : ∀ q ≤ (k : ℕ),
      v_seq q ≤ K' * (S k v + ∑ j ∈ Finset.Ico q (k : ℕ), w_seq j * v_seq j) := by
    intro q hqk; by_cases hq : 0 < q
    · let p : ℕ+ := Nat.toPNat q hq
      have hpk : p ≤ k := hqk
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr p.pos
      have htri : S p (fderiv ℝ (𝒢 p k) x v) ≤ S p (pnatCocycle A p k v) +
          ∑ j ∈ Finset.Ico p k,
            S p (pnatCocycle A p (j + 1) (fderiv ℝ (g j) (𝒢 j k x) (fderiv ℝ (𝒢 j k) x v))) := by
        rw [fderiv_polyNonlinearCocycle_backward hC hS hbg hg hc_small hpk x v]
        exact ((S p).apply_sub_le _ _).trans (add_le_add le_rfl (moduleNorm_sum_le _ _ _))
      have hsum_le : ∑ j ∈ Finset.Ico p k,
          S p (pnatCocycle A p (j + 1) (fderiv ℝ (g j) (𝒢 j k x) (fderiv ℝ (𝒢 j k) x v))) ≤
            ∑ j ∈ Finset.Ico p k, K' * ((2 : ℝ) ^ a * ((j : ℝ) / (p : ℝ)) ^ a) *
              ((c * C / ((j : ℝ) + 1)) * S j (fderiv ℝ (𝒢 j k) x v)) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hpj1 : p ≤ j + 1 :=
          le_trans (Finset.mem_Ico.mp hj).1 (by simp [← PNat.coe_le_coe, PNat.add_coe])
        have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr j.pos
        have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast j.pos
        have hA := (hgrowth (j + 1) p hpj1).2 (fderiv ℝ (g j) (𝒢 j k x) (fderiv ℝ (𝒢 j k) x v))
        have hg_bd := polyPerturb_fderiv_apply_le hC hS hg j (𝒢 j k x) (fderiv ℝ (𝒢 j k) x v)
        have hrpow : ((((j + 1 : ℕ+) : ℕ) : ℝ) / (p : ℝ)) ^ a ≤
            (2 : ℝ) ^ a * ((j : ℝ) / (p : ℝ)) ^ a := by
          rw [pnat_coe_add_one_real, show ((j : ℝ) + 1) / (p : ℝ) =
            (((j : ℝ) + 1) / (j : ℝ)) * ((j : ℝ) / (p : ℝ)) by field_simp [hj_pos.ne'],
            Real.mul_rpow (by positivity) (by positivity)]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hj_pos).mpr (by linarith)) ha.le)
            (by positivity)
        exact (hA.trans (mul_le_mul_of_nonneg_left hg_bd (by positivity))).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow hK'.le)
            (mul_nonneg (by positivity) ((S j).apply_nonneg _)))
      have hmul := mul_le_mul_of_nonneg_left
        (htri.trans (add_le_add ((hgrowth k p hpk).2 v) hsum_le))
        (Real.rpow_pos_of_pos (div_pos hp_pos hk_pos) a).le
      rw [show v_seq q = ((p : ℝ) / (k : ℝ)) ^ a * S p (fderiv ℝ (𝒢 p k) x v) by
        simp only [v_seq, hq, ↓reduceDIte]; rfl]
      refine hmul.trans_eq ?_
      rw [mul_add, show ((p : ℝ) / (k : ℝ)) ^ a * (K' * ((k : ℝ) / (p : ℝ)) ^ a * S k v) =
        K' * (((p : ℝ) / (k : ℝ)) ^ a * ((k : ℝ) / (p : ℝ)) ^ a) * S k v by ring,
        div_rpow_mul_inv_eq_one hp_pos hk_pos, mul_one, Finset.mul_sum, mul_add, Finset.mul_sum]
      congr 1
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans
        (pnat_sum_Ico_eq_nat hpk (fun j ↦ K' * (w_seq j * v_seq j)))
      have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr j.pos
      have hpj : ((p : ℝ) / (k : ℝ)) ^ a * ((j : ℝ) / (p : ℝ)) ^ a = ((j : ℝ) / (k : ℝ)) ^ a := by
        rw [mul_comm, div_rpow_mul_div_rpow hj_pos hp_pos hk_pos]
      have hwj : w_seq (j : ℕ) = c * C * (2 : ℝ) ^ a / ((j : ℝ) + 1) := by
        simp [w_seq, Nat.succ_le_of_lt j.pos]
      have hvj : v_seq (j : ℕ) = ((j : ℝ) / (k : ℝ)) ^ a * S j (fderiv ℝ (𝒢 j k) x v) := by
        simp only [v_seq, j.pos, ↓reduceDIte,
          show Nat.toPNat (j : ℕ) j.pos = j from Subtype.ext rfl]
      rw [hwj, hvj, ← hpj]; ring
    · rw [show v_seq q = 0 by simp [v_seq, hq]]
      exact mul_nonneg hK'.le (add_nonneg ((S k).apply_nonneg v)
        (Finset.sum_nonneg fun j hj ↦ mul_nonneg (hw_nn j (Finset.mem_Ico.mp hj).2.le)
          (hv_nn j (Finset.mem_Ico.mp hj).2.le)))
  have hgron := discrete_gronwall_nat_backward hK'.le ((S k).apply_nonneg v) hv_nn hw_nn hw_sm
    hv_step (m : ℕ) hmk
  rw [show v_seq (m : ℕ) = ((m : ℝ) / (k : ℝ)) ^ a * S m (fderiv ℝ (𝒢 m k) x v) by
    simp only [v_seq, m.pos, ↓reduceDIte,
      show Nat.toPNat (m : ℕ) m.pos = m from Subtype.ext rfl]] at hgron
  have hexp : Real.exp (∑ j ∈ Finset.Ico (m : ℕ) (k : ℕ), 2 * K' * w_seq j) ≤
      ((k : ℝ) / (m : ℝ)) ^ (2 * c * C * K' * (2 : ℝ) ^ a) := by
    have hsum_eq : (∑ j ∈ Finset.Ico (m : ℕ) (k : ℕ), 2 * K' * w_seq j) =
        (2 * c * C * K' * (2 : ℝ) ^ a) *
          ∑ j ∈ Finset.Ico (m : ℕ) (k : ℕ), (1 : ℝ) / ((j : ℝ) + 1) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 : 1 ≤ j := (Nat.succ_le_of_lt m.pos).trans (Finset.mem_Ico.mp hj).1
      rw [show w_seq j = c * C * (2 : ℝ) ^ a / ((j : ℝ) + 1) by simp [w_seq, hj1]]; ring
    rw [hsum_eq]; exact exp_mul_sum_inv_succ_le_rpow m.pos hmk (by positivity)
  have hv_m := hgron.trans
    (mul_le_mul_of_nonneg_left hexp (mul_nonneg hK'.le ((S k).apply_nonneg v)))
  calc S m (fderiv ℝ (𝒢 m k) x v)
      = ((k : ℝ) / (m : ℝ)) ^ a * (((m : ℝ) / (k : ℝ)) ^ a * S m (fderiv ℝ (𝒢 m k) x v)) := by
        rw [← mul_assoc, div_rpow_mul_inv_eq_one hk_pos hm_pos, one_mul]
    _ ≤ ((k : ℝ) / (m : ℝ)) ^ a *
          (K' * S k v * ((k : ℝ) / (m : ℝ)) ^ (2 * c * C * K' * (2 : ℝ) ^ a)) :=
        mul_le_mul_of_nonneg_left hv_m (by positivity)
    _ = K' * ((k : ℝ) / (m : ℝ)) ^ (a + 2 * c * C * K' * (2 : ℝ) ^ a) * S k v := by
        rw [Real.rpow_add (div_pos hk_pos hm_pos)]; ring

/-- Backward `S`-norm Lipschitz estimate for `polyNonlinearCocycle` (`m ≤ k`). -/
theorem polyNonlinearCocycle_backward_sub_le {m k : ℕ+} (hmk : m ≤ k) (x y : X) :
    S m (polyNonlinearCocycle hC hS hbg hg hc_small m k x -
        polyNonlinearCocycle hC hS hbg hg hc_small m k y) ≤
      K' * ((k : ℝ) / (m : ℝ)) ^ (a + 2 * c * C * K' * (2 : ℝ) ^ a) * S k (x - y) :=
  moduleNorm_sub_le_of_fderiv_le (isEquivToNorm_of_polyBounds hC hS m)
    ((polyNonlinearCocycle hC hS hbg hg hc_small m k).differentiable le_rfl) x y
    fun z ↦ fderiv_polyNonlinearCocycle_backward_apply_le hC hS hbg hg hc_small hmk z (x - y)

/-- Backward `S`-norm growth bound at `0` for `polyNonlinearCocycle` (`m ≤ k`). -/
theorem polyNonlinearCocycle_backward_apply_le {m k : ℕ+} (hmk : m ≤ k) (x : X) :
    S m (polyNonlinearCocycle hC hS hbg hg hc_small m k x) ≤
      K' * ((k : ℝ) / (m : ℝ)) ^ (a + 2 * c * C * K' * (2 : ℝ) ^ a) * S k x := by
  simpa using polyNonlinearCocycle_backward_sub_le hC hS hbg hg hc_small hmk x 0

/-- Forward Lipschitz-derivative bound (`\eqref{175}`, `main.tex:850-853`): for `n ≤ m`,
`S m ((D𝒢(m, n)(x) - D𝒢(m, n)(y)) v)` is bounded by
`(K'^3 * L * C) * (m / n) ^ (2a + 3cCK' + 1) * S n (x - y) * S n v`. -/
theorem fderiv_polyNonlinearCocycle_sub_apply_le {m n : ℕ+} (hnm : n ≤ m) (x y v : X) :
    S m ((fderiv ℝ (polyNonlinearCocycle hC hS hbg hg hc_small m n) x -
        fderiv ℝ (polyNonlinearCocycle hC hS hbg hg hc_small m n) y) v) ≤
      (K' ^ 3 * L * C) * ((m : ℝ) / (n : ℝ)) ^ (2 * a + 3 * c * C * K' + 1) *
        S n (x - y) * S n v := by
  let 𝒢 := polyNonlinearCocycle hC hS hbg hg hc_small
  obtain ⟨hK', ha, hgrowth⟩ := hasPNatPolyGrowthWith_iff.mp hbg
  obtain ⟨hc_pos, hL_pos, _, _, _, _⟩ := isPolyC11Perturbation_iff.mp hg
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr m.pos
  let β : ℝ := 2 * a + 2 * c * C * K' + 1
  have hβ_sub : 0 < β - a := by
    dsimp [β]; linarith [show 0 < c * C * K' by positivity]
  let u₀ : ℝ := K' ^ 2 * L * C * S n (x - y) * S n v
  let u : ℕ+ → ℝ := fun k ↦ ((n : ℝ) / (k : ℝ)) ^ β *
    S k ((fderiv ℝ (𝒢 k n) x - fderiv ℝ (𝒢 k n) y) v)
  let z : ℕ+ → ℝ := fun j ↦ c * C / ((j : ℝ) + 1)
  have hu₀_nn : 0 ≤ u₀ := mul_nonneg (mul_nonneg (by positivity) ((S n).apply_nonneg _))
    ((S n).apply_nonneg _)
  have hu_step : ∀ k : ℕ+, n ≤ k → u k ≤ K' * (u₀ + ∑ j ∈ Finset.Ico n k, z j * u j) := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr k.pos
    have hdiff_eq : (fderiv ℝ (𝒢 k n) x - fderiv ℝ (𝒢 k n) y) v =
        (∑ j ∈ Finset.Ico n k, pnatCocycle A k (j + 1)
          (fderiv ℝ (g j) (𝒢 j n x) ((fderiv ℝ (𝒢 j n) x - fderiv ℝ (𝒢 j n) y) v))) +
        (∑ j ∈ Finset.Ico n k, pnatCocycle A k (j + 1)
          ((fderiv ℝ (g j) (𝒢 j n x) - fderiv ℝ (g j) (𝒢 j n y)) (fderiv ℝ (𝒢 j n) y v))) := by
      rw [sub_apply, fderiv_polyNonlinearCocycle_forward hC hS hbg hg hc_small hk x v,
        fderiv_polyNonlinearCocycle_forward hC hS hbg hg hc_small hk y v,
        add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← map_sub, ← map_add]; congr 1; simp only [sub_apply, map_sub]; abel
    have htri : S k ((fderiv ℝ (𝒢 k n) x - fderiv ℝ (𝒢 k n) y) v) ≤
        (∑ j ∈ Finset.Ico n k, S k (pnatCocycle A k (j + 1)
          (fderiv ℝ (g j) (𝒢 j n x) ((fderiv ℝ (𝒢 j n) x - fderiv ℝ (𝒢 j n) y) v)))) +
        (∑ j ∈ Finset.Ico n k, S k (pnatCocycle A k (j + 1)
          ((fderiv ℝ (g j) (𝒢 j n x) - fderiv ℝ (g j) (𝒢 j n y)) (fderiv ℝ (𝒢 j n) y v)))) := by
      rw [hdiff_eq]
      exact ((S k).apply_add_le _ _).trans
        (add_le_add (moduleNorm_sum_le _ _ _) (moduleNorm_sum_le _ _ _))
    have hzz1 : ∑ j ∈ Finset.Ico n k, S k (pnatCocycle A k (j + 1)
          (fderiv ℝ (g j) (𝒢 j n x) ((fderiv ℝ (𝒢 j n) x - fderiv ℝ (𝒢 j n) y) v))) ≤
        ∑ j ∈ Finset.Ico n k, K' * ((k : ℝ) / (j : ℝ)) ^ a *
          (z j * S j ((fderiv ℝ (𝒢 j n) x - fderiv ℝ (𝒢 j n) y) v)) := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hA := (hgrowth k (j + 1) (pnat_add_one_le_of_lt (Finset.mem_Ico.mp hj).2)).1
        (fderiv ℝ (g j) (𝒢 j n x) ((fderiv ℝ (𝒢 j n) x - fderiv ℝ (𝒢 j n) y) v))
      have hg_bd := polyPerturb_fderiv_apply_le hC hS hg j (𝒢 j n x)
        ((fderiv ℝ (𝒢 j n) x - fderiv ℝ (𝒢 j n) y) v)
      exact (hA.trans (mul_le_mul_of_nonneg_left hg_bd (by positivity))).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (rpow_div_succ_le k j ha.le) hK'.le)
          (mul_nonneg (by positivity) ((S j).apply_nonneg _)))
    have hzz2 : ∑ j ∈ Finset.Ico n k, S k (pnatCocycle A k (j + 1)
          ((fderiv ℝ (g j) (𝒢 j n x) - fderiv ℝ (g j) (𝒢 j n y)) (fderiv ℝ (𝒢 j n) y v))) ≤
        (K' * u₀) * ((k : ℝ) / (n : ℝ)) ^ β := by
      have hterm_le : ∑ j ∈ Finset.Ico n k, S k (pnatCocycle A k (j + 1)
            ((fderiv ℝ (g j) (𝒢 j n x) - fderiv ℝ (g j) (𝒢 j n y)) (fderiv ℝ (𝒢 j n) y v))) ≤
          ∑ j ∈ Finset.Ico n k, (K' * u₀) * ((k : ℝ) / (n : ℝ)) ^ (2 * a + 2 * c * C * K') *
            ((1 : ℝ) / ((j : ℝ) + 1)) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hnj : n ≤ j := (Finset.mem_Ico.mp hj).1
        have hjk : j < k := (Finset.mem_Ico.mp hj).2
        have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr j.pos
        have hj_le_k : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hjk.le
        have hA := (hgrowth k (j + 1) (pnat_add_one_le_of_lt hjk)).1
          ((fderiv ℝ (g j) (𝒢 j n x) - fderiv ℝ (g j) (𝒢 j n y)) (fderiv ℝ (𝒢 j n) y v))
        have hg_lip := polyPerturb_fderiv_sub_apply_le hC hS hg j (𝒢 j n x) (𝒢 j n y)
          (fderiv ℝ (𝒢 j n) y v)
        have hprod_j : S j (𝒢 j n x - 𝒢 j n y) * S j (fderiv ℝ (𝒢 j n) y v) ≤
            (K' ^ 2 * ((j : ℝ) / (n : ℝ)) ^ (2 * a + 2 * c * C * K')) *
              (S n (x - y) * S n v) := by
          refine (mul_le_mul (polyNonlinearCocycle_sub_le hC hS hbg hg hc_small hnj x y)
            (fderiv_polyNonlinearCocycle_apply_le hC hS hbg hg hc_small hnj y v)
            ((S j).apply_nonneg _) (mul_nonneg (by positivity) ((S n).apply_nonneg _))).trans_eq ?_
          rw [show (K' * ((j : ℝ) / (n : ℝ)) ^ (a + c * C * K') * S n (x - y)) *
                (K' * ((j : ℝ) / (n : ℝ)) ^ (a + c * C * K') * S n v) =
              (K' ^ 2 * (((j : ℝ) / (n : ℝ)) ^ (a + c * C * K') *
                ((j : ℝ) / (n : ℝ)) ^ (a + c * C * K'))) * (S n (x - y) * S n v) by ring,
            ← Real.rpow_add (div_pos hj_pos hn_pos),
            show a + c * C * K' + (a + c * C * K') = 2 * a + 2 * c * C * K' by ring]
        have hrpow_kj : ((k : ℝ) / (((j + 1 : ℕ+) : ℕ) : ℝ)) ^ a *
            ((j : ℝ) / (n : ℝ)) ^ (2 * a + 2 * c * C * K') ≤
              ((k : ℝ) / (n : ℝ)) ^ (2 * a + 2 * c * C * K') := by
          refine (mul_le_mul_of_nonneg_right (rpow_div_succ_le k j ha.le) (by positivity)).trans ?_
          rw [show 2 * a + 2 * c * C * K' = a + (a + 2 * c * C * K') by ring,
            Real.rpow_add (div_pos hj_pos hn_pos), Real.rpow_add (div_pos hk_pos hn_pos),
            ← mul_assoc, div_rpow_mul_div_rpow hk_pos hj_pos hn_pos]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity)
              (div_le_div_of_nonneg_right hj_le_k hn_pos.le) (by positivity)) (by positivity)
        calc S k (pnatCocycle A k (j + 1)
              ((fderiv ℝ (g j) (𝒢 j n x) - fderiv ℝ (g j) (𝒢 j n y)) (fderiv ℝ (𝒢 j n) y v)))
            ≤ K' * ((k : ℝ) / (((j + 1 : ℕ+) : ℕ) : ℝ)) ^ a *
                ((L * C / ((j : ℝ) + 1)) * S j (𝒢 j n x - 𝒢 j n y) * S j (fderiv ℝ (𝒢 j n) y v)) :=
              hA.trans (mul_le_mul_of_nonneg_left hg_lip (by positivity))
          _ ≤ K' * ((k : ℝ) / (((j + 1 : ℕ+) : ℕ) : ℝ)) ^ a *
                ((L * C / ((j : ℝ) + 1)) * ((K' ^ 2 *
                  ((j : ℝ) / (n : ℝ)) ^ (2 * a + 2 * c * C * K')) * (S n (x - y) * S n v))) := by
              rw [mul_assoc (L * C / ((j : ℝ) + 1))]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hprod_j (by positivity)) (by positivity)
          _ = (K' * u₀) * (((k : ℝ) / (((j + 1 : ℕ+) : ℕ) : ℝ)) ^ a *
                ((j : ℝ) / (n : ℝ)) ^ (2 * a + 2 * c * C * K')) *
                  ((1 : ℝ) / ((j : ℝ) + 1)) := by dsimp [u₀]; ring
          _ ≤ (K' * u₀) * ((k : ℝ) / (n : ℝ)) ^ (2 * a + 2 * c * C * K') *
                ((1 : ℝ) / ((j : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hrpow_kj (mul_nonneg hK'.le hu₀_nn)) (by positivity)
      have hharm : ∑ j ∈ Finset.Ico n k, (1 : ℝ) / ((j : ℝ) + 1) ≤ (k : ℝ) / (n : ℝ) :=
        (sum_pnat_inv_succ_le_sub_one hk).trans (by linarith)
      calc ∑ j ∈ Finset.Ico n k, S k (pnatCocycle A k (j + 1)
            ((fderiv ℝ (g j) (𝒢 j n x) - fderiv ℝ (g j) (𝒢 j n y)) (fderiv ℝ (𝒢 j n) y v)))
          ≤ ((K' * u₀) * ((k : ℝ) / (n : ℝ)) ^ (2 * a + 2 * c * C * K')) *
              ((k : ℝ) / (n : ℝ)) := by
            refine (hterm_le.trans_eq (Finset.mul_sum _ _ _).symm).trans ?_
            exact mul_le_mul_of_nonneg_left hharm
              (mul_nonneg (mul_nonneg hK'.le hu₀_nn) (by positivity))
        _ = (K' * u₀) * ((k : ℝ) / (n : ℝ)) ^ β := by
            dsimp [β]; rw [Real.rpow_add (div_pos hk_pos hn_pos) _ 1, Real.rpow_one, mul_assoc]
    have hmul := mul_le_mul_of_nonneg_left (htri.trans (add_le_add hzz1 hzz2))
      (Real.rpow_pos_of_pos (div_pos hn_pos hk_pos) β).le
    have hsum_beta : ((n : ℝ) / (k : ℝ)) ^ β *
        (∑ j ∈ Finset.Ico n k, K' * ((k : ℝ) / (j : ℝ)) ^ a *
          (z j * S j ((fderiv ℝ (𝒢 j n) x - fderiv ℝ (𝒢 j n) y) v))) ≤
        K' * ∑ j ∈ Finset.Ico n k, z j * u j := by
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
      have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr j.pos
      have hjk_le : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hj).2.le
      have hexp_le : ((n : ℝ) / (k : ℝ)) ^ β * ((k : ℝ) / (j : ℝ)) ^ a ≤
          ((n : ℝ) / (j : ℝ)) ^ β := by
        rw [show β = (β - a) + a by ring, Real.rpow_add (div_pos hn_pos hk_pos),
          Real.rpow_add (div_pos hn_pos hj_pos), mul_assoc,
          div_rpow_mul_div_rpow hn_pos hk_pos hj_pos]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (by positivity)
            (div_le_div_of_nonneg_left hn_pos.le hj_pos hjk_le) hβ_sub.le) (by positivity)
      calc ((n : ℝ) / (k : ℝ)) ^ β * (K' * ((k : ℝ) / (j : ℝ)) ^ a *
            (z j * S j ((fderiv ℝ (𝒢 j n) x - fderiv ℝ (𝒢 j n) y) v)))
          = K' * z j * ((((n : ℝ) / (k : ℝ)) ^ β * ((k : ℝ) / (j : ℝ)) ^ a) *
              S j ((fderiv ℝ (𝒢 j n) x - fderiv ℝ (𝒢 j n) y) v)) := by ring
        _ ≤ K' * z j * (((n : ℝ) / (j : ℝ)) ^ β *
              S j ((fderiv ℝ (𝒢 j n) x - fderiv ℝ (𝒢 j n) y) v)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hexp_le ((S j).apply_nonneg _))
              (mul_nonneg hK'.le (by dsimp [z]; positivity))
        _ = K' * (z j * u j) := by dsimp [u]; ring
    calc u k ≤ ((n : ℝ) / (k : ℝ)) ^ β *
          (∑ j ∈ Finset.Ico n k, K' * ((k : ℝ) / (j : ℝ)) ^ a *
            (z j * S j ((fderiv ℝ (𝒢 j n) x - fderiv ℝ (𝒢 j n) y) v))) +
          K' * u₀ * (((n : ℝ) / (k : ℝ)) ^ β * ((k : ℝ) / (n : ℝ)) ^ β) :=
        hmul.trans_eq (by ring)
      _ ≤ K' * (∑ j ∈ Finset.Ico n k, z j * u j) + K' * u₀ * 1 := by
          rw [div_rpow_mul_inv_eq_one hn_pos hk_pos]; exact add_le_add hsum_beta le_rfl
      _ = K' * (u₀ + ∑ j ∈ Finset.Ico n k, z j * u j) := by ring
  have hgron := discrete_gronwall_pnat hK'.le hu₀_nn
    (fun k _ ↦ mul_nonneg (by positivity) ((S k).apply_nonneg _))
    (fun _ _ ↦ by dsimp [z]; positivity) hu_step m hnm
  have hexp : Real.exp (∑ j ∈ Finset.Ico n m, K' * z j) ≤ ((m : ℝ) / (n : ℝ)) ^ (c * C * K') := by
    rw [show (∑ j ∈ Finset.Ico n m, K' * z j) =
      (c * C * K') * ∑ j ∈ Finset.Ico n m, (1 : ℝ) / ((j : ℝ) + 1) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by dsimp [z]; ring]
    exact exp_mul_sum_pnat_inv_succ_le_rpow hnm (by positivity)
  have hu_m := hgron.trans (mul_le_mul_of_nonneg_left hexp (mul_nonneg hK'.le hu₀_nn))
  calc S m ((fderiv ℝ (𝒢 m n) x - fderiv ℝ (𝒢 m n) y) v)
      = ((m : ℝ) / (n : ℝ)) ^ β * u m := by
        dsimp [u]; rw [← mul_assoc, div_rpow_mul_inv_eq_one hm_pos hn_pos, one_mul]
    _ ≤ ((m : ℝ) / (n : ℝ)) ^ β * (K' * u₀ * ((m : ℝ) / (n : ℝ)) ^ (c * C * K')) :=
        mul_le_mul_of_nonneg_left hu_m (by positivity)
    _ = (K' ^ 3 * L * C) * ((m : ℝ) / (n : ℝ)) ^ (2 * a + 3 * c * C * K' + 1) *
          S n (x - y) * S n v := by
        rw [show ((m : ℝ) / (n : ℝ)) ^ β * (K' * u₀ * ((m : ℝ) / (n : ℝ)) ^ (c * C * K')) =
          (K' * u₀) * (((m : ℝ) / (n : ℝ)) ^ β * ((m : ℝ) / (n : ℝ)) ^ (c * C * K')) by ring,
          ← Real.rpow_add (div_pos hm_pos hn_pos)]
        dsimp [β, u₀]
        rw [show 2 * a + 2 * c * C * K' + 1 + c * C * K' = 2 * a + 3 * c * C * K' + 1 by ring]
        ring

omit [CompleteSpace X] in
include hC hS hbg hg in
private lemma sum_cocycle_perturb_sq_le {m k : ℕ+} (hmk : m ≤ k) (hk2m : (k : ℕ) ≤ 2 * (m : ℕ))
    {F : ℕ+ → X} {M : ℝ}
    (hF : ∀ j ∈ Finset.Ico m k, S j (F j) ≤ K' * (2 : ℝ) ^ (a + 1) * M) :
    ∑ j ∈ Finset.Ico m k, S k (pnatCocycle A k (j + 1) (g j (F j))) ≤
      (K' ^ 3 * L * C * (2 : ℝ) ^ (3 * a + 2)) * M ^ 2 := by
  obtain ⟨hK', ha, hgrowth⟩ := hasPNatPolyGrowthWith_iff.mp hbg
  have hL_pos : 0 < L := (isPolyC11Perturbation_iff.mp hg).2.1
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr m.pos
  have hk_le_real : (k : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hk2m
  have hterm : ∑ j ∈ Finset.Ico m k, S k (pnatCocycle A k (j + 1) (g j (F j))) ≤
      ∑ j ∈ Finset.Ico m k,
        (K' ^ 3 * L * C * (2 : ℝ) ^ (3 * a + 2) * M ^ 2) * ((1 : ℝ) / ((j : ℝ) + 1)) := by
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hmj_real : (m : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hj).1
    have hA := (hgrowth k (j + 1) (pnat_add_one_le_of_lt (Finset.mem_Ico.mp hj).2)).1 (g j (F j))
    have hg_sq := polyPerturb_apply_sq_le hC hS hg j (F j)
    have hsq : (S j (F j)) ^ 2 ≤ (K' * (2 : ℝ) ^ (a + 1) * M) ^ 2 :=
      pow_le_pow_left₀ ((S j).apply_nonneg _) (hF j hj) 2
    have hrpow_fwd : ((k : ℝ) / (((j + 1 : ℕ+) : ℕ) : ℝ)) ^ a ≤ (2 : ℝ) ^ a := by
      refine Real.rpow_le_rpow (by positivity) ?_ ha.le
      rw [pnat_coe_add_one_real, div_le_iff₀ (by positivity)]; linarith
    calc S k (pnatCocycle A k (j + 1) (g j (F j)))
        ≤ K' * (2 : ℝ) ^ a * ((L * C / ((j : ℝ) + 1)) * (K' * (2 : ℝ) ^ (a + 1) * M) ^ 2) :=
          (hA.trans (mul_le_mul_of_nonneg_left hg_sq (by positivity))).trans
            (mul_le_mul (mul_le_mul_of_nonneg_left hrpow_fwd hK'.le)
              (mul_le_mul_of_nonneg_left hsq (by positivity)) (by positivity) (by positivity))
      _ = (K' ^ 3 * L * C * (2 : ℝ) ^ (3 * a + 2) * M ^ 2) * ((1 : ℝ) / ((j : ℝ) + 1)) := by
          rw [show K' * (2 : ℝ) ^ a *
                ((L * C / ((j : ℝ) + 1)) * (K' * (2 : ℝ) ^ (a + 1) * M) ^ 2) =
              (K' ^ 3 * L * C * ((2 : ℝ) ^ a * ((2 : ℝ) ^ (a + 1) * (2 : ℝ) ^ (a + 1))) * M ^ 2) *
                ((1 : ℝ) / ((j : ℝ) + 1)) by ring,
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
            show a + (a + 1 + (a + 1)) = 3 * a + 2 by ring]
  have hharm : ∑ j ∈ Finset.Ico m k, (1 : ℝ) / ((j : ℝ) + 1) ≤ 1 := by
    have hdiv : (k : ℝ) / (m : ℝ) ≤ 2 := (div_le_iff₀ hm_pos).mpr hk_le_real
    linarith [sum_pnat_inv_succ_le_sub_one hmk]
  exact (hterm.trans_eq (Finset.mul_sum _ _ _).symm).trans
    ((mul_le_mul_of_nonneg_left hharm (by positivity)).trans_eq (by ring))

/-- Backward quadratic remainder estimate on a dyadic-length interval `m ≤ k` with
`(k : ℕ) ≤ 2 * (m : ℕ)`:
`S k (\cA(k, m)(𝒢(m, k)(x)) - x) ≤ (K'^3 * L * C * 2 ^ (3a + 2)) * (S k x)^2`, with constant
independent of `c`. -/
theorem polyNonlinearCocycle_backward_quad_rem_le {m k : ℕ+} (hmk : m ≤ k)
    (hk2m : (k : ℕ) ≤ 2 * (m : ℕ)) (x : X) :
    S k (pnatCocycle A k m (polyNonlinearCocycle hC hS hbg hg hc_small m k x) - x) ≤
      (K' ^ 3 * L * C * (2 : ℝ) ^ (3 * a + 2)) * (S k x) ^ 2 := by
  let 𝒢 := polyNonlinearCocycle hC hS hbg hg hc_small
  obtain ⟨hK', ha, _⟩ := hasPNatPolyGrowthWith_iff.mp hbg
  have hc_pos : 0 < c := (isPolyC11Perturbation_iff.mp hg).1
  have hk_le_real : (k : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hk2m
  have hrem : pnatCocycle A k m (𝒢 m k x) - x =
      -(∑ j ∈ Finset.Ico m k, pnatCocycle A k (j + 1) (g j (𝒢 j k x))) := by
    rw [polyNonlinearCocycle_duhamel_backward hC hS hbg hg hc_small hmk x, map_sub, map_sum,
      pnatCocycle_comp_apply, pnatCocycle_self, ContinuousLinearEquiv.refl_apply,
      show (∑ j ∈ Finset.Ico m k, (pnatCocycle A k m) (pnatCocycle A m (j + 1) (g j (𝒢 j k x)))) =
        ∑ j ∈ Finset.Ico m k, pnatCocycle A k (j + 1) (g j (𝒢 j k x)) from
          Finset.sum_congr rfl fun j _ ↦ pnatCocycle_comp_apply A k m (j + 1) _]
    abel
  rw [hrem, (S k).apply_neg]
  refine (moduleNorm_sum_le _ _ _).trans
    (sum_cocycle_perturb_sq_le hC hS hbg hg hmk hk2m fun j hj ↦ ?_)
  have hmj_real : (m : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hj).1
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr j.pos
  have hrpow : ((k : ℝ) / (j : ℝ)) ^ (a + 2 * c * C * K' * (2 : ℝ) ^ a) ≤ (2 : ℝ) ^ (a + 1) :=
    (Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hj_pos).mpr (by linarith))
      (by positivity)).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  exact (polyNonlinearCocycle_backward_apply_le hC hS hbg hg hc_small
    (Finset.mem_Ico.mp hj).2.le x).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hrpow hK'.le) ((S k).apply_nonneg x))

/-- Forward quadratic remainder estimate on a dyadic-length interval `m ≤ k` with
`(k : ℕ) ≤ 2 * (m : ℕ)`:
`S k (𝒢(k, m)(x) - \cA(k, m) x) ≤ (K'^3 * L * C * 2 ^ (3a + 2)) * (S m x)^2`. -/
theorem polyNonlinearCocycle_forward_quad_rem_le {m k : ℕ+} (hmk : m ≤ k)
    (hk2m : (k : ℕ) ≤ 2 * (m : ℕ)) (x : X) :
    S k (polyNonlinearCocycle hC hS hbg hg hc_small k m x - pnatCocycle A k m x) ≤
      (K' ^ 3 * L * C * (2 : ℝ) ^ (3 * a + 2)) * (S m x) ^ 2 := by
  let 𝒢 := polyNonlinearCocycle hC hS hbg hg hc_small
  obtain ⟨hK', ha, _⟩ := hasPNatPolyGrowthWith_iff.mp hbg
  have hc_pos : 0 < c := (isPolyC11Perturbation_iff.mp hg).1
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr m.pos
  have hk_le_real : (k : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hk2m
  rw [polyNonlinearCocycle_duhamel_forward hC hS hbg hg hc_small hmk x, add_sub_cancel_left]
  refine (moduleNorm_sum_le _ _ _).trans
    (sum_cocycle_perturb_sq_le hC hS hbg hg hmk hk2m fun j hj ↦ ?_)
  have hj_le_real : (j : ℝ) ≤ 2 * (m : ℝ) :=
    (by exact_mod_cast (Finset.mem_Ico.mp hj).2.le : (j : ℝ) ≤ (k : ℝ)).trans hk_le_real
  have hcCK_le1 : c * C * K' ≤ 1 := by
    have hprod := mul_le_mul_of_nonneg_left
      (Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 2) ha.le) (by positivity : 0 ≤ c * C * K')
    linarith
  have hrpow : ((j : ℝ) / (m : ℝ)) ^ (a + c * C * K') ≤ (2 : ℝ) ^ (a + 1) :=
    (Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hm_pos).mpr hj_le_real)
      (by positivity)).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  exact (polyNonlinearCocycle_apply_le hC hS hbg hg hc_small (Finset.mem_Ico.mp hj).1 x).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow hK'.le) ((S m).apply_nonneg x))

/-- Dyadic nonlinear block perturbation `f_n(x) := 𝒢(2^{n+1}, 2^n)(x) - B_n x` (`main.tex:860-865`).
-/
noncomputable def dyadicNonlinearPerturbation (n : ℕ) (x : X) : X :=
  polyNonlinearCocycle hC hS hbg hg hc_small (dyadicPNat (n + 1)) (dyadicPNat n) x -
    dyadicBlockOp A n x

lemma dyadicNonlinearPerturbation_def (n : ℕ) (x : X) :
    dyadicNonlinearPerturbation hC hS hbg hg hc_small n x =
      polyNonlinearCocycle hC hS hbg hg hc_small (dyadicPNat (n + 1)) (dyadicPNat n) x -
        dyadicBlockOp A n x := by rfl

@[simp] lemma dyadicNonlinearPerturbation_apply (n : ℕ) (x : X) :
    dyadicNonlinearPerturbation hC hS hbg hg hc_small n x =
      polyNonlinearCocycle hC hS hbg hg hc_small (dyadicPNat (n + 1)) (dyadicPNat n) x -
        dyadicBlockOp A n x := by rfl

/-- Each dyadic perturbation `f_n` is `C^1`. -/
theorem contDiff_dyadicNonlinearPerturbation (n : ℕ) :
    ContDiff ℝ 1 (dyadicNonlinearPerturbation hC hS hbg hg hc_small n) :=
  (polyNonlinearCocycle hC hS hbg hg hc_small (dyadicPNat (n + 1)) (dyadicPNat n)).contDiff.sub
    (dyadicBlockOp A n : X →L[ℝ] X).contDiff

private lemma hasFDerivAt_dyadicNonlinearPerturbation (n : ℕ) (x : X) :
    HasFDerivAt (dyadicNonlinearPerturbation hC hS hbg hg hc_small n)
      (fderiv ℝ (polyNonlinearCocycle hC hS hbg hg hc_small (dyadicPNat (n + 1)) (dyadicPNat n)) x -
        (dyadicBlockOp A n : X →L[ℝ] X)) x :=
  (((polyNonlinearCocycle hC hS hbg hg hc_small
    (dyadicPNat (n + 1)) (dyadicPNat n)).differentiable le_rfl) x).hasFDerivAt.sub
      (dyadicBlockOp A n : X →L[ℝ] X).hasFDerivAt

/-- Each dyadic perturbation vanishes to first order at `0` (`main.tex:870`). -/
theorem dyadicNonlinearPerturbation_zero_and_fderiv_zero (n : ℕ) :
    dyadicNonlinearPerturbation hC hS hbg hg hc_small n 0 = 0 ∧
      fderiv ℝ (dyadicNonlinearPerturbation hC hS hbg hg hc_small n) 0 = 0 := by
  refine ⟨by simp, ?_⟩
  rw [(hasFDerivAt_dyadicNonlinearPerturbation hC hS hbg hg hc_small n 0).fderiv,
    fderiv_polyNonlinearCocycle_zero, dyadicBlockOp_def, sub_self]

/-- First inequality of `\eqref{fm}` for `dyadicNonlinearPerturbation` (`main.tex:874-882`): when
`c ≤ 1`, `‖Df_n(x) v‖_{2^{n+1}} ≤ (K'^2 * C * 2 ^ (2a + CK' + 1) * c) * ‖v‖_{2^n}`. -/
theorem fderiv_dyadicNonlinearPerturbation_apply_le (hc_one : c ≤ 1) (n : ℕ) (x v : X) :
    dyadicNormSeq S (n + 1)
        (fderiv ℝ (dyadicNonlinearPerturbation hC hS hbg hg hc_small n) x v) ≤
      (K' ^ 2 * C * (2 : ℝ) ^ (2 * a + C * K' + 1) * c) * dyadicNormSeq S n v := by
  rw [dyadicNormSeq_apply, dyadicNormSeq_apply]
  let 𝒢 := polyNonlinearCocycle hC hS hbg hg hc_small
  obtain ⟨hK', ha, hgrowth⟩ := hasPNatPolyGrowthWith_iff.mp hbg
  have hc_pos : 0 < c := (isPolyC11Perturbation_iff.mp hg).1
  let m₁ := dyadicPNat (n + 1)
  let m₀ := dyadicPNat n
  have hm₀_le : m₀ ≤ m₁ := dyadicPNat_le_iff.mpr (Nat.le_succ n)
  have hm₀_pos : (0 : ℝ) < (m₀ : ℝ) := Nat.cast_pos.mpr m₀.pos
  have hm₁_div : (m₁ : ℝ) / (m₀ : ℝ) = 2 := by
    rw [coe_real_dyadicPNat, coe_real_dyadicPNat, pow_succ, mul_div_cancel_left₀ _ (by positivity)]
  have hfd_eq : fderiv ℝ (dyadicNonlinearPerturbation hC hS hbg hg hc_small n) x v =
      ∑ j ∈ Finset.Ico m₀ m₁, pnatCocycle A m₁ (j + 1)
        (fderiv ℝ (g j) (𝒢 j m₀ x) (fderiv ℝ (𝒢 j m₀) x v)) := by
    rw [(hasFDerivAt_dyadicNonlinearPerturbation hC hS hbg hg hc_small n x).fderiv,
      sub_apply, fderiv_polyNonlinearCocycle_forward hC hS hbg hg hc_small hm₀_le x v]
    change pnatCocycle A m₁ m₀ v + _ - dyadicBlockOp A n v = _
    rw [dyadicBlockOp_apply, add_sub_cancel_left]
  have hterm : ∑ j ∈ Finset.Ico m₀ m₁,
      S m₁ (pnatCocycle A m₁ (j + 1) (fderiv ℝ (g j) (𝒢 j m₀ x) (fderiv ℝ (𝒢 j m₀) x v))) ≤
        ∑ j ∈ Finset.Ico m₀ m₁,
          (K' ^ 2 * C * (2 : ℝ) ^ (2 * a + C * K') * c * S m₀ v) * ((1 : ℝ) / ((j : ℝ) + 1)) := by
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hm₀j : m₀ ≤ j := (Finset.mem_Ico.mp hj).1
    have hjm₁ : j < m₁ := (Finset.mem_Ico.mp hj).2
    have hm₀j_real : (m₀ : ℝ) ≤ (j : ℝ) := by exact_mod_cast hm₀j
    have hjm₁_real : (j : ℝ) ≤ (m₁ : ℝ) := by exact_mod_cast hjm₁.le
    have hA := (hgrowth m₁ (j + 1) (pnat_add_one_le_of_lt hjm₁)).1
      (fderiv ℝ (g j) (𝒢 j m₀ x) (fderiv ℝ (𝒢 j m₀) x v))
    have hg_bd := polyPerturb_fderiv_apply_le hC hS hg j (𝒢 j m₀ x) (fderiv ℝ (𝒢 j m₀) x v)
    have h𝒢_bd := fderiv_polyNonlinearCocycle_apply_le hC hS hbg hg hc_small hm₀j x v
    have hrpow1 : ((m₁ : ℝ) / (((j + 1 : ℕ+) : ℕ) : ℝ)) ^ a ≤ (2 : ℝ) ^ a := by
      rw [pnat_coe_add_one_real, ← hm₁_div]
      exact Real.rpow_le_rpow (by positivity)
        (div_le_div_of_nonneg_left (by positivity) hm₀_pos (by linarith)) ha.le
    have hrpow2 : ((j : ℝ) / (m₀ : ℝ)) ^ (a + c * C * K') ≤ (2 : ℝ) ^ (a + C * K') := by
      have hdiv_le2 : (j : ℝ) / (m₀ : ℝ) ≤ 2 := by
        rw [← hm₁_div]; exact div_le_div_of_nonneg_right hjm₁_real hm₀_pos.le
      have hexp_le : a + c * C * K' ≤ a + C * K' := by
        linarith [mul_le_mul_of_nonneg_right hc_one (by positivity : 0 ≤ C * K')]
      exact (Real.rpow_le_rpow (by positivity) hdiv_le2 (by positivity)).trans
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le)
    calc S m₁ (pnatCocycle A m₁ (j + 1) (fderiv ℝ (g j) (𝒢 j m₀ x) (fderiv ℝ (𝒢 j m₀) x v)))
        ≤ K' * (2 : ℝ) ^ a *
            ((c * C / ((j : ℝ) + 1)) * (K' * (2 : ℝ) ^ (a + C * K') * S m₀ v)) :=
          ((hA.trans (mul_le_mul_of_nonneg_left hg_bd (by positivity))).trans
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left h𝒢_bd (by positivity)) (by positivity))).trans
            (mul_le_mul (mul_le_mul_of_nonneg_left hrpow1 hK'.le)
              (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hrpow2 hK'.le) ((S m₀).apply_nonneg v))
                (by positivity)) (by positivity) (by positivity))
      _ = (K' ^ 2 * C * (2 : ℝ) ^ (2 * a + C * K') * c * S m₀ v) *
            ((1 : ℝ) / ((j : ℝ) + 1)) := by
          rw [show K' * (2 : ℝ) ^ a *
                ((c * C / ((j : ℝ) + 1)) * (K' * (2 : ℝ) ^ (a + C * K') * S m₀ v)) =
              (K' ^ 2 * C * ((2 : ℝ) ^ a * (2 : ℝ) ^ (a + C * K')) * c * S m₀ v) *
                ((1 : ℝ) / ((j : ℝ) + 1)) by ring,
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
            show a + (a + C * K') = 2 * a + C * K' by ring]
  have hharm : ∑ j ∈ Finset.Ico m₀ m₁, (1 : ℝ) / ((j : ℝ) + 1) ≤ 2 := by
    have h1 := sum_pnat_inv_succ_le_sub_one hm₀_le; rw [hm₁_div] at h1; linarith
  calc S m₁ (fderiv ℝ (dyadicNonlinearPerturbation hC hS hbg hg hc_small n) x v)
      ≤ (K' ^ 2 * C * (2 : ℝ) ^ (2 * a + C * K') * c * S m₀ v) * 2 := by
        rw [hfd_eq]
        exact ((moduleNorm_sum_le _ _ _).trans hterm).trans
          ((Finset.mul_sum _ _ _).symm.trans_le (mul_le_mul_of_nonneg_left hharm (by positivity)))
    _ = (K' ^ 2 * C * (2 : ℝ) ^ (2 * a + C * K' + 1) * c) * S m₀ v := by
        rw [show (K' ^ 2 * C * (2 : ℝ) ^ (2 * a + C * K') * c * S m₀ v) * 2 =
            (K' ^ 2 * C * ((2 : ℝ) ^ (2 * a + C * K') * (2 : ℝ) ^ (1 : ℝ)) * c) * S m₀ v by
              rw [Real.rpow_one]; ring,
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]

/-- Second inequality of `\eqref{fm}` for `dyadicNonlinearPerturbation` (`main.tex:884-891`): when
`c ≤ 1`, `‖(Df_n(x) - Df_n(y)) v‖_{2^{n+1}}` is bounded by
`(K'^3 * L * C * 2 ^ (2a + 3CK' + 1)) * ‖x - y‖_{2^n} * ‖v‖_{2^n}`, independent of `c`. -/
theorem fderiv_dyadicNonlinearPerturbation_sub_apply_le (hc_one : c ≤ 1) (n : ℕ) (x y v : X) :
    dyadicNormSeq S (n + 1)
        ((fderiv ℝ (dyadicNonlinearPerturbation hC hS hbg hg hc_small n) x -
          fderiv ℝ (dyadicNonlinearPerturbation hC hS hbg hg hc_small n) y) v) ≤
      (K' ^ 3 * L * C * (2 : ℝ) ^ (2 * a + 3 * C * K' + 1)) *
        dyadicNormSeq S n (x - y) * dyadicNormSeq S n v := by
  rw [dyadicNormSeq_apply, dyadicNormSeq_apply, dyadicNormSeq_apply]
  obtain ⟨hK', _, _⟩ := hasPNatPolyGrowthWith_iff.mp hbg
  have hL_pos : 0 < L := (isPolyC11Perturbation_iff.mp hg).2.1
  let m₁ := dyadicPNat (n + 1)
  let m₀ := dyadicPNat n
  have hm₀_le : m₀ ≤ m₁ := dyadicPNat_le_iff.mpr (Nat.le_succ n)
  have hm₁_div : (m₁ : ℝ) / (m₀ : ℝ) = 2 := by
    rw [coe_real_dyadicPNat, coe_real_dyadicPNat, pow_succ, mul_div_cancel_left₀ _ (by positivity)]
  have hdiff : fderiv ℝ (dyadicNonlinearPerturbation hC hS hbg hg hc_small n) x -
      fderiv ℝ (dyadicNonlinearPerturbation hC hS hbg hg hc_small n) y =
        fderiv ℝ (polyNonlinearCocycle hC hS hbg hg hc_small m₁ m₀) x -
          fderiv ℝ (polyNonlinearCocycle hC hS hbg hg hc_small m₁ m₀) y := by
    rw [(hasFDerivAt_dyadicNonlinearPerturbation hC hS hbg hg hc_small n x).fderiv,
      (hasFDerivAt_dyadicNonlinearPerturbation hC hS hbg hg hc_small n y).fderiv,
      sub_sub_sub_cancel_right]
  have h175 := fderiv_polyNonlinearCocycle_sub_apply_le hC hS hbg hg hc_small hm₀_le x y v
  rw [hm₁_div] at h175
  have hrpow : (2 : ℝ) ^ (2 * a + 3 * c * C * K' + 1) ≤ (2 : ℝ) ^ (2 * a + 3 * C * K' + 1) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by linarith [mul_le_mul_of_nonneg_right hc_one (by positivity : 0 ≤ C * K')])
  rw [hdiff]
  exact h175.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow (by positivity))
      ((S m₀).apply_nonneg _)) ((S m₀).apply_nonneg _))

end PolyNonlinearCocycle

end Papers.arxiv_2210_04804
