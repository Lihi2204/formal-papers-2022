module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac Konan, "The arithmetical
   combinatorics of k,l-regular partitions", arXiv:2207.12366, https://arxiv.org/abs/2207.12366,
   DOI: https://doi.org/10.1016/j.disc.2022.113278. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_12366.Basic
public import Papers.arxiv_2207_12366.OverpartitionBridge

/-!
# Bivariate Formal Series and Shifted-Difference Machinery

Reusable bivariate `q,z`-series, triangular evaluation (`evalTri`), infinite formal product
(`limProd`), shifted block finsets (`shiftedFinset`), and shift-gap bijections (`shiftAdd` /
`shiftSub`) supporting Section 5 (`SchurTheorem` and `AlladiTheorem`) of Isaac Konan,
*The arithmetical combinatorics of $k,l$-regular partitions*, `arXiv:2207.12366`, under standard
Lean axioms.
-/

public section

namespace Papers.arxiv_2207_12366

open Nat (Partition)
open Nat.Partition
open scoped PowerSeries PowerSeries.WithPiTopology

/-! ### Formal Bivariate Series and Triangular Evaluation -/

/-- Triangular number `r * (r - 1) / 2`. -/
@[expose] def tri : ℕ → ℕ
  | 0 => 0
  | r + 1 => tri r + r

theorem pred_le_tri {r : ℕ} (hr : 2 ≤ r) : r - 1 ≤ tri r := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩; simp only [tri]; omega

/-- Univariate formal power series ring `ℤ⟦X⟧` in the `q`-variable. -/
abbrev QSeries := ℤ⟦X⟧
/-- The `q`-variable `X : ℤ⟦X⟧`. -/
@[expose] noncomputable def qVar : QSeries := PowerSeries.X
theorem qVar_def : qVar = PowerSeries.X := rfl
/-- The `z`-variable `X : QSeries⟦X⟧`. -/
@[expose] noncomputable def zVar : QSeries⟦X⟧ := PowerSeries.X
theorem zVar_def : zVar = PowerSeries.X := rfl
/-- `qValLe M u` asserts that the `q`-series `u` has zero coefficients below `X^M`. -/
@[expose] def qValLe (M : ℕ) (u : QSeries) : Prop := ∀ d < M, u.coeff d = 0
/-- `VanishesBelow M U` asserts that every `z`-coefficient of `U` vanishes below `q^M`. -/
@[expose] def VanishesBelow (M : ℕ) (U : QSeries⟦X⟧) : Prop := ∀ r, qValLe M (U.coeff r)

theorem qValLe_mul_l {M : ℕ} (w : QSeries) {u : QSeries} (hu : qValLe M u) :
    qValLe M (w * u) := fun d hd ↦ by
  rw [PowerSeries.coeff_mul]; exact Finset.sum_eq_zero fun e he ↦ by
    rw [hu e.2 (lt_of_le_of_lt (Nat.le_of_add_left_le (Finset.mem_antidiagonal.mp he).le) hd),
      mul_zero]

theorem qValLe_mul_r {M : ℕ} {u : QSeries} (hu : qValLe M u) (w : QSeries) :
    qValLe M (u * w) := mul_comm u w ▸ qValLe_mul_l w hu

theorem qValLe_qPow {M k : ℕ} (h : M ≤ k) : qValLe M (qVar ^ k) := fun d hd ↦ by
  rw [qVar, PowerSeries.coeff_X_pow]; split_ifs with hdk <;> [omega; rfl]

theorem qValLe_pow_mul {c m : ℕ} (hc : 1 ≤ c) : qValLe m ((qVar ^ c) ^ m) := by
  rw [← pow_mul]; exact qValLe_qPow (Nat.le_mul_of_pos_left m hc)

theorem vb_add {M : ℕ} {U V : QSeries⟦X⟧}
    (hU : VanishesBelow M U) (hV : VanishesBelow M V) : VanishesBelow M (U + V) :=
  fun r d hd ↦ by simp [hU r d hd, hV r d hd]

theorem vb_sub {M : ℕ} {U V : QSeries⟦X⟧}
    (hU : VanishesBelow M U) (hV : VanishesBelow M V) : VanishesBelow M (U - V) :=
  fun r d hd ↦ by simp [hU r d hd, hV r d hd]

theorem vb_mul_l {M : ℕ} (W : QSeries⟦X⟧) {U : QSeries⟦X⟧}
    (hU : VanishesBelow M U) : VanishesBelow M (W * U) := fun r d hd ↦ by
  rw [PowerSeries.coeff_mul, map_sum]
  exact Finset.sum_eq_zero fun p _ ↦ qValLe_mul_l (W.coeff p.1) (hU p.2) d hd

theorem vb_mul_r {M : ℕ} {U : QSeries⟦X⟧}
    (hU : VanishesBelow M U) (W : QSeries⟦X⟧) : VanishesBelow M (U * W) :=
  mul_comm U W ▸ vb_mul_l W hU

theorem vb_mul_sub1 {M : ℕ} {a b : QSeries⟦X⟧}
    (ha : VanishesBelow M (a - 1)) (hb : VanishesBelow M (b - 1)) :
    VanishesBelow M (a * b - 1) := by
  rw [show a * b - 1 = (a - 1) * b + (b - 1) by ring]; exact vb_add (vb_mul_r ha b) hb

theorem vb_rescale {M : ℕ} (x : QSeries) {U : QSeries⟦X⟧}
    (hU : VanishesBelow M U) : VanishesBelow M (PowerSeries.rescale x U) := fun r ↦ by
  rw [PowerSeries.coeff_rescale]; exact qValLe_mul_l (x ^ r) (hU r)

theorem eq_of_vb_sub {U V : QSeries⟦X⟧} (h : ∀ M, VanishesBelow M (U - V)) : U = V :=
  PowerSeries.ext fun r ↦ PowerSeries.ext fun d ↦ by
    have hd := h (d + 1) r d (Nat.lt_succ_self d); simp only [map_sub, sub_eq_zero] at hd; exact hd

theorem vb_prod_sub {ι : Type*} (s : Finset ι) {M : ℕ} (f g : ι → QSeries⟦X⟧)
    (h : ∀ i ∈ s, VanishesBelow M (f i - g i)) :
    VanishesBelow M ((∏ i ∈ s, f i) - ∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro r d _; simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      show f a * (∏ i ∈ t, f i) - g a * (∏ i ∈ t, g i) =
        (f a - g a) * (∏ i ∈ t, f i) + g a * ((∏ i ∈ t, f i) - ∏ i ∈ t, g i) by ring]
    exact vb_add (vb_mul_r (h a (Finset.mem_insert_self a t)) _)
      (vb_mul_l (g a) (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)))

/-- Formal infinite product `∏_{m ≥ 0} f m` when `f m - 1` vanishes below `q^m`. -/
@[expose] noncomputable def limProd (f : ℕ → QSeries⟦X⟧) : QSeries⟦X⟧ :=
  PowerSeries.mk fun r ↦ PowerSeries.mk fun d ↦
    ((∏ m ∈ Finset.range (d + 1), f m).coeff r).coeff d

theorem vb_limProd_sub_prod {f : ℕ → QSeries⟦X⟧}
    (hf : ∀ m, VanishesBelow m (f m - 1)) (M : ℕ) :
    VanishesBelow M (limProd f - ∏ m ∈ Finset.range M, f m) := fun r d hd ↦ by
  have hstab : ∀ k, ((∏ m ∈ Finset.range (d + 1 + k), f m).coeff r).coeff d =
      ((∏ m ∈ Finset.range (d + 1), f m).coeff r).coeff d := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Nat.add_succ, Finset.prod_range_succ]; let P := ∏ x ∈ Finset.range (d + 1 + k), f x
      have hv := vb_mul_l P (hf (d + 1 + k)) r d (by omega)
      rw [show P * (f (d + 1 + k) - 1) = P * f (d + 1 + k) - P by ring,
        map_sub, map_sub, sub_eq_zero] at hv; exact hv.trans ih
  obtain ⟨k, hk⟩ : ∃ k, M = d + 1 + k := ⟨M - (d + 1), by omega⟩
  simp only [limProd, map_sub, PowerSeries.coeff_mk, hk, hstab k, sub_self]

theorem limProd_mul {f g : ℕ → QSeries⟦X⟧}
    (hf : ∀ m, VanishesBelow m (f m - 1)) (hg : ∀ m, VanishesBelow m (g m - 1)) :
    limProd (fun m ↦ f m * g m) = limProd f * limProd g := by
  refine eq_of_vb_sub fun M ↦ ?_
  let PF := ∏ m ∈ Finset.range M, f m; let PG := ∏ m ∈ Finset.range M, g m
  rw [show limProd (fun m ↦ f m * g m) - limProd f * limProd g =
      (limProd (fun m ↦ f m * g m) - ∏ m ∈ Finset.range M, (f m * g m)) +
        (limProd f - PF) * (-PG) + (-limProd f) * (limProd g - PG) by
      rw [Finset.prod_mul_distrib]; dsimp only [PF, PG]; ring]
  exact vb_add (vb_add (vb_limProd_sub_prod (fun m ↦ vb_mul_sub1 (hf m) (hg m)) M)
    (vb_mul_r (vb_limProd_sub_prod hf M) (-PG)))
    (vb_mul_l (-limProd f) (vb_limProd_sub_prod hg M))

theorem limProd_cons {f : ℕ → QSeries⟦X⟧} (hf : ∀ m, VanishesBelow m (f m - 1)) :
    limProd f = f 0 * limProd (fun m ↦ f (m + 1)) := by
  refine eq_of_vb_sub fun M ↦ ?_
  have hp : ∏ m ∈ Finset.range (M + 1), f m = f 0 * ∏ m ∈ Finset.range M, f (m + 1) := by
    rw [Finset.prod_range_succ', mul_comm]
  rw [show limProd f - f 0 * limProd (fun m ↦ f (m + 1)) =
      (limProd f - ∏ m ∈ Finset.range (M + 1), f m) -
        f 0 * (limProd (fun m ↦ f (m + 1)) - ∏ m ∈ Finset.range M, f (m + 1)) by rw [hp]; ring]
  exact vb_sub (fun r d hd ↦ vb_limProd_sub_prod hf (M + 1) r d (Nat.lt_succ_of_lt hd))
    (vb_mul_l (f 0)
      (vb_limProd_sub_prod (fun m r d hd ↦ hf (m + 1) r d (Nat.lt_succ_of_lt hd)) M))

theorem rescale_limProd (x : QSeries) {f : ℕ → QSeries⟦X⟧}
    (hf : ∀ m, VanishesBelow m (f m - 1)) :
    PowerSeries.rescale x (limProd f) = limProd (fun m ↦ PowerSeries.rescale x (f m)) := by
  refine eq_of_vb_sub fun M ↦ ?_
  have hp : PowerSeries.rescale x (∏ m ∈ Finset.range M, f m) =
      ∏ m ∈ Finset.range M, PowerSeries.rescale x (f m) := map_prod _ _ _
  rw [show PowerSeries.rescale x (limProd f) - limProd (fun m ↦ PowerSeries.rescale x (f m)) =
      PowerSeries.rescale x (limProd f - ∏ m ∈ Finset.range M, f m) -
        (limProd (fun m ↦ PowerSeries.rescale x (f m)) -
          ∏ m ∈ Finset.range M, PowerSeries.rescale x (f m)) by rw [map_sub, hp]; ring]
  exact vb_sub (vb_rescale x (vb_limProd_sub_prod hf M))
    (vb_limProd_sub_prod (fun m ↦ by
      simpa only [map_sub, map_one] using vb_rescale x (hf m)) M)

theorem vb_limProd_sub1 {D : ℕ} {f : ℕ → QSeries⟦X⟧}
    (hf : ∀ m, VanishesBelow m (f m - 1)) (hD : ∀ m, VanishesBelow D (f m - 1)) :
    VanishesBelow D (limProd f - 1) := by
  rw [show limProd f - 1 = (limProd f - ∏ m ∈ Finset.range D, f m) +
      ((∏ m ∈ Finset.range D, f m) - ∏ _m ∈ Finset.range D, (1 : QSeries⟦X⟧)) by simp]
  exact vb_add (vb_limProd_sub_prod hf D)
    (vb_prod_sub (Finset.range D) f (fun _ ↦ 1) fun m _ ↦ hD m)

/-- Linear bivariate binomial factor `1 + u * z`. -/
@[expose] noncomputable def linFac (u : QSeries) : QSeries⟦X⟧ := 1 + PowerSeries.C u * zVar
theorem linFac_def (u : QSeries) : linFac u = 1 + PowerSeries.C u * zVar := rfl
/-- Formal geometric inverse `(1 - u * z)⁻¹ = ∑_{r ≥ 0} u^r z^r`. -/
@[expose] noncomputable def geomInv (u : QSeries) : QSeries⟦X⟧ := PowerSeries.mk fun r ↦ u ^ r
theorem geomInv_def (u : QSeries) : geomInv u = PowerSeries.mk fun r ↦ u ^ r := rfl
@[simp] theorem coeff_geomInv (u : QSeries) (r : ℕ) : (geomInv u).coeff r = u ^ r :=
  PowerSeries.coeff_mk _ _
@[simp] theorem constantCoeff_zVar : PowerSeries.constantCoeff zVar = 0 := by simp [zVar]
@[simp] theorem constantCoeff_geomInv (u : QSeries) :
    PowerSeries.constantCoeff (geomInv u) = 1 := by simp [geomInv]

theorem one_sub_mul_geomInv (u : QSeries) :
    (1 - PowerSeries.C u * zVar) * geomInv u = 1 :=
  PowerSeries.ext fun r ↦ by cases r with
  | zero => simp [geomInv, zVar]
  | succ k =>
    rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul, zVar,
      PowerSeries.coeff_succ_X_mul, geomInv, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      pow_succ', sub_self, PowerSeries.coeff_one]
    split_ifs <;> simp_all

theorem one_sub_mul_limProd_cons {a : QSeries} {U : QSeries⟦X⟧} {f : ℕ → QSeries⟦X⟧}
    (hf : ∀ m, VanishesBelow m (f m - 1)) (hf0 : f 0 = U * geomInv a) :
    (1 - PowerSeries.C a * zVar) * limProd f = U * limProd (fun m ↦ f (m + 1)) := by
  rw [limProd_cons hf, hf0, show (1 - PowerSeries.C a * zVar) *
      (U * geomInv a * limProd fun m ↦ f (m + 1)) =
      U * ((1 - PowerSeries.C a * zVar) * geomInv a) * limProd fun m ↦ f (m + 1) by ring,
    one_sub_mul_geomInv, mul_one]

theorem rescale_C (a b : QSeries) :
    PowerSeries.rescale a (PowerSeries.C b) = PowerSeries.C b :=
  PowerSeries.ext fun r ↦ by cases r <;> simp [PowerSeries.coeff_rescale]

theorem rescale_linFac (x u : QSeries) :
    PowerSeries.rescale x (linFac u) = linFac (x * u) :=
  PowerSeries.ext fun r ↦ by
    rw [linFac, linFac, map_add, map_one, map_mul, rescale_C, zVar, PowerSeries.rescale_X]
    rcases r with _ | _ | r <;> simp [mul_comm x u]

theorem rescale_geomInv (x u : QSeries) :
    PowerSeries.rescale x (geomInv u) = geomInv (x * u) :=
  PowerSeries.ext fun _ ↦ by simp [geomInv, PowerSeries.coeff_rescale, mul_pow]

theorem vb_lf {M : ℕ} {u : QSeries} (hu : qValLe M u) :
    VanishesBelow M (linFac u - 1) := fun r ↦ by
  rcases r with _ | _ | r <;> [intro d _; simpa [linFac, zVar] using hu; intro d _] <;>
    simp [linFac, zVar]

theorem vb_gi {M : ℕ} {u : QSeries} (hu : qValLe M u) :
    VanishesBelow M (geomInv u - 1) := fun r ↦ by
  cases r with
  | zero => intro d _; simp [geomInv]
  | succ r =>
    rw [show (geomInv u - 1).coeff (r + 1) = u * u ^ r by simp [geomInv, pow_succ']]
    exact qValLe_mul_r hu (u ^ r)

/-- Triangular specialization `z^r ↦ q^{c · tri r}` sending a bivariate series to `QSeries`. -/
@[expose] noncomputable def evalTri (c : ℕ) (U : QSeries⟦X⟧) : QSeries :=
  PowerSeries.mk fun d ↦ ∑ r ∈ Finset.range (d + 2), ((qVar ^ c) ^ tri r * U.coeff r).coeff d

theorem coeff_evalTri_eq_sum {c : ℕ} (hc : 1 ≤ c) (U : QSeries⟦X⟧) {d R : ℕ}
    (hR : d + 2 ≤ R) :
    (evalTri c U).coeff d = ∑ r ∈ Finset.range R, ((qVar ^ c) ^ tri r * U.coeff r).coeff d := by
  simp only [evalTri, PowerSeries.coeff_mk]
  refine Finset.sum_subset (Finset.range_mono hR) fun r _ hrnot ↦ ?_
  have hrd : d + 2 ≤ r := Nat.not_lt.mp (mt Finset.mem_range.mpr hrnot)
  have htri : d + 1 ≤ c * tri r :=
    le_trans (le_trans (by omega) (pred_le_tri (by omega))) (Nat.le_mul_of_pos_left _ hc)
  rw [← pow_mul]; exact qValLe_mul_r (qValLe_qPow htri) (U.coeff r) d (Nat.lt_succ_self d)

theorem evalTri_one (c : ℕ) : evalTri c 1 = 1 :=
  PowerSeries.ext fun d ↦ by
    simp only [evalTri, PowerSeries.coeff_mk]; rw [Finset.sum_eq_single 0]
    · simp [tri]
    · intro r _ hr0; simp [PowerSeries.coeff_one, hr0]
    · exact fun h0 ↦ absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) h0

theorem evalTri_sub (c : ℕ) (U V : QSeries⟦X⟧) :
    evalTri c (U - V) = evalTri c U - evalTri c V :=
  PowerSeries.ext fun _ ↦ by simp [evalTri, mul_sub, Finset.sum_sub_distrib]

theorem evalTri_C_mul {c : ℕ} (hc : 1 ≤ c) (a : QSeries) (U : QSeries⟦X⟧) :
    evalTri c (PowerSeries.C a * U) = a * evalTri c U :=
  PowerSeries.ext fun d ↦ by
    rw [coeff_evalTri_eq_sum hc _ le_rfl, PowerSeries.coeff_mul, show ∑ r ∈ Finset.range (d + 2),
        ((qVar ^ c) ^ tri r * (PowerSeries.C a * U).coeff r).coeff d =
        (a * ∑ r ∈ Finset.range (d + 2), (qVar ^ c) ^ tri r * U.coeff r).coeff d by
      rw [Finset.mul_sum, map_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [PowerSeries.coeff_C_mul, mul_left_comm], PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [coeff_evalTri_eq_sum hc U (Nat.add_le_add_right (Nat.le_of_add_left_le
      (Finset.mem_antidiagonal.mp he).le) 2), map_sum]

theorem evalTri_rescale_eq_mul_zVar {c : ℕ} (hc : 1 ≤ c) (U : QSeries⟦X⟧) :
    evalTri c (PowerSeries.rescale (qVar ^ c) U) = evalTri c (zVar * U) :=
  PowerSeries.ext fun d ↦ by
    rw [coeff_evalTri_eq_sum hc (PowerSeries.rescale (qVar ^ c) U) le_rfl,
      coeff_evalTri_eq_sum hc (zVar * U) (Nat.le_succ (d + 2)),
      Finset.sum_range_succ' _ (d + 1), Finset.sum_range_succ' _ (d + 2),
      Finset.sum_range_succ' _ (d + 1)]
    have hz0 : ((qVar ^ c) ^ tri 0 * (zVar * U).coeff 0).coeff d = 0 := by simp [zVar]
    have h1 : ((qVar ^ c) ^ tri 0 * (PowerSeries.rescale (qVar ^ c) U).coeff 0).coeff d =
        ((qVar ^ c) ^ tri 1 * (zVar * U).coeff 1).coeff d := by
      simp [tri, PowerSeries.coeff_rescale, zVar]
    have hsum : ∑ r ∈ Finset.range (d + 1),
        ((qVar ^ c) ^ tri (r + 1) * (PowerSeries.rescale (qVar ^ c) U).coeff (r + 1)).coeff d =
        ∑ r ∈ Finset.range (d + 1),
          ((qVar ^ c) ^ tri (r + 2) * (zVar * U).coeff (r + 2)).coeff d :=
      Finset.sum_congr rfl fun r _ ↦ by
        rw [PowerSeries.coeff_rescale, zVar, PowerSeries.coeff_succ_X_mul, ← mul_assoc, ← pow_add]
        rfl
    rw [hz0, add_zero, h1, hsum]

theorem qValLe_evalTri (c M : ℕ) {U : QSeries⟦X⟧} (hU : VanishesBelow M U) :
    qValLe M (evalTri c U) := fun d hd ↦ by
  simp only [evalTri, PowerSeries.coeff_mk]
  exact Finset.sum_eq_zero fun r _ ↦ qValLe_mul_l _ (hU r) d hd

theorem evalTri_step_of_telescope {c : ℕ} (hc : 1 ≤ c) (a : QSeries)
    {F F' T : QSeries⟦X⟧}
    (htel : F - PowerSeries.C a * F' = PowerSeries.rescale (qVar ^ c) T - zVar * T) :
    evalTri c F = a * evalTri c F' := by
  have h := congrArg (evalTri c) htel
  rw [evalTri_sub, evalTri_C_mul hc, evalTri_sub, evalTri_rescale_eq_mul_zVar hc, sub_self] at h
  exact sub_eq_zero.mp h

theorem coeff_iter_reg (G F : ℕ → QSeries) (g₀ : QSeries) (n M : ℕ)
    (hstep : ∀ k, G k = F k * G (k + 1)) (htail : qValLe (n + 1) (G M - g₀)) :
    (G 0).coeff n = ((∏ k ∈ Finset.range M, F k) * g₀).coeff n := by
  have hiter : ∀ k, G 0 = (∏ j ∈ Finset.range k, F j) * G k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [ih, Finset.prod_range_succ, hstep k, mul_assoc]
  rw [hiter M]; let P := ∏ j ∈ Finset.range M, F j
  have hq := qValLe_mul_l P htail n (Nat.lt_succ_self n)
  rw [show P * (G M - g₀) = P * G M - P * g₀ by ring, map_sub, sub_eq_zero] at hq; exact hq

theorem prod_regular_mod {c : ℕ} (hc : 1 ≤ c) (R : ℕ) :
    ∏ j ∈ Finset.range R, (∏ m ∈ Finset.range (c - 1), (1 + qVar ^ (c * j + (m + 1)))) =
      ∏ i ∈ Finset.range (c * R),
        if ¬ c ∣ (i + 1) then 1 + qVar ^ (i + 1) else (1 : QSeries) := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [Finset.prod_range_succ, ih, show c * (R + 1) = c * R + c by ring, Finset.prod_range_add]
    congr 1; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : c ≠ 0)
    rw [Nat.add_sub_cancel, Finset.prod_range_succ]
    have hc1 : (k + 1) ∣ (k + 1) * R + k + 1 := ⟨R + 1, by ring⟩
    rw [ite_eq_right_iff.mpr fun h ↦ absurd hc1 h, mul_one]
    refine Finset.prod_congr rfl fun m hm ↦ ?_
    have hm' := Finset.mem_range.mp hm
    have hnd : ¬ (k + 1) ∣ ((k + 1) * R + m + 1) := fun hd ↦ by
      have : (k + 1) ∣ m + 1 :=
        (Nat.dvd_add_iff_right ⟨R, rfl⟩).mpr (by rw [← Nat.add_assoc]; exact hd)
      have := Nat.le_of_dvd (Nat.succ_pos m) this; omega
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hnd h, add_assoc]

/-- Bivariate generating series `∑_{a ∈ A} z^{len a} q^{wt a}` for a finset `A`. -/
@[expose] noncomputable def bivSeries {α : Type*} (len wt : α → ℕ) (A : Finset α) : QSeries⟦X⟧ :=
  PowerSeries.mk fun r ↦ ∑ a ∈ A with len a = r, qVar ^ wt a
theorem bivSeries_def {α : Type*} (len wt : α → ℕ) (A : Finset α) :
    bivSeries len wt A = PowerSeries.mk fun r ↦ ∑ a ∈ A with len a = r, qVar ^ wt a := rfl
@[simp] theorem coeff_bivSeries {α : Type*} (len wt : α → ℕ) (A : Finset α) (r : ℕ) :
    (bivSeries len wt A).coeff r = ∑ a ∈ A with len a = r, qVar ^ wt a :=
  PowerSeries.coeff_mk _ _

theorem bivSeries_union {α : Type*} [DecidableEq α] (len wt : α → ℕ)
    {A B : Finset α} (h : Disjoint A B) :
    bivSeries len wt (A ∪ B) = bivSeries len wt A + bivSeries len wt B :=
  PowerSeries.ext fun r ↦ by
    simp only [bivSeries, PowerSeries.coeff_mk, map_add, Finset.filter_union]
    exact Finset.sum_union (h.mono (fun _ hx ↦ (Finset.mem_filter.mp hx).1)
      (fun _ hx ↦ (Finset.mem_filter.mp hx).1))

theorem qValLe_bivSeries_of_wt {α : Type*} (wt : List α → ℕ) (B : Finset (List α))
    {W r : ℕ} (h : ∀ ls ∈ B, ls.length = r → W ≤ wt ls) :
    qValLe W ((bivSeries List.length wt B).coeff r) := fun d hd ↦ by
  simp only [bivSeries, PowerSeries.coeff_mk, map_sum]
  exact Finset.sum_eq_zero fun ls hls ↦
    qValLe_qPow (h ls (Finset.mem_filter.mp hls).1 (Finset.mem_filter.mp hls).2) d hd

theorem bivSeries_product_image {α β γ : Type*} [DecidableEq γ]
    (len₁ wt₁ : α → ℕ) (len₂ wt₂ : β → ℕ) (len₃ wt₃ : γ → ℕ)
    (A : Finset α) (B : Finset β) (g : α × β → γ)
    (hg : ∀ p₁ ∈ A ×ˢ B, ∀ p₂ ∈ A ×ˢ B, g p₁ = g p₂ → p₁ = p₂)
    (hlen : ∀ a ∈ A, ∀ b ∈ B, len₃ (g (a, b)) = len₁ a + len₂ b)
    (hwt : ∀ a ∈ A, ∀ b ∈ B, wt₃ (g (a, b)) = wt₁ a + wt₂ b) :
    bivSeries len₃ wt₃ ((A ×ˢ B).image g) = bivSeries len₁ wt₁ A * bivSeries len₂ wt₂ B := by
  classical
  refine PowerSeries.ext fun r ↦ ?_
  simp only [bivSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mul]
  have h1 : ∑ c ∈ ((A ×ˢ B).image g).filter (fun c ↦ len₃ c = r), qVar ^ wt₃ c =
      ∑ p ∈ (A ×ˢ B).filter (fun p ↦ len₁ p.1 + len₂ p.2 = r), qVar ^ (wt₁ p.1 + wt₂ p.2) := by
    rw [Finset.filter_image, Finset.sum_image]
    · refine Finset.sum_congr (Finset.filter_congr fun p hp ↦ ?_) fun p hp ↦ ?_
      · obtain ⟨ha, hb⟩ := Finset.mem_product.mp hp; simp [hlen p.1 ha p.2 hb]
      · obtain ⟨ha, hb⟩ := Finset.mem_product.mp (Finset.mem_of_mem_filter p hp)
        simp [hwt p.1 ha p.2 hb]
    · exact fun p₁ hp₁ p₂ hp₂ ↦
        hg p₁ (Finset.mem_of_mem_filter p₁ hp₁) p₂ (Finset.mem_of_mem_filter p₂ hp₂)
  have hpart : (A ×ˢ B).filter (fun p ↦ len₁ p.1 + len₂ p.2 = r) =
      (Finset.antidiagonal r).biUnion fun uv ↦
        (A.filter fun a ↦ len₁ a = uv.1) ×ˢ (B.filter fun b ↦ len₂ b = uv.2) := by
    ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
      Finset.mem_antidiagonal]
    exact ⟨fun ⟨⟨ha, hb⟩, hr⟩ ↦ ⟨(len₁ a, len₂ b), hr, ⟨ha, rfl⟩, ⟨hb, rfl⟩⟩,
      fun ⟨⟨u, v⟩, huv, ⟨ha, hu⟩, ⟨hb, hv⟩⟩ ↦ ⟨⟨ha, hb⟩, by omega⟩⟩
  rw [h1, hpart, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun uv _ ↦ ?_
    rw [Finset.sum_product]; simpa only [pow_add] using (Finset.sum_mul_sum _ _ _ _).symm
  · intro u _ v _ huv; rw [Function.onFun, Finset.disjoint_left]; intro p hp₁ hp₂
    simp only [Finset.mem_product, Finset.mem_filter] at hp₁ hp₂
    exact huv (Prod.ext (hp₁.1.2.symm.trans hp₂.1.2) (hp₁.2.2.symm.trans hp₂.2.2))

theorem coeff_evalTri_bivSeries {α : Type*} {c : ℕ} (hc : 1 ≤ c)
    (len wt : α → ℕ) (A : Finset α) (d : ℕ) :
    (evalTri c (bivSeries len wt A)).coeff d =
      ((A.filter fun a ↦ c * tri (len a) + wt a = d).card : ℤ) := by
  classical
  simp only [evalTri, bivSeries, PowerSeries.coeff_mk]
  have hsum : ∑ r ∈ Finset.range (d + 2),
      ((qVar ^ c) ^ tri r * ∑ a ∈ A with len a = r, qVar ^ wt a).coeff d =
      ∑ r ∈ Finset.range (d + 2),
        ∑ a ∈ A with len a = r, (qVar ^ (c * tri (len a) + wt a)).coeff d := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum, map_sum]; refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [← pow_mul, ← pow_add, (Finset.mem_filter.mp ha).2]
  rw [hsum, ← Finset.sum_biUnion]
  · have hsub : (Finset.range (d + 2)).biUnion (fun r ↦ A.filter fun a ↦ len a = r) =
        A.filter fun a ↦ len a < d + 2 := by ext a; simp [and_comm]
    rw [hsub]; simp_rw [qVar, PowerSeries.coeff_X_pow]; rw [← Finset.sum_filter]
    have hfilt : (A.filter fun a ↦ len a < d + 2).filter (fun a ↦ d = c * tri (len a) + wt a) =
        A.filter fun a ↦ c * tri (len a) + wt a = d := by
      ext a; simp only [Finset.mem_filter]
      refine ⟨fun ⟨⟨ha, _⟩, hd'⟩ ↦ ⟨ha, hd'.symm⟩, fun ⟨ha, hd'⟩ ↦ ⟨⟨ha, ?_⟩, hd'.symm⟩⟩
      by_contra hge
      have htri : d + 1 ≤ c * tri (len a) :=
        le_trans (le_trans (by omega) (pred_le_tri (by omega))) (Nat.le_mul_of_pos_left _ hc)
      omega
    rw [hfilt, Finset.sum_const, Int.nsmul_eq_mul, mul_one]
  · intro r₁ _ r₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro a ha₁ ha₂
    exact hne ((Finset.mem_filter.mp ha₁).2.symm.trans (Finset.mem_filter.mp ha₂).2)

theorem coeff_reg_eventually (k d : ℕ) :
    ∀ᶠ N in Filter.atTop,
      (∏ i ∈ Finset.range N,
        if ¬ k ∣ (i + 1) then 1 + qVar ^ (i + 1) else (1 : QSeries)).coeff d =
        (regularPartitionsSeries ℤ k 2).coeff d := by
  let _instTop : TopologicalSpace ℤ := ⊥
  have _instDisc : DiscreteTopology ℤ := ⟨rfl⟩
  have hp := (hasProd_regularPartitionsSeries ℤ k (by decide : 0 < 2)).tendsto_prod_nat
  rw [PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto] at hp
  have hd := hp d; rw [nhds_discrete, Filter.tendsto_pure] at hd
  exact hd.mono fun N hN ↦ hN ▸ congrArg (PowerSeries.coeff d) (Finset.prod_congr rfl fun i _ ↦ by
    by_cases hk : ¬ k ∣ (i + 1) <;> simp [hk, Finset.sum_range_succ, qVar])

/-! ### List, Shifted-Gap, and Block-Decomposition Helpers -/

theorem pairwise_of_lt_rel {α : Type*} {key : α → ℕ} {R : α → α → Prop} :
    ∀ {l : List α}, l.Pairwise (fun a b ↦ key a < key b) →
      (∀ a ∈ l, ∀ b ∈ l, key a < key b → R a b) → l.Pairwise R
  | [], _, _ => List.Pairwise.nil
  | a :: t, hlt, h => by
    obtain ⟨ha_lt, ht_lt⟩ := List.pairwise_cons.mp hlt
    exact List.pairwise_cons.mpr
      ⟨fun b hb ↦ h a List.mem_cons_self b (List.mem_cons_of_mem a hb) (ha_lt b hb),
       pairwise_of_lt_rel ht_lt fun u hu v hv huv ↦
         h u (List.mem_cons_of_mem a hu) v (List.mem_cons_of_mem a hv) huv⟩

theorem rel_of_mem_pw_lt {α : Type*} {key : α → ℕ} {R : α → α → Prop} :
    ∀ {l : List α}, l.Pairwise (fun a b ↦ key a < key b) → l.Pairwise R →
      ∀ {u v : α}, u ∈ l → v ∈ l → key u < key v → R u v
  | [], _, _, _, _, hu, _, _ => by simp at hu
  | _ :: _, hlt, hpw, u, v, hu, hv, huv => by
    obtain ⟨hx_lt, ht_lt⟩ := List.pairwise_cons.mp hlt
    obtain ⟨hx_R, ht_R⟩ := List.pairwise_cons.mp hpw
    rcases List.mem_cons.mp hu with rfl | hu' <;> rcases List.mem_cons.mp hv with rfl | hv'
    · omega
    · exact hx_R v hv'
    · exfalso; have := hx_lt u hu'; omega
    · exact rel_of_mem_pw_lt ht_lt ht_R hu' hv' huv

theorem eq_of_key_eq_pw_lt {α : Type*} {key : α → ℕ} :
    ∀ {l : List α}, l.Pairwise (fun a b ↦ key a < key b) →
      ∀ {u v : α}, u ∈ l → v ∈ l → key u = key v → u = v
  | [], _, _, _, hu, _, _ => by simp at hu
  | _ :: _, hlt, u, v, hu, hv, heq => by
    obtain ⟨hx_lt, ht_lt⟩ := List.pairwise_cons.mp hlt
    rcases List.mem_cons.mp hu with rfl | hu' <;> rcases List.mem_cons.mp hv with rfl | hv'
    · rfl
    · exfalso; exact absurd heq (Nat.ne_of_lt (hx_lt v hv'))
    · exfalso; exact absurd heq.symm (Nat.ne_of_lt (hx_lt u hu'))
    · exact eq_of_key_eq_pw_lt ht_lt hu' hv' heq

theorem sum_le1_of_pw_zero {f : ℕ → ℕ} (hle : ∀ k, f k ≤ 1) :
    ∀ xs : List ℕ, xs.Nodup → (∀ u ∈ xs, ∀ v ∈ xs, u < v → f u = 0 ∨ f v = 0) →
      (xs.map f).sum ≤ 1
  | [], _, _ => by simp
  | a :: t, hnd, h => by
    obtain ⟨hat, ht_nd⟩ := List.nodup_cons.mp hnd; simp only [List.map_cons, List.sum_cons]
    by_cases ha : f a = 0
    · rw [ha, zero_add]; exact sum_le1_of_pw_zero hle t ht_nd fun u hu v hv huv ↦
        h u (List.mem_cons_of_mem a hu) v (List.mem_cons_of_mem a hv) huv
    · have ha1 : f a = 1 := Nat.le_antisymm (hle a) (Nat.pos_of_ne_zero ha)
      have htz : (t.map f).sum = 0 := by
        rw [List.sum_eq_zero_iff]; intro y hy; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
        rcases lt_or_gt_of_ne (fun hab : a = b ↦ hat (hab ▸ hb)) with hab | hba
        · exact (h a List.mem_cons_self b (List.mem_cons_of_mem a hb) hab).resolve_left ha
        · exact (h b (List.mem_cons_of_mem a hb) a List.mem_cons_self hba).resolve_right ha
      rw [ha1, htz]

theorem eq_rep_of_forall_eq {α : Type*} {a : α} :
    ∀ {l : List α}, (∀ x ∈ l, x = a) → l = List.replicate l.length a
  | [], _ => rfl
  | x :: _, h => by
    rw [h x List.mem_cons_self, List.length_cons, List.replicate_succ]
    exact congrArg (a :: ·) (eq_rep_of_forall_eq fun y hy ↦ h y (List.mem_cons_of_mem x hy))

theorem list_count_filter_le {α : Type*} [BEq α] (p : α → Bool) (a : α) :
    ∀ l : List α, (l.filter p).count a ≤ l.count a
  | [] => le_rfl
  | x :: t => by
    simp only [List.filter_cons, List.count_cons]; have ih := list_count_filter_le p a t
    by_cases hp : p x = true
    · simp only [hp, ↓reduceIte, List.count_cons]; omega
    · simp only [Bool.eq_false_iff.mpr hp, Bool.false_eq_true, ↓reduceIte]; omega

theorem forall_ge_one_iff_Icc {n : ℕ} {P : ℕ → Prop} (h : ∀ i, n < i → P i) :
    (∀ i ∈ Finset.Icc 1 n, P i) ↔ ∀ i ≥ 1, P i :=
  ⟨fun H i (hi : 1 ≤ i) ↦ if hin : i ≤ n then H i (Finset.mem_Icc.mpr ⟨hi, hin⟩) else
    h i (Nat.lt_of_not_le hin), fun H i hi ↦ H i (Finset.mem_Icc.mp hi).1⟩

/-- Finset of valid block-concatenated lists up to level `M`. -/
@[expose] def shiftedFinset {α : Type*} [DecidableEq α] (block : ℕ → Finset (List α)) :
    ℕ → Finset (List α)
  | 0 => {[]}
  | M + 1 => (shiftedFinset block M ×ˢ block (M + 1)).image fun p ↦ p.1 ++ p.2

theorem filter_split_of_mono {α : Type*} (key : α → ℕ) (M : ℕ) :
    ∀ {l : List α}, l.Pairwise (fun x y ↦ key x ≤ key y) → (∀ x ∈ l, key x ≤ M + 1) →
      l = l.filter (fun x ↦ decide (key x ≤ M)) ++
        l.filter (fun x ↦ decide (key x = M + 1))
  | [], _, _ => rfl
  | x :: t, hpw, hle => by
    obtain ⟨hx_le, ht_pw⟩ := List.pairwise_cons.mp hpw
    have hxt : ∀ y ∈ t, key y ≤ M + 1 := fun y hy ↦ hle y (List.mem_cons_of_mem x hy)
    have hxM : key x ≤ M + 1 := hle x List.mem_cons_self
    by_cases hx : key x ≤ M
    · have hne : ¬ key x = M + 1 := by omega
      simp only [List.filter_cons, decide_eq_true hx, decide_eq_false hne, ↓reduceIte,
        List.cons_append]
      exact congrArg (x :: ·) (filter_split_of_mono key M ht_pw hxt)
    · have hxeq : key x = M + 1 := by omega
      have ht_eq : ∀ y ∈ t, key y = M + 1 := fun y hy ↦ by
        have := hx_le y hy; have := hxt y hy; omega
      have hfil : t.filter (fun x ↦ decide (key x ≤ M)) = [] :=
        List.filter_eq_nil_iff.mpr fun y hy ↦ by have := ht_eq y hy; simp; omega
      simp [hxeq, hfil, List.filter_eq_self.mpr fun y hy ↦ decide_eq_true (ht_eq y hy)]

theorem mem_shiftedFinset_gen {α : Type*} [DecidableEq α]
    (val : α → ℕ) (R : α → α → Prop)
    (hR_lt : ∀ a b, val a < val b → R a b) (hR_le : ∀ a b, R a b → val a ≤ val b)
    (P : α → Prop) (keyTag : ℕ → α) (hkt : ∀ u, val (keyTag u) = u)
    (bad : Option α) (hbad : ∀ b, bad = some b → val b = 1)
    (block : ℕ → Finset (List α)) (W : ℕ)
    (hblock : ∀ M (bk : List α), bk ∈ block (M + 1) ↔
      (∀ x ∈ bk, val x = M + 1 ∧ P x) ∧ bk.Pairwise R ∧
      bk.count (keyTag (M + 1)) ≤ W ∧ (∀ b, bad = some b → ∀ t, bk ≠ b :: t))
    (M : ℕ) {ls : List α} :
    ls ∈ shiftedFinset block M ↔
      ls.Pairwise R ∧ (∀ x ∈ ls, 1 ≤ val x ∧ val x ≤ M ∧ P x) ∧
      (∀ u, ls.count (keyTag u) ≤ W) ∧ (∀ b, bad = some b → ∀ t, ls ≠ b :: t) := by
  induction M generalizing ls with
  | zero =>
    simp only [shiftedFinset, Finset.mem_singleton]
    refine ⟨fun h ↦ h ▸ ⟨List.Pairwise.nil, by simp, by simp, fun b _ t ht ↦ by injection ht⟩,
      fun ⟨_, hbnd, _⟩ ↦ ?_⟩
    cases ls with
    | nil => rfl
    | cons x _ => have := hbnd x List.mem_cons_self; omega
  | succ M ih =>
    simp only [shiftedFinset, Finset.mem_image, Finset.mem_product]; constructor
    · rintro ⟨⟨pref, bk⟩, ⟨hpref, hbk⟩, rfl⟩
      obtain ⟨hpw1, hbnd1, hcnt1, hhead1⟩ := ih.mp hpref
      obtain ⟨hall2, hpw2, hcnt2, hhead2⟩ := (hblock M bk).mp hbk
      refine ⟨List.pairwise_append.mpr ⟨hpw1, hpw2, fun a ha b hb ↦ hR_lt _ _ ?_⟩,
        fun x hx ↦ ?_, fun u ↦ ?_, fun b hb t ht ↦ ?_⟩
      · have := (hbnd1 a ha).2.1; have := (hall2 b hb).1; omega
      · rcases List.mem_append.mp hx with hx1 | hx2
        · obtain ⟨h1, h2, h3⟩ := hbnd1 x hx1; exact ⟨h1, by omega, h3⟩
        · obtain ⟨h1, h2⟩ := hall2 x hx2; exact ⟨by omega, by omega, h2⟩
      · rw [List.count_append]; by_cases huM : u = M + 1
        · subst huM; have h0 : pref.count (keyTag (M + 1)) = 0 := List.count_eq_zero.mpr
            fun hm ↦ by have := (hbnd1 _ hm).2.1; rw [hkt] at this; omega
          rw [h0, zero_add]; exact hcnt2
        · have h0 : bk.count (keyTag u) = 0 := List.count_eq_zero.mpr fun hm ↦ by
            have := (hall2 _ hm).1; rw [hkt] at this; exact huM (by omega)
          rw [h0, add_zero]; exact hcnt1 u
      · cases pref with
        | nil => exact hhead2 b hb t ht
        | cons y r =>
          rw [List.cons_append, List.cons.injEq] at ht
          exact hhead1 b hb r (congrArg (· :: r) ht.1)
    · rintro ⟨hpw, hbnd, hcnt, hhead⟩
      let pref := ls.filter fun x ↦ decide (val x ≤ M)
      let bk := ls.filter fun x ↦ decide (val x = M + 1)
      have hsplit : ls = pref ++ bk :=
        filter_split_of_mono val M (hpw.imp (hR_le _ _)) fun x hx ↦ (hbnd x hx).2.1
      have hpb1 : ∀ x ∈ pref, 1 ≤ val x ∧ val x ≤ M := fun x hx ↦ by
        obtain ⟨hx_ls, hxM⟩ := List.mem_filter.mp hx
        exact ⟨(hbnd x hx_ls).1, of_decide_eq_true hxM⟩
      have hbk1 : ∀ x ∈ bk, val x = M + 1 :=
        fun x hx ↦ of_decide_eq_true (List.mem_filter.mp hx).2
      refine ⟨(pref, bk), ⟨ih.mpr ⟨hpw.filter _, fun x hx ↦ ?_, fun u ↦ ?_, fun b hb t ht ↦ ?_⟩,
        (hblock M bk).mpr ⟨fun x hx ↦ ⟨hbk1 x hx, ?_⟩, hpw.filter _,
          (list_count_filter_le _ _ _).trans (hcnt (M + 1)), fun b hb t ht ↦ ?_⟩⟩, hsplit.symm⟩
      · obtain ⟨hx_ls, hxM⟩ := List.mem_filter.mp hx; obtain ⟨h1, _, h3⟩ := hbnd x hx_ls
        exact ⟨h1, of_decide_eq_true hxM, h3⟩
      · exact (list_count_filter_le _ _ _).trans (hcnt u)
      · cases M with
        | zero =>
          have : pref = [] := List.filter_eq_nil_iff.mpr fun x hx ↦ by
            have := (hbnd x hx).1; simp; omega
          rw [this] at ht; injection ht
        | succ _ =>
          dsimp only at ht
          rw [ht, List.cons_append] at hsplit
          exact hhead b hb (t ++ bk) hsplit
      · exact (hbnd x (List.mem_filter.mp hx).1).2.2
      · cases M with
        | zero =>
          have hp0 : pref = [] := List.filter_eq_nil_iff.mpr fun x hx ↦ by
            have := (hbnd x hx).1; simp; omega
          rw [hp0, List.nil_append, ht] at hsplit; exact hhead b hb t hsplit
        | succ _ => have := hbk1 b (ht ▸ List.mem_cons_self); have := hbad b hb; omega

theorem bivSeries_shiftedFinset {α : Type*} [DecidableEq α]
    (key : α → ℕ) (wt : List α → ℕ) (hwt0 : wt [] = 0)
    (hwt : ∀ l₁ l₂, wt (l₁ ++ l₂) = wt l₁ + wt l₂) (block : ℕ → Finset (List α))
    (hbnd : ∀ M, ∀ l ∈ shiftedFinset block M, ∀ x ∈ l, key x ≤ M)
    (hbk : ∀ M, ∀ b ∈ block (M + 1), ∀ x ∈ b, key x = M + 1) (M : ℕ) :
    bivSeries List.length wt (shiftedFinset block M) =
      ∏ m ∈ Finset.range M, bivSeries List.length wt (block (m + 1)) := by
  induction M with
  | zero =>
    refine PowerSeries.ext fun r ↦ ?_
    rw [shiftedFinset, bivSeries, Finset.range_zero, Finset.prod_empty, PowerSeries.coeff_mk]
    cases r <;> simp [Finset.filter_singleton, hwt0, PowerSeries.coeff_one]
  | succ M ih =>
    rw [Finset.prod_range_succ, ← ih, shiftedFinset]
    refine bivSeries_product_image _ _ _ _ _ _ _ _ _ ?_ (fun _ _ _ _ ↦ List.length_append)
      (fun a _ b _ ↦ hwt a b)
    rintro ⟨l₁, b₁⟩ h1 ⟨l₂, b₂⟩ h2 heq
    obtain ⟨hl₁, hb₁⟩ := Finset.mem_product.mp h1; obtain ⟨hl₂, hb₂⟩ := Finset.mem_product.mp h2
    have hfil : ∀ (l b : List α), (∀ x ∈ l, key x ≤ M) → (∀ x ∈ b, key x = M + 1) →
        (l ++ b).filter (fun x ↦ decide (key x ≤ M)) = l := fun l b hl hb ↦ by
      rw [List.filter_append, List.filter_eq_self.mpr fun x hx ↦ decide_eq_true (hl x hx),
        List.filter_eq_nil_iff.mpr fun x hx ↦ by have := hb x hx; simp; omega, List.append_nil]
    have hl := (hfil l₁ b₁ (hbnd M l₁ hl₁) (hbk M b₁ hb₁)).symm.trans
      ((congrArg (List.filter fun x ↦ decide (key x ≤ M)) heq).trans
        (hfil l₂ b₂ (hbnd M l₂ hl₂) (hbk M b₂ hb₂)))
    subst hl; exact Prod.ext rfl (List.append_cancel_left heq)

theorem coeff_bivSeries_image {α : Type*} [DecidableEq α]
    (g : ℕ → List α) (off u : ℕ) (wt : List α → ℕ)
    (hlen : ∀ c, (g c).length = c + off) (hwt : ∀ c, wt (g c) = u * (c + off))
    (S : Finset ℕ) (r : ℕ) :
    (bivSeries List.length wt (S.image g)).coeff r =
      if off ≤ r ∧ r - off ∈ S then (qVar ^ u) ^ r else 0 := by
  classical
  simp only [bivSeries, PowerSeries.coeff_mk]; split_ifs with hr
  · have hf : (S.image g).filter (·.length = r) = {g (r - off)} := by
      ext l; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_singleton]
      refine ⟨fun ⟨⟨c, _, hce⟩, hl⟩ ↦ ?_,
        fun h ↦ h ▸ ⟨⟨r - off, hr.2, rfl⟩, by rw [hlen]; omega⟩⟩
      rw [← hce, hlen] at hl; have : c = r - off := by omega
      subst this; exact hce.symm
    rw [hf, Finset.sum_singleton, hwt, show r - off + off = r by omega, pow_mul]
  · refine Finset.sum_eq_zero fun l hl ↦ ?_
    obtain ⟨c, hc, hce⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hl).1
    have hlen_l := (Finset.mem_filter.mp hl).2
    rw [← hce, hlen] at hlen_l; exact absurd ⟨by omega, by simpa [← hlen_l] using hc⟩ hr

/-- Generic gap predicate between adjacent shifted parts with strength flag `str`. -/
@[expose] def GenGap {α : Type*} (c : ℕ) (val : α → ℕ) (str : α → Prop) (a b : α) : Prop :=
  val a + c ≤ val b ∧ (str a → val a + (c + 1) ≤ val b)

/-- Pre-shift monotonicity predicate corresponding to `GenGap`. -/
@[expose] def GenShift {α : Type*} (val : α → ℕ) (str : α → Prop) (u v : α) : Prop :=
  val u ≤ val v ∧ (str u → val u < val v)

theorem genGap_trans {α : Type*} {c : ℕ} {val : α → ℕ} {str : α → Prop} :
    ∀ {a b d}, GenGap c val str a b → GenGap c val str b d → GenGap c val str a d
  | _, _, _, ⟨h1, h1'⟩, ⟨h2, _⟩ => ⟨by omega, fun hs ↦ by have := h1' hs; omega⟩

theorem genShift_trans {α : Type*} {val : α → ℕ} {str : α → Prop} :
    ∀ {a b d}, GenShift val str a b → GenShift val str b d → GenShift val str a d
  | _, _, _, ⟨h1, h1'⟩, ⟨h2, _⟩ => ⟨by omega, fun hs ↦ lt_of_lt_of_le (h1' hs) h2⟩

/-- Add progressive offset `off + c * idx` along a list using `addO`. -/
@[expose] def shiftAdd {α : Type*} (addO : ℕ → α → α) (c : ℕ) : ℕ → List α → List α
  | _, [] => []
  | off, x :: xs => addO off x :: shiftAdd addO c (off + c) xs

@[simp] theorem shiftAdd_nil {α : Type*} (addO : ℕ → α → α) (c off : ℕ) :
    shiftAdd addO c off [] = [] := rfl

@[simp] theorem shiftAdd_cons {α : Type*} (addO : ℕ → α → α) (c off : ℕ) (x : α) (xs : List α) :
    shiftAdd addO c off (x :: xs) = addO off x :: shiftAdd addO c (off + c) xs := rfl

/-- Subtract progressive offset `off + c * idx` along a list using `subO`. -/
@[expose] def shiftSub {α : Type*} (subO : ℕ → α → α) (c : ℕ) : ℕ → List α → List α
  | _, [] => []
  | off, y :: ys => subO off y :: shiftSub subO c (off + c) ys

@[simp] theorem shiftSub_nil {α : Type*} (subO : ℕ → α → α) (c off : ℕ) :
    shiftSub subO c off [] = [] := rfl

@[simp] theorem shiftSub_cons {α : Type*} (subO : ℕ → α → α) (c off : ℕ) (y : α) (ys : List α) :
    shiftSub subO c off (y :: ys) = subO off y :: shiftSub subO c (off + c) ys := rfl

theorem sum_shiftAdd {α : Type*} {c : ℕ} {val : α → ℕ} {addO : ℕ → α → α}
    (hva : ∀ d x, val (addO d x) = val x + d) :
    ∀ (off : ℕ) (xs : List α),
      ((shiftAdd addO c off xs).map val).sum =
        (xs.map val).sum + xs.length * off + c * tri xs.length
  | _, [] => by simp [shiftAdd, tri]
  | off, x :: xs => by
    simp only [shiftAdd, List.map_cons, List.sum_cons, List.length_cons, tri, hva,
      sum_shiftAdd hva (off + c) xs]; ring

theorem shiftSub_shiftAdd {α : Type*} {c : ℕ} {addO subO : ℕ → α → α}
    (hsa : ∀ d x, subO d (addO d x) = x) :
    ∀ (off : ℕ) (xs : List α), shiftSub subO c off (shiftAdd addO c off xs) = xs
  | _, [] => rfl
  | off, x :: xs => by simp only [shiftAdd, shiftSub, hsa, shiftSub_shiftAdd hsa (off + c) xs]

theorem shiftAdd_ge {α : Type*} {c : ℕ} {val : α → ℕ} {addO : ℕ → α → α}
    (hva : ∀ d x, val (addO d x) = val x + d) :
    ∀ (off : ℕ) (xs : List α), (∀ x ∈ xs, 1 ≤ val x) →
      ∀ y ∈ shiftAdd addO c off xs, off + 1 ≤ val y
  | _, [], _, _, hy => by simp [shiftAdd] at hy
  | off, x :: xs, hpos, y, hy => by
    rw [shiftAdd] at hy; rcases List.mem_cons.mp hy with rfl | hy'
    · rw [hva]; have := hpos x List.mem_cons_self; omega
    · have := shiftAdd_ge hva (off + c) xs
        (fun w hw ↦ hpos w (List.mem_cons_of_mem x hw)) y hy'; omega

theorem shiftAdd_forall {α : Type*} {addO : ℕ → α → α} {c : ℕ} {P : α → Prop}
    (hP : ∀ d a, c ∣ d → (P (addO d a) ↔ P a)) :
    ∀ {off : ℕ}, c ∣ off → ∀ {xs : List α}, (∀ x ∈ xs, P x) →
      ∀ y ∈ shiftAdd addO c off xs, P y
  | _, _, [], _, _, hy => by simp [shiftAdd] at hy
  | off, hd, x :: xs, hx, y, hy => by
    rw [shiftAdd] at hy; rcases List.mem_cons.mp hy with rfl | hy'
    · exact (hP off x hd).mpr (hx x List.mem_cons_self)
    · exact shiftAdd_forall hP (dvd_add hd ⟨1, by ring⟩)
        (fun z hz ↦ hx z (List.mem_cons_of_mem x hz)) y hy'

theorem shiftAdd_pw {α : Type*} {c : ℕ} {val : α → ℕ} {str : α → Prop}
    {addO : ℕ → α → α} (hva : ∀ d x, val (addO d x) = val x + d)
    (hsta : ∀ d x, c ∣ d → (str (addO d x) ↔ str x)) :
    ∀ {off : ℕ}, c ∣ off → ∀ {xs : List α}, xs.Pairwise (GenShift val str) →
      (shiftAdd addO c off xs).Pairwise (GenGap c val str)
  | _, _, [], _ => List.Pairwise.nil
  | _, _, [x], _ => List.pairwise_singleton _ _
  | off, hd, x :: y :: rest, hpw => by
    obtain ⟨hxy, hpw'⟩ := List.pairwise_cons.mp hpw
    have hrest := shiftAdd_pw hva hsta (dvd_add hd ⟨1, by ring⟩) hpw'
    have hstep : GenGap c val str (addO off x) (addO (off + c) y) :=
      ⟨by simp only [hva]; have := (hxy y List.mem_cons_self).1; omega, fun hs ↦ by
        have := (hxy y List.mem_cons_self).2 ((hsta off x hd).mp hs); simp only [hva]; omega⟩
    dsimp only [shiftAdd] at hrest ⊢
    exact List.pairwise_cons.mpr ⟨fun z hz ↦ by
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact hstep
      · exact genGap_trans hstep ((List.pairwise_cons.mp hrest).1 z hz'), hrest⟩

theorem shiftSub_pw {α : Type*} {c : ℕ} (hc : 1 ≤ c) {val : α → ℕ} {str P : α → Prop}
    {addO subO : ℕ → α → α} (hvs : ∀ d y, d ≤ val y → val (subO d y) = val y - d)
    (has : ∀ d y, d ≤ val y → addO d (subO d y) = y)
    (hsts : ∀ d y, c ∣ d → d + 1 ≤ val y → (str (subO d y) ↔ str y))
    (hPs : ∀ d y, c ∣ d → d + 1 ≤ val y → (P (subO d y) ↔ P y)) :
    ∀ {off : ℕ}, c ∣ off → ∀ {ys : List α}, ys.Pairwise (GenGap c val str) →
      (∀ y ∈ ys, off + 1 ≤ val y ∧ P y) →
      (shiftSub subO c off ys).Pairwise (GenShift val str) ∧
        (∀ x ∈ shiftSub subO c off ys, 1 ≤ val x ∧ P x) ∧
        shiftAdd addO c off (shiftSub subO c off ys) = ys
  | _, _, [], _, _ => ⟨List.Pairwise.nil, by simp [shiftSub], rfl⟩
  | off, hd, [a], _, hge =>
    ⟨List.pairwise_singleton _ _, fun x hx ↦ by
        simp only [shiftSub, List.mem_singleton] at hx; subst hx
        have ha := hge a List.mem_cons_self; rw [hvs _ _ (by omega)]
        exact ⟨by omega, (hPs off a hd ha.1).mpr ha.2⟩,
      by
        simp only [shiftSub, shiftAdd]
        have := (hge a List.mem_cons_self).1; rw [has _ _ (by omega)]⟩
  | off, hd, a :: b :: rest, hpw, hge => by
    obtain ⟨hab, hpw'⟩ := List.pairwise_cons.mp hpw
    have ha := hge a List.mem_cons_self
    have hge' : ∀ d ∈ b :: rest, (off + c) + 1 ≤ val d ∧ P d := fun d hd' ↦
      ⟨by have := (hab d hd').1; omega, (hge d (List.mem_cons_of_mem a hd')).2⟩
    obtain ⟨hpw'', hpos'', hinv⟩ :=
      shiftSub_pw hc hvs has hsts hPs (dvd_add hd ⟨1, by ring⟩) hpw' hge'
    have hb_ge := (hge' b List.mem_cons_self).1
    have hstep : GenShift val str (subO off a) (subO (off + c) b) :=
      ⟨by rw [hvs _ _ (by omega), hvs _ _ (by omega)]; have := (hab b List.mem_cons_self).1; omega,
       fun hs ↦ by
         have h1 := (hab b List.mem_cons_self).2 ((hsts off a hd ha.1).mp hs)
         rw [hvs _ _ (by omega), hvs _ _ (by omega)]; omega⟩
    refine ⟨?_, fun x hx ↦ ?_, ?_⟩
    · dsimp only [shiftSub] at hpw'' ⊢
      exact List.pairwise_cons.mpr ⟨fun z hz ↦ by
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact hstep
        · exact genShift_trans hstep ((List.pairwise_cons.mp hpw'').1 z hz'), hpw''⟩
    · rw [shiftSub] at hx; rcases List.mem_cons.mp hx with rfl | hx'
      · rw [hvs _ _ (by omega)]; exact ⟨by omega, (hPs off a hd ha.1).mpr ha.2⟩
      · exact hpos'' x hx'
    · dsimp only [shiftSub, shiftAdd] at hinv ⊢; rw [hinv, has _ _ (by omega)]

theorem length_le_of_tri_sum {α : Type*} {c n : ℕ} (hc : 1 ≤ c) (val : α → ℕ)
    {ls : List α} (hpos : ∀ a ∈ ls, 1 ≤ val a)
    (hsum : (ls.map val).sum + c * tri ls.length = n) : ls.length ≤ n := by
  cases ls with
  | nil => simp
  | cons x t =>
    have hx : 1 ≤ val x := hpos x List.mem_cons_self
    simp only [List.map_cons, List.sum_cons, List.length_cons] at hsum ⊢
    rcases Nat.lt_trichotomy (t.length + 1) 2 with hlt2 | heq2 | hgt2
    · omega
    · rw [heq2] at hsum ⊢; simp only [tri] at hsum; omega
    · have := pred_le_tri (by omega : 2 ≤ t.length + 1)
      have := Nat.mul_le_mul_right (tri (t.length + 1)) hc; omega


theorem card_regularPartitions_two_eq_countP (n k : ℕ) :
    (regularPartitions n k 2).card =
      (genDistinctLists 1 n).countP fun l ↦ l.all fun i ↦ decide (¬ k ∣ i) := by
  have hfilt : regularPartitions n k 2 = (distincts n).filter (IsRegularPartition k 2) := by
    ext p
    simp only [mem_regularPartitions_two_right_iff, Finset.mem_filter, isRegularPartition_iff,
      distincts, Finset.mem_univ, true_and, Multiset.nodup_iff_count_le_one]
    exact ⟨fun ⟨hnd, hk⟩ ↦ ⟨hnd, fun i hi ↦ ⟨hk i hi, Nat.lt_succ_of_le (hnd i)⟩⟩,
      fun ⟨hnd, hk⟩ ↦ ⟨hnd, fun i hi ↦ (hk i hi).1⟩⟩
  rw [hfilt]; refine card_distincts_filter_eq_countP _ _ fun p ↦ ?_
  rw [isRegularPartition_iff, List.all_eq_true]
  refine ⟨fun h i hi ↦ decide_eq_true (h i ((Multiset.mem_sort (· ≤ ·)).mp hi)).1, ?_⟩
  intro h i hi
  have his : i ∈ (distinctsEquivList n p).1 := (Multiset.mem_sort (· ≤ ·)).mpr hi
  have hcnt := (count_eq_one_iff_mem_distinctsEquivList p i).mpr his
  exact ⟨of_decide_eq_true (h i his), by omega⟩


end Papers.arxiv_2207_12366
