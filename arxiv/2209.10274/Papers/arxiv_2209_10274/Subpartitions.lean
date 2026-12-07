module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darlison Nyirenda, Molatelo Rapudi, "Some
   consequences of Glaisher's map and a generalization of Sylvester's theorem",
   arXiv:2209.10274 (v1), https://arxiv.org/abs/2209.10274. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_10274.GeneratingSeries
public import Mathlib.Analysis.Real.Sqrt

import PaperLib.NumberTheory.QSeries.Lebesgue

/-!
# Subpartition Identities, Explicit Bijections, and Sum Formulas

Generating-series and bijective proofs for Section 2 (`main.tex`, L73–148) of Nyirenda and Rapudi,
*Some consequences of Glaisher's map and a generalization of Sylvester's theorem*
(`arXiv:2209.10274v3`): equality `f(n, p, t) = r(n, p)`, the explicit bijection
`FSet n p t ≃ RSet n p` and its inverse via `phiEquiv`, the arithmetic sum and congruence
formulas (Equations (2.1)–(2.2)), and Corollary 2.1 (, Eq. )
for `fOdd n t` and `fEven n t`. All declarations hold under standard Lean axioms.

## Main declarations

* `powerSeriesMk_fCount_mul_pentagonal`, `powerSeriesMk_fCount_eq_powerSeriesMk_rCount`,
  `fCount_eq_rCount`: Proposition 2.1.
* `fSetEquivOfPhi`, `fSetEquiv`, `fSetEquivOfPhi_count_dvd`, `fSetEquivOfPhi_symm_count_dvd`,
  `fSetEquiv_count_dvd`, `fSetEquiv_symm_count_dvd`: explicit forward and inverse bijections
  `FSet n p t ≃ RSet n p`.
* `sum_fCount_Icc_eq_mul_rCount`, `sum_fCount_Icc_modEq_zero`, `dvd_sum_fCount_Icc`:
  Equations (2.1) and (2.2).
* `fCount_two_eq_dCount`, `powerSeriesMk_fEven_sub_fOdd_eq_mul_ramanujanPhi`,
  `fOdd_eq_sum_dCount`, `nat_floor_real_sqrt_div_eq`, `fOdd_eq_sum_dCount_realSqrt`,
  `fEven_eq_dCount_add_sum_dCount`, `mainTex_L146_sign_counterexample`:
  specialization $p = 2$, Corollary 2.1, and L146 sign counterexample.

## Source correspondence

* Section 2 (`main.tex`, L74–111): Proposition 2.1, explicit bijection
  `F(n, p, t) ↔ R(n, p)`, Equation (2.1), and Equation (2.2).
* Section 2 (`main.tex`, L112–148): $p = 2$ specialization and Corollary 2.1 (,
  Equation ).

## Formalization Notes

* `main.tex`, L146 (inside the proof of Corollary 2.1, `arXiv:2209.10274v3`): the displayed
  intermediate formula omits the negation sign when solving for `f_o`, writing `(-1)^j` instead
  of `(-1)^(j+1)`. See `mainTex_L146_sign_counterexample` (`n = 2, t = 1`, where `fOdd 2 1 = 1`
  whereas the printed sum evaluates to `-1`); Corollary 2.1 itself (L116) correctly states
  `(-1)^(j+1)` and is formalized in `fOdd_eq_sum_dCount` and `fOdd_eq_sum_dCount_realSqrt`.
-/

public section

namespace Papers.arxiv_2209_10274

open scoped Finset PowerSeries PowerSeries.WithPiTopology
open PowerSeries (X)

/-! ### Proposition 2.1: Generating-Series Equality `f(n, p, t) = r(n, p)` -/

private theorem expand_eq_of_eq_sub {R : Type*} [CommRing R] {a b : ℕ} (hab : a = b)
    (ha : a ≠ 0) (hb : b ≠ 0) (f : R⟦X⟧) :
    PowerSeries.expand a ha f = PowerSeries.expand b hb f := by subst hab; rfl

private theorem hasProd_ite_dvd_one_sub_X_pow_sub (R : Type*) [CommRing R] [TopologicalSpace R]
    {p : ℕ} (hp : 1 ≤ p) (s : ℕ) (hs : s ≠ 0) :
    HasProd (fun i : ℕ ↦ if p ∣ i + 1 then 1 - (X : R⟦X⟧) ^ (s * (i + 1)) else 1)
      (PowerSeries.expand (s * p) (mul_ne_zero hs (by omega))
        (PowerSeries.pentagonalSeries R)) := by
  let g : ℕ → R⟦X⟧ := fun i ↦ if p ∣ i + 1 then 1 - (X : R⟦X⟧) ^ (s * (i + 1)) else 1
  let e : ℕ → ℕ := fun m ↦ p * m + (p - 1)
  have hinj : Function.Injective e := fun _ _ h ↦
    Nat.eq_of_mul_eq_mul_left hp (by dsimp [e] at h; omega)
  have hpe : ∀ m : ℕ, e m + 1 = p * (m + 1) := fun m ↦ by
    dsimp [e]; rcases p with _ | p'
    · omega
    · change (p' + 1) * m + p' + 1 = (p' + 1) * (m + 1); ring
  have hcomp : g ∘ e = fun m : ℕ ↦ 1 - (X : R⟦X⟧) ^ (s * p * (m + 1)) := by
    ext1 m; simp only [Function.comp_apply, g, hpe, dvd_mul_right, ↓reduceIte, mul_assoc]
  have hbase : HasProd (fun m : ℕ ↦ 1 - (X : R⟦X⟧) ^ (s * p * (m + 1)))
      (PowerSeries.expand (s * p) (mul_ne_zero hs (by omega))
        (PowerSeries.pentagonalSeries R)) := by
    refine (PowerSeries.hasProd_expand_comp (PowerSeries.WithPiTopology.hasProd_one_sub_X_pow R)
      (s * p) (mul_ne_zero hs (by omega))).congr_fun fun m ↦ ?_
    rw [map_sub, map_one, map_pow, PowerSeries.expand_X, ← pow_mul]
  rw [← hcomp] at hbase
  refine (hinj.hasProd_iff fun i hi ↦ ?_).mp hbase
  split_ifs with hd
  · obtain ⟨m, hm⟩ := hd; rcases m with _ | m'
    · omega
    · exfalso; refine hi ⟨m', ?_⟩; dsimp [e]
      rcases p with _ | p' <;> [omega; (change (p' + 1) * m' + p' = i; linarith)]
  · rfl

private theorem hasProd_one_sub_X_pow_mul_sub (R : Type*) [CommRing R] [TopologicalSpace R]
    {s : ℕ} (hs : s ≠ 0) :
    HasProd (fun i : ℕ ↦ 1 - (X : R⟦X⟧) ^ (s * (i + 1)))
      (PowerSeries.expand s hs (PowerSeries.pentagonalSeries R)) := by
  simpa using hasProd_ite_dvd_one_sub_X_pow_sub R (p := 1) le_rfl s hs

/-- Euler-product clearing identity matching the telescoping cancellation of Proposition 2.1:
`(∑ f(n, p, t) X^n) * (X; X)_∞ * (X^{pt}; X^{pt})_∞ = (X^p; X^p)_∞ * (X^{pt}; X^{pt})_∞`
over any commutative ring `R`. -/
theorem powerSeriesMk_fCount_mul_pentagonal (R : Type*) [CommRing R] {p t : ℕ}
    (hp : 2 ≤ p) (ht : 1 ≤ t) :
    (PowerSeries.mk fun n ↦ (fCount n p t : R)) * PowerSeries.pentagonalSeries R *
        PowerSeries.expand (p * t) (mul_ne_zero (by omega) (by omega))
          (PowerSeries.pentagonalSeries R) =
      PowerSeries.expand p (by omega) (PowerSeries.pentagonalSeries R) *
        PowerSeries.expand (p * t) (mul_ne_zero (by omega) (by omega))
          (PowerSeries.pentagonalSeries R) := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  have hf := hasProd_powerSeriesMk_fCount R hp ht
  have h1 := PowerSeries.WithPiTopology.hasProd_one_sub_X_pow R
  have ht_ne : t ≠ 0 := by omega
  have hp_ne : p ≠ 0 := by omega
  have hpt_ne : p * t ≠ 0 := mul_ne_zero hp_ne ht_ne
  have ht_prod : HasProd (fun i : ℕ ↦ if p ∣ i + 1 then 1 - (X : R⟦X⟧) ^ (t * (i + 1)) else 1)
      (PowerSeries.expand (p * t) hpt_ne (PowerSeries.pentagonalSeries R)) := by
    rw [expand_eq_of_eq_sub (mul_comm p t)]
    exact hasProd_ite_dvd_one_sub_X_pow_sub R (by omega) t ht_ne
  have hpt_prod := hasProd_one_sub_X_pow_mul_sub R hpt_ne
  have hp_ite_prod : HasProd (fun i : ℕ ↦ if p ∣ i + 1 then 1 - (X : R⟦X⟧) ^ (i + 1) else 1)
      (PowerSeries.expand p hp_ne (PowerSeries.pentagonalSeries R)) := by
    simpa using hasProd_ite_dvd_one_sub_X_pow_sub R (p := p) (by omega) 1 one_ne_zero
  refine (((hf.mul h1).mul ht_prod).congr_fun fun i ↦ ?_).unique (hp_ite_prod.mul hpt_prod)
  by_cases hd : p ∣ i + 1
  · simp only [hd, ↓reduceIte]
    have hgeom : (∑ k ∈ Finset.range p, (X : R⟦X⟧) ^ ((i + 1) * k * t)) *
        (1 - (X : R⟦X⟧) ^ (t * (i + 1))) = 1 - (X : R⟦X⟧) ^ (p * t * (i + 1)) := by
      have hsum : (∑ k ∈ Finset.range p, (X : R⟦X⟧) ^ ((i + 1) * k * t)) =
          ∑ k ∈ Finset.range p, ((X : R⟦X⟧) ^ (t * (i + 1))) ^ k :=
        Finset.sum_congr rfl fun k _ ↦ by rw [← pow_mul]; congr 1; ring
      rw [hsum, geom_sum_mul_neg, ← pow_mul]; congr 2; ring
    rw [← hgeom]; ring
  · simp only [hd, ↓reduceIte, mul_one, one_mul]
    simp_rw [pow_mul, geom_sum_mul_neg, ← pow_mul, mul_comm (i + 1) (p * t)]

/-- For `t = 1`, `FSet n p 1` coincides with `RSet n p`. -/
theorem FSet_one_eq_RSet (n : ℕ) {p : ℕ} (hp : 2 ≤ p) : FSet n p 1 = RSet n p := by
  ext lam; simp only [mem_FSet, mem_RSet, mul_one]
  refine ⟨fun h m hm ↦ ?_, fun h m hm ↦ ?_⟩
  · by_cases hd : p ∣ m
    · obtain ⟨j, _, hj, hc⟩ := (h m hm).1 hd; omega
    · exact (h m hm).2 hd
  · refine ⟨fun _ ↦ ⟨lam.parts.count m, Multiset.count_pos.mpr hm, ?_, rfl⟩,
      fun _ ↦ h m hm⟩
    have := h m hm; omega

/-- At `t = 1`, `fCount n p 1 = rCount n p`. -/
theorem fCount_one_eq_rCount (n : ℕ) {p : ℕ} (hp : 2 ≤ p) : fCount n p 1 = rCount n p := by
  rw [fCount_def, rCount_def, FSet_one_eq_RSet n hp]

/-- Generating-series equality `∑ f(n, p, t) X^n = ∑ r(n, p) X^n` in `R⟦X⟧`. -/
theorem powerSeriesMk_fCount_eq_powerSeriesMk_rCount (R : Type*) [CommRing R] {p t : ℕ}
    (hp : 2 ≤ p) (ht : 1 ≤ t) :
    (PowerSeries.mk fun n ↦ (fCount n p t : R)) = PowerSeries.mk fun n ↦ (rCount n p : R) := by
  have hf := (PowerSeries.isUnit_expand_pentagonalSeries (R := R) (m := p * t)
    (mul_ne_zero (by omega) (by omega))).mul_right_cancel
    (powerSeriesMk_fCount_mul_pentagonal R hp ht)
  have hr := (PowerSeries.isUnit_expand_pentagonalSeries (R := R) (m := p * 1)
    (mul_ne_zero (by omega) one_ne_zero)).mul_right_cancel
    (powerSeriesMk_fCount_mul_pentagonal R hp (t := 1) le_rfl)
  have hfr : (PowerSeries.mk fun n ↦ (fCount n p 1 : R)) =
      PowerSeries.mk fun n ↦ (rCount n p : R) := by ext n; simp [fCount_one_eq_rCount n hp]
  rw [hfr] at hr
  exact (PowerSeries.isUnit_pentagonalSeries (R := R)).mul_right_cancel (hf.trans hr.symm)

/-- **Proposition 2.1**: for `p ≥ 2`, `t ≥ 1`, and all `n ≥ 0`,
`f(n, p, t) = r(n, p)`. -/
theorem fCount_eq_rCount (n : ℕ) {p t : ℕ} (hp : 2 ≤ p) (ht : 1 ≤ t) :
    fCount n p t = rCount n p := by
  have h := PowerSeries.ext_iff.mp (powerSeriesMk_fCount_eq_powerSeriesMk_rCount ℤ hp ht) n
  exact Int.ofNat.inj (by simpa using h)

/-! ### Explicit Bijection `FSet n p t ≃ RSet n p` -/

private def mulScaleParts (t : ℕ) (s : Multiset ℕ) : Multiset ℕ :=
  ∑ a ∈ s.toFinset, Multiset.replicate (s.count a / t) (t * a)

private def divScaleParts (t : ℕ) (s : Multiset ℕ) : Multiset ℕ :=
  s.bind fun a ↦ Multiset.replicate t (a / t)

private theorem count_mulScaleParts {t : ℕ} (ht : 1 ≤ t) (s : Multiset ℕ) (b : ℕ) :
    (mulScaleParts t s).count b = if t ∣ b then s.count (b / t) / t else 0 := by
  rw [mulScaleParts, Multiset.count_sum']
  simp_rw [Multiset.count_replicate]
  by_cases htb : t ∣ b
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd htb h]
    have hsum : (∑ a ∈ s.toFinset, if t * a = b then s.count a / t else 0) =
        ∑ a ∈ s.toFinset, if a = b / t then s.count (b / t) / t else 0 := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      obtain ⟨q, rfl⟩ := htb; rw [Nat.mul_div_right q ht]
      by_cases haq : a = q
      · subst haq; simp
      · have hne : t * a ≠ t * q := fun h ↦ haq (Nat.eq_of_mul_eq_mul_left ht h)
        simp [haq, hne]
    rw [hsum, Finset.sum_ite_eq']
    split_ifs with hmem
    · rfl
    · simp [Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hmem)]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h htb]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [ite_eq_right_iff]; intro h; exact absurd ⟨a, h.symm⟩ htb

private theorem mem_mulScaleParts_of {t : ℕ} (ht : 1 ≤ t) {s : Multiset ℕ} {b : ℕ}
    (hb : b ∈ mulScaleParts t s) : ∃ a ∈ s, b = t * a ∧ t ≤ s.count a := by
  have hpos : 0 < (mulScaleParts t s).count b := Multiset.count_pos.mpr hb
  rw [count_mulScaleParts ht] at hpos
  split_ifs at hpos with htb
  · obtain ⟨a, rfl⟩ := htb
    rw [Nat.mul_div_right a ht] at hpos
    have hle : t ≤ s.count a := (Nat.div_pos_iff.mp hpos).2
    exact ⟨a, Multiset.count_pos.mp (by omega), rfl, hle⟩
  · omega

private theorem sum_mulScaleParts {t : ℕ} {s : Multiset ℕ} (hdiv : ∀ a ∈ s, t ∣ s.count a) :
    (mulScaleParts t s).sum = s.sum := by
  rw [mulScaleParts, Multiset.sum_sum]
  have h1 : (∑ a ∈ s.toFinset, (Multiset.replicate (s.count a / t) (t * a)).sum) =
      ∑ a ∈ s.toFinset, s.count a * a := Finset.sum_congr rfl fun a ha ↦ by
    rw [Multiset.sum_replicate, smul_eq_mul, ← mul_assoc,
      Nat.div_mul_cancel (hdiv a (Multiset.mem_toFinset.mp ha))]
  let sumHom : Multiset ℕ →+ ℕ :=
    { toFun := Multiset.sum, map_zero' := Multiset.sum_zero, map_add' := Multiset.sum_add }
  have h2 := congrArg sumHom (Multiset.toFinset_sum_count_nsmul_eq s)
  simp only [map_sum, sumHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    Multiset.sum_nsmul, smul_eq_mul] at h2
  rw [h1]; exact h2

private theorem count_divScaleParts {t : ℕ} (ht : 1 ≤ t) {s : Multiset ℕ}
    (hdiv : ∀ a ∈ s, t ∣ a) (m : ℕ) : (divScaleParts t s).count m = s.count (t * m) * t := by
  induction s using Multiset.induction_on with
  | empty => simp [divScaleParts]
  | @cons a s ih =>
    have ha : t ∣ a := hdiv a (Multiset.mem_cons_self a s)
    have hs : ∀ x ∈ s, t ∣ x := fun x hx ↦ hdiv x (Multiset.mem_cons_of_mem hx)
    rw [divScaleParts, Multiset.cons_bind, Multiset.count_add, ← divScaleParts, ih hs,
      Multiset.count_replicate, Multiset.count_cons, Nat.add_mul,
      add_comm _ (s.count (t * m) * t)]
    congr 1
    by_cases hm : a / t = m
    · have htm : t * m = a := by rw [← hm, Nat.mul_div_cancel' ha]
      simp [hm, htm]
    · have htm : t * m ≠ a := fun h ↦ hm (by rw [← h, Nat.mul_div_right m ht])
      simp [hm, htm]

private theorem sum_divScaleParts {t : ℕ} {s : Multiset ℕ} (hdiv : ∀ a ∈ s, t ∣ a) :
    (divScaleParts t s).sum = s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp [divScaleParts]
  | @cons a s ih =>
    have ha : t ∣ a := hdiv a (Multiset.mem_cons_self a s)
    have hs : ∀ x ∈ s, t ∣ x := fun x hx ↦ hdiv x (Multiset.mem_cons_of_mem hx)
    rw [divScaleParts, Multiset.cons_bind, Multiset.sum_add, ← divScaleParts, ih hs,
      Multiset.sum_replicate, smul_eq_mul, Nat.mul_div_cancel' ha, Multiset.sum_cons]

private theorem mem_divScaleParts_of {t : ℕ} {s : Multiset ℕ} {m : ℕ}
    (hm : m ∈ divScaleParts t s) : ∃ a ∈ s, m = a / t := by
  obtain ⟨a, ha, hrep⟩ := Multiset.mem_bind.mp hm
  exact ⟨a, ha, Multiset.eq_of_mem_replicate hrep⟩

private theorem filter_add_filter_not_sum {n : ℕ} (lam : n.Partition)
    (Q : ℕ → Prop) [DecidablePred Q] :
    (lam.parts.filter Q).sum + (lam.parts.filter fun m ↦ ¬ Q m).sum = n := by
  rw [← Multiset.sum_add, Multiset.filter_add_not, lam.parts_sum]

private def fSubpartNotDvd {n p t : ℕ} (x : FSet n p t) :
    BSet (x.1.parts.filter fun m : ℕ ↦ ¬ p ∣ m).sum p (p * t) :=
  ⟨⟨x.1.parts.filter fun m : ℕ ↦ ¬ p ∣ m,
      fun {_} hm ↦ x.1.parts_pos (Multiset.mem_filter.mp hm).1, rfl⟩,
    mem_BSet.mpr ⟨fun _ hm ↦ (Multiset.mem_filter.mp hm).2, fun m hm ↦ by
      dsimp only at hm ⊢
      have hm_mem := Multiset.mem_filter.mp hm
      rw [Multiset.count_filter, ite_eq_left_iff.mpr fun h ↦ absurd hm_mem.2 h]
      exact ((mem_FSet.mp x.2) m hm_mem.1).2 hm_mem.2⟩⟩

private def rSubpartNotDvd {n p t : ℕ} (y : RSet n p) :
    CSet (y.1.parts.filter fun m : ℕ ↦ ¬ p * t ∣ m).sum (p * t) p :=
  ⟨⟨y.1.parts.filter fun m : ℕ ↦ ¬ p * t ∣ m,
      fun {_} hm ↦ y.1.parts_pos (Multiset.mem_filter.mp hm).1, rfl⟩,
    mem_CSet.mpr ⟨fun _ hm ↦ (Multiset.mem_filter.mp hm).2, fun m hm ↦ by
      dsimp only at hm ⊢
      have hm_mem := Multiset.mem_filter.mp hm
      rw [Multiset.count_filter, ite_eq_left_iff.mpr fun h ↦ absurd hm_mem.2 h]
      exact mem_RSet.mp y.2 m hm_mem.1⟩⟩

private noncomputable def fSetToRSetFun (n : ℕ) {p t : ℕ} (ht : 1 ≤ t)
    (φ : ∀ m : ℕ, BSet m p (p * t) ≃ CSet m (p * t) p) (x : FSet n p t) : RSet n p :=
  let lam_p := x.1.parts.filter (p ∣ ·)
  let lam_r := fSubpartNotDvd x
  let mu_1 := mulScaleParts t lam_p
  let mu_2 := ((φ (x.1.parts.filter fun m : ℕ ↦ ¬ p ∣ m).sum lam_r).1).parts
  have hdiv_cnt : ∀ a ∈ lam_p, t ∣ lam_p.count a := fun a ha ↦ by
    have ha' := Multiset.mem_filter.mp ha
    obtain ⟨j, _, _, hc⟩ := ((mem_FSet.mp x.2) a ha'.1).1 ha'.2
    rw [Multiset.count_filter_of_pos ha'.2, hc]; exact dvd_mul_left t j
  have hsum : (mu_1 + mu_2).sum = n := by
    rw [Multiset.sum_add, sum_mulScaleParts hdiv_cnt, ((φ _ lam_r).1).parts_sum]
    exact filter_add_filter_not_sum x.1 (p ∣ ·)
  have hmem : ∀ m ∈ mu_1 + mu_2, (mu_1 + mu_2).count m < p := fun m hm ↦ by
    have hmu1_dvd : ∀ b ∈ mu_1, p * t ∣ b := fun b hb ↦ by
      obtain ⟨a, ha, rfl, _⟩ := mem_mulScaleParts_of ht hb
      rw [mul_comm t a]; exact mul_dvd_mul_right (Multiset.mem_filter.mp ha).2 t
    have hmu2_ndvd : ∀ b ∈ mu_2, ¬ p * t ∣ b := fun b hb ↦ (mem_CSet.mp (φ _ lam_r).2).1 b hb
    rw [Multiset.count_add]
    rcases Multiset.mem_add.mp hm with h1 | h2
    · rw [Multiset.count_eq_zero.mpr (fun h ↦ hmu2_ndvd m h (hmu1_dvd m h1)), add_zero]
      obtain ⟨a, ha, rfl, _⟩ := mem_mulScaleParts_of ht h1
      have ha' := Multiset.mem_filter.mp ha
      obtain ⟨j, _, hj, hc⟩ := ((mem_FSet.mp x.2) a ha'.1).1 ha'.2
      rw [count_mulScaleParts ht, ite_eq_left_iff.mpr fun h ↦ absurd (dvd_mul_right t a) h,
        Nat.mul_div_right a ht, Multiset.count_filter_of_pos ha'.2, hc, Nat.mul_div_left j ht]
      omega
    · rw [Multiset.count_eq_zero.mpr (fun h ↦ hmu2_ndvd m h2 (hmu1_dvd m h)), zero_add]
      exact (mem_CSet.mp (φ _ lam_r).2).2 m h2
  ⟨⟨mu_1 + mu_2, fun hm ↦ (Multiset.mem_add.mp hm).elim
    (fun h1 ↦ let ⟨_, ha, heq, _⟩ := mem_mulScaleParts_of ht h1
      heq ▸ Nat.mul_pos ht (x.1.parts_pos (Multiset.mem_filter.mp ha).1))
    (fun h2 ↦ ((φ _ lam_r).1).parts_pos h2), hsum⟩, mem_RSet.mpr hmem⟩

private noncomputable def rSetToFSetFun (n : ℕ) {p t : ℕ} (hp : 2 ≤ p) (ht : 1 ≤ t)
    (φ : ∀ m : ℕ, BSet m p (p * t) ≃ CSet m (p * t) p) (y : RSet n p) : FSet n p t :=
  let mu_1 := y.1.parts.filter (p * t ∣ ·)
  let mu_2 := rSubpartNotDvd (t := t) y
  let lam_p := divScaleParts t mu_1
  let lam_r := (((φ (y.1.parts.filter fun m : ℕ ↦ ¬ p * t ∣ m).sum).symm mu_2).1).parts
  have hdiv_mu1 : ∀ α ∈ mu_1, t ∣ α := fun α hα ↦
    dvd_trans (dvd_mul_left t p) (Multiset.mem_filter.mp hα).2
  have hsum : (lam_p + lam_r).sum = n := by
    rw [Multiset.sum_add, sum_divScaleParts hdiv_mu1, (((φ _).symm mu_2).1).parts_sum]
    exact filter_add_filter_not_sum y.1 (p * t ∣ ·)
  have hmem : ∀ m ∈ lam_p + lam_r,
      (p ∣ m → ∃ j, 1 ≤ j ∧ j ≤ p - 1 ∧ (lam_p + lam_r).count m = j * t) ∧
      (¬ p ∣ m → (lam_p + lam_r).count m < p * t) := fun m hm ↦ by
    have hlam_p_dvd : ∀ a ∈ lam_p, p ∣ a := fun a ha ↦ by
      obtain ⟨α, hα, rfl⟩ := mem_divScaleParts_of ha
      obtain ⟨k, hk⟩ := (Multiset.mem_filter.mp hα).2
      rw [hk, mul_right_comm p t k, Nat.mul_div_cancel _ ht]; exact dvd_mul_right p k
    have hlam_r_ndvd : ∀ a ∈ lam_r, ¬ p ∣ a := fun a ha ↦
      (mem_BSet.mp ((φ _).symm mu_2).2).1 a ha
    refine ⟨fun hpm ↦ ?_, fun hpnm ↦ ?_⟩
    · have hnotr : m ∉ lam_r := fun h ↦ hlam_r_ndvd m h hpm
      have hmp : m ∈ lam_p := (Multiset.mem_add.mp hm).elim id fun h ↦ absurd h hnotr
      rw [Multiset.count_add, Multiset.count_eq_zero.mpr hnotr, add_zero,
        count_divScaleParts ht hdiv_mu1,
        Multiset.count_filter_of_pos (mul_comm t m ▸ mul_dvd_mul_right hpm t)]
      have htm_mem : t * m ∈ y.1.parts := by
        obtain ⟨α, hα, rfl⟩ := mem_divScaleParts_of hmp
        rw [Nat.mul_div_cancel' (hdiv_mu1 α hα)]; exact (Multiset.mem_filter.mp hα).1
      exact ⟨y.1.parts.count (t * m), Multiset.count_pos.mpr htm_mem,
        Nat.le_sub_one_of_lt (mem_RSet.mp y.2 (t * m) htm_mem), rfl⟩
    · rw [Multiset.count_add, Multiset.count_eq_zero.mpr (fun h ↦ hpnm (hlam_p_dvd m h)),
        zero_add]
      by_cases hmr : m ∈ lam_r
      · exact (mem_BSet.mp ((φ _).symm mu_2).2).2 m hmr
      · rw [Multiset.count_eq_zero.mpr hmr]; exact Nat.mul_pos (by omega) ht
  ⟨⟨lam_p + lam_r, fun hm ↦ (Multiset.mem_add.mp hm).elim
    (fun h1 ↦ let ⟨α, hα, heq⟩ := mem_divScaleParts_of h1
      heq ▸ Nat.div_pos (Nat.le_of_dvd (y.1.parts_pos (Multiset.mem_filter.mp hα).1)
        (hdiv_mu1 α hα)) ht)
    (fun h2 ↦ (((φ _).symm mu_2).1).parts_pos h2), hsum⟩, mem_FSet.mpr hmem⟩

private theorem fSetToRSetFun_filter_dvd {n p t : ℕ} (ht : 1 ≤ t)
    (φ : ∀ m : ℕ, BSet m p (p * t) ≃ CSet m (p * t) p) (x : FSet n p t) :
    (fSetToRSetFun n ht φ x).1.parts.filter (p * t ∣ ·) =
      mulScaleParts t (x.1.parts.filter (p ∣ ·)) := by
  dsimp only [fSetToRSetFun]
  rw [Multiset.filter_add, Multiset.filter_eq_self.mpr fun b hb ↦ by
    obtain ⟨a, ha, rfl, _⟩ := mem_mulScaleParts_of ht hb
    rw [mul_comm t a]; exact mul_dvd_mul_right (Multiset.mem_filter.mp ha).2 t,
    Multiset.filter_eq_nil.mpr fun b hb ↦ (mem_CSet.mp (φ _ _).2).1 b hb, add_zero]

private theorem fSetToRSetFun_filter_not_dvd {n p t : ℕ} (ht : 1 ≤ t)
    (φ : ∀ m : ℕ, BSet m p (p * t) ≃ CSet m (p * t) p) (x : FSet n p t) :
    (fSetToRSetFun n ht φ x).1.parts.filter (fun m : ℕ ↦ ¬ p * t ∣ m) =
      ((φ _ (fSubpartNotDvd x)).1).parts := by
  dsimp only [fSetToRSetFun]
  rw [Multiset.filter_add, Multiset.filter_eq_nil.mpr fun b hb hdiv ↦ by
    obtain ⟨a, ha, rfl, _⟩ := mem_mulScaleParts_of ht hb
    exact hdiv (by rw [mul_comm t a]; exact mul_dvd_mul_right (Multiset.mem_filter.mp ha).2 t),
    zero_add, Multiset.filter_eq_self.mpr fun b hb ↦ (mem_CSet.mp (φ _ _).2).1 b hb]

private theorem rSetToFSetFun_filter_dvd {n p t : ℕ} (hp : 2 ≤ p) (ht : 1 ≤ t)
    (φ : ∀ m : ℕ, BSet m p (p * t) ≃ CSet m (p * t) p) (y : RSet n p) :
    (rSetToFSetFun n hp ht φ y).1.parts.filter (p ∣ ·) =
      divScaleParts t (y.1.parts.filter (p * t ∣ ·)) := by
  dsimp only [rSetToFSetFun]
  rw [Multiset.filter_add, Multiset.filter_eq_self.mpr fun a ha ↦ by
    obtain ⟨α, hα, rfl⟩ := mem_divScaleParts_of ha
    obtain ⟨k, hk⟩ := (Multiset.mem_filter.mp hα).2
    rw [hk, mul_right_comm p t k, Nat.mul_div_cancel _ ht]; exact dvd_mul_right p k,
    Multiset.filter_eq_nil.mpr fun a ha ↦ (mem_BSet.mp ((φ _).symm _).2).1 a ha, add_zero]

private theorem rSetToFSetFun_filter_not_dvd {n p t : ℕ} (hp : 2 ≤ p) (ht : 1 ≤ t)
    (φ : ∀ m : ℕ, BSet m p (p * t) ≃ CSet m (p * t) p) (y : RSet n p) :
    (rSetToFSetFun n hp ht φ y).1.parts.filter (fun m : ℕ ↦ ¬ p ∣ m) =
      (((φ _).symm (rSubpartNotDvd y)).1).parts := by
  dsimp only [rSetToFSetFun]
  rw [Multiset.filter_add, Multiset.filter_eq_nil.mpr fun a ha hdiv ↦ by
    obtain ⟨α, hα, rfl⟩ := mem_divScaleParts_of ha
    obtain ⟨k, hk⟩ := (Multiset.mem_filter.mp hα).2
    exact hdiv (by
      rw [hk, mul_right_comm p t k, Nat.mul_div_cancel _ ht]; exact dvd_mul_right p k),
    zero_add, Multiset.filter_eq_self.mpr fun a ha ↦ (mem_BSet.mp ((φ _).symm _).2).1 a ha]

private theorem subtype_parts_congr {P Q : ℕ → Type*}
    (hp : ∀ {n}, P n → n.Partition) (hq : ∀ {n}, Q n → n.Partition)
    (hinj : ∀ {n} {a b : P n}, (hp a).parts = (hp b).parts → a = b)
    (f : ∀ n, P n → Q n) {a b : ℕ} (hab : a = b) {z : P a} {w : P b}
    (hzw : (hp z).parts = (hp w).parts) : (hq (f a z)).parts = (hq (f b w)).parts := by
  subst hab; exact congrArg (fun x ↦ (hq (f a x)).parts) (hinj hzw)

private theorem fSetToRSet_left_inv (n : ℕ) {p t : ℕ} (hp : 2 ≤ p) (ht : 1 ≤ t)
    (φ : ∀ m : ℕ, BSet m p (p * t) ≃ CSet m (p * t) p) (x : FSet n p t) :
    rSetToFSetFun n hp ht φ (fSetToRSetFun n ht φ x) = x := by
  apply Subtype.ext; ext1; set y := fSetToRSetFun n ht φ x
  have h1 : (rSetToFSetFun n hp ht φ y).1.parts.filter (p ∣ ·) = x.1.parts.filter (p ∣ ·) := by
    rw [rSetToFSetFun_filter_dvd, fSetToRSetFun_filter_dvd]; ext m
    have hdiv_mu1 : ∀ b ∈ mulScaleParts t (x.1.parts.filter (p ∣ ·)), t ∣ b := fun b hb ↦ by
      obtain ⟨a, _, rfl, _⟩ := mem_mulScaleParts_of ht hb; exact dvd_mul_right t a
    rw [count_divScaleParts ht hdiv_mu1, count_mulScaleParts ht,
      ite_eq_left_iff.mpr fun h ↦ absurd (dvd_mul_right t m) h, Nat.mul_div_right m ht]
    by_cases hm : p ∣ m
    · rw [Multiset.count_filter_of_pos hm]
      by_cases hmem : m ∈ x.1.parts
      · obtain ⟨j, _, _, hc⟩ := ((mem_FSet.mp x.2) m hmem).1 hm
        rw [hc, Nat.mul_div_left j ht, mul_comm]
      · simp [Multiset.count_eq_zero.mpr hmem]
    · rw [Multiset.count_filter_of_neg hm, Nat.zero_div, zero_mul]
  have h2 : (rSetToFSetFun n hp ht φ y).1.parts.filter (fun m : ℕ ↦ ¬ p ∣ m) =
      x.1.parts.filter (fun m : ℕ ↦ ¬ p ∣ m) := by
    rw [rSetToFSetFun_filter_not_dvd]
    have hflt := fSetToRSetFun_filter_not_dvd ht φ x
    have hsum_eq : (y.1.parts.filter fun m : ℕ ↦ ¬ p * t ∣ m).sum =
        (x.1.parts.filter fun m : ℕ ↦ ¬ p ∣ m).sum :=
      (congrArg Multiset.sum hflt).trans ((φ _ (fSubpartNotDvd x)).1).parts_sum
    rw [subtype_parts_congr (fun z ↦ z.1) (fun z ↦ z.1)
      (fun h ↦ Subtype.ext (Nat.Partition.ext h)) (fun m z ↦ (φ m).symm z) hsum_eq hflt,
      Equiv.symm_apply_apply]; rfl
  rw [← Multiset.filter_add_not (p ∣ ·) (rSetToFSetFun n hp ht φ y).1.parts, h1, h2,
    Multiset.filter_add_not]

private theorem fSetToRSet_right_inv (n : ℕ) {p t : ℕ} (hp : 2 ≤ p) (ht : 1 ≤ t)
    (φ : ∀ m : ℕ, BSet m p (p * t) ≃ CSet m (p * t) p) (y : RSet n p) :
    fSetToRSetFun n ht φ (rSetToFSetFun n hp ht φ y) = y := by
  apply Subtype.ext; ext1; set x := rSetToFSetFun n hp ht φ y
  have h1 : (fSetToRSetFun n ht φ x).1.parts.filter (p * t ∣ ·) =
      y.1.parts.filter (p * t ∣ ·) := by
    rw [fSetToRSetFun_filter_dvd, rSetToFSetFun_filter_dvd]; ext b
    have hdiv_mu1 : ∀ α ∈ y.1.parts.filter (p * t ∣ ·), t ∣ α := fun α hα ↦
      dvd_trans (dvd_mul_left t p) (Multiset.mem_filter.mp hα).2
    rw [count_mulScaleParts ht]
    by_cases hptb : p * t ∣ b
    · have htb : t ∣ b := dvd_trans (dvd_mul_left t p) hptb
      rw [ite_eq_left_iff.mpr fun h ↦ absurd htb h, count_divScaleParts ht hdiv_mu1,
        Nat.mul_div_cancel' htb, Nat.mul_div_left _ ht, Multiset.count_filter_of_pos hptb]
    · rw [Multiset.count_filter_of_neg hptb]
      split_ifs with htb
      · rw [count_divScaleParts ht hdiv_mu1, Nat.mul_div_cancel' htb, Nat.mul_div_left _ ht,
          Multiset.count_filter_of_neg hptb]
      · rfl
  have h2 : (fSetToRSetFun n ht φ x).1.parts.filter (fun m : ℕ ↦ ¬ p * t ∣ m) =
      y.1.parts.filter (fun m : ℕ ↦ ¬ p * t ∣ m) := by
    rw [fSetToRSetFun_filter_not_dvd]
    have hflt := rSetToFSetFun_filter_not_dvd hp ht φ y
    have hsum_eq : (x.1.parts.filter fun m : ℕ ↦ ¬ p ∣ m).sum =
        (y.1.parts.filter fun m : ℕ ↦ ¬ p * t ∣ m).sum :=
      (congrArg Multiset.sum hflt).trans (((φ _).symm (rSubpartNotDvd y)).1).parts_sum
    rw [subtype_parts_congr (fun z ↦ z.1) (fun z ↦ z.1)
      (fun h ↦ Subtype.ext (Nat.Partition.ext h)) (fun m z ↦ φ m z) hsum_eq hflt,
      Equiv.apply_symm_apply]; rfl
  rw [← Multiset.filter_add_not (p * t ∣ ·) (fSetToRSetFun n ht φ x).1.parts, h1, h2,
    Multiset.filter_add_not]

/-- Explicit bijection `FSet n p t ≃ RSet n p` induced by any family of bijections
`φ m : BSet m p (p * t) ≃ CSet m (p * t) p` (`main.tex`, L90–101). -/
noncomputable def fSetEquivOfPhi (n : ℕ) {p t : ℕ} (hp : 2 ≤ p) (ht : 1 ≤ t)
    (φ : ∀ m : ℕ, BSet m p (p * t) ≃ CSet m (p * t) p) : FSet n p t ≃ RSet n p where
  toFun := fSetToRSetFun n ht φ
  invFun := rSetToFSetFun n hp ht φ
  left_inv := fSetToRSet_left_inv n hp ht φ
  right_inv := fSetToRSet_right_inv n hp ht φ

/-- Explicit bijection `FSet n p t ≃ RSet n p` instantiated with `phiEquiv`. -/
noncomputable def fSetEquiv (n : ℕ) {p t : ℕ} (hp : 2 ≤ p) (ht : 1 ≤ t) :
    FSet n p t ≃ RSet n p :=
  fSetEquivOfPhi n hp ht fun m ↦ phiEquiv m hp (by nlinarith)

/-- Multiplicity scaling on `p`-divisible parts under `fSetEquivOfPhi`:
for `p ∣ m`, part `t * m` in the image occurs `λ.parts.count m / t` times. -/
theorem fSetEquivOfPhi_count_dvd (n : ℕ) {p t : ℕ} (hp : 2 ≤ p) (ht : 1 ≤ t)
    (φ : ∀ m : ℕ, BSet m p (p * t) ≃ CSet m (p * t) p) (x : FSet n p t) {m : ℕ}
    (hpm : p ∣ m) :
    (fSetEquivOfPhi n hp ht φ x).1.parts.count (t * m) * t = x.1.parts.count m := by
  change (fSetToRSetFun n ht φ x).1.parts.count (t * m) * t = x.1.parts.count m
  have hflt : (fSetToRSetFun n ht φ x).1.parts.count (t * m) =
      ((fSetToRSetFun n ht φ x).1.parts.filter (p * t ∣ ·)).count (t * m) :=
    (Multiset.count_filter_of_pos (mul_comm t m ▸ mul_dvd_mul_right hpm t)).symm
  rw [hflt, fSetToRSetFun_filter_dvd, count_mulScaleParts ht,
    ite_eq_left_iff.mpr fun h ↦ absurd (dvd_mul_right t m) h, Nat.mul_div_right m ht,
    Multiset.count_filter_of_pos hpm]
  by_cases hm : m ∈ x.1.parts
  · obtain ⟨j, _, _, hc⟩ := ((mem_FSet.mp x.2) m hm).1 hpm
    rw [hc, Nat.mul_div_left j ht]
  · simp [Multiset.count_eq_zero.mpr hm]

/-- Multiplicity scaling on `p * t`-divisible parts under `(fSetEquivOfPhi ...).symm`:
for `p * t ∣ α`, part `α / t` in the preimage occurs `μ.parts.count α * t` times. -/
theorem fSetEquivOfPhi_symm_count_dvd (n : ℕ) {p t : ℕ} (hp : 2 ≤ p) (ht : 1 ≤ t)
    (φ : ∀ m : ℕ, BSet m p (p * t) ≃ CSet m (p * t) p) (y : RSet n p) {α : ℕ}
    (hptα : p * t ∣ α) :
    ((fSetEquivOfPhi n hp ht φ).symm y).1.parts.count (α / t) = y.1.parts.count α * t := by
  change (rSetToFSetFun n hp ht φ y).1.parts.count (α / t) = y.1.parts.count α * t
  have hdiv_t : t ∣ α := dvd_trans (dvd_mul_left t p) hptα
  have hdiv_p : p ∣ α / t := by
    obtain ⟨k, hk⟩ := hptα
    rw [hk, mul_right_comm p t k, Nat.mul_div_cancel _ ht]; exact dvd_mul_right p k
  have hdiv_mu1 : ∀ a ∈ y.1.parts.filter (p * t ∣ ·), t ∣ a := fun a ha ↦
    dvd_trans (dvd_mul_left t p) (Multiset.mem_filter.mp ha).2
  have hflt : (rSetToFSetFun n hp ht φ y).1.parts.count (α / t) =
      ((rSetToFSetFun n hp ht φ y).1.parts.filter (p ∣ ·)).count (α / t) :=
    (Multiset.count_filter_of_pos hdiv_p).symm
  rw [hflt, rSetToFSetFun_filter_dvd, count_divScaleParts ht hdiv_mu1,
    Nat.mul_div_cancel' hdiv_t, Multiset.count_filter_of_pos hptα]

/-- Multiplicity scaling on `p`-divisible parts under `fSetEquiv`. -/
theorem fSetEquiv_count_dvd (n : ℕ) {p t : ℕ} (hp : 2 ≤ p) (ht : 1 ≤ t)
    (x : FSet n p t) {m : ℕ} (hpm : p ∣ m) :
    (fSetEquiv n hp ht x).1.parts.count (t * m) * t = x.1.parts.count m :=
  fSetEquivOfPhi_count_dvd n hp ht _ x hpm

/-- Multiplicity scaling on `p * t`-divisible parts under `(fSetEquiv ...).symm`. -/
theorem fSetEquiv_symm_count_dvd (n : ℕ) {p t : ℕ} (hp : 2 ≤ p) (ht : 1 ≤ t)
    (y : RSet n p) {α : ℕ} (hptα : p * t ∣ α) :
    ((fSetEquiv n hp ht).symm y).1.parts.count (α / t) = y.1.parts.count α * t :=
  fSetEquivOfPhi_symm_count_dvd n hp ht _ y hptα

/-! ### Equations (2.1)–(2.2): Sum and Congruence Identities -/

/-- **Equation (2.1)**: `∑_{t=1}^ℓ f(n, p, t) = ℓ * r(n, p)` for `p ≥ 2`. -/
theorem sum_fCount_Icc_eq_mul_rCount (n l : ℕ) {p : ℕ} (hp : 2 ≤ p) :
    ∑ t ∈ Finset.Icc 1 l, fCount n p t = l * rCount n p := by
  rw [Finset.sum_congr rfl fun t ht ↦ fCount_eq_rCount n hp (Finset.mem_Icc.mp ht).1,
    Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul]

/-- **Equation (2.2) (modular form)**: `∑_{t=1}^ℓ f(n, p, t) ≡ 0 [MOD ℓ]` for `p ≥ 2`. -/
theorem sum_fCount_Icc_modEq_zero (n l : ℕ) {p : ℕ} (hp : 2 ≤ p) :
    (∑ t ∈ Finset.Icc 1 l, fCount n p t) ≡ 0 [MOD l] := by
  rw [sum_fCount_Icc_eq_mul_rCount n l hp, Nat.modEq_zero_iff_dvd]
  exact dvd_mul_right l (rCount n p)

/-- **Equation (2.2) (divisibility form)**: `ℓ ∣ ∑_{t=1}^ℓ f(n, p, t)` for `p ≥ 2`. -/
theorem dvd_sum_fCount_Icc (n l : ℕ) {p : ℕ} (hp : 2 ≤ p) :
    l ∣ ∑ t ∈ Finset.Icc 1 l, fCount n p t := by
  rw [sum_fCount_Icc_eq_mul_rCount n l hp]; exact dvd_mul_right l (rCount n p)

/-! ### Specialization $p = 2$ and Corollary 2.1 -/

/-- Specialization $p = 2$ of Proposition 2.1: `f(n, 2, t) = d(n)` for `t ≥ 1`. -/
theorem fCount_two_eq_dCount (n : ℕ) {t : ℕ} (ht : 1 ≤ t) : fCount n 2 t = dCount n := by
  rw [fCount_eq_rCount n le_rfl ht, rCount_two]

/-- Generating-function identity for Corollary 2.1 (`main.tex`, L123–127):
`∑ (f_e(n, t) - f_o(n, t)) X^n = (∑ d(n) X^n) * φ(-X^{2t})` in `R⟦X⟧`. -/
theorem powerSeriesMk_fEven_sub_fOdd_eq_mul_ramanujanPhi (R : Type*) [CommRing R] {t : ℕ}
    (ht : 1 ≤ t) :
    (PowerSeries.mk fun n ↦ (fEven n t : R) - (fOdd n t : R)) =
      (PowerSeries.mk fun n ↦ (dCount n : R)) *
        PowerSeries.expand (2 * t) (by omega)
          (PowerSeries.rescale (-1) (PowerSeries.ramanujanPhi R)) := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  have h2t : 2 * t ≠ 0 := by omega
  let P_add : R⟦X⟧ := ∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (n + 1))
  let U : R⟦X⟧ := PowerSeries.expand (2 * t) h2t P_add
  let V : R⟦X⟧ := PowerSeries.expand (2 * t) h2t (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (n + 1)))
  have hU_hasProd : HasProd
      (fun i : ℕ ↦ if 2 ∣ i + 1 then 1 + (X : R⟦X⟧) ^ ((i + 1) * t) else 1) U := by
    let g : ℕ → R⟦X⟧ := fun i ↦ if 2 ∣ i + 1 then 1 + (X : R⟦X⟧) ^ ((i + 1) * t) else 1
    let e : ℕ → ℕ := fun m ↦ 2 * m + 1
    have hinj : Function.Injective e := fun a b h ↦ by dsimp [e] at h; omega
    have hcomp : g ∘ e = fun m : ℕ ↦ 1 + (X : R⟦X⟧) ^ (2 * t * (m + 1)) := by
      ext1 m; have h2m : 2 ∣ e m + 1 := ⟨m + 1, by dsimp [e]; omega⟩
      simp only [Function.comp_apply, g, h2m, ↓reduceIte]; congr 2; dsimp [e]; ring
    have hm : HasProd (fun m : ℕ ↦ 1 + (X : R⟦X⟧) ^ (m + 1)) P_add := by
      have heq : (fun m : ℕ ↦ 1 + (X : R⟦X⟧) ^ (m + 1)) =
          fun m : ℕ ↦ 1 + (X : R⟦X⟧) * (X : R⟦X⟧) ^ m := by ext1 m; rw [← pow_succ']
      dsimp only [P_add]; rw [heq]
      exact (PowerSeries.multipliable_one_add_mul_pow (X : R⟦X⟧) (by simp)).hasProd
    have hbase : HasProd (fun m : ℕ ↦ 1 + (X : R⟦X⟧) ^ (2 * t * (m + 1))) U := by
      refine (PowerSeries.hasProd_expand_comp hm (2 * t) h2t).congr_fun fun m ↦ ?_
      rw [map_add, map_one, map_pow, PowerSeries.expand_X, ← pow_mul]
    rw [← hcomp] at hbase
    refine (hinj.hasProd_iff fun i hi ↦ ?_).mp hbase
    exact ite_eq_right_iff.mpr fun ⟨m, hm⟩ ↦ absurd ⟨m - 1, by dsimp [e]; omega⟩ hi
  have hV_hasProd : HasProd
      (fun i : ℕ ↦ if 2 ∣ i + 1 then 1 - (X : R⟦X⟧) ^ ((i + 1) * t) else 1) V := by
    have hV_eq : V = PowerSeries.expand (t * 2) (mul_ne_zero (by omega) two_ne_zero)
        (PowerSeries.pentagonalSeries R) := by
      dsimp only [V]; rw [PowerSeries.WithPiTopology.tprod_one_sub_X_pow R]
      exact expand_eq_of_eq_sub (mul_comm 2 t) h2t _ _
    rw [hV_eq]
    refine (hasProd_ite_dvd_one_sub_X_pow_sub R (p := 2) (by omega) t (by omega)).congr_fun
      fun i ↦ ?_
    split_ifs <;> simp [mul_comm t (i + 1)]
  have hLHS := (hasProd_powerSeriesMk_fEven_sub_fOdd R ht).mul hU_hasProd
  have hRHS := (hasProd_powerSeriesMk_fCount R (p := 2) le_rfl ht).mul hV_hasProd
  have hprod_eq : (PowerSeries.mk fun n ↦ (fEven n t : R) - (fOdd n t : R)) * U =
      (PowerSeries.mk fun n ↦ (fCount n 2 t : R)) * V := by
    refine (hLHS.congr_fun fun i ↦ ?_).unique hRHS
    by_cases hd : 2 ∣ i + 1
    · simp only [hd, ↓reduceIte, Finset.sum_range_succ, mul_zero, mul_one]; ring
    · simp only [hd, ↓reduceIte, mul_one]
  have hV_id : V = U * PowerSeries.expand (2 * t) h2t
      (PowerSeries.rescale (-1) (PowerSeries.ramanujanPhi R)) := by
    dsimp only [V, U, P_add]
    rw [← map_mul, tprod_one_sub_eq_tprod_one_add_mul_rescale_ramanujanPhi R]
  have hf_d : (PowerSeries.mk fun n ↦ (fCount n 2 t : R)) =
      PowerSeries.mk fun n ↦ (dCount n : R) := by ext n; simp [fCount_two_eq_dCount n ht]
  have hU_unit : IsUnit U := by
    rw [PowerSeries.isUnit_iff_constantCoeff, PowerSeries.constantCoeff_expand]
    have heq : (fun n : ℕ ↦ (1 + (X : R⟦X⟧) ^ (n + 1))) =
        fun n : ℕ ↦ 1 + (X : R⟦X⟧) * (X : R⟦X⟧) ^ n := by ext1 n; rw [← pow_succ']
    dsimp only [P_add]
    rw [heq, PowerSeries.constantCoeff_tprod_one_add_mul_pow _ (by simp)]
    simp
  rw [hf_d, hV_id, ← mul_assoc, mul_comm (PowerSeries.mk fun n ↦ (dCount n : R)) U, mul_assoc,
    mul_comm _ U] at hprod_eq
  exact hU_unit.mul_left_cancel hprod_eq

private theorem coeff_mul_expand_rescale_neg_one_ramanujanPhi (R : Type*) [CommRing R]
    (f : R⟦X⟧) {s : ℕ} (hs : s ≠ 0) (n B : ℕ)
    (hB : ∀ k : ℤ, (B : ℤ) < |k| → n < s * k.natAbs ^ 2) :
    PowerSeries.coeff n (f * PowerSeries.expand s hs
        (PowerSeries.rescale (-1) (PowerSeries.ramanujanPhi R))) =
      ∑ k ∈ Finset.Icc (-(B : ℤ)) B, ((k.negOnePow : ℤ) : R) *
        Int.extendZero (fun m ↦ PowerSeries.coeff m f) ((n : ℤ) - (s * k.natAbs ^ 2 : ℕ)) := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  have hsum : HasSum (fun k : ℤ ↦ (((k.negOnePow : ℤ) : R)) •
        (X : R⟦X⟧) ^ (s * k.natAbs ^ 2))
      (PowerSeries.expand s hs (PowerSeries.rescale (-1) (PowerSeries.ramanujanPhi R))) := by
    refine (PowerSeries.hasSum_expand
      (PowerSeries.hasSum_rescale_neg_one_ramanujanPhi (R := R)) s hs).congr_fun fun k ↦ ?_
    rw [Algebra.smul_def, map_intCast, Units.smul_def, zsmul_eq_mul, map_mul, map_intCast,
      map_pow, PowerSeries.expand_X, ← pow_mul]
  rw [← hsum.tsum_eq]
  exact PowerSeries.coeff_mul_tsum_int_eq_sum_Icc f hsum.summable (n := n) (B := (B : ℤ)) hB

/-- **Corollary 2.1 (, Eq. )**: exact alternating square-step
sum formula for `f_o(n, t)` using `Nat.sqrt`. -/
theorem fOdd_eq_sum_dCount (n : ℕ) {t : ℕ} (ht : 1 ≤ t) :
    (fOdd n t : ℤ) = ∑ j ∈ Finset.Icc 1 (Nat.sqrt (n / (2 * t))),
      (-1 : ℤ) ^ (j + 1) * (dCount (n - 2 * t * j ^ 2) : ℤ) := by
  have hid := congrArg (PowerSeries.coeff n)
    (powerSeriesMk_fEven_sub_fOdd_eq_mul_ramanujanPhi ℤ ht)
  let B : ℕ := Nat.sqrt (n / (2 * t))
  have hB : ∀ k : ℤ, (B : ℤ) < |k| → n < 2 * t * k.natAbs ^ 2 := fun k hk ↦ by
    have hk_gt : B < k.natAbs := by rw [← Int.natCast_natAbs] at hk; omega
    have hsq : n / (2 * t) < k.natAbs ^ 2 := by
      by_contra! hle; exact absurd (Nat.le_sqrt.mpr (by simpa only [sq] using hle)) (by omega)
    nlinarith [Nat.lt_div_mul_add (by omega : 0 < 2 * t) (a := n)]
  have hcoeff := coeff_mul_expand_rescale_neg_one_ramanujanPhi ℤ
    (PowerSeries.mk fun m ↦ (dCount m : ℤ)) (by omega) n B hB
  simp only [PowerSeries.coeff_mk, Int.cast_id] at hid hcoeff
  rw [hcoeff] at hid
  let term : ℤ → ℤ := fun k ↦ (k.negOnePow : ℤ) *
    Int.extendZero (fun m ↦ (dCount m : ℤ)) ((n : ℤ) - (2 * t * k.natAbs ^ 2 : ℕ))
  have hsplit_zero : ∑ k ∈ Finset.Icc (-(B : ℤ)) B, term k = term 0 +
      (∑ k ∈ Finset.Icc (-(B : ℤ)) (-1), term k) + ∑ k ∈ Finset.Icc 1 (B : ℤ), term k := by
    have hunion : Finset.Icc (-(B : ℤ)) B =
        insert 0 (Finset.Icc (-(B : ℤ)) (-1) ∪ Finset.Icc 1 (B : ℤ)) := by
      ext k; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_Icc]; omega
    rw [hunion, Finset.sum_insert (by simp), Finset.sum_union
      (Finset.disjoint_left.mpr fun k h1 h2 ↦ by rw [Finset.mem_Icc] at h1 h2; omega)]
    ring
  have hneg_pos : ∑ k ∈ Finset.Icc (-(B : ℤ)) (-1), term k =
      ∑ k ∈ Finset.Icc 1 (B : ℤ), term k :=
    Finset.sum_bij (fun k _ ↦ -k)
      (fun k hk ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hk; omega))
      (fun _ _ _ _ h ↦ neg_inj.mp h)
      (fun k hk ↦ ⟨-k, Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hk; omega), neg_neg k⟩)
      (fun k _ ↦ by dsimp only [term]; simp)
  have hpos_nat : ∑ k ∈ Finset.Icc 1 (B : ℤ), term k =
      ∑ j ∈ Finset.Icc 1 B, (-1 : ℤ) ^ j * (dCount (n - 2 * t * j ^ 2) : ℤ) := by
    refine Finset.sum_bij (fun k _ ↦ k.toNat)
      (fun k hk ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hk; omega))
      (fun a ha b hb _ ↦ by rw [Finset.mem_Icc] at ha hb; omega)
      (fun j hj ↦ ⟨(j : ℤ), Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hj; omega), rfl⟩)
      (fun k hk ↦ ?_)
    rw [Finset.mem_Icc] at hk
    have hk_cast : (k.toNat : ℤ) = k := Int.toNat_of_nonneg (by omega)
    have hk_natAbs : k.natAbs = k.toNat :=
      Int.natCast_inj.mp (by rw [Int.natCast_natAbs, abs_of_nonneg (by omega), hk_cast])
    have hle_n : 2 * t * k.toNat ^ 2 ≤ n := by
      rw [mul_comm]; exact (Nat.le_div_iff_mul_le (by omega)).mp
        (by simpa only [sq] using Nat.le_sqrt.mp (by omega : k.toNat ≤ B))
    have hneg1 : (k.negOnePow : ℤ) = (-1 : ℤ) ^ k.toNat := by
      conv_lhs => rw [← hk_cast, Int.negOnePow_def, zpow_natCast]; simp
    dsimp only [term]; rw [hk_natAbs, ← Int.ofNat_sub hle_n, Int.extendZero_natCast, hneg1]
  have hsplit : ∑ k ∈ Finset.Icc (-(B : ℤ)) B, term k = (dCount n : ℤ) +
      2 * ∑ j ∈ Finset.Icc 1 B, (-1 : ℤ) ^ j * (dCount (n - 2 * t * j ^ 2) : ℤ) := by
    rw [hsplit_zero, hneg_pos, hpos_nat]; dsimp only [term]; simp; ring
  have hsum_d : (fEven n t : ℤ) + (fOdd n t : ℤ) = (dCount n : ℤ) := by
    exact_mod_cast (fEven_add_fOdd n t).trans (fCount_two_eq_dCount n ht)
  have hsign : (fOdd n t : ℤ) =
      -∑ j ∈ Finset.Icc 1 B, (-1 : ℤ) ^ j * (dCount (n - 2 * t * j ^ 2) : ℤ) := by
    linarith [hid, hsplit, hsum_d]
  rw [hsign, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ' (-1 : ℤ) j, neg_one_mul]; ring

/-- Identification of the real floor bound `⌊√(n / (2t))⌋` with `Nat.sqrt (n / (2 * t))`. -/
theorem nat_floor_real_sqrt_div_eq (n : ℕ) {t : ℕ} (ht : 1 ≤ t) :
    Nat.floor (Real.sqrt ((n : ℝ) / (2 * t : ℕ))) = Nat.sqrt (n / (2 * t)) := by
  refine le_antisymm ?_ ?_
  · rw [Nat.le_sqrt, Nat.le_div_iff_mul_le (by omega), ← Nat.cast_le (α := ℝ)]
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _)
      (Nat.floor_le (Real.sqrt_nonneg ((n : ℝ) / (2 * t : ℕ)))) 2
    rw [Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),
      le_div_iff₀ (by positivity), sq] at hsq
    push_cast at hsq ⊢; exact hsq
  · rw [Nat.le_floor_iff (Real.sqrt_nonneg _)]; refine Real.le_sqrt_of_sq_le ?_
    rw [le_div_iff₀ (by positivity)]
    have hsq : ((Nat.sqrt (n / (2 * t)) ^ 2 * (2 * t) : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Nat.le_div_iff_mul_le (by omega)).mp
        (by simpa only [sq] using Nat.sqrt_le (n / (2 * t)))
    push_cast at hsq ⊢; exact hsq

/-- **Corollary 2.1 (, Eq. )**: exact statement with upper limit
`⌊√(n / (2t))⌋`. -/
theorem fOdd_eq_sum_dCount_realSqrt (n : ℕ) {t : ℕ} (ht : 1 ≤ t) :
    (fOdd n t : ℤ) = ∑ j ∈ Finset.Icc 1 (Nat.floor (Real.sqrt ((n : ℝ) / (2 * t : ℕ)))),
      (-1 : ℤ) ^ (j + 1) * (dCount (n - 2 * t * j ^ 2) : ℤ) := by
  rw [nat_floor_real_sqrt_div_eq n ht]; exact fOdd_eq_sum_dCount n ht

/-- Companion formula for `f_e(n, t)` obtained from `f_e(n, t) + f_o(n, t) = d(n)`. -/
theorem fEven_eq_dCount_add_sum_dCount (n : ℕ) {t : ℕ} (ht : 1 ≤ t) :
    (fEven n t : ℤ) = (dCount n : ℤ) +
      ∑ j ∈ Finset.Icc 1 (Nat.sqrt (n / (2 * t))),
        (-1 : ℤ) ^ j * (dCount (n - 2 * t * j ^ 2) : ℤ) := by
  have hsum_d : (fEven n t : ℤ) + (fOdd n t : ℤ) = (dCount n : ℤ) := by
    exact_mod_cast (fEven_add_fOdd n t).trans (fCount_two_eq_dCount n ht)
  have ho := fOdd_eq_sum_dCount n ht
  simp_rw [pow_succ' (-1 : ℤ), neg_one_mul, neg_mul, Finset.sum_neg_distrib] at ho
  linarith

/-- Compiling counterexample (`n = 2`, `t = 1`) to the intermediate proof display of Corollary 2.1
in `arXiv:2209.10274v3` (`main.tex`, L146), which drops the minus sign when solving for `f_o` and
writes `(-1)^j` instead of `(-1)^(j + 1)`. Under all standing assumptions (`t = 1 ≥ 1`,
`n = 2 ≥ 0`), `fOdd 2 1 = 1` whereas the printed expression equals `-1`. -/
theorem mainTex_L146_sign_counterexample :
    (1 ≤ (1 : ℕ)) ∧
      (fOdd 2 1 : ℤ) ≠
        ∑ j ∈ Finset.Icc 1 (Nat.floor (Real.sqrt ((2 : ℝ) / (2 * 1 : ℕ)))),
          (-1 : ℤ) ^ j * (dCount (2 - 2 * 1 * j ^ 2) : ℤ) ∧
      (fOdd 2 1 : ℤ) = 1 ∧
      (∑ j ∈ Finset.Icc 1 (Nat.floor (Real.sqrt ((2 : ℝ) / (2 * 1 : ℕ)))),
          (-1 : ℤ) ^ j * (dCount (2 - 2 * 1 * j ^ 2) : ℤ)) = -1 := by
  have hfloor : Nat.floor (Real.sqrt ((2 : ℝ) / (2 * 1 : ℕ))) = 1 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      nat_floor_real_sqrt_div_eq 2 (t := 1) le_rfl]
    decide
  have hf : (fOdd 2 1 : ℤ) = 1 := by
    rw [fOdd_eq_sum_dCount 2 (t := 1) le_rfl,
      show Nat.sqrt (2 / (2 * 1)) = 1 by decide, Finset.Icc_self, Finset.sum_singleton]
    simp
  have hprinted : (∑ j ∈ Finset.Icc 1 (Nat.floor (Real.sqrt ((2 : ℝ) / (2 * 1 : ℕ)))),
      (-1 : ℤ) ^ j * (dCount (2 - 2 * 1 * j ^ 2) : ℤ)) = -1 := by
    rw [hfloor, Finset.Icc_self, Finset.sum_singleton]; simp
  exact ⟨le_rfl, by rw [hf, hprinted]; decide, hf, hprinted⟩

end Papers.arxiv_2209_10274
