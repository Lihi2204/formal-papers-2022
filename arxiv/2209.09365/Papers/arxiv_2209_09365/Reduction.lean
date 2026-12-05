module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renat Gontsov, Irina Goryuchkina, Alberto
   Lastra, "Small divisors in the problem of the convergence of generalized power series
   solutions of $q$-difference equations", arXiv:2209.09365, https://arxiv.org/abs/2209.09365.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2209_09365.Defs
public import Papers.arxiv_2209_09365.Majorant
public import Papers.arxiv_2209_09365.LiftGFPS
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Exact Taylor Shift and GGL Reduction Lemmas 1–2

This module defines `taylorShift` and `taylorRemainder`, proves
`lift_taylorRemainder_to_admissible`, and gives self-contained proofs of GGL Lemmas 1 and 2
(`ggl_lemma1_large_cutoff`, `ggl_lemma2`) reducing generalized formal power series solutions
above the cutoff exponent to the multivariate reduced equation.

All results in this module are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2209_09365

open Complex Polynomial MvPolynomial Pointwise

public section
private lemma multiDot_re_pos {s : ℕ} {α : Fin s → ℂ} (hα : ∀ i, 0 < (α i).re)
    {m : Fin s →₀ ℕ} (hm : m ≠ 0) : 0 < (multiDot m α).re := by
  rw [multiDot_eq_sum, Complex.re_sum]
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin s, 0 < m i := by
    by_contra h; push Not at h; exact hm (Finsupp.ext fun i => Nat.eq_zero_of_le_zero (h i))
  have hre : ∀ i : Fin s, ((m i : ℂ) * α i).re = (m i : ℝ) * (α i).re := fun i => by
    simp [Complex.mul_re]
  simp_rw [hre]
  exact lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr hi₀) (hα i₀))
    (Finset.single_le_sum (fun i _ => mul_nonneg (Nat.cast_nonneg _) (hα i).le)
      (Finset.mem_univ i₀))


private lemma zPow_prod_eq_zPow_multiDot {s : ℕ} (α : Fin s → ℂ) (k : Fin s →₀ ℕ) :
    ∏ i : Fin s, zPow (α i) ^ k i = zPow (multiDot k α) := by
  have hpow : ∀ (a : ℂ) (m : ℕ), zPow a ^ m = zPow ((m : ℂ) * a) := fun a m => by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ih, ← zPow_add]; congr 1; push_cast; ring
  simp_rw [hpow, multiDot_eq_sum]
  induction (Finset.univ : Finset (Fin s)) using Finset.induction_on with
  | empty => simp
  | insert i S hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, ← zPow_add]

private lemma hahn_mul_support_re_ge {f g : HahnSeries ExpKey ℂ} {a b : ℝ}
    (hf : ∀ e ∈ f.support, a ≤ (ofExpKey e).re) (hg : ∀ e ∈ g.support, b ≤ (ofExpKey e).re) :
    ∀ e ∈ (f * g).support, a + b ≤ (ofExpKey e).re := fun e he => by
  rcases Set.mem_add.mp (HahnSeries.support_mul_subset he) with ⟨e₁, he₁, e₂, he₂, rfl⟩
  rw [ofExpKey_add, Complex.add_re]; exact add_le_add (hf e₁ he₁) (hg e₂ he₂)

private lemma hahn_mul_support_re_gt {f g : HahnSeries ExpKey ℂ} {a b : ℝ}
    (hf : ∀ e ∈ f.support, a ≤ (ofExpKey e).re) (hg : ∀ e ∈ g.support, b < (ofExpKey e).re) :
    ∀ e ∈ (f * g).support, a + b < (ofExpKey e).re := fun e he => by
  rcases Set.mem_add.mp (HahnSeries.support_mul_subset he) with ⟨e₁, he₁, e₂, he₂, rfl⟩
  rw [ofExpKey_add, Complex.add_re]; exact add_lt_add_of_le_of_lt (hf e₁ he₁) (hg e₂ he₂)

private lemma hahn_finset_prod_support_re_nonneg {ι : Type*} (S : Finset ι)
    {f : ι → HahnSeries ExpKey ℂ} (hf : ∀ x ∈ S, ∀ e ∈ (f x).support, 0 ≤ (ofExpKey e).re) :
    ∀ e ∈ (∏ x ∈ S, f x).support, 0 ≤ (ofExpKey e).re := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro e he; rw [Finset.prod_empty, ← HahnSeries.single_zero_one] at he
    have h0 := Set.mem_singleton_iff.mp (HahnSeries.support_single_subset he); subst h0; simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    simpa only [add_zero] using hahn_mul_support_re_ge (hf a (Finset.mem_insert_self a t))
      (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

private lemma hahn_finset_prod_support_re_pos {ι : Type*} {S : Finset ι} (hS : S.Nonempty)
    {f : ι → HahnSeries ExpKey ℂ} (hf : ∀ x ∈ S, ∀ e ∈ (f x).support, 0 < (ofExpKey e).re) :
    ∀ e ∈ (∏ x ∈ S, f x).support, 0 < (ofExpKey e).re := by
  classical
  obtain ⟨a, ha⟩ := hS; rw [← Finset.mul_prod_erase S f ha]
  simpa only [zero_add, mul_comm] using hahn_mul_support_re_gt
    (hahn_finset_prod_support_re_nonneg (S.erase a) fun x hx e he =>
      (hf x (Finset.mem_of_mem_erase hx) e he).le) (hf a ha)


private lemma exists_min_re_in_subset {φ : HahnSeries ExpKey ℂ} (hφ : IsGFPS φ)
    {B : Set ExpKey} (hB_sub : B ⊆ φ.support) (hB_ne : B.Nonempty) :
    ∃ e₀ ∈ B, ∀ e ∈ B, (ofExpKey e₀).re ≤ (ofExpKey e).re := by
  obtain ⟨e₁, he₁⟩ := hB_ne
  let S : Set ExpKey := {e ∈ B | (ofLex e).1 ≤ (ofLex e₁).1}
  have hS_fin : S.Finite :=
    ((isGFPS_iff φ).mp hφ (ofLex e₁).1).subset fun e he => ⟨hB_sub he.1, he.2⟩
  obtain ⟨e₀, he₀, he₀_min⟩ := Finset.exists_min_image hS_fin.toFinset (fun e => (ofExpKey e).re)
    (hS_fin.toFinset_nonempty.mpr ⟨e₁, he₁, le_rfl⟩)
  have he₀' := hS_fin.mem_toFinset.mp he₀
  refine ⟨e₀, he₀'.1, fun e he => ?_⟩
  by_cases hle : (ofLex e).1 ≤ (ofLex e₁).1
  · exact he₀_min e (hS_fin.mem_toFinset.mpr ⟨he, hle⟩)
  · push Not at hle
    exact le_trans (by simpa [ofExpKey_re] using he₀'.2) (by simpa [ofExpKey_re] using hle.le)

private lemma evalGFPSReducedRHS_eq_sum {s n : ℕ} (q : ℂ) (α : Fin s → ℂ)
    (M : MvPolynomial (Sum (Fin s) (Fin (n + 1))) ℂ) (ψ : HahnSeries ExpKey ℂ) :
    evalGFPSReducedRHS q α M ψ =
      ∑ d ∈ M.support, HahnSeries.C (M.coeff d) *
        (zPow (multiDot (zPart d) α) * ∏ x ∈ uIndexSet (uPart d), dilatationPow q x.1.val ψ) := by
  rw [evalGFPSReducedRHS_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun d _ => ?_
  change HahnSeries.C (M.coeff d) * _ = _; congr 1
  rw [Fintype.prod_sum_type]; simp only [Sum.elim_inl, Sum.elim_inr]
  have hz : (∏ i : Fin s, zPow (α i) ^ d (Sum.inl i)) = zPow (multiDot (zPart d) α) := by
    simp_rw [← zPart_apply d]; exact zPow_prod_eq_zPow_multiDot α (zPart d)
  have hu : (∏ k : Fin (n + 1), dilatationPow q k.val ψ ^ d (Sum.inr k)) =
      ∏ x ∈ uIndexSet (uPart d), dilatationPow q x.1.val ψ := by
    simp_rw [← uPart_apply d]; rw [uIndexSet_def, Finset.prod_sigma]
    exact Finset.prod_congr rfl fun k _ => by dsimp only; rw [Finset.prod_const, Finset.card_range]
  rw [hz, hu]

private lemma dilatationPow_support_re_pos (q : ℂ) {ψ : HahnSeries ExpKey ℂ}
    (hψ : ∀ e ∈ ψ.support, 0 < (ofExpKey e).re) (k : ℕ) :
    ∀ e ∈ (dilatationPow q k ψ).support, 0 < (ofExpKey e).re := fun e he => by
  rw [HahnSeries.mem_support, dilatationPow_coeff] at he; exact hψ e (right_ne_zero_of_mul he)


/-! ### Part 2: Exact Taylor Shift and GGL Lemmas 1–2 -/

private lemma mv_coeff_add {σ R : Type*} [CommSemiring R] (P Q : MvPolynomial σ R) (m : σ →₀ ℕ) :
    (P + Q).coeff m = P.coeff m + Q.coeff m := by
  rw [AddMonoidAlgebra.coeff_add]; rfl

private noncomputable def taylorShiftHom {n : ℕ} (q : ℂ) (φ₀ : HahnSeries ExpKey ℂ) (lam : ℂ) :
    MvPolynomial (Option (Fin (n + 1))) ℂ →ₐ[ℂ]
      MvPolynomial (Fin (n + 1)) (HahnSeries ExpKey ℂ) :=
  MvPolynomial.aeval fun o : Option (Fin (n + 1)) =>
    Option.elim o (MvPolynomial.C zSeries) fun k =>
      MvPolynomial.C (dilatationPow q k.val φ₀) +
        MvPolynomial.C (HahnSeries.C (qPow q lam ^ k.val) * zPow lam) * MvPolynomial.X k

/-- Exact Taylor expansion of `z^{-(α₀ + λ)} F(z, φ₀ + z^λ ψ, ..., σ^n(φ₀ + z^λ ψ))` as a
polynomial in the variables `u_k = σ^k ψ` with coefficients in `HahnSeries ExpKey ℂ`. -/
noncomputable def taylorShift {n : ℕ} (F : MvPolynomial (Option (Fin (n + 1))) ℂ)
    (q : ℂ) (φ₀ : HahnSeries ExpKey ℂ) (lam α₀ : ℂ) :
    MvPolynomial (Fin (n + 1)) (HahnSeries ExpKey ℂ) :=
  MvPolynomial.C (zPow (-(α₀ + lam))) *
    MvPolynomial.aeval (fun o : Option (Fin (n + 1)) =>
      Option.elim o (MvPolynomial.C zSeries) fun k =>
        MvPolynomial.C (dilatationPow q k.val φ₀) +
          MvPolynomial.C (HahnSeries.C (qPow q lam ^ k.val) * zPow lam) * MvPolynomial.X k) F

theorem taylorShift_def {n : ℕ} (F : MvPolynomial (Option (Fin (n + 1))) ℂ)
    (q : ℂ) (φ₀ : HahnSeries ExpKey ℂ) (lam α₀ : ℂ) :
    taylorShift F q φ₀ lam α₀ =
      MvPolynomial.C (zPow (-(α₀ + lam))) *
        MvPolynomial.aeval (fun o : Option (Fin (n + 1)) =>
          Option.elim o (MvPolynomial.C zSeries) fun k =>
            MvPolynomial.C (dilatationPow q k.val φ₀) +
              MvPolynomial.C (HahnSeries.C (qPow q lam ^ k.val) * zPow lam) *
                MvPolynomial.X k) F := by
  rfl

/-- Remainder `L(q^λ σ) u - taylorShift F q φ₀ lam α₀` representing the right-hand side `M` in
equation (7) of the paper. -/
noncomputable def taylorRemainder {n : ℕ} (F : MvPolynomial (Option (Fin (n + 1))) ℂ)
    (q : ℂ) (φ₀ : HahnSeries ExpKey ℂ) (lam α₀ : ℂ) (L : Polynomial ℂ) :
    MvPolynomial (Fin (n + 1)) (HahnSeries ExpKey ℂ) :=
  (∑ k : Fin (n + 1),
    MvPolynomial.C (HahnSeries.C (L.coeff k.val * qPow q lam ^ k.val)) * MvPolynomial.X k) -
    taylorShift F q φ₀ lam α₀

theorem taylorRemainder_def {n : ℕ} (F : MvPolynomial (Option (Fin (n + 1))) ℂ)
    (q : ℂ) (φ₀ : HahnSeries ExpKey ℂ) (lam α₀ : ℂ) (L : Polynomial ℂ) :
    taylorRemainder F q φ₀ lam α₀ L =
      (∑ k : Fin (n + 1),
        MvPolynomial.C (HahnSeries.C (L.coeff k.val * qPow q lam ^ k.val)) * MvPolynomial.X k) -
        taylorShift F q φ₀ lam α₀ := by
  rfl

private lemma eval_taylorShiftHom {n : ℕ} (F : MvPolynomial (Option (Fin (n + 1))) ℂ)
    (q : ℂ) (φ₀ : HahnSeries ExpKey ℂ) (lam : ℂ) (ψ : HahnSeries ExpKey ℂ) :
    MvPolynomial.aeval (fun k : Fin (n + 1) => dilatationPow q k.val ψ)
        (taylorShiftHom q φ₀ lam F) =
      evalQDiffEq F q (φ₀ + zPow lam * ψ) := by
  rw [evalQDiffEq_def]
  change ((MvPolynomial.aeval (fun k : Fin (n + 1) => dilatationPow q k.val ψ)).restrictScalars ℂ
    |>.comp (taylorShiftHom q φ₀ lam)) F = MvPolynomial.aeval (qDiffArgs q (φ₀ + zPow lam * ψ)) F
  congr 1; apply MvPolynomial.algHom_ext
  rintro (_ | k)
  · simp [taylorShiftHom, qDiffArgs_none]
  · simp only [AlgHom.comp_apply, AlgHom.coe_restrictScalars', taylorShiftHom, MvPolynomial.aeval_X,
      Option.elim_some, map_add, qDiffArgs_some, dilatationPow_zPow_mul, MvPolynomial.aeval_C,
      Algebra.algebraMap_self, RingHom.id_apply]
    rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, Algebra.algebraMap_self,
      RingHom.id_apply, mul_assoc]

/-- Evaluating `taylorShift` at `u_k = σ^k ψ` recovers `z^{-(α₀ + λ)} F(φ₀ + z^λ ψ)`. -/
theorem eval_taylorShift {n : ℕ} (F : MvPolynomial (Option (Fin (n + 1))) ℂ)
    (q : ℂ) (φ₀ : HahnSeries ExpKey ℂ) (lam α₀ : ℂ) (ψ : HahnSeries ExpKey ℂ) :
    MvPolynomial.aeval (fun k : Fin (n + 1) => dilatationPow q k.val ψ)
        (taylorShift F q φ₀ lam α₀) =
      zPow (-(α₀ + lam)) * evalQDiffEq F q (φ₀ + zPow lam * ψ) := by
  rw [taylorShift_def, map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
  exact congr_arg (zPow (-(α₀ + lam)) * ·) (eval_taylorShiftHom F q φ₀ lam ψ)

/-- When `deg L ≤ n` and `φ₀ + z^λ ψ` solves `F = 0`, `L(q^λ σ) ψ` equals `taylorRemainder`
evaluated at `(ψ, σψ, ..., σ^n ψ)`. -/
theorem applyLinearOp_eq_eval_taylorRemainder {n : ℕ}
    {F : MvPolynomial (Option (Fin (n + 1))) ℂ} {q : ℂ} {φ₀ ψ : HahnSeries ExpKey ℂ}
    {lam α₀ : ℂ} {L : Polynomial ℂ}
    (hdeg : L.natDegree ≤ n) (hsol : evalQDiffEq F q (φ₀ + zPow lam * ψ) = 0) :
    applyLinearOp L q lam ψ =
      MvPolynomial.aeval (fun k : Fin (n + 1) => dilatationPow q k.val ψ)
        (taylorRemainder F q φ₀ lam α₀ L) := by
  rw [taylorRemainder_def, map_sub, eval_taylorShift, hsol, mul_zero, sub_zero, map_sum]
  simp_rw [map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    Algebra.algebraMap_self, RingHom.id_apply, ← map_mul HahnSeries.C]
  rw [applyLinearOp_def, Polynomial.sum_def, Fin.sum_univ_eq_sum_range
    (fun k => HahnSeries.C (L.coeff k * qPow q lam ^ k) * dilatationPow q k ψ)]
  refine Finset.sum_subset (fun k hk => Finset.mem_range.mpr
    (Nat.lt_succ_of_le ((Polynomial.le_natDegree_of_mem_supp k hk).trans hdeg))) fun k _ hk => ?_
  simp only [Polynomial.mem_support_iff, not_not] at hk; simp [hk]

/-- Hypothesis that all exponents occurring in the coefficients of `taylorRemainder` are finitely
supported and lie in the semigroup generated by `α` with admissibility condition `k ≠ 0 ∨ |p| ≥ 2`
(Lemma 1 of GGL). -/
def TaylorExponentsInSemigroup {s n : ℕ} (F : MvPolynomial (Option (Fin (n + 1))) ℂ)
    (q : ℂ) (φ₀ : HahnSeries ExpKey ℂ) (lam α₀ : ℂ) (L : Polynomial ℂ) (α : Fin s → ℂ) : Prop :=
  ∀ p : Fin (n + 1) →₀ ℕ,
    ((taylorRemainder F q φ₀ lam α₀ L).coeff p).support.Finite ∧
    ∀ e ∈ ((taylorRemainder F q φ₀ lam α₀ L).coeff p).support,
      ∃ k : Fin s →₀ ℕ, multiDot k α = ofExpKey e ∧ (k ≠ 0 ∨ 2 ≤ multiDeg p)

theorem taylorExponentsInSemigroup_iff {s n : ℕ} (F : MvPolynomial (Option (Fin (n + 1))) ℂ)
    (q : ℂ) (φ₀ : HahnSeries ExpKey ℂ) (lam α₀ : ℂ) (L : Polynomial ℂ) (α : Fin s → ℂ) :
    TaylorExponentsInSemigroup F q φ₀ lam α₀ L α ↔
      ∀ p : Fin (n + 1) →₀ ℕ,
        ((taylorRemainder F q φ₀ lam α₀ L).coeff p).support.Finite ∧
        ∀ e ∈ ((taylorRemainder F q φ₀ lam α₀ L).coeff p).support,
          ∃ k : Fin s →₀ ℕ, multiDot k α = ofExpKey e ∧ (k ≠ 0 ∨ 2 ≤ multiDeg p) := by
  rfl

private lemma finSupp_hahnSeries_eq_sum {f : HahnSeries ExpKey ℂ} (hf : f.support.Finite) :
    f = ∑ e ∈ hf.toFinset, HahnSeries.C (f.coeff e) * zPow (ofExpKey e) := by
  ext e₀; rw [HahnSeries.coeff_sum]
  have hterm : ∀ e, (HahnSeries.C (f.coeff e) * zPow (ofExpKey e)).coeff e₀ =
      if e = e₀ then f.coeff e else 0 := fun e => by
    rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul, zPow_def,
      toExpKey_ofExpKey, HahnSeries.coeff_single]
    by_cases h : e = e₀ <;> [subst h; skip] <;> simp [*, Ne.symm]
  simp_rw [hterm]; rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · by_contra hne; exact h (hf.mem_toFinset.mpr hne)

/-- Lifting a semigroup-supported `taylorRemainder` to an admissible reduced polynomial
`M : MvPolynomial (Sum (Fin s) (Fin (n + 1))) ℂ`. -/
theorem lift_taylorRemainder_to_admissible {s n : ℕ}
    {F : MvPolynomial (Option (Fin (n + 1))) ℂ} {q : ℂ} {φ₀ : HahnSeries ExpKey ℂ}
    {lam α₀ : ℂ} {L : Polynomial ℂ} {α : Fin s → ℂ}
    (ht : TaylorExponentsInSemigroup F q φ₀ lam α₀ L α) :
    ∃ M : MvPolynomial (Sum (Fin s) (Fin (n + 1))) ℂ,
      IsAdmissibleReducedPoly M ∧
      ∀ ψ : HahnSeries ExpKey ℂ,
        evalGFPSReducedRHS q α M ψ =
          MvPolynomial.aeval (fun k : Fin (n + 1) => dilatationPow q k.val ψ)
            (taylorRemainder F q φ₀ lam α₀ L) := by
  classical
  set R := taylorRemainder F q φ₀ lam α₀ L
  have hfin : ∀ p, (R.coeff p).support.Finite := fun p => (ht p).1
  let chooseK := fun p e => if h : e ∈ (R.coeff p).support then ((ht p).2 e h).choose else 0
  have hchooseK : ∀ p e (h : e ∈ (R.coeff p).support),
      multiDot (chooseK p e) α = ofExpKey e ∧ (chooseK p e ≠ 0 ∨ 2 ≤ multiDeg p) := fun p e h => by
    dsimp only [chooseK]; split_ifs; exact ((ht p).2 e h).choose_spec
  let mkDeg : (Fin s →₀ ℕ) → (Fin (n + 1) →₀ ℕ) → (Sum (Fin s) (Fin (n + 1)) →₀ ℕ) :=
    fun k p => Finsupp.equivFunOnFinite.symm (Sum.elim k p)
  have hmkDeg_z : ∀ k p, zPart (mkDeg k p) = k := fun k p => by ext i; simp [mkDeg]
  have hmkDeg_u : ∀ k p, uPart (mkDeg k p) = p := fun k p => by ext j; simp [mkDeg]
  let M : MvPolynomial (Sum (Fin s) (Fin (n + 1))) ℂ :=
    ∑ p ∈ R.support, ∑ e ∈ (hfin p).toFinset,
      MvPolynomial.monomial (mkDeg (chooseK p e) p) ((R.coeff p).coeff e)
  refine ⟨M, (isAdmissibleReducedPoly_iff M).mpr fun d hd => ?_, fun ψ => ?_⟩
  · obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hd)
    obtain ⟨e, he, hde⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hp)
    rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hde), hmkDeg_z, hmkDeg_u]
    exact (hchooseK p e ((hfin p).mem_toFinset.mp he)).2
  · rw [evalGFPSReducedRHS_def, map_sum]; conv_rhs => rw [MvPolynomial.as_sum R, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_sum, MvPolynomial.aeval_monomial]
    have hterm : ∀ e ∈ (hfin p).toFinset,
        MvPolynomial.aeval (Sum.elim (fun i => zPow (α i)) (fun k => dilatationPow q k.val ψ))
          (MvPolynomial.monomial (mkDeg (chooseK p e) p) ((R.coeff p).coeff e)) =
        (HahnSeries.C ((R.coeff p).coeff e) * zPow (ofExpKey e)) *
          ∏ j : Fin (n + 1), dilatationPow q j.val ψ ^ p j := fun e he => by
      rw [MvPolynomial.aeval_monomial]; change HahnSeries.C ((R.coeff p).coeff e) * _ = _
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      have hz : (∏ i : Fin s, zPow (α i) ^ mkDeg (chooseK p e) p (Sum.inl i)) =
          zPow (ofExpKey e) := by
        simp_rw [← zPart_apply, hmkDeg_z, zPow_prod_eq_zPow_multiDot,
          (hchooseK p e ((hfin p).mem_toFinset.mp he)).1]
      have hu : (∏ j : Fin (n + 1), dilatationPow q j.val ψ ^ mkDeg (chooseK p e) p (Sum.inr j)) =
          ∏ j : Fin (n + 1), dilatationPow q j.val ψ ^ p j :=
        Finset.prod_congr rfl fun j _ => by rw [← uPart_apply, hmkDeg_u]
      rw [hz, hu, mul_assoc]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← finSupp_hahnSeries_eq_sum (hfin p),
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]; rfl

private lemma zPow_support_finite (a : ℂ) : (zPow a).support.Finite := by
  rw [zPow_def]; exact (Set.finite_singleton _).subset HahnSeries.support_single_subset

private lemma hahn_C_support_finite (c : ℂ) :
    (HahnSeries.C c : HahnSeries ExpKey ℂ).support.Finite :=
  (Set.finite_singleton 0).subset HahnSeries.support_single_subset

private lemma hahn_C_support_re_nonneg (c : ℂ) :
    ∀ e ∈ (HahnSeries.C c : HahnSeries ExpKey ℂ).support, (0 : ℝ) ≤ (ofExpKey e).re := fun e h => by
  have h0 := Set.mem_singleton_iff.mp (HahnSeries.support_single_subset h); subst h0; simp

private lemma zPow_support_re_ge (a : ℂ) : ∀ e ∈ (zPow a).support, a.re ≤ (ofExpKey e).re := by
  intro e he; rw [zPow_def] at he
  have h1 := Set.mem_singleton_iff.mp (HahnSeries.support_single_subset he)
  subst h1; rw [ofExpKey_toExpKey]

private lemma dilatationPow_support_finite (q : ℂ) {f : HahnSeries ExpKey ℂ}
    (hf : f.support.Finite) (k : ℕ) : (dilatationPow q k f).support.Finite :=
  hf.subset fun e he => by
    rw [HahnSeries.mem_support, dilatationPow_coeff] at he; exact right_ne_zero_of_mul he

private lemma dilatationPow_support_re_ge (q : ℂ) {f : HahnSeries ExpKey ℂ} {μ : ℝ}
    (hf : ∀ e ∈ f.support, μ ≤ (ofExpKey e).re) (k : ℕ) :
    ∀ e ∈ (dilatationPow q k f).support, μ ≤ (ofExpKey e).re := fun e he => by
  rw [HahnSeries.mem_support, dilatationPow_coeff] at he; exact hf e (right_ne_zero_of_mul he)

private lemma hahn_support_finite_add {f g : HahnSeries ExpKey ℂ}
    (hf : f.support.Finite) (hg : g.support.Finite) : (f + g).support.Finite :=
  (hf.union hg).subset (HahnSeries.support_add_subset f g)

private lemma hahn_support_finite_mul {f g : HahnSeries ExpKey ℂ}
    (hf : f.support.Finite) (hg : g.support.Finite) : (f * g).support.Finite :=
  ((hf.prod hg).image fun p : ExpKey × ExpKey => p.1 + p.2).subset fun e he => by
    rcases Set.mem_add.mp (HahnSeries.support_mul_subset he) with ⟨a, ha, b, hb, rfl⟩
    exact ⟨(a, b), ⟨ha, hb⟩, rfl⟩

private lemma hahn_support_finite_finset_sum {ι : Type*} (S : Finset ι)
    {f : ι → HahnSeries ExpKey ℂ} (hf : ∀ x ∈ S, (f x).support.Finite) :
    (∑ x ∈ S, f x).support.Finite := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact hahn_support_finite_add (hf a (Finset.mem_insert_self a t))
      (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

private lemma hahn_finset_sum_support_mem {ι : Type*} (S : Finset ι)
    {f : ι → HahnSeries ExpKey ℂ} {e : ExpKey} (he : e ∈ (∑ x ∈ S, f x).support) :
    ∃ x ∈ S, e ∈ (f x).support := by
  classical
  induction S using Finset.induction_on with
  | empty => simp at he
  | insert a t ha ih =>
    rw [Finset.sum_insert ha] at he
    rcases HahnSeries.support_add_subset _ _ he with h | h
    · exact ⟨a, Finset.mem_insert_self a t, h⟩
    · obtain ⟨x, hx, hxe⟩ := ih h; exact ⟨x, Finset.mem_insert_of_mem hx, hxe⟩

private lemma taylorShiftHom_coeff_zero {n : ℕ} (F : MvPolynomial (Option (Fin (n + 1))) ℂ)
    (q : ℂ) (φ₀ : HahnSeries ExpKey ℂ) (lam : ℂ) :
    (taylorShiftHom q φ₀ lam F).coeff 0 = evalQDiffEq F q φ₀ := by
  have h := eval_taylorShiftHom F q φ₀ lam 0; simp only [map_zero, mul_zero, add_zero] at h
  rw [← h, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  have hsum : ∀ p ∈ (taylorShiftHom q φ₀ lam F).support,
      (taylorShiftHom q φ₀ lam F).coeff p * ∏ x : Fin (n + 1), (0 : HahnSeries ExpKey ℂ) ^ p x =
        if p = 0 then (taylorShiftHom q φ₀ lam F).coeff 0 else 0 := fun p _ => by
    split_ifs with hp
    · subst hp; simp
    · obtain ⟨k, hk⟩ : ∃ k : Fin (n + 1), p k ≠ 0 := by
        by_contra hall; push Not at hall; exact hp (Finsupp.ext hall)
      rw [Finset.prod_eq_zero (Finset.mem_univ k) (zero_pow hk), mul_zero]
  rw [Finset.sum_congr rfl hsum, Finset.sum_ite_eq']
  split_ifs with h0
  · rfl
  · exact by simpa [MvPolynomial.mem_support_iff] using h0

private lemma taylorShift_coeff_single {n : ℕ} (F : MvPolynomial (Option (Fin (n + 1))) ℂ)
    (q : ℂ) (φ₀ : HahnSeries ExpKey ℂ) (lam α₀ : ℂ) (k : Fin (n + 1)) :
    (taylorShift F q φ₀ lam α₀).coeff (Finsupp.single k 1) =
      HahnSeries.C (qPow q lam ^ k.val) *
        (zPow (-α₀) * evalQDiffEq (MvPolynomial.pderiv (some k) F) q φ₀) := by
  have hanti : Finset.HasAntidiagonal.antidiagonal (Finsupp.single k 1) =
      {(0, Finsupp.single k 1), (Finsupp.single k 1, 0)} := by
    ext ⟨a, b⟩; simp only [Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    refine ⟨fun hab => ?_, by rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp⟩
    have hk : a k + b k = 1 := by simpa using congr_arg (fun f : Fin (n + 1) →₀ ℕ => f k) hab
    have ho : ∀ j ≠ k, a j = 0 ∧ b j = 0 := fun j hj => by
      simpa [Finsupp.single_eq_of_ne hj] using congr_arg (fun f : Fin (n + 1) →₀ ℕ => f j) hab
    rcases (by omega : (a k = 0 ∧ b k = 1) ∨ (a k = 1 ∧ b k = 0)) with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · left; exact ⟨Finsupp.ext fun j => by by_cases h : j = k <;> [subst h; skip] <;> simp_all,
        Finsupp.ext fun j => by
          by_cases h : j = k <;> [subst h; skip] <;> simp [Finsupp.single_eq_of_ne, *]⟩
    · right; exact ⟨Finsupp.ext fun j => by
          by_cases h : j = k <;> [subst h; skip] <;> simp [Finsupp.single_eq_of_ne, *],
        Finsupp.ext fun j => by by_cases h : j = k <;> [subst h; skip] <;> simp_all⟩
  have hne0 : (0 : Fin (n + 1) →₀ ℕ) ≠ Finsupp.single k 1 :=
    (Finsupp.single_ne_zero.mpr one_ne_zero).symm
  have hΦ1 : ∀ G : MvPolynomial (Option (Fin (n + 1))) ℂ,
      (taylorShiftHom q φ₀ lam G).coeff (Finsupp.single k 1) =
        HahnSeries.C (qPow q lam ^ k.val) * zPow lam *
          evalQDiffEq (MvPolynomial.pderiv (some k) G) q φ₀ := fun G => by
    induction G using MvPolynomial.induction_on with
    | C a =>
      have hC : taylorShiftHom (n := n) q φ₀ lam (MvPolynomial.C a) =
          MvPolynomial.C (HahnSeries.C a) := by
        simp only [taylorShiftHom, MvPolynomial.aeval_C]; rfl
      rw [hC, MvPolynomial.coeff_C, MvPolynomial.pderiv_C, evalQDiffEq_def, map_zero, mul_zero]
      simp [hne0]
    | add p q' ihp ihq =>
      rw [map_add, mv_coeff_add, ihp, ihq, map_add, evalQDiffEq_def, evalQDiffEq_def,
        evalQDiffEq_def, map_add, mul_add]
    | mul_X p x ihp =>
      rw [map_mul, MvPolynomial.coeff_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X,
        evalQDiffEq_def, map_add, map_mul, map_mul, hanti,
        Finset.sum_pair (fun h => hne0 (congr_arg Prod.fst h)), taylorShiftHom_coeff_zero, ihp]
      cases x with
      | none =>
        simp only [taylorShiftHom, MvPolynomial.aeval_X, Option.elim_none, MvPolynomial.coeff_C,
          hne0, ite_false, ite_true, mul_zero, zero_add,
          Pi.single_eq_of_ne (show (none : Option (Fin (n + 1))) ≠ some k by simp),
          map_zero, evalQDiffEq_def, qDiffArgs_none]; ring
      | some j =>
        have hne0' : Finsupp.single j 1 ≠ (0 : Fin (n + 1) →₀ ℕ) :=
          Finsupp.single_ne_zero.mpr one_ne_zero
        simp only [taylorShiftHom, MvPolynomial.aeval_X, Option.elim_some, mv_coeff_add,
          MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C, MvPolynomial.coeff_X, ite_true, hne0,
          hne0', ite_false, zero_add, add_zero, mul_zero, evalQDiffEq_def, qDiffArgs_some]
        by_cases hjk : j = k
        · subst hjk; simp only [Pi.single_eq_same, ite_true, map_one, mul_one]; ring
        · have hne_s : Finsupp.single j 1 ≠ Finsupp.single k 1 :=
            fun h => hjk ((Finsupp.single_left_inj one_ne_zero).mp h)
          simp only [hne_s, ite_false, Pi.single_eq_of_ne (show some j ≠ some k by simp [hjk]),
            map_zero, mul_zero, add_zero]; ring
  rw [taylorShift_def, MvPolynomial.coeff_C_mul]
  change zPow (-(α₀ + lam)) * (taylorShiftHom q φ₀ lam F).coeff (Finsupp.single k 1) = _
  rw [hΦ1 F, ← (by rw [← zPow_add]; congr 1; ring : zPow (-(α₀ + lam)) * zPow lam = zPow (-α₀))]
  ring

private lemma totalDegree_pderiv_le {σ : Type*} (x : σ) (F : MvPolynomial σ ℂ) :
    (MvPolynomial.pderiv x F).totalDegree ≤ F.totalDegree := by
  classical
  rw [MvPolynomial.totalDegree]; refine Finset.sup_le fun d hd => ?_
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hd
  have hsum : d.sum (fun _ v => v) ≤ (d + Finsupp.single x 1).sum (fun _ v => v) := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
    omega
  exact hsum.trans (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr
    (left_ne_zero_of_mul hd)))

private lemma taylorShiftHom_coeff_support {n : ℕ} (F : MvPolynomial (Option (Fin (n + 1))) ℂ)
    (q : ℂ) {φ₀ : HahnSeries ExpKey ℂ} (lam : ℂ) {μ : ℝ}
    (hμ : μ ≤ 0) (hm₀ : ∀ e ∈ φ₀.support, μ ≤ (ofExpKey e).re) :
    (φ₀.support.Finite → ∀ p : Fin (n + 1) →₀ ℕ,
      ((taylorShiftHom q φ₀ lam F).coeff p).support.Finite) ∧
    ∀ p : Fin (n + 1) →₀ ℕ, ∀ e ∈ ((taylorShiftHom q φ₀ lam F).coeff p).support,
      (multiDeg p : ℝ) * lam.re + (F.totalDegree : ℝ) * μ ≤ (ofExpKey e).re := by
  classical
  let Ok (P : MvPolynomial (Fin (n + 1)) (HahnSeries ExpKey ℂ)) (r : ℕ) : Prop :=
    (φ₀.support.Finite → ∀ p, (P.coeff p).support.Finite) ∧
    ∀ p, ∀ e ∈ (P.coeff p).support, (multiDeg p : ℝ) * lam.re + (r : ℝ) * μ ≤ (ofExpKey e).re
  have hOk_one : Ok 1 0 := ⟨fun _ p => by
    rw [MvPolynomial.coeff_one]; split_ifs
    · exact hahn_C_support_finite 1
    · simp,
    fun p e he => by
      rw [MvPolynomial.coeff_one] at he; split_ifs at he with hp
      · subst hp; simpa using hahn_C_support_re_nonneg 1 e he
      · simp at he⟩
  have hOk_X : ∀ P r x, Ok P r → Ok (P * taylorShiftHom q φ₀ lam (MvPolynomial.X x)) (r + 1) := by
    intro P r x hP; cases x with
    | none =>
      have hmul : P * taylorShiftHom q φ₀ lam (MvPolynomial.X none) = MvPolynomial.C zSeries * P :=
        by simp [taylorShiftHom, mul_comm]
      refine ⟨fun hφ₀ p => by
        rw [hmul, MvPolynomial.coeff_C_mul]
        exact hahn_support_finite_mul
          (by rw [zSeries_def]; exact zPow_support_finite 1) (hP.1 hφ₀ p),
        fun p e he => by
          rw [hmul, MvPolynomial.coeff_C_mul] at he
          have h := hahn_mul_support_re_ge (fun e' he' => by
            have h1 := zPow_support_re_ge 1 e' (by rwa [← zSeries_def])
            simp only [Complex.one_re] at h1; linarith) (hP.2 p) e he
          rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]; linarith⟩
    | some k =>
      have hiff : ∀ p : Fin (n + 1) →₀ ℕ, Finsupp.single k 1 ≤ p ↔ 1 ≤ p k := fun p =>
        ⟨fun h => by simpa using h k, fun h j => by
          by_cases hjk : j = k
          · subst hjk; simpa [Finsupp.single_eq_same] using h
          · rw [Finsupp.single_eq_of_ne hjk]; exact Nat.zero_le _⟩
      have hstep : ∀ p, (P * taylorShiftHom q φ₀ lam (MvPolynomial.X (some k))).coeff p =
          dilatationPow q k.val φ₀ * P.coeff p + (HahnSeries.C (qPow q lam ^ k.val) * zPow lam) *
            if 1 ≤ p k then P.coeff (p - Finsupp.single k 1) else 0 := fun p => by
        rw [show P * taylorShiftHom q φ₀ lam (MvPolynomial.X (some k)) =
            MvPolynomial.C (dilatationPow q k.val φ₀) * P +
            MvPolynomial.C (HahnSeries.C (qPow q lam ^ k.val) * zPow lam) * (P * MvPolynomial.X k)
            by simp only [taylorShiftHom, MvPolynomial.aeval_X, Option.elim_some]; ring,
          mv_coeff_add, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul]
        congr 2; rw [MvPolynomial.X, MvPolynomial.coeff_mul_monomial']
        by_cases hpk : 1 ≤ p k <;> simp [hpk, hiff p]
      refine ⟨fun hφ₀ p => by
        rw [hstep p]
        refine hahn_support_finite_add
          (hahn_support_finite_mul (dilatationPow_support_finite q hφ₀ k.val) (hP.1 hφ₀ p)) ?_
        split_ifs
        · exact hahn_support_finite_mul (hahn_support_finite_mul
            (hahn_C_support_finite _) (zPow_support_finite lam)) (hP.1 hφ₀ _)
        · simp,
        fun p e he => by
          rw [hstep p] at he
          rcases HahnSeries.support_add_subset _ _ he with h1 | h2
          · have h := hahn_mul_support_re_ge (dilatationPow_support_re_ge q hm₀ k.val) (hP.2 p) e h1
            rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]; linarith
          · split_ifs at h2 with hpk
            · have hre_B := by
                simpa only [zero_add] using hahn_mul_support_re_ge
                  (hahn_C_support_re_nonneg (qPow q lam ^ k.val)) (zPow_support_re_ge lam)
              have h := hahn_mul_support_re_ge hre_B (hP.2 (p - Finsupp.single k 1)) e h2
              have hdeg_p : (multiDeg (p - Finsupp.single k 1) : ℝ) + 1 = (multiDeg p : ℝ) := by
                have := multiDeg_sub ((hiff p).mpr hpk); rw [multiDeg_single] at this
                have : 1 ≤ multiDeg p := by
                  rw [multiDeg_eq_sum]
                  exact hpk.trans (Finset.single_le_sum
                    (fun _ _ => Nat.zero_le _) (Finset.mem_univ k))
                exact_mod_cast (by omega : multiDeg (p - Finsupp.single k 1) + 1 = multiDeg p)
              rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← hdeg_p, add_mul, one_mul]
              linarith
            · rw [mul_zero] at h2; simp at h2⟩
  have hmon : ∀ d : Option (Fin (n + 1)) →₀ ℕ,
      Ok (taylorShiftHom q φ₀ lam (MvPolynomial.monomial d 1)) (d.sum fun _ v => v) := by
    intro d; induction d using Finsupp.induction with
    | zero =>
      simpa only [Finsupp.sum_zero_index,
        show MvPolynomial.monomial (0 : Option (Fin (n + 1)) →₀ ℕ) (1 : ℂ) = 1 from rfl,
        map_one] using hOk_one
    | single_add x c d' _ hc ih =>
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl,
        show MvPolynomial.monomial (Finsupp.single x c + d') (1 : ℂ) =
          MvPolynomial.monomial d' 1 * MvPolynomial.X x ^ c by
            rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul,
              add_comm (Finsupp.single x c) d'], map_mul, map_pow]
      clear hc
      induction c with
      | zero => simpa using ih
      | succ c ihc =>
        rw [pow_succ, ← mul_assoc, Nat.add_right_comm]; exact hOk_X _ _ x ihc
  have hFsum : taylorShiftHom q φ₀ lam F =
      ∑ d ∈ F.support, MvPolynomial.C (HahnSeries.C (F.coeff d)) *
        taylorShiftHom q φ₀ lam (MvPolynomial.monomial d 1) := by
    conv_lhs => rw [MvPolynomial.as_sum F]
    rw [map_sum]; refine Finset.sum_congr rfl fun d _ => ?_
    rw [show MvPolynomial.monomial d (F.coeff d) = MvPolynomial.C (F.coeff d) *
        MvPolynomial.monomial d 1 by rw [MvPolynomial.C_mul_monomial, mul_one], map_mul]
    simp only [taylorShiftHom, MvPolynomial.aeval_C]; rfl
  refine ⟨fun hφ₀ p => by
    rw [hFsum, MvPolynomial.coeff_sum]
    refine hahn_support_finite_finset_sum _ fun d _ => by
      rw [MvPolynomial.coeff_C_mul]
      exact hahn_support_finite_mul (hahn_C_support_finite _) ((hmon d).1 hφ₀ p),
    fun p e he => by
      rw [hFsum, MvPolynomial.coeff_sum] at he
      obtain ⟨d, hd, he'⟩ := hahn_finset_sum_support_mem _ he
      rw [MvPolynomial.coeff_C_mul] at he'
      have hmul := hahn_mul_support_re_ge
        (hahn_C_support_re_nonneg (F.coeff d)) ((hmon d).2 p) e he'
      have hd_le : ((d.sum (fun _ v => v) : ℕ) : ℝ) ≤ (F.totalDegree : ℝ) := by
        exact_mod_cast MvPolynomial.le_totalDegree hd
      linarith [mul_le_mul_of_nonpos_right hd_le hμ]⟩

private lemma exists_single_of_multiDeg_eq_one' {m : ℕ} {p : Fin m →₀ ℕ} (hp : multiDeg p = 1) :
    ∃ k : Fin m, p = Finsupp.single k 1 := by
  obtain ⟨k, hk⟩ : ∃ k, p k ≠ 0 := by
    by_contra h; push Not at h; exact multiDeg_pos_iff.mp (by omega) (Finsupp.ext h)
  refine ⟨k, Finsupp.ext fun j => ?_⟩
  rw [multiDeg_eq_sum] at hp
  have hpk : p k ≤ 1 := hp ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
  by_cases hjk : j = k
  · subst hjk; simp; omega
  · rw [Finsupp.single_eq_of_ne hjk]
    have := Finset.add_sum_erase Finset.univ (fun i : Fin m => p i) (Finset.mem_univ k)
    have := Finset.single_le_sum (f := fun i : Fin m => p i) (fun _ _ => Nat.zero_le _)
      (Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩)
    omega

private lemma eval_taylorShiftHom_sub_zero {n : ℕ}
    (G : MvPolynomial (Option (Fin (n + 1))) ℂ) (q : ℂ) (φ₀ ψ : HahnSeries ExpKey ℂ) (lam : ℂ) :
    evalQDiffEq G q (φ₀ + zPow lam * ψ) - evalQDiffEq G q φ₀ =
      ∑ p ∈ (taylorShiftHom q φ₀ lam G).support.erase 0,
        (taylorShiftHom q φ₀ lam G).coeff p * ∏ k : Fin (n + 1), dilatationPow q k.val ψ ^ p k := by
  rw [← eval_taylorShiftHom G q φ₀ lam ψ, ← taylorShiftHom_coeff_zero G q φ₀ lam,
    MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  by_cases h0 : (0 : Fin (n + 1) →₀ ℕ) ∈ (taylorShiftHom q φ₀ lam G).support
  · rw [← Finset.add_sum_erase _ _ h0]; simp
  · rw [Finset.erase_eq_of_notMem h0]
    have hc0 : (taylorShiftHom q φ₀ lam G).coeff 0 = 0 := by
      simpa [MvPolynomial.mem_support_iff] using h0
    simp [hc0]

private lemma isGFPS_tail_of_split {φ φ₀ ψ : HahnSeries ExpKey ℂ} {lam : ℂ}
    (hφ_gfps : IsGFPS φ) (hφ : φ = φ₀ + zPow lam * ψ) (hφ₀ : φ₀.support.Finite) : IsGFPS ψ := by
  have hψ : ψ = zPow (-lam) * (φ - φ₀) := by
    rw [hφ, add_sub_cancel_left, ← mul_assoc, ← zPow_add, neg_add_cancel, zPow_zero, one_mul]
  rw [hψ, sub_eq_add_neg]
  exact isGFPS_mul (isGFPS_zPow (-lam)) (isGFPS_add hφ_gfps
    (isGFPS_neg ((isGFPS_iff φ₀).mpr fun _ => hφ₀.subset fun _ he => he.1)))

/-- GGL Lemma 1 (large cutoff): when `Re λ > Re α₀ - deg(F) · min(0, m_min)`, every coefficient
of `taylorRemainder F q φ₀ lam α₀ L` is finitely supported on strictly positive real-part
exponents, so there exist generators `α : Fin s → ℂ` with `Re(α_i) > 0` satisfying
`TaylorExponentsInSemigroup F q φ₀ lam α₀ L α`. -/
theorem ggl_lemma1_large_cutoff {n : ℕ} {F : MvPolynomial (Option (Fin (n + 1))) ℂ}
    {q : ℂ} {φ φ₀ ψ : HahnSeries ExpKey ℂ} {lam α₀ : ℂ} {L : Polynomial ℂ} {m_min : ℝ}
    (hsol : IsFormalSolution F q φ) (hlead : HasLeadingLinearPart F q φ α₀ L)
    (hφ : φ = φ₀ + zPow lam * ψ) (hφ₀ : φ₀.support.Finite)
    (hψ_pos : ∀ e ∈ ψ.support, 0 < (ofExpKey e).re)
    (hm₀ : ∀ e ∈ φ₀.support, m_min ≤ (ofExpKey e).re)
    (hmφ : ∀ e ∈ φ.support, m_min ≤ (ofExpKey e).re)
    (hlam : α₀.re - (F.totalDegree : ℝ) * min 0 m_min < lam.re) :
    ∃ (s : ℕ) (α : Fin s → ℂ), (∀ i, 0 < (α i).re) ∧
      TaylorExponentsInSemigroup F q φ₀ lam α₀ L α := by
  classical
  have hsol' := (isFormalSolution_iff F q φ).mp hsol
  have hlead' := (hasLeadingLinearPart_iff F q φ α₀ L).mp hlead
  set μ : ℝ := min 0 m_min; have hμ : μ ≤ 0 := min_le_left 0 m_min
  have hm₀' : ∀ e ∈ φ₀.support, μ ≤ (ofExpKey e).re := fun e h => (min_le_right 0 _).trans (hm₀ e h)
  have hmφ' : ∀ e ∈ φ.support, μ ≤ (ofExpKey e).re := fun e h => (min_le_right 0 _).trans (hmφ e h)
  have hlam_pos : 0 < lam.re := by
    let k₀ : Fin (n + 1) := ⟨L.natDegree, Nat.lt_succ_of_le hlead'.2.1⟩
    have hcoeff_ne :
        (evalQDiffEq (MvPolynomial.pderiv (some k₀) F) q φ).coeff (toExpKey α₀) ≠ 0 := by
      rw [(hlead'.2.2 k₀).1]; exact Polynomial.leadingCoeff_ne_zero.mpr hlead'.1
    have hre_α₀ := (taylorShiftHom_coeff_support (MvPolynomial.pderiv (some k₀) F) q 0 hμ hmφ').2
      0 (toExpKey α₀) (by rwa [taylorShiftHom_coeff_zero])
    simp only [multiDeg_zero, Nat.cast_zero, zero_mul, zero_add, ofExpKey_toExpKey] at hre_α₀
    have hd : ((MvPolynomial.pderiv (some k₀) F).totalDegree : ℝ) ≤ (F.totalDegree : ℝ) := by
      exact_mod_cast totalDegree_pderiv_le (some k₀) F
    linarith [mul_le_mul_of_nonpos_right hd hμ]
  have hts_supp := taylorShiftHom_coeff_support F q lam hμ hm₀'
  have hts_re : ∀ p, ∀ e ∈ ((taylorShift F q φ₀ lam α₀).coeff p).support,
      ((multiDeg p : ℝ) - 1) * lam.re - α₀.re + (F.totalDegree : ℝ) * μ ≤ (ofExpKey e).re := by
    intro p e he; rw [taylorShift_def, MvPolynomial.coeff_C_mul] at he
    have h := hahn_mul_support_re_ge (zPow_support_re_ge (-(α₀ + lam))) (hts_supp.2 p) e he
    simp only [Complex.neg_re, Complex.add_re] at h; linarith
  let linP : MvPolynomial (Fin (n + 1)) (HahnSeries ExpKey ℂ) :=
    ∑ j : Fin (n + 1),
      MvPolynomial.C (HahnSeries.C (L.coeff j.val * qPow q lam ^ j.val)) * MvPolynomial.X j
  have hlin_single : ∀ k : Fin (n + 1), linP.coeff (Finsupp.single k 1) =
      HahnSeries.C (L.coeff k.val * qPow q lam ^ k.val) := fun k => by
    dsimp only [linP]; rw [MvPolynomial.coeff_sum, Finset.sum_eq_single k (fun j _ hjk => by
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
        ite_eq_right fun h => hjk ((Finsupp.single_left_inj one_ne_zero).mp h), mul_zero])
      (fun h => (h (Finset.mem_univ k)).elim), MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    simp
  have hlin_ne1 : ∀ p : Fin (n + 1) →₀ ℕ, multiDeg p ≠ 1 → linP.coeff p = 0 := fun p hp => by
    dsimp only [linP]; rw [MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun j _ => by
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
        ite_eq_right fun (h : Finsupp.single j 1 = p) => hp (by rw [← h, multiDeg_single]),
        mul_zero]
  set R := taylorRemainder F q φ₀ lam α₀ L
  have hR_eq : ∀ p, R.coeff p = linP.coeff p - (taylorShift F q φ₀ lam α₀).coeff p := fun p => by
    rw [show R = taylorRemainder F q φ₀ lam α₀ L from rfl, taylorRemainder_def,
      MvPolynomial.coeff_sub]
  have hR_fin : ∀ p, (R.coeff p).support.Finite := fun p => by
    rw [hR_eq, sub_eq_add_neg]
    refine hahn_support_finite_add ?_ (by
      rw [HahnSeries.support_neg, taylorShift_def, MvPolynomial.coeff_C_mul]
      exact hahn_support_finite_mul (zPow_support_finite _) (hts_supp.1 hφ₀ p))
    by_cases hp1 : multiDeg p = 1
    · obtain ⟨k, rfl⟩ := exists_single_of_multiDeg_eq_one' hp1
      rw [hlin_single]; exact hahn_C_support_finite _
    · rw [hlin_ne1 p hp1]; simp
  have hprod_psi_pos : ∀ {p : Fin (n + 1) →₀ ℕ}, p ≠ 0 →
      ∀ e ∈ (∏ k : Fin (n + 1), dilatationPow q k.val ψ ^ p k).support, 0 < (ofExpKey e).re := by
    intro p hp
    rw [show (∏ k : Fin (n + 1), dilatationPow q k.val ψ ^ p k) =
        ∏ x ∈ uIndexSet p, dilatationPow q x.1.val ψ by
      rw [uIndexSet_def, Finset.prod_sigma]; exact Finset.prod_congr rfl fun k _ => by
        dsimp only; rw [Finset.prod_const, Finset.card_range]]
    exact hahn_finset_prod_support_re_pos (Finset.card_pos.mp (by
      rw [uIndexSet_card]; exact multiDeg_pos_iff.mpr hp))
      fun x _ => dilatationPow_support_re_pos q hψ_pos x.1.val
  have hdeg1 : ∀ k : Fin (n + 1), ∀ e ∈ (R.coeff (Finsupp.single k 1)).support,
      0 < (ofExpKey e).re := by
    intro k e he
    have hR1 : R.coeff (Finsupp.single k 1) = HahnSeries.C (qPow q lam ^ k.val) *
        (HahnSeries.C (L.coeff k.val) -
          zPow (-α₀) * evalQDiffEq (MvPolynomial.pderiv (some k) F) q φ₀) := by
      rw [hR_eq, hlin_single, taylorShift_coeff_single, map_mul]; ring
    rw [hR1, HahnSeries.C_mul_eq_smul, HahnSeries.mem_support, HahnSeries.coeff_smul,
      smul_eq_mul] at he
    by_contra hle0; push Not at hle0; apply right_ne_zero_of_mul he
    rw [HahnSeries.coeff_sub, HahnSeries.C_apply, HahnSeries.coeff_single, zPow_mul_coeff,
      toExpKey_neg, sub_neg_eq_add]
    set G := MvPolynomial.pderiv (some k) F
    have hdiff_gt : ∀ e₁ ∈ (evalQDiffEq G q φ - evalQDiffEq G q φ₀).support,
        (G.totalDegree : ℝ) * μ + lam.re < (ofExpKey e₁).re := fun e₁ he₁ => by
      rw [hφ, eval_taylorShiftHom_sub_zero] at he₁
      obtain ⟨p, hp, hp_mem⟩ := hahn_finset_sum_support_mem _ he₁
      have hp_ne : p ≠ 0 := (Finset.mem_erase.mp hp).1
      have hp1 : (1 : ℝ) ≤ (multiDeg p : ℝ) := by exact_mod_cast multiDeg_pos_iff.mpr hp_ne
      simpa only [add_zero] using hahn_mul_support_re_gt (fun e₂ he₂ => by
        have := (taylorShiftHom_coeff_support G q lam hμ hm₀').2 p e₂ he₂; nlinarith)
        (hprod_psi_pos hp_ne) e₁ hp_mem
    have hGdeg : α₀.re < (G.totalDegree : ℝ) * μ + lam.re := by
      have hd : (G.totalDegree : ℝ) ≤ (F.totalDegree : ℝ) := by
        exact_mod_cast totalDegree_pderiv_le (some k) F
      linarith [mul_le_mul_of_nonpos_right hd hμ]
    have heq_le : (evalQDiffEq G q φ₀).coeff (e + toExpKey α₀) =
        (evalQDiffEq G q φ).coeff (e + toExpKey α₀) := by
      by_contra hneq
      have hre : (ofExpKey (e + toExpKey α₀)).re ≤ α₀.re := by
        rw [ofExpKey_add, ofExpKey_toExpKey, Complex.add_re]; linarith
      linarith [hdiff_gt (e + toExpKey α₀) (by
        rw [HahnSeries.mem_support, HahnSeries.coeff_sub]; exact sub_ne_zero.mpr (Ne.symm hneq))]
    rw [heq_le]; split_ifs with he0
    · subst he0; rw [zero_add, (hlead'.2.2 k).1, sub_self]
    · rw [zero_sub, neg_eq_zero]; by_contra hnz
      rcases (hlead'.2.2 k).2 (e + toExpKey α₀) hnz with hEq | hGt
      · exact he0 (add_right_cancel (hEq.trans (zero_add (toExpKey α₀)).symm))
      · rw [← ofExpKey_re, ofExpKey_add, ofExpKey_toExpKey, Complex.add_re] at hGt; linarith
  have hdeg2 : ∀ p : Fin (n + 1) →₀ ℕ, 2 ≤ multiDeg p →
      ∀ e ∈ (R.coeff p).support, 0 < (ofExpKey e).re := fun p hp2 e he => by
    rw [hR_eq, hlin_ne1 p (by omega), zero_sub, HahnSeries.support_neg] at he
    have : (2 : ℝ) ≤ (multiDeg p : ℝ) := by exact_mod_cast hp2
    have := hts_re p e he; nlinarith
  have hdeg0 : ∀ e ∈ (R.coeff 0).support, 0 < (ofExpKey e).re := fun e he => by
    rw [hR_eq, hlin_ne1 0 (by simp), zero_sub, HahnSeries.support_neg] at he
    have heval0 : MvPolynomial.aeval (fun k : Fin (n + 1) => dilatationPow q k.val ψ)
        (taylorShift F q φ₀ lam α₀) = 0 := by rw [eval_taylorShift, ← hφ, hsol'.2, mul_zero]
    have hsplit : (taylorShift F q φ₀ lam α₀).coeff 0 =
        -∑ p ∈ (taylorShift F q φ₀ lam α₀).support.erase 0, (taylorShift F q φ₀ lam α₀).coeff p *
          ∏ k : Fin (n + 1), dilatationPow q k.val ψ ^ p k := by
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq'] at heval0
      simp only [Algebra.algebraMap_self, RingHom.id_apply] at heval0
      refine eq_neg_of_add_eq_zero_left ?_
      by_cases h0 : (0 : Fin (n + 1) →₀ ℕ) ∈ (taylorShift F q φ₀ lam α₀).support
      · rw [← heval0, ← Finset.add_sum_erase _ _ h0]; simp
      · rw [Finset.erase_eq_of_notMem h0]
        simpa [show (taylorShift F q φ₀ lam α₀).coeff 0 = 0 by
          simpa [MvPolynomial.mem_support_iff] using h0] using heval0
    rw [hsplit, HahnSeries.support_neg] at he
    obtain ⟨p, hp, hp_mem⟩ := hahn_finset_sum_support_mem _ he
    have hp_ne : p ≠ 0 := (Finset.mem_erase.mp hp).1
    have hcoeff_nn : ∀ e' ∈ ((taylorShift F q φ₀ lam α₀).coeff p).support,
        0 ≤ (ofExpKey e').re := by
      by_cases hp1 : multiDeg p = 1
      · obtain ⟨k, rfl⟩ := exists_single_of_multiDeg_eq_one' hp1
        intro e' he'
        rw [show (taylorShift F q φ₀ lam α₀).coeff (Finsupp.single k 1) =
            HahnSeries.C (L.coeff k.val * qPow q lam ^ k.val) - R.coeff (Finsupp.single k 1) by
          rw [hR_eq, hlin_single]; abel, sub_eq_add_neg] at he'
        rcases HahnSeries.support_add_subset _ _ he' with h1 | h2
        · exact hahn_C_support_re_nonneg _ e' h1
        · rw [HahnSeries.support_neg] at h2; exact (hdeg1 k e' h2).le
      · intro e' he'
        have : (2 : ℝ) ≤ (multiDeg p : ℝ) := by
          exact_mod_cast (by have := multiDeg_pos_iff.mpr hp_ne; omega : 2 ≤ multiDeg p)
        have := hts_re p e' he'; nlinarith
    simpa only [zero_add] using hahn_mul_support_re_gt hcoeff_nn (hprod_psi_pos hp_ne) e hp_mem
  have hall_pos : ∀ p : Fin (n + 1) →₀ ℕ, ∀ e ∈ (R.coeff p).support, 0 < (ofExpKey e).re := by
    intro p; by_cases hp0 : p = 0
    · subst hp0; exact hdeg0
    · by_cases hp1 : multiDeg p = 1
      · obtain ⟨k, rfl⟩ := exists_single_of_multiDeg_eq_one' hp1; exact hdeg1 k
      · exact hdeg2 p (by have := multiDeg_pos_iff.mpr hp0; omega)
  let E : Finset ExpKey := R.support.biUnion fun p => (hR_fin p).toFinset
  let equiv : Fin E.card ≃ E := E.equivFin.symm
  let α : Fin E.card → ℂ := fun i => ofExpKey (equiv i).1
  refine ⟨E.card, α, fun i => by
      obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp (equiv i).2
      exact hall_pos p _ ((hR_fin p).mem_toFinset.mp hp),
    (taylorExponentsInSemigroup_iff ..).mpr fun p => ⟨hR_fin p, fun e he => ?_⟩⟩
  have hpR : p ∈ R.support := by
    rw [MvPolynomial.mem_support_iff]; intro h0; rw [h0, HahnSeries.support_zero] at he; exact he
  let i₀ := equiv.symm ⟨e, Finset.mem_biUnion.mpr ⟨p, hpR, (hR_fin p).mem_toFinset.mpr he⟩⟩
  exact ⟨Finsupp.single i₀ 1, by
      rw [multiDot_single, Nat.cast_one, one_mul]; simp only [α, i₀, Equiv.apply_symm_apply],
    Or.inl (Finsupp.single_ne_zero.mpr one_ne_zero)⟩

/-- GGL Lemma 2: under the hypotheses of `ggl_lemma1_large_cutoff` plus non-resonance on
`ψ.support`, the tail `ψ` lifts to a multivariate formal power series `ψm` with zero constant term
in finitely many generators `α_1, ..., α_s` of positive real part. -/
theorem ggl_lemma2 {n : ℕ} {F : MvPolynomial (Option (Fin (n + 1))) ℂ}
    {q : ℂ} {φ φ₀ ψ : HahnSeries ExpKey ℂ} {lam α₀ : ℂ} {L : Polynomial ℂ} {m_min : ℝ}
    (hsol : IsFormalSolution F q φ) (hlead : HasLeadingLinearPart F q φ α₀ L)
    (hφ : φ = φ₀ + zPow lam * ψ) (hφ₀ : φ₀.support.Finite)
    (hψ_pos : ∀ e ∈ ψ.support, 0 < (ofExpKey e).re)
    (hm₀ : ∀ e ∈ φ₀.support, m_min ≤ (ofExpKey e).re)
    (hmφ : ∀ e ∈ φ.support, m_min ≤ (ofExpKey e).re)
    (hlam : α₀.re - (F.totalDegree : ℝ) * min 0 m_min < lam.re)
    (hnores : ∀ e ∈ ψ.support, L.eval (qPow q lam * qPow q (ofExpKey e)) ≠ 0) :
    ∃ (s : ℕ) (α : Fin s → ℂ) (hα : ∀ i, 0 < (α i).re) (ψm : MvPowerSeries (Fin s) ℂ),
      MvPowerSeries.constantCoeff ψm = 0 ∧ ψ = evalMvPowerSeriesExp α hα ψm := by
  classical
  have hsol' := (isFormalSolution_iff F q φ).mp hsol
  have hlead' := (hasLeadingLinearPart_iff F q φ α₀ L).mp hlead
  obtain ⟨s, α, hα, htaylor⟩ := ggl_lemma1_large_cutoff hsol hlead hφ hφ₀ hψ_pos hm₀ hmφ hlam
  obtain ⟨M, hM, hMeval⟩ := lift_taylorRemainder_to_admissible htaylor
  have hψ_eq : applyLinearOp L q lam ψ = evalGFPSReducedRHS q α M ψ := by
    rw [hMeval ψ]; exact applyLinearOp_eq_eval_taylorRemainder hlead'.2.1 (hφ ▸ hsol'.2)
  have hsemigroup : ∀ e ∈ ψ.support, ∃ m : Fin s →₀ ℕ, m ≠ 0 ∧ multiDot m α = ofExpKey e := by
    by_contra hnot; push Not at hnot
    let B := {e ∈ ψ.support | ∀ m : Fin s →₀ ℕ, m ≠ 0 → multiDot m α ≠ ofExpKey e}
    obtain ⟨e₀, he₀, he₀_min⟩ := exists_min_re_in_subset (B := B)
      (isGFPS_tail_of_split hsol'.1 hφ hφ₀) (fun _ h => h.1)
      (by obtain ⟨e, he, h⟩ := hnot; exact ⟨e, he, h⟩)
    have hlhs_ne : (evalGFPSReducedRHS q α M ψ).coeff e₀ ≠ 0 := by
      rw [← hψ_eq, applyLinearOp_coeff]; exact mul_ne_zero (hnores e₀ he₀.1) he₀.1
    rw [evalGFPSReducedRHS_eq_sum, HahnSeries.coeff_sum] at hlhs_ne
    obtain ⟨d, hd, hd_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hlhs_ne
    rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul] at hd_ne
    have hterm_ne : e₀ - toExpKey (multiDot (zPart d) α) ∈
        (∏ x ∈ uIndexSet (uPart d), dilatationPow q x.1.val ψ).support := by
      have := right_ne_zero_of_mul hd_ne
      rw [zPow_mul_coeff] at this; exact this
    have hprod_decomp : ∀ (S : Finset ((_ : Fin (n + 1)) × ℕ)) (e : ExpKey),
        e ∈ (∏ x ∈ S, dilatationPow q x.1.val ψ).support →
        ∃ f : ((_ : Fin (n + 1)) × ℕ) → ExpKey,
          (∀ x ∈ S, f x ∈ ψ.support) ∧ ∑ x ∈ S, f x = e := by
      intro S; induction S using Finset.induction_on with
      | empty =>
        intro e he; rw [Finset.prod_empty, ← HahnSeries.single_zero_one] at he
        have h0 := Set.mem_singleton_iff.mp (HahnSeries.support_single_subset he)
        exact ⟨fun _ => 0, fun _ h => (Finset.notMem_empty _ h).elim, by simp [h0]⟩
      | insert a t ha ih =>
        intro e he; rw [Finset.prod_insert ha] at he
        rcases Set.mem_add.mp (HahnSeries.support_mul_subset he) with ⟨e₁, he₁, e₂, he₂, rfl⟩
        rw [HahnSeries.mem_support, dilatationPow_coeff] at he₁
        obtain ⟨f, hf_mem, hf_sum⟩ := ih e₂ he₂
        refine ⟨fun x => if x = a then e₁ else f x, fun x hx => ?_, ?_⟩
        · rcases Finset.mem_insert.mp hx with rfl | hx'
          · simpa using right_ne_zero_of_mul he₁
          · dsimp only; rw [ite_eq_right fun (hxa : x = a) => ha (hxa ▸ hx')]; exact hf_mem x hx'
        · rw [Finset.sum_insert ha]; simp only [ite_true]; congr 1; rw [← hf_sum]
          exact Finset.sum_congr rfl fun x hx => ite_eq_right fun (hxa : x = a) => ha (hxa ▸ hx)
    obtain ⟨f, hf_mem, hf_sum⟩ := hprod_decomp (uIndexSet (uPart d)) _ hterm_ne
    have hof_sum : ∀ S : Finset ((_ : Fin (n + 1)) × ℕ),
        ofExpKey (∑ x ∈ S, f x) = ∑ x ∈ S, ofExpKey (f x) := fun S => by
      induction S using Finset.induction_on with
      | empty => simp
      | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ofExpKey_add, ih]
    have hre_total : (ofExpKey e₀).re =
        (multiDot (zPart d) α).re + ∑ y ∈ uIndexSet (uPart d), (ofExpKey (f y)).re := by
      have hsum_e : e₀ = toExpKey (multiDot (zPart d) α) + ∑ y ∈ uIndexSet (uPart d), f y := by
        rw [hf_sum]; abel
      rw [show ofExpKey e₀ = multiDot (zPart d) α + ∑ y ∈ uIndexSet (uPart d), ofExpKey (f y) by
        rw [hsum_e, ofExpKey_add, ofExpKey_toExpKey, hof_sum], Complex.add_re, Complex.re_sum]
    have hf_semi : ∀ x ∈ uIndexSet (uPart d),
        ∃ m : Fin s →₀ ℕ, m ≠ 0 ∧ multiDot m α = ofExpKey (f x) := fun x hx => by
      have hlt : (ofExpKey (f x)).re < (ofExpKey e₀).re := by
        have hnn : 0 ≤ ∑ y ∈ (uIndexSet (uPart d)).erase x, (ofExpKey (f y)).re :=
          Finset.sum_nonneg fun y hy => (hψ_pos (f y) (hf_mem y (Finset.mem_of_mem_erase hy))).le
        rw [← Finset.add_sum_erase _ _ hx] at hre_total
        rcases (isAdmissibleReducedPoly_iff M).mp hM d hd with hz | hu
        · linarith [multiDot_re_pos hα hz]
        · have hcard : 2 ≤ (uIndexSet (uPart d)).card := by rw [uIndexSet_card]; exact hu
          obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hx]; omega :
            0 < ((uIndexSet (uPart d)).erase x).card)
          have hy₀_pos := hψ_pos (f y₀) (hf_mem y₀ (Finset.mem_of_mem_erase hy₀))
          have hy₀_le := Finset.single_le_sum (f := fun y => (ofExpKey (f y)).re)
            (fun y hy => (hψ_pos (f y) (hf_mem y (Finset.mem_of_mem_erase hy))).le) hy₀
          have hz_nn : 0 ≤ (multiDot (zPart d) α).re := by
            rcases eq_or_ne (zPart d) 0 with h0 | h0
            · simp [h0]
            · exact (multiDot_re_pos hα h0).le
          linarith
      by_contra hno; push Not at hno; linarith [he₀_min (f x) ⟨hf_mem x hx, hno⟩]
    let mFn := fun x => if h : x ∈ uIndexSet (uPart d) then (hf_semi x h).choose else 0
    have hmFn : ∀ x (h : x ∈ uIndexSet (uPart d)),
        mFn x ≠ 0 ∧ multiDot (mFn x) α = ofExpKey (f x) :=
      fun x h => by dsimp only [mFn]; split_ifs; exact (hf_semi x h).choose_spec
    let m₀ : Fin s →₀ ℕ := zPart d + ∑ x ∈ uIndexSet (uPart d), mFn x
    have hm₀_ne : m₀ ≠ 0 := by
      rcases (isAdmissibleReducedPoly_iff M).mp hM d hd with hz | hu
      · intro h0; have := congr_arg multiDeg h0; rw [multiDeg_zero, multiDeg_add] at this
        have := multiDeg_pos_iff.mpr hz; omega
      · obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by rw [uIndexSet_card]; omega :
          0 < (uIndexSet (uPart d)).card)
        intro h0
        have hle : mFn x₀ ≤ m₀ :=
          le_add_of_le_right (Finset.single_le_sum (f := mFn) (fun _ _ => zero_le) hx₀)
        rw [h0] at hle; exact (hmFn x₀ hx₀).1 (le_antisymm hle zero_le)
    have hdot_sum : ∀ S : Finset ((_ : Fin (n + 1)) × ℕ),
        multiDot (∑ x ∈ S, mFn x) α = ∑ x ∈ S, multiDot (mFn x) α := fun S => by
      induction S using Finset.induction_on with
      | empty => simp
      | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, multiDot_add, ih]
    exact he₀.2 m₀ hm₀_ne (by
      rw [show m₀ = zPart d + ∑ x ∈ uIndexSet (uPart d), mFn x from rfl, multiDot_add, hdot_sum,
        Finset.sum_congr rfl (fun x hx => (hmFn x hx).2), ← hof_sum, hf_sum,
        ofExpKey_sub, ofExpKey_toExpKey]; ring)
  let rep := fun e => if h : e ∈ ψ.support then (hsemigroup e h).choose else 0
  have hrep : ∀ e (h : e ∈ ψ.support), rep e ≠ 0 ∧ multiDot (rep e) α = ofExpKey e := fun e h => by
    dsimp only [rep]; split_ifs; exact (hsemigroup e h).choose_spec
  let ψm : MvPowerSeries (Fin s) ℂ := fun m =>
    if toExpKey (multiDot m α) ∈ ψ.support ∧ rep (toExpKey (multiDot m α)) = m then
      ψ.coeff (toExpKey (multiDot m α)) else 0
  refine ⟨s, α, hα, ψm, ?_, ?_⟩
  · rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact ite_eq_right fun (h : toExpKey (multiDot 0 α) ∈ ψ.support ∧
      rep (toExpKey (multiDot 0 α)) = 0) => absurd h.2 (hrep _ h.1).1
  · ext e; rw [evalMvPowerSeriesExp_coeff]
    by_cases he : e ∈ ψ.support
    · have hterm : ∀ m ∈ multiDotFiber α hα e,
          MvPowerSeries.coeff m ψm = if m = rep e then ψ.coeff e else 0 := fun m hm => by
        have hdot : toExpKey (multiDot m α) = e := by
          rw [(mem_multiDotFiber α hα e m).mp hm, toExpKey_ofExpKey]
        change (if toExpKey (multiDot m α) ∈ ψ.support ∧
          rep (toExpKey (multiDot m α)) = m then ψ.coeff (toExpKey (multiDot m α)) else 0) = _
        rw [hdot]; split_ifs with h1 h2 h2
        · rfl
        · exact (h2 h1.2.symm).elim
        · exact (h1 ⟨he, h2.symm⟩).elim
        · rfl
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      simp [(mem_multiDotFiber α hα e _).mpr (hrep e he).2]
    · have he0 : ψ.coeff e = 0 := by simpa [HahnSeries.mem_support] using he
      rw [he0]
      symm; refine Finset.sum_eq_zero fun m hm => ?_
      have hdot : toExpKey (multiDot m α) = e := by
        rw [(mem_multiDotFiber α hα e m).mp hm, toExpKey_ofExpKey]
      change (if toExpKey (multiDot m α) ∈ ψ.support ∧ _ then _ else 0) = 0
      rw [hdot]; exact ite_eq_right fun h => (he h.1).elim


end

end Papers.arxiv_2209_09365
