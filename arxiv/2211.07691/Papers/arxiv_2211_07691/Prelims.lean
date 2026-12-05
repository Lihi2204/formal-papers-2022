module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashanth Amireddy, Ankit Garg, Neeraj
   Kayal, Chandan Saha, Bhargav Thankey, "Low-depth arithmetic circuit lower bounds via shifted
   partials", arXiv:2211.07691, https://arxiv.org/abs/2211.07691. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_07691.Defs
public import CslibFrontier.Computability.Circuit.Arithmetic.SetMultilinearLowerBound
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Preliminaries for Low-Depth Arithmetic Circuit Lower Bounds via Shifted Partials

Formalization of Section 2 (`sec_prelim.tex`) and Appendix A.1–A.2 (`app_prelim.tex:1-66`) of
`arXiv:2211.07691`:

- Lemma 2.2 (`lem:binomial-coeffs`, `sec_prelim.tex:36-44`, `app_prelim.tex:4-24`):
  approximations for `M(a, b) = monomialCount a b`.
- Proposition 2.3 (`prop:ders`, `sec_prelim.tex:53-61`): sum and `t`-factor Leibniz product rules
  for iterated partial derivatives.
- Proposition 2.4 (`prop:sub`, `sec_prelim.tex:87-98`): span and dimension bounds for sums and
  pointwise products of polynomial sets.
- Proposition 2.6 (`prop:sub-additive`, `sec_prelim.tex:116-123`): subadditivity of `SP` and `APP`.
- Proposition 2.9 (`clm:prelim`, `sec_prelim.tex:264-272`, `app_prelim.tex:53-66`):
  canonical binary tree properties.
- Lemma 2.12 (`lem:imm-proj`, `sec_prelim.tex:302-308`): projection of `IMM_{n, d}` to `P_w`
  preserving formula product-depth, homogeneity, and UPT structure, plus the counterexample
  for unbalanced words showing the exact `≤ s` bound needs `∑ w = 0` (matching the footnote at
  `sec_prelim.tex:307`).
-/

public section

namespace Papers.arxiv_2211_07691

open MvPolynomial Cslib.Circuits.Arithmetic

/-! ### Lemma 2.2: Approximations for `M(a, b)` -/

section BinomialApprox

/-- Descending factorial identity for `monomialCount a b`:
`monomialCount a b * b! = ∏ j ∈ range b, (a + j)` when `a ≥ 1`. -/
theorem monomialCount_mul_factorial {a : ℕ} (ha : 0 < a) (b : ℕ) :
    monomialCount a b * b.factorial = ∏ j ∈ Finset.range b, (a + j) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [monomialCount_eq_choose] at ih ⊢
    rw [Finset.prod_range_succ, Nat.factorial_succ]
    have hchoose : (a + (b + 1) - 1).choose (b + 1) * (b + 1) =
        (a + b - 1).choose b * (a + b) := by
      have h1 : a + (b + 1) - 1 = a + b := by omega
      have h2 := Nat.add_one_mul_choose_eq (a + b - 1) b
      have h3 : (a + b - 1) + 1 = a + b := by omega
      rw [h1]
      rw [h3] at h2
      linarith
    calc (a + (b + 1) - 1).choose (b + 1) * ((b + 1) * b.factorial)
        = ((a + (b + 1) - 1).choose (b + 1) * (b + 1)) * b.factorial := by ring
      _ = (a + b - 1).choose b * (a + b) * b.factorial := by rw [hchoose]
      _ = ((a + b - 1).choose b * b.factorial) * (a + b) := by ring
      _ = (∏ j ∈ Finset.range b, (a + j)) * (a + b) := by rw [ih]

/-- Step ratio for `monomialCount a (b + c) / monomialCount a b`. -/
theorem monomialCount_add_div_eq_prod {a : ℕ} (ha : 0 < a) (b c : ℕ) :
    (monomialCount a (b + c) : ℝ) / (monomialCount a b : ℝ) =
      ∏ j ∈ Finset.range c, ((a + b + j : ℝ) / (b + j + 1 : ℝ)) := by
  induction c with
  | zero =>
    simp [ne_of_gt (show (0 : ℝ) < monomialCount a b by exact_mod_cast monomialCount_pos ha b)]
  | succ c ih =>
    rw [Finset.prod_range_succ, ← ih]
    have hstep : (monomialCount a (b + c + 1) : ℝ) * (b + c + 1 : ℝ) =
        (monomialCount a (b + c) : ℝ) * (a + b + c : ℝ) := by
      have hnat : monomialCount a (b + c + 1) * (b + c + 1) =
          monomialCount a (b + c) * (a + b + c) := by
        rw [monomialCount_eq_choose, monomialCount_eq_choose]
        have h1 : a + (b + c + 1) - 1 = a + b + c := by omega
        have h2 := Nat.add_one_mul_choose_eq (a + (b + c) - 1) (b + c)
        have h3 : (a + (b + c) - 1) + 1 = a + b + c := by omega
        rw [h1]
        rw [h3] at h2
        linarith
      exact_mod_cast hnat
    have hbc1 : (b + c + 1 : ℝ) ≠ 0 := by positivity
    have hstep' : (monomialCount a (b + c + 1) : ℝ) =
        (monomialCount a (b + c) : ℝ) * ((a + b + c : ℝ) / (b + c + 1 : ℝ)) := by
      field_simp [hbc1]
      linarith
    rw [show b + (c + 1) = b + c + 1 by omega, hstep']
    ring

/-- Ratio identity for `monomialCount c d / monomialCount b d`. -/
theorem monomialCount_var_ratio_eq_prod {b c : ℕ} (hb : 0 < b) (hc : 0 < c) (d : ℕ) :
    (monomialCount c d : ℝ) / (monomialCount b d : ℝ) =
      ∏ j ∈ Finset.range d, ((c + j : ℝ) / (b + j : ℝ)) := by
  have h1 := monomialCount_mul_factorial hc d
  have h2 := monomialCount_mul_factorial hb d
  have hf : (d.factorial : ℝ) ≠ 0 := by positivity
  have hmb : (monomialCount b d : ℝ) ≠ 0 := by exact_mod_cast (monomialCount_pos hb d).ne'
  have h1R : (monomialCount c d : ℝ) * (d.factorial : ℝ) =
      ∏ j ∈ Finset.range d, ((c + j : ℕ) : ℝ) := by
    exact_mod_cast h1
  have h2R : (monomialCount b d : ℝ) * (d.factorial : ℝ) =
      ∏ j ∈ Finset.range d, ((b + j : ℕ) : ℝ) := by
    exact_mod_cast h2
  rw [Finset.prod_div_distrib]
  have hc_cast : (∏ j ∈ Finset.range d, ((c : ℝ) + (j : ℝ))) =
      ∏ j ∈ Finset.range d, ((c + j : ℕ) : ℝ) :=
    Finset.prod_congr rfl fun j _ => by push_cast; rfl
  have hb_cast : (∏ j ∈ Finset.range d, ((b : ℝ) + (j : ℝ))) =
      ∏ j ∈ Finset.range d, ((b + j : ℕ) : ℝ) :=
    Finset.prod_congr rfl fun j _ => by push_cast; rfl
  rw [hc_cast, hb_cast, ← h1R, ← h2R]
  field_simp [hf, hmb]

/-- Elementary factorial lower bound: `(b / e)^b ≤ b!` for all `b : ℕ`. -/
theorem div_exp_pow_le_factorial (b : ℕ) :
    ((b : ℝ) / Real.exp 1) ^ b ≤ (b.factorial : ℝ) := by
  rw [div_pow, ← Real.exp_nat_mul, mul_one, div_le_iff₀ (Real.exp_pos _)]
  have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg b) (b + 1)
  have hterm : (b : ℝ) ^ b / (b.factorial : ℝ) ≤
      ∑ i ∈ Finset.range (b + 1), (b : ℝ) ^ i / (i.factorial : ℝ) :=
    Finset.single_le_sum (f := fun i => (b : ℝ) ^ i / (i.factorial : ℝ))
      (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self b))
  have hle : (b : ℝ) ^ b / (b.factorial : ℝ) ≤ Real.exp b := hterm.trans hsum
  have hf : (0 : ℝ) < b.factorial := by positivity
  rwa [div_le_iff₀ hf, mul_comm] at hle

/-- **Lemma 2.2, Item 1** (`lem:binomial-coeffs`, `sec_prelim.tex:40`, `app_prelim.tex:7-14`):
for positive integers `b ≤ a`, `(a / b)^b ≤ M(a, b) ≤ (6a / b)^b`. -/
theorem monomialCount_bounds {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hba : b ≤ a) :
    ((a : ℝ) / (b : ℝ)) ^ b ≤ (monomialCount a b : ℝ) ∧
      (monomialCount a b : ℝ) ≤ (6 * (a : ℝ) / (b : ℝ)) ^ b := by
  have hprod : (monomialCount a b : ℝ) * (b.factorial : ℝ) =
      ∏ j ∈ Finset.range b, ((a : ℝ) + (j : ℝ)) := by
    have hR : (monomialCount a b : ℝ) * (b.factorial : ℝ) =
        ∏ j ∈ Finset.range b, ((a + j : ℕ) : ℝ) := by
      exact_mod_cast monomialCount_mul_factorial ha b
    simpa [Nat.cast_add] using hR
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb
  constructor
  · rw [div_pow, div_le_iff₀ (pow_pos hb_pos b)]
    have hlow : (a : ℝ) ^ b ≤ ∏ j ∈ Finset.range b, ((a : ℝ) + (j : ℝ)) := by
      calc (a : ℝ) ^ b = ∏ _j ∈ Finset.range b, (a : ℝ) := by
            rw [Finset.prod_const, Finset.card_range]
        _ ≤ ∏ j ∈ Finset.range b, ((a : ℝ) + (j : ℝ)) :=
          Finset.prod_le_prod₀ (fun _ _ => by positivity)
            (fun j _ => by linarith [Nat.cast_nonneg (α := ℝ) j])
    have hfac : (b.factorial : ℝ) ≤ (b : ℝ) ^ b := by exact_mod_cast Nat.factorial_le_pow b
    calc (a : ℝ) ^ b ≤ (monomialCount a b : ℝ) * (b.factorial : ℝ) := by linarith
      _ ≤ (monomialCount a b : ℝ) * (b : ℝ) ^ b :=
        mul_le_mul_of_nonneg_left hfac (Nat.cast_nonneg _)
  · have hup : ∏ j ∈ Finset.range b, ((a : ℝ) + (j : ℝ)) ≤ (2 * (a : ℝ)) ^ b := by
      calc ∏ j ∈ Finset.range b, ((a : ℝ) + (j : ℝ))
          ≤ ∏ _j ∈ Finset.range b, (2 * (a : ℝ)) := by
            refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j hj => ?_
            have hjb : j < b := Finset.mem_range.mp hj
            have : (j : ℝ) ≤ (a : ℝ) := by exact_mod_cast hjb.le.trans hba
            linarith
        _ = (2 * (a : ℝ)) ^ b := by rw [Finset.prod_const, Finset.card_range]
    have hfac := div_exp_pow_le_factorial b
    have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have hdiv : (monomialCount a b : ℝ) ≤ (2 * (a : ℝ)) ^ b / ((b : ℝ) / Real.exp 1) ^ b := by
      rw [le_div_iff₀ (by positivity)]
      calc (monomialCount a b : ℝ) * ((b : ℝ) / Real.exp 1) ^ b
          ≤ (monomialCount a b : ℝ) * (b.factorial : ℝ) :=
            mul_le_mul_of_nonneg_left hfac (Nat.cast_nonneg _)
        _ ≤ (2 * (a : ℝ)) ^ b := by linarith
    refine hdiv.trans ?_
    rw [← div_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ b
    rw [div_div_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hb_pos.le
    nlinarith [Nat.cast_nonneg (α := ℝ) a]

/-- **Lemma 2.2, Item 2** (`lem:binomial-coeffs`, `sec_prelim.tex:41`, `app_prelim.tex:15-19`):
for positive integers `c ≤ b ≤ a`, `(a / (2b))^c ≤ M(a, b + c) / M(a, b) ≤ (2a / b)^c`. -/
theorem monomialCount_ratio_bounds {a b c : ℕ} (hc : 0 < c) (hcb : c ≤ b) (hba : b ≤ a) :
    ((a : ℝ) / (2 * (b : ℝ))) ^ c ≤
        (monomialCount a (b + c) : ℝ) / (monomialCount a b : ℝ) ∧
      (monomialCount a (b + c) : ℝ) / (monomialCount a b : ℝ) ≤
        (2 * (a : ℝ) / (b : ℝ)) ^ c := by
  have ha : 0 < a := lt_of_lt_of_le (lt_of_lt_of_le hc hcb) hba
  have hb : 0 < b := lt_of_lt_of_le hc hcb
  rw [monomialCount_add_div_eq_prod ha b c]
  constructor
  · calc ((a : ℝ) / (2 * (b : ℝ))) ^ c
        = ∏ _j ∈ Finset.range c, ((a : ℝ) / (2 * (b : ℝ))) := by
            rw [Finset.prod_const, Finset.card_range]
      _ ≤ ∏ j ∈ Finset.range c, ((a + b + j : ℝ) / (b + j + 1 : ℝ)) := by
          refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j hj => ?_
          have hjc : j < c := Finset.mem_range.mp hj
          have h1 : (b + j + 1 : ℝ) ≤ 2 * (b : ℝ) := by
            exact_mod_cast (show b + j + 1 ≤ 2 * b by omega)
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) b,
            Nat.cast_nonneg (α := ℝ) j]
  · calc ∏ j ∈ Finset.range c, ((a + b + j : ℝ) / (b + j + 1 : ℝ))
        ≤ ∏ _j ∈ Finset.range c, (2 * (a : ℝ) / (b : ℝ)) := by
          refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j _ => ?_
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hbaR : (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast hba
          nlinarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) b,
            Nat.cast_nonneg (α := ℝ) j]
      _ = (2 * (a : ℝ) / (b : ℝ)) ^ c := by rw [Finset.prod_const, Finset.card_range]

/-- **Lemma 2.2, Item 3** (`lem:binomial-coeffs`, `sec_prelim.tex:42`, `app_prelim.tex:20-23`):
for positive integers `c ≤ b` and any `d : ℕ`, `(c / b)^d ≤ M(c, d) / M(b, d)`. -/
theorem monomialCount_var_ratio_ge {b c : ℕ} (hc : 0 < c) (hcb : c ≤ b) (d : ℕ) :
    ((c : ℝ) / (b : ℝ)) ^ d ≤ (monomialCount c d : ℝ) / (monomialCount b d : ℝ) := by
  have hb : 0 < b := lt_of_lt_of_le hc hcb
  rw [monomialCount_var_ratio_eq_prod hb hc d]
  calc ((c : ℝ) / (b : ℝ)) ^ d
      = ∏ _j ∈ Finset.range d, ((c : ℝ) / (b : ℝ)) := by
          rw [Finset.prod_const, Finset.card_range]
    _ ≤ ∏ j ∈ Finset.range d, ((c + j : ℝ) / (b + j : ℝ)) := by
        refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j _ => ?_
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hcbR : (c : ℝ) ≤ (b : ℝ) := by exact_mod_cast hcb
        nlinarith [Nat.cast_nonneg (α := ℝ) j]

end BinomialApprox

/-! ### Proposition 2.3: Sum and product rules of partial derivatives -/

section DerivativeRules

variable {R : Type*} {σ : Type*} [CommSemiring R]

/-- **Proposition 2.3, Item 1** (`prop:ders`, `sec_prelim.tex:57`): sum rule for iterated partial
derivatives. -/
theorem pderivMultiset_add_poly (X : Multiset σ) (P Q : MvPolynomial σ R) :
    pderivMultiset X (P + Q) = pderivMultiset X P + pderivMultiset X Q :=
  map_add (pderivMultiset X) P Q

/-- Single-variable Leibniz rule for finite products. -/
theorem pderiv_finset_prod {ι : Type*} [DecidableEq ι] (v : σ) (S : Finset ι)
    (Q : ι → MvPolynomial σ R) :
    pderiv v (∏ i ∈ S, Q i) =
      ∑ j ∈ S, (∏ i ∈ S.erase j, Q i) * pderiv v (Q j) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, pderiv_mul, ih, Finset.mul_sum, Finset.sum_insert ha,
      Finset.erase_insert ha, mul_comm (pderiv v (Q a))]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hja : j ≠ a := fun h => ha (h ▸ hj)
    rw [Finset.erase_insert_of_ne hja.symm, Finset.prod_insert (by simp [ha]), mul_assoc]

/-- **Proposition 2.3, Item 2 (function-indexed form)** (`prop:ders`, `sec_prelim.tex:59`,
and Equation (2), `sec_der_structural.tex:34`): for any finite sets `P ⊆ α`, `S ⊆ ι`, and
`μ : α → σ`, the partial derivative `∂_{μ(P)} (∏_{i ∈ S} Q_i)` expands as the sum over all
assignments `f : P → S` of `∏_{i ∈ S} ∂_{μ(f⁻¹(i))} Q_i`. -/
theorem pderivMultiset_finset_prod {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (P : Finset α) (μ : α → σ) (S : Finset ι) (Q : ι → MvPolynomial σ R) :
    pderivMultiset (P.val.map μ) (∏ i ∈ S, Q i) =
      ∑ f ∈ Fintype.piFinset (fun _ : P => S),
        ∏ i ∈ S, pderivMultiset
          ((P.attach.filter fun x => f x = i).val.map (fun x => μ x.1)) (Q i) := by
  induction P using Finset.induction_on with
  | empty =>
    simp only [Finset.empty_val, Multiset.map_zero, pderivMultiset_zero_apply]
    have huniq : Fintype.piFinset (fun _ : (∅ : Finset α) => S) =
        {fun x => (Finset.notMem_empty _ x.2).elim} := by
      ext f
      simp only [Fintype.mem_piFinset, Finset.mem_singleton]
      constructor
      · intro _; ext ⟨x, hx⟩; exact (Finset.notMem_empty x hx).elim
      · rintro rfl ⟨x, hx⟩; exact (Finset.notMem_empty x hx).elim
    rw [huniq, Finset.sum_singleton]
    simp
  | insert a P ha ih =>
    have hval : (insert a P).val.map μ = μ a ::ₘ P.val.map μ := by
      rw [Finset.insert_val, Multiset.ndinsert_of_notMem ha, Multiset.map_cons]
    rw [hval, pderivMultiset_cons_apply, ih, map_sum]
    simp_rw [pderiv_finset_prod]
    rw [Finset.sum_comm]
    let e : ι × (↥P → ι) → (↥(insert a P) → ι) :=
      fun jf x =>
        if hx : x.1 = a then jf.1
        else jf.2 ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hx⟩
    rw [← Finset.sum_product']
    refine Finset.sum_nbij' e
      (fun g => (g ⟨a, Finset.mem_insert_self a P⟩,
        fun x => g ⟨x.1, Finset.mem_insert_of_mem x.2⟩))
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨j, f⟩ h
      simp only [Finset.mem_product, Fintype.mem_piFinset] at h ⊢
      intro x
      dsimp only [e]
      split_ifs
      · exact h.1
      · exact h.2 _
    · intro g hg
      simp only [Finset.mem_product, Fintype.mem_piFinset] at hg ⊢
      exact ⟨hg _, fun x => hg _⟩
    · rintro ⟨j, f⟩ _
      refine Prod.ext (by simp [e]) ?_
      funext ⟨x, hx⟩
      have hxa : x ≠ a := fun h => ha (h ▸ hx)
      simp [e, hxa]
    · intro g _
      funext ⟨x, hx⟩
      dsimp only [e]
      split_ifs with h
      · subst h; rfl
      · rfl
    · rintro ⟨j, f⟩ h
      simp only [Finset.mem_product, Fintype.mem_piFinset] at h
      have hj : j ∈ S := h.1
      rw [← Finset.prod_erase_mul S _ hj]
      congr 1
      · refine Finset.prod_congr rfl fun i hi => ?_
        have hij : i ≠ j := (Finset.mem_erase.mp hi).1
        congr 1
        have hfilt :
            ((insert a P).attach.filter fun x => e (j, f) x = i).val.map (fun x => μ x.1) =
              (P.attach.filter fun x => f x = i).val.map (fun x => μ x.1) := by
          change Multiset.map (μ ∘ Subtype.val) _ = Multiset.map (μ ∘ Subtype.val) _
          rw [← Multiset.map_map, ← Multiset.map_map]
          congr 1
          have h1 :
              ((insert a P).attach.filter fun x => e (j, f) x = i).image Subtype.val =
                (P.attach.filter fun x => f x = i).image Subtype.val := by
            ext x
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and,
              Subtype.exists, exists_and_right, exists_eq_right]
            constructor
            · rintro ⟨hx, hgx⟩
              dsimp only [e] at hgx
              split_ifs at hgx with hxa
              · exact absurd hgx.symm hij
              · exact ⟨(Finset.mem_insert.mp hx).resolve_left hxa, hgx⟩
            · rintro ⟨hx, hfx⟩
              have hxa : x ≠ a := fun h => ha (h ▸ hx)
              exact ⟨Finset.mem_insert_of_mem hx, by simp [e, hxa, hfx]⟩
          have hinj₁ : ∀ s : Finset ↥(insert a P),
              (s.image Subtype.val).val = s.val.map Subtype.val :=
            fun s => Finset.image_val_of_injOn Subtype.val_injective.injOn
          have hinj₂ : ∀ s : Finset ↥P,
              (s.image Subtype.val).val = s.val.map Subtype.val :=
            fun s => Finset.image_val_of_injOn Subtype.val_injective.injOn
          rw [← hinj₁, ← hinj₂, h1]
        rw [hfilt]
      · rw [← pderivMultiset_cons_apply]
        congr 1
        have hfilt :
            ((insert a P).attach.filter fun x => e (j, f) x = j).val.map (fun x => μ x.1) =
              μ a ::ₘ (P.attach.filter fun x => f x = j).val.map (fun x => μ x.1) := by
          have h1 :
              ((insert a P).attach.filter fun x => e (j, f) x = j).image Subtype.val =
                insert a ((P.attach.filter fun x => f x = j).image Subtype.val) := by
            ext x
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and,
              Subtype.exists, exists_and_right, exists_eq_right, Finset.mem_insert]
            constructor
            · rintro ⟨hx, hgx⟩
              dsimp only [e] at hgx
              split_ifs at hgx with hxa
              · exact Or.inl hxa
              · exact Or.inr ⟨hx.resolve_left hxa, hgx⟩
            · rintro (rfl | ⟨hx, hfx⟩)
              · exact ⟨Or.inl rfl, by simp [e]⟩
              · have hxa : x ≠ a := fun h => ha (h ▸ hx)
                exact ⟨Or.inr hx, by simp [e, hxa, hfx]⟩
          have ha' : a ∉ (P.attach.filter fun x => f x = j).image Subtype.val := by
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and,
              Subtype.exists, exists_and_right, exists_eq_right, not_exists]
            intro hx _
            exact ha hx
          have hval1 :
              (((insert a P).attach.filter fun x => e (j, f) x = j).image Subtype.val).val =
                ((insert a P).attach.filter fun x => e (j, f) x = j).val.map Subtype.val :=
            Finset.image_val_of_injOn Subtype.val_injective.injOn
          have hval2 : ((P.attach.filter fun x => f x = j).image Subtype.val).val =
              (P.attach.filter fun x => f x = j).val.map Subtype.val :=
            Finset.image_val_of_injOn Subtype.val_injective.injOn
          change Multiset.map (μ ∘ Subtype.val) _ = μ a ::ₘ Multiset.map (μ ∘ Subtype.val) _
          rw [← Multiset.map_map, ← Multiset.map_map, ← hval1, ← hval2, h1, Finset.insert_val,
            Multiset.ndinsert_of_notMem ha', Multiset.map_cons]
        rw [hfilt]

/-- Ordered partition predicate on `P : Finset α` indexed by `S : Finset ι`:
`κ : ι → Finset α` assigns pairwise disjoint subsets of `P` to `i ∈ S` whose union is `P`
(and `∅` outside `S`). -/
@[expose]
def IsFinsetPartition {α ι : Type*} [DecidableEq α]
    (P : Finset α) (S : Finset ι) (κ : ι → Finset α) : Prop :=
  (∀ i ∉ S, κ i = ∅) ∧
    (S : Set ι).PairwiseDisjoint κ ∧
    S.biUnion κ = P

/-- **Proposition 2.3, Item 2 (partition form)** (`prop:ders`, `sec_prelim.tex:59`,
and Equation (2), `sec_der_structural.tex:34`): `∂_{μ(P)} (∏_{i ∈ S} Q_i)` is the sum over all
ordered partitions `κ : ι → Finset α` of `P` indexed by `S` of `∏_{i ∈ S} ∂_{μ(κ i)} Q_i`. -/
theorem pderivMultiset_finset_prod_partitions {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    [Fintype ι] (P : Finset α) (μ : α → σ) (S : Finset ι) (Q : ι → MvPolynomial σ R)
    [DecidablePred (IsFinsetPartition P S)] :
    pderivMultiset (P.val.map μ) (∏ i ∈ S, Q i) =
      ∑ κ ∈ (Fintype.piFinset (fun _ : ι => P.powerset)).filter (IsFinsetPartition P S),
        ∏ i ∈ S, pderivMultiset ((κ i).val.map μ) (Q i) := by
  classical
  rw [pderivMultiset_finset_prod P μ S Q]
  let toPart : (P → ι) → (ι → Finset α) :=
    fun f i => if i ∈ S then (P.attach.filter fun x => f x = i).image Subtype.val else ∅
  refine Finset.sum_nbij toPart ?_ ?_ ?_ ?_
  · intro f hf
    simp only [Fintype.mem_piFinset] at hf
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_powerset]
    refine ⟨fun i => ?_, ?_, ?_, ?_⟩
    · dsimp only [toPart]
      split_ifs
      · intro x hx
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and,
          Subtype.exists, exists_and_right, exists_eq_right] at hx
        exact hx.1
      · exact Finset.empty_subset P
    · intro i hi; simp [toPart, hi]
    · intro i hi j hj hij
      simp only [Finset.mem_coe] at hi hj
      change Disjoint (toPart f i) (toPart f j)
      rw [Finset.disjoint_left]
      intro x hxi hxj
      simp only [toPart, hi, hj, ↓reduceIte, Finset.mem_image, Finset.mem_filter,
        Finset.mem_attach, true_and, Subtype.exists, exists_and_right, exists_eq_right] at hxi hxj
      exact hij (hxi.2.symm.trans hxj.2)
    · ext x
      simp only [Finset.mem_biUnion, toPart]
      constructor
      · rintro ⟨i, hi, hx⟩
        simp only [hi, ↓reduceIte, Finset.mem_image, Finset.mem_filter, Finset.mem_attach,
          true_and, Subtype.exists, exists_and_right, exists_eq_right] at hx
        exact hx.1
      · intro hx
        refine ⟨f ⟨x, hx⟩, hf ⟨x, hx⟩, ?_⟩
        simp only [hf ⟨x, hx⟩, ↓reduceIte, Finset.mem_image, Finset.mem_filter, Finset.mem_attach,
          true_and, Subtype.exists, exists_and_right, exists_eq_right]
        exact ⟨hx, trivial⟩
  · intro f₁ hf₁ f₂ hf₂ heq
    simp only [Finset.mem_coe, Fintype.mem_piFinset] at hf₁ hf₂
    funext ⟨x, hx⟩
    have hmem : x ∈ toPart f₁ (f₁ ⟨x, hx⟩) := by
      simp only [toPart, hf₁ ⟨x, hx⟩, ↓reduceIte, Finset.mem_image, Finset.mem_filter,
        Finset.mem_attach, true_and, Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨hx, trivial⟩
    rw [heq] at hmem
    simp only [toPart, hf₁ ⟨x, hx⟩, ↓reduceIte, Finset.mem_image, Finset.mem_filter,
      Finset.mem_attach, true_and, Subtype.exists, exists_and_right, exists_eq_right] at hmem
    exact hmem.2.symm
  · intro κ hκ
    simp only [Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_powerset] at hκ
    obtain ⟨_, hzero, hdisj, hunion⟩ := hκ
    have hex : ∀ x : P, ∃ i ∈ S, x.1 ∈ κ i := fun x => by
      have hx : x.1 ∈ S.biUnion κ := hunion.symm ▸ x.2
      exact Finset.mem_biUnion.mp hx
    choose f hfS hfx using hex
    refine ⟨f, by simpa only [Finset.mem_coe, Fintype.mem_piFinset] using hfS, ?_⟩
    funext i
    by_cases hi : i ∈ S
    · ext x
      simp only [toPart, hi, ↓reduceIte, Finset.mem_image, Finset.mem_filter, Finset.mem_attach,
        true_and, Subtype.exists, exists_and_right, exists_eq_right]
      constructor
      · rintro ⟨hx, rfl⟩
        exact hfx ⟨x, hx⟩
      · intro hx
        have hxP : x ∈ P := hunion ▸ Finset.mem_biUnion.mpr ⟨i, hi, hx⟩
        refine ⟨hxP, ?_⟩
        by_contra hne
        exact Finset.disjoint_left.mp (hdisj (hfS ⟨x, hxP⟩) hi hne) (hfx ⟨x, hxP⟩) hx
    · simp [toPart, hi, hzero i hi]
  · intro f _
    refine Finset.prod_congr rfl fun i hi => ?_
    simp only [toPart, hi, ↓reduceIte]
    have hval : ((P.attach.filter fun x => f x = i).image Subtype.val).val =
        (P.attach.filter fun x => f x = i).val.map Subtype.val :=
      Finset.image_val_of_injOn Subtype.val_injective.injOn
    rw [hval, Multiset.map_map]
    rfl

end DerivativeRules

/-! ### Proposition 2.4 & Proposition 2.6: Polynomial subspaces and subadditivity -/

section SubspaceAndSubadditivity

variable {K : Type*} [Field K]

/-- Finite-dimensionality of a binary supremum of finite-dimensional submodules. -/
theorem finiteDimensional_sup {V : Type*} [AddCommGroup V] [Module K V]
    (U W : Submodule K V) [FiniteDimensional K U] [FiniteDimensional K W] :
    FiniteDimensional K ↥(U ⊔ W) := by
  let g : U × W →ₗ[K] V := U.subtype.coprod W.subtype
  have hrange : LinearMap.range g = U ⊔ W := by
    rw [LinearMap.range_coprod, Submodule.range_subtype, Submodule.range_subtype]
  have hfin : Module.Finite K (LinearMap.range g) := inferInstance
  rwa [hrange] at hfin

/-- Subadditivity of `finrank` on binary suprema of finite-dimensional submodules. -/
private theorem finrank_sup_le_add {V : Type*} [AddCommGroup V] [Module K V]
    (U W : Submodule K V) [FiniteDimensional K U] [FiniteDimensional K W] :
    Module.finrank K ↥(U ⊔ W) ≤ Module.finrank K U + Module.finrank K W :=
  Submodule.finrank_add_le_finrank_add_finrank U W

/-- **Proposition 2.4, Item 1** (`prop:sub`, `sec_prelim.tex:91`). -/
theorem zero_mem_span_poly {σ : Type*} (S : Set (MvPolynomial σ K)) :
    (0 : MvPolynomial σ K) ∈ Submodule.span K S :=
  Submodule.zero_mem _

/-- **Proposition 2.4, Item 2** (`prop:sub`, `sec_prelim.tex:92`). -/
theorem finrank_span_poly_le_card {σ : Type*} (S : Finset (MvPolynomial σ K)) :
    Module.finrank K (Submodule.span K (S : Set (MvPolynomial σ K))) ≤ S.card :=
  finrank_span_finset_le_card S

/-- **Proposition 2.4, Item 3** (`prop:sub`, `sec_prelim.tex:93`). -/
theorem finrank_span_poly_mono {σ : Type*} {S T : Set (MvPolynomial σ K)} (hST : S ⊆ T)
    [FiniteDimensional K (Submodule.span K T)] :
    Module.finrank K (Submodule.span K S) ≤ Module.finrank K (Submodule.span K T) :=
  Submodule.finrank_mono (Submodule.span_mono hST)

/-- **Proposition 2.4, Item 4** (`prop:sub`, `sec_prelim.tex:94`): span and dimension
subadditivity for pointwise sums of polynomial sets. -/
theorem span_poly_add_le {σ : Type*} (S T : Set (MvPolynomial σ K)) :
    Submodule.span K { r | ∃ p ∈ S, ∃ q ∈ T, r = p + q } ≤
      Submodule.span K S ⊔ Submodule.span K T := by
  rw [Submodule.span_le]
  rintro r ⟨p, hp, q, hq, rfl⟩
  exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.subset_span hp))
    (Submodule.mem_sup_right (Submodule.subset_span hq))

theorem finrank_span_poly_add_le {σ : Type*} (S T : Finset (MvPolynomial σ K)) :
    Module.finrank K (Submodule.span K ({ r | ∃ p ∈ S, ∃ q ∈ T, r = p + q } :
        Set (MvPolynomial σ K))) ≤
      Module.finrank K (Submodule.span K (S : Set (MvPolynomial σ K))) +
        Module.finrank K (Submodule.span K (T : Set (MvPolynomial σ K))) := by
  set U := Submodule.span K (S : Set (MvPolynomial σ K))
  set W := Submodule.span K (T : Set (MvPolynomial σ K))
  have hU : FiniteDimensional K U := FiniteDimensional.span_of_finite K S.finite_toSet
  have hW : FiniteDimensional K W := FiniteDimensional.span_of_finite K T.finite_toSet
  have hUW : FiniteDimensional K ↥(U ⊔ W) := finiteDimensional_sup U W
  have hle : Submodule.span K ({ r | ∃ p ∈ S, ∃ q ∈ T, r = p + q } : Set (MvPolynomial σ K)) ≤
      U ⊔ W := by
    rw [Submodule.span_le]
    rintro r ⟨p, hp, q, hq, rfl⟩
    exact Submodule.add_mem _
      (Submodule.mem_sup_left (Submodule.subset_span (Finset.mem_coe.mpr hp)))
      (Submodule.mem_sup_right (Submodule.subset_span (Finset.mem_coe.mpr hq)))
  exact (Submodule.finrank_mono hle).trans (finrank_sup_le_add U W)

/-- **Proposition 2.4, Item 5** (`prop:sub`, `sec_prelim.tex:95`):
`dim ⟨S · T⟩ ≤ dim ⟨S⟩ * dim ⟨T⟩`. -/
theorem finrank_span_polySetMul_le {σ : Type*} (S T : Finset (MvPolynomial σ K)) :
    Module.finrank K (Submodule.span K (polySetMul S T : Set (MvPolynomial σ K))) ≤
      Module.finrank K (Submodule.span K (S : Set (MvPolynomial σ K))) *
        Module.finrank K (Submodule.span K (T : Set (MvPolynomial σ K))) := by
  set U := Submodule.span K (S : Set (MvPolynomial σ K))
  set V := Submodule.span K (T : Set (MvPolynomial σ K))
  have hU : FiniteDimensional K U := FiniteDimensional.span_of_finite K S.finite_toSet
  have hV : FiniteDimensional K V := FiniteDimensional.span_of_finite K T.finite_toSet
  let b : U →ₗ[K] V →ₗ[K] MvPolynomial σ K :=
    LinearMap.mk₂ K (fun u v => (u : MvPolynomial σ K) * (v : MvPolynomial σ K))
      (fun u₁ u₂ v => add_mul _ _ _)
      (fun c u v => smul_mul_assoc c _ _)
      (fun u v₁ v₂ => mul_add _ _ _)
      (fun c u v => mul_smul_comm c _ _)
  let f : TensorProduct K U V →ₗ[K] MvPolynomial σ K := TensorProduct.lift b
  have hle : Submodule.span K (polySetMul S T : Set (MvPolynomial σ K)) ≤ LinearMap.range f := by
    rw [Submodule.span_le]
    intro r hr
    rw [Finset.mem_coe, mem_polySetMul_iff] at hr
    obtain ⟨p, hp, q, hq, rfl⟩ := hr
    refine ⟨TensorProduct.tmul K ⟨p, Submodule.subset_span hp⟩ ⟨q, Submodule.subset_span hq⟩, ?_⟩
    simp [f, b]
  have hUV : FiniteDimensional K (TensorProduct K U V) := inferInstance
  have hrg : FiniteDimensional K (LinearMap.range f) := inferInstance
  calc Module.finrank K (Submodule.span K (polySetMul S T : Set (MvPolynomial σ K)))
      ≤ Module.finrank K (LinearMap.range f) := Submodule.finrank_mono hle
    _ ≤ Module.finrank K (TensorProduct K U V) := LinearMap.finrank_range_le f
    _ = Module.finrank K U * Module.finrank K V := Module.finrank_tensorProduct

/-- Finite-dimensionality of a finite supremum of finite-dimensional submodules. -/
theorem finiteDimensional_biSup {ι V : Type*} [AddCommGroup V] [Module K V]
    (s : Finset ι) (W : ι → Submodule K V) [∀ i, FiniteDimensional K (W i)] :
    FiniteDimensional K ↥(⨆ i ∈ s, W i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hbot : (⨆ i ∈ (∅ : Finset ι), W i) = ⊥ := by simp
    rw [hbot]
    infer_instance
  | insert a s _ ih =>
    rw [Finset.iSup_insert]
    exact finiteDimensional_sup (W a) (⨆ i ∈ s, W i)

/-- Helper: `finrank` of a finite supremum of finite-dimensional submodules is at most the sum
of their `finrank`s. -/
theorem finrank_biSup_le_sum {ι V : Type*} [AddCommGroup V] [Module K V]
    (s : Finset ι) (W : ι → Submodule K V) [∀ i, FiniteDimensional K (W i)] :
    Module.finrank K ↥(⨆ i ∈ s, W i) ≤ ∑ i ∈ s, Module.finrank K (W i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hbot : (⨆ i ∈ (∅ : Finset ι), W i) = ⊥ := by simp
    rw [hbot, finrank_bot, Finset.sum_empty]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.iSup_insert]
    have : FiniteDimensional K ↥(⨆ i ∈ s, W i) := finiteDimensional_biSup s W
    exact (finrank_sup_le_add (W a) (⨆ i ∈ s, W i)).trans (Nat.add_le_add_left ih _)

/-- **Proposition 2.6, Item 1** (`prop:sub-additive`, `sec_prelim.tex:120`): subadditivity of
`SP_{k, ℓ}`. -/
theorem shiftedPartialDim_linear_comb_le {n : ℕ} (k ℓ : ℕ) (c₁ c₂ : K)
    (P Q : MvPolynomial (Fin n) K) :
    shiftedPartialDim k ℓ (C c₁ * P + C c₂ * Q) ≤
      shiftedPartialDim k ℓ P + shiftedPartialDim k ℓ Q := by
  have : FiniteDimensional K (shiftedPartialSpace k ℓ P) :=
    finiteDimensional_shiftedPartialSpace k ℓ P
  have : FiniteDimensional K (shiftedPartialSpace k ℓ Q) :=
    finiteDimensional_shiftedPartialSpace k ℓ Q
  have hle : shiftedPartialSpace k ℓ (C c₁ * P + C c₂ * Q) ≤
      shiftedPartialSpace k ℓ P ⊔ shiftedPartialSpace k ℓ Q := by
    rw [shiftedPartialSpace_eq_span, Submodule.span_le]
    intro r hr
    rw [Finset.mem_coe, mem_polySetMul_iff] at hr
    obtain ⟨m, hm, d, hd, rfl⟩ := hr
    rw [mem_pderivSet_iff] at hd
    obtain ⟨X, hX, rfl⟩ := hd
    rw [map_add, ← smul_eq_C_mul, ← smul_eq_C_mul, map_smul, map_smul, mul_add,
      mul_smul_comm, mul_smul_comm]
    refine Submodule.add_mem _ (Submodule.smul_mem _ c₁ ?_) (Submodule.smul_mem _ c₂ ?_)
    · exact Submodule.mem_sup_left (by
        rw [shiftedPartialSpace_eq_span]
        exact Submodule.subset_span (Finset.mem_coe.mpr
          (mem_polySetMul_iff.mpr ⟨m, hm, pderivMultiset X P,
            mem_pderivSet_iff.mpr ⟨X, hX, rfl⟩, rfl⟩)))
    · exact Submodule.mem_sup_right (by
        rw [shiftedPartialSpace_eq_span]
        exact Submodule.subset_span (Finset.mem_coe.mpr
          (mem_polySetMul_iff.mpr ⟨m, hm, pderivMultiset X Q,
            mem_pderivSet_iff.mpr ⟨X, hX, rfl⟩, rfl⟩)))
  simp only [shiftedPartialDim_eq_finrank]
  exact (Submodule.finrank_mono hle).trans (finrank_sup_le_add _ _)

theorem shiftedPartialDim_add_le {n : ℕ} (k ℓ : ℕ) (P Q : MvPolynomial (Fin n) K) :
    shiftedPartialDim k ℓ (P + Q) ≤ shiftedPartialDim k ℓ P + shiftedPartialDim k ℓ Q := by
  simpa using shiftedPartialDim_linear_comb_le k ℓ 1 1 P Q

theorem shiftedPartialDim_zero {n : ℕ} (k ℓ : ℕ) :
    shiftedPartialDim k ℓ (0 : MvPolynomial (Fin n) K) = 0 := by
  rw [shiftedPartialDim_eq_finrank, shiftedPartialSpace_eq_span]
  have hle : Submodule.span K (polySetMul (monomialSet K n ℓ)
      (pderivSet k (0 : MvPolynomial (Fin n) K)) : Set (MvPolynomial (Fin n) K)) ≤ ⊥ := by
    rw [Submodule.span_le]
    intro r hr
    rw [Finset.mem_coe, mem_polySetMul_iff] at hr
    obtain ⟨m, _, d, hd, rfl⟩ := hr
    rw [mem_pderivSet_iff] at hd
    obtain ⟨X, _, rfl⟩ := hd
    simp
  rw [le_bot_iff.mp hle, finrank_bot]

theorem shiftedPartialDim_sum_le {ι : Type*} {n : ℕ} (k ℓ : ℕ) (s : Finset ι)
    (P : ι → MvPolynomial (Fin n) K) :
    shiftedPartialDim k ℓ (∑ i ∈ s, P i) ≤ ∑ i ∈ s, shiftedPartialDim k ℓ (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [shiftedPartialDim_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (shiftedPartialDim_add_le k ℓ _ _).trans (Nat.add_le_add_left ih _)

/-- **Proposition 2.6, Item 2** (`prop:sub-additive`, `sec_prelim.tex:121`): subadditivity of
`APP_{k, n₀}`. -/
theorem affineProjPartialDim_linear_comb_le {n : ℕ} (k n₀ : ℕ) (c₁ c₂ : K)
    (P Q : MvPolynomial (Fin n) K) :
    affineProjPartialDim k n₀ (C c₁ * P + C c₂ * Q) ≤
      affineProjPartialDim k n₀ P + affineProjPartialDim k n₀ Q := by
  rw [affineProjPartialDim_le_iff]
  intro A
  have : FiniteDimensional K (projPartialSpace k A P) :=
    finiteDimensional_projPartialSpace k A P
  have : FiniteDimensional K (projPartialSpace k A Q) :=
    finiteDimensional_projPartialSpace k A Q
  have hle : projPartialSpace k A (C c₁ * P + C c₂ * Q) ≤
      projPartialSpace k A P ⊔ projPartialSpace k A Q := by
    rw [projPartialSpace_eq_span, Submodule.span_le]
    rintro r ⟨d, hd, rfl⟩
    rw [Finset.mem_coe, mem_pderivSet_iff] at hd
    obtain ⟨X, hX, rfl⟩ := hd
    rw [map_add, ← smul_eq_C_mul, ← smul_eq_C_mul, map_smul, map_smul, map_add, map_smul, map_smul]
    refine Submodule.add_mem _ (Submodule.smul_mem _ c₁ ?_) (Submodule.smul_mem _ c₂ ?_)
    · exact Submodule.mem_sup_left (by
        rw [projPartialSpace_eq_span]
        exact Submodule.subset_span
          ⟨pderivMultiset X P, Finset.mem_coe.mpr (mem_pderivSet_iff.mpr ⟨X, hX, rfl⟩), rfl⟩)
    · exact Submodule.mem_sup_right (by
        rw [projPartialSpace_eq_span]
        exact Submodule.subset_span
          ⟨pderivMultiset X Q, Finset.mem_coe.mpr (mem_pderivSet_iff.mpr ⟨X, hX, rfl⟩), rfl⟩)
  calc Module.finrank K (projPartialSpace k A (C c₁ * P + C c₂ * Q))
      ≤ Module.finrank K ↥(projPartialSpace k A P ⊔ projPartialSpace k A Q) :=
        Submodule.finrank_mono hle
    _ ≤ Module.finrank K (projPartialSpace k A P) + Module.finrank K (projPartialSpace k A Q) :=
        finrank_sup_le_add _ _
    _ ≤ affineProjPartialDim k n₀ P + affineProjPartialDim k n₀ Q :=
        Nat.add_le_add (finrank_projPartialSpace_le_app k n₀ A P)
          (finrank_projPartialSpace_le_app k n₀ A Q)

theorem affineProjPartialDim_add_le {n : ℕ} (k n₀ : ℕ) (P Q : MvPolynomial (Fin n) K) :
    affineProjPartialDim k n₀ (P + Q) ≤
      affineProjPartialDim k n₀ P + affineProjPartialDim k n₀ Q := by
  simpa using affineProjPartialDim_linear_comb_le k n₀ 1 1 P Q

theorem affineProjPartialDim_zero {n : ℕ} (k n₀ : ℕ) :
    affineProjPartialDim k n₀ (0 : MvPolynomial (Fin n) K) = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [affineProjPartialDim_le_iff]
  intro A
  have hle : projPartialSpace k A (0 : MvPolynomial (Fin n) K) ≤ ⊥ := by
    rw [projPartialSpace_eq_span, Submodule.span_le]
    rintro r ⟨d, hd, rfl⟩
    rw [Finset.mem_coe, mem_pderivSet_iff] at hd
    obtain ⟨X, _, rfl⟩ := hd
    simp
  rw [le_bot_iff.mp hle, finrank_bot]

theorem affineProjPartialDim_sum_le {ι : Type*} {n : ℕ} (k n₀ : ℕ) (s : Finset ι)
    (P : ι → MvPolynomial (Fin n) K) :
    affineProjPartialDim k n₀ (∑ i ∈ s, P i) ≤ ∑ i ∈ s, affineProjPartialDim k n₀ (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [affineProjPartialDim_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (affineProjPartialDim_add_le k n₀ _ _).trans (Nat.add_le_add_left ih _)

end SubspaceAndSubadditivity

/-! ### Proposition 2.9: Canonical binary trees -/

namespace BinTree

theorem leaves_canon (T : BinTree) : T.canon.leaves = T.leaves := by
  induction T with
  | leaf => rfl
  | node l r ihl ihr =>
    simp only [canon_node]
    split_ifs <;> simp [ihl, ihr, add_comm]

/-- **Proposition 2.9, Item 1 (right-heavy)** (`clm:prelim`, `sec_prelim.tex:268`,
`app_prelim.tex:57`): `canon(T)` is right-heavy. -/
theorem canon_isRightHeavy (T : BinTree) : T.canon.IsRightHeavy := by
  induction T with
  | leaf => trivial
  | node l r ihl ihr =>
    simp only [canon_node]
    split_ifs with h
    · refine ⟨?_, ihr, ihl⟩
      rcases h with hgt | ⟨heq, _⟩ <;> omega
    · refine ⟨?_, ihl, ihr⟩
      push Not at h
      exact h.1

/-- **Proposition 2.9, Item 1 (isomorphism)** (`clm:prelim`, `sec_prelim.tex:268`):
`T` is isomorphic to `canon(T)`. -/
theorem isIso_canon (T : BinTree) : T.IsIso T.canon := by
  induction T with
  | leaf => trivial
  | node l r ihl ihr =>
    simp only [canon_node]
    split_ifs
    · exact Or.inr ⟨ihl, ihr⟩
    · exact Or.inl ⟨ihl, ihr⟩

/-- Explicit isomorphism witness `T ≃ canon(T)`. -/
def isoCanon : (T : BinTree) → Iso T T.canon
  | .leaf => .leaf
  | .node l r => by
    rw [canon_node]
    split_ifs
    · exact .swap (isoCanon l) (isoCanon r)
    · exact .keep (isoCanon l) (isoCanon r)

/-- **Proposition 2.9, Item 2** (`clm:prelim`, `sec_prelim.tex:269`, `app_prelim.tex:59-62`):
`T` and `T'` are isomorphic iff `canon(T) = canon(T')`. -/
theorem isIso_iff_canon_eq {T₁ T₂ : BinTree} : T₁.IsIso T₂ ↔ T₁.canon = T₂.canon := by
  constructor
  · intro h
    induction T₁ generalizing T₂ with
    | leaf => cases T₂ <;> first | rfl | exact h.elim
    | node l₁ r₁ ihl ihr =>
      cases T₂ with
      | leaf => exact h.elim
      | node l₂ r₂ =>
        rcases h with ⟨hl, hr⟩ | ⟨hl, hr⟩
        · simp only [canon_node, ihl hl, ihr hr]
        · have h1 := ihl hl
          have h2 := ihr hr
          simp only [canon_node, h1, h2]
          by_cases hcmp : r₂.canon.leaves > l₂.canon.leaves ∨
              (r₂.canon.leaves = l₂.canon.leaves ∧ r₂.canon.encode > l₂.canon.encode)
          · have hnot : ¬(l₂.canon.leaves > r₂.canon.leaves ∨
                (l₂.canon.leaves = r₂.canon.leaves ∧ l₂.canon.encode > r₂.canon.encode)) := by
              rcases hcmp with hgt | ⟨heq, hgt⟩ <;> omega
            simp only [hcmp, hnot, ↓reduceIte]
          · push Not at hcmp
            by_cases hrev : l₂.canon.leaves > r₂.canon.leaves ∨
                (l₂.canon.leaves = r₂.canon.leaves ∧ l₂.canon.encode > r₂.canon.encode)
            · have hnot : ¬(r₂.canon.leaves > l₂.canon.leaves ∨
                  (r₂.canon.leaves = l₂.canon.leaves ∧ r₂.canon.encode > l₂.canon.encode)) := by
                omega
              simp only [hnot, hrev, ↓reduceIte]
            · push Not at hrev
              have heq_enc : l₂.canon.encode = r₂.canon.encode := by omega
              have heq_tree : l₂.canon = r₂.canon := encode_injective heq_enc
              rw [heq_tree]
  · intro h
    exact isIso_trans (isIso_canon T₁) (h ▸ isIso_symm (isIso_canon T₂))

theorem canon_canon (T : BinTree) : T.canon.canon = T.canon :=
  (isIso_iff_canon_eq.mp (isIso_canon T)).symm

/-- Every valid subtree of a canonical tree is itself canonical (`app_prelim.tex:64`). -/
theorem canon_subtree_of_canon {T : BinTree} (hT : T = T.canon) {p : List Bool}
    (hp : T.ValidPos p) : (T.subtree p).canon = T.subtree p := by
  induction p generalizing T with
  | nil => simpa [subtree_nil] using hT.symm
  | cons b p ih =>
    cases T with
    | leaf => exact hp.elim
    | node l r =>
      have hcanon : (BinTree.node l r).canon = BinTree.node l r := hT.symm
      rw [canon_node] at hcanon
      split_ifs at hcanon with h
      · injection hcanon with h1 h2
        cases b
        · exact ih (by rw [← h1, canon_canon]) hp
        · exact ih (by rw [← h2, canon_canon]) hp
      · injection hcanon with h1 h2
        cases b
        · exact ih (by rw [← h1, canon_canon]) hp
        · exact ih (by rw [← h2, canon_canon]) hp

/-- An explicit isomorphism `φ : Iso T₁ T₂` induces isomorphisms on every valid subtree. -/
theorem Iso.isIso_subtree {T₁ T₂ : BinTree} (φ : Iso T₁ T₂) {p : List Bool}
    (hp : T₁.ValidPos p) : (T₁.subtree p).IsIso (T₂.subtree (φ.mapPos p)) := by
  induction φ generalizing p with
  | leaf =>
    cases p with
    | nil => exact isIso_refl .leaf
    | cons _ _ => exact hp.elim
  | keep fl fr ihl ihr =>
    cases p with
    | nil =>
      exact Or.inl
        ⟨by simpa [subtree_nil, Iso.mapPos_nil] using ihl (p := []) (validPos_nil _),
         by simpa [subtree_nil, Iso.mapPos_nil] using ihr (p := []) (validPos_nil _)⟩
    | cons b p =>
      cases b
      · exact ihl hp
      · exact ihr hp
  | swap fl fr ihl ihr =>
    cases p with
    | nil =>
      exact Or.inr
        ⟨by simpa [subtree_nil, Iso.mapPos_nil] using ihl (p := []) (validPos_nil _),
         by simpa [subtree_nil, Iso.mapPos_nil] using ihr (p := []) (validPos_nil _)⟩
    | cons b p =>
      cases b
      · exact ihl hp
      · exact ihr hp

theorem Iso.validPos_mapPos {T₁ T₂ : BinTree} (φ : Iso T₁ T₂) {p : List Bool}
    (hp : T₁.ValidPos p) : T₂.ValidPos (φ.mapPos p) := by
  induction φ generalizing p with
  | leaf => cases p <;> exact hp
  | keep fl fr ihl ihr =>
    cases p with
    | nil => trivial
    | cons b p => cases b <;> [exact ihl hp; exact ihr hp]
  | swap fl fr ihl ihr =>
    cases p with
    | nil => trivial
    | cons b p => cases b <;> [exact ihl hp; exact ihr hp]

/-- **Proposition 2.9, Item 3** (`clm:prelim`, `sec_prelim.tex:270`, `app_prelim.tex:64`):
for any isomorphism `φ : Iso T T.canon` and any valid node `p` in `T`,
`canon(T_p) = canon(T)_{φ(p)}`. -/
theorem canon_subtree_eq_subtree_mapPos {T : BinTree} (φ : Iso T T.canon) {p : List Bool}
    (hp : T.ValidPos p) :
    (T.subtree p).canon = T.canon.subtree (φ.mapPos p) := by
  have hiso := φ.isIso_subtree hp
  rw [isIso_iff_canon_eq.mp hiso]
  exact canon_subtree_of_canon (canon_canon T).symm (φ.validPos_mapPos hp)

end BinTree

/-! ### Lemma 2.12: Projection from `IMM` to `P_w` and unbalanced-word counterexample -/

section IMMProjection

variable {K : Type*}

/-- Helper: `aeval` by degree-1 homogeneous polynomials preserves `IsHomogeneous d`. -/
theorem isHomogeneous_aeval_degree_one [CommSemiring K] {σ τ : Type*}
    {f : σ → MvPolynomial τ K} (hf : ∀ i, (f i).IsHomogeneous 1) {d : ℕ}
    {P : MvPolynomial σ K} (hP : P.IsHomogeneous d) :
    (aeval f P).IsHomogeneous d := by
  classical
  rw [P.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun m hm => ?_
  rw [aeval_monomial, algebraMap_eq]
  have hdeg : m.degree = d := by
    simpa [Finsupp.degree_eq_weight_one, Pi.one_def] using hP (mem_support_iff.mp hm)
  rw [← hdeg, Finsupp.degree, Finsupp.prod]
  refine IsHomogeneous.C_mul ?_ _
  exact IsHomogeneous.prod m.support (fun i => f i ^ m i) (fun i => m i) fun i _ => by
    simpa [mul_one] using (hf i).pow (m i)

/-- Substituting variables or `0` preserves semantic homogeneity. -/
theorem IsHomogeneousFormula.subst_of_isHomogeneous [CommSemiring K] {n m : ℕ}
    (ρ : Fin n → Option (Fin m)) {F : SPFormula K n} (hF : IsHomogeneousFormula F) :
    IsHomogeneousFormula (SPFormula.subst ρ F) := by
  induction F with
  | input i =>
    rcases h : ρ i with _ | j
    · rw [SPFormula.subst_input, h]; exact isHomogeneousFormula_zero
    · rw [SPFormula.subst_input, h]; exact isHomogeneousFormula_input j
  | gate op args ih =>
    obtain ⟨⟨d, hd⟩, hargs⟩ := hF
    rw [SPFormula.subst_gate]
    refine ⟨⟨d, ?_⟩, fun j => ih j (hargs j)⟩
    rw [← SPFormula.subst_gate, SPFormula.polynomial_subst]
    refine isHomogeneous_aeval_degree_one (fun i => ?_) hd
    rcases ρ i with _ | j
    · exact isHomogeneous_zero _ _ _
    · exact isHomogeneous_X K j

/-- Substituting variables or `0` preserves `IsBinaryMulFormula` and shrinks `parseTrees`. -/
theorem IsBinaryMulFormula.subst {n m : ℕ} (ρ : Fin n → Option (Fin m)) {F : SPFormula K n}
    (hF : IsBinaryMulFormula F) : IsBinaryMulFormula (SPFormula.subst ρ F) := by
  induction F with
  | input i =>
    rcases h : ρ i with _ | j
    · rw [SPFormula.subst_input, h]; intro k; exact k.elim0
    · rw [SPFormula.subst_input, h]; trivial
  | gate op args ih =>
    cases op with
    | const a => exact hF.elim
    | add k c => exact fun j => ih j (hF j)
    | mul k => exact ⟨hF.1, fun j => ih j (hF.2 j)⟩

theorem parseTrees_subst_subset {n m : ℕ} (ρ : Fin n → Option (Fin m)) (F : SPFormula K n) :
    parseTrees (SPFormula.subst ρ F) ⊆ parseTrees F := by
  induction F with
  | input i =>
    rcases h : ρ i with _ | j
    · simp [SPFormula.subst_input, h]
    · simp [SPFormula.subst_input, h]
  | gate op args ih =>
    cases op with
    | const a => simp [SPFormula.subst_gate]
    | add k c =>
      intro T hT
      simp only [SPFormula.subst_gate, parseTrees_add_gate, Finset.mem_biUnion, Finset.mem_univ,
        true_and] at hT ⊢
      obtain ⟨j, hj⟩ := hT
      exact ⟨j, ih j hj⟩
    | mul k =>
      match k, args, ih with
      | 2, args, ih =>
        intro T hT
        simp only [SPFormula.subst_gate, parseTrees_mul_two_gate, Finset.mem_image,
          Finset.mem_product] at hT ⊢
        obtain ⟨⟨T₁, T₂⟩, ⟨h1, h2⟩, rfl⟩ := hT
        exact ⟨⟨T₁, T₂⟩, ⟨ih 0 h1, ih 1 h2⟩, rfl⟩
      | 0, _, _ => simp [SPFormula.subst_gate, parseTrees_mul_ne_two_gate (m := 0) (by decide)]
      | 1, _, _ => simp [SPFormula.subst_gate, parseTrees_mul_ne_two_gate (m := 1) (by decide)]
      | r + 3, _, _ =>
        simp [SPFormula.subst_gate, parseTrees_mul_ne_two_gate (m := r + 3) (by omega)]

theorem IsUPTFormula.subst {n m : ℕ} (ρ : Fin n → Option (Fin m)) {F : SPFormula K n}
    {T : BinTree} (hF : IsUPTFormula F T) :
    IsUPTFormula (SPFormula.subst ρ F) T :=
  ⟨hF.1.subst ρ, hF.2.1, fun P hP => hF.2.2 P (parseTrees_subst_subset ρ F hP)⟩

/-- **Lemma 2.12 (balanced / fixed-sink exact form)** (`lem:imm-proj`, `sec_prelim.tex:302-308`):
given an `h`-unbiased word `w : Fin d → ℤ`, `n ≥ 2 ^ h`, a sink `τ < 2 ^ |∑ w|`, and a formula
`C` computing `IMM_{n, d}` (with variables numbered by `e`), there exists a formula `C'`
computing `wordPoly K w τ` (with variables numbered by `f`) with `C'.productDepth = C.productDepth`
and `C'.nodeCount = C.nodeCount` (hence `≤ C.nodeCount`), preserving homogeneity and UPT with
identical canonical parse tree `T`. When `∑ i, w i = 0`, `wordPoly K w 0 = wordPolyAllSinks K w`. -/
theorem exists_formula_wordPoly_of_imm [CommSemiring K] {n d N : ℕ} [NeZero n]
    {w : Fin d → ℤ} {h : ℕ} (hw : IsUnbiased w h) (hn : 2 ^ h ≤ n) {τ : ℕ}
    (hτ : τ < 2 ^ (∑ i, w i).natAbs) (e : Fin N → Fin d × Fin n × Fin n)
    (f : WordVar w ≃ Fin (Fintype.card (WordVar w)))
    (C : SPFormula K N) (hC : rename e C.polynomial = imm K n d) :
    ∃ C' : SPFormula K (Fintype.card (WordVar w)),
      C'.polynomial = rename f (wordPoly K w τ) ∧
      C'.productDepth ≤ C.productDepth ∧
      C'.nodeCount ≤ C.nodeCount ∧
      (IsHomogeneousFormula C → IsHomogeneousFormula C') ∧
      (∀ T, IsUPTFormula C T → IsUPTFormula C' T) := by
  classical
  let ρ : Fin N → Option (Fin (Fintype.card (WordVar w))) :=
    fun v => (wordSubst w τ n K (e v)).elim (fun x => some (f x)) fun _ => none
  refine ⟨SPFormula.subst ρ C, ?_, by simp, by simp,
    fun hhom => hhom.subst_of_isHomogeneous ρ, fun T hupt => hupt.subst ρ⟩
  rw [← projection_wordSubst_imm hw hn hτ, ← hC, SPFormula.polynomial_subst]
  change _ = ((rename f).comp ((projection (wordSubst w τ n K)).comp (rename e))) C.polynomial
  congr 1
  refine algHom_ext fun v => ?_
  simp only [aeval_X, AlgHom.comp_apply, rename_X, projection_X, ρ]
  rcases hsub : wordSubst w τ n K (e v) with x | a
  · simp
  · simp [wordSubst_eq_inr hsub]

/-- **Lemma 2.12 (balanced word `P_w`, exact size `≤ size(C)`)** (`lem:imm-proj`,
`sec_prelim.tex:302-308`): when `∑ i, w i = 0`, `P_w = wordPolyAllSinks K w` has a formula `C'`
with `productDepth ≤ Δ`, `nodeCount ≤ size(C)`, preserving homogeneity and UPT structure. -/
theorem exists_formula_wordPolyAllSinks_of_imm_balanced [CommSemiring K] {n d N : ℕ} [NeZero n]
    {w : Fin d → ℤ} {h : ℕ} (hw : IsUnbiased w h) (hbal : ∑ i, w i = 0) (hn : 2 ^ h ≤ n)
    (e : Fin N → Fin d × Fin n × Fin n) (f : WordVar w ≃ Fin (Fintype.card (WordVar w)))
    (C : SPFormula K N) (hC : rename e C.polynomial = imm K n d) :
    ∃ C' : SPFormula K (Fintype.card (WordVar w)),
      C'.polynomial = rename f (wordPolyAllSinks K w) ∧
      C'.productDepth ≤ C.productDepth ∧
      C'.nodeCount ≤ C.nodeCount ∧
      (IsHomogeneousFormula C → IsHomogeneousFormula C') ∧
      (∀ T, IsUPTFormula C T → IsUPTFormula C' T) := by
  have hτ : 0 < 2 ^ (∑ i, w i).natAbs := Nat.two_pow_pos _
  obtain ⟨C', hpoly, hpd, hnc, hhom, hupt⟩ :=
    exists_formula_wordPoly_of_imm hw hn hτ e f C hC
  refine ⟨C', ?_, hpd, hnc, hhom, hupt⟩
  have hsum := sum_wordPoly (K := K) (w := w)
  rw [hbal, Int.natAbs_zero, pow_zero, Finset.sum_range_one] at hsum
  rwa [← hsum]

/-- **Lemma 2.12 (general `h`-unbiased word `P_w`, with `2^|∑ w|` size factor)**
(`lem:imm-proj`, `sec_prelim.tex:302-308`, footnote): for any `h`-unbiased `w`, `P_w` has a
formula `C'` of product-depth `≤ C.productDepth` and `nodeCount ≤ 2^|∑ w| * C.nodeCount + 1`,
preserving homogeneity and UPT structure. -/
theorem exists_formula_wordPolyAllSinks_of_imm [CommSemiring K] {n d N : ℕ} [NeZero n]
    {w : Fin d → ℤ} {h : ℕ} (hw : IsUnbiased w h) (hn : 2 ^ h ≤ n)
    (e : Fin N → Fin d × Fin n × Fin n) (f : WordVar w ≃ Fin (Fintype.card (WordVar w)))
    (C : SPFormula K N) (hC : rename e C.polynomial = imm K n d) :
    ∃ C' : SPFormula K (Fintype.card (WordVar w)),
      C'.polynomial = rename f (wordPolyAllSinks K w) ∧
      C'.productDepth ≤ C.productDepth ∧
      C'.nodeCount ≤ 2 ^ (∑ i, w i).natAbs * C.nodeCount + 1 ∧
      (IsHomogeneousFormula C → IsHomogeneousFormula C') ∧
      (∀ T, IsUPTFormula C T → IsUPTFormula C' T) := by
  classical
  set m := 2 ^ (∑ i, w i).natAbs
  let ρ : Fin m → Fin N → Option (Fin (Fintype.card (WordVar w))) :=
    fun τ v => (wordSubst w τ.1 n K (e v)).elim (fun x => some (f x)) fun _ => none
  let C' : SPFormula K (Fintype.card (WordVar w)) :=
    SPFormula.add (fun _ : Fin m => (1 : K)) fun τ => SPFormula.subst (ρ τ) C
  have hsub (τ : Fin m) : (SPFormula.subst (ρ τ) C).polynomial = rename f (wordPoly K w τ.1) := by
    rw [← projection_wordSubst_imm hw hn τ.2, ← hC, SPFormula.polynomial_subst]
    change _ = ((rename f).comp ((projection (wordSubst w τ.1 n K)).comp (rename e))) C.polynomial
    congr 1
    refine algHom_ext fun v => ?_
    simp only [aeval_X, AlgHom.comp_apply, rename_X, projection_X, ρ]
    rcases hsub : wordSubst w τ.1 n K (e v) with x | a
    · simp
    · simp [wordSubst_eq_inr hsub]
  refine ⟨C', ?_, ?_, ?_, ?_, ?_⟩
  · simp only [C', SPFormula.polynomial_add, map_one, one_mul, hsub, ← map_sum]
    rw [← sum_wordPoly (K := K) (w := w), Fin.sum_univ_eq_sum_range]
  · simp only [C', SPFormula.productDepth_add, SPFormula.productDepth_subst]
    exact Finset.sup_le fun _ _ => le_rfl
  · simp only [C', SPFormula.add, Cslib.Circuits.Formula.nodeCount_gate,
      SPFormula.nodeCount_subst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact le_rfl
  · intro hhom
    refine ⟨⟨d, ?_⟩, fun τ => hhom.subst_of_isHomogeneous (ρ τ)⟩
    have hpoly : C'.polynomial = rename f (wordPolyAllSinks K w) := by
      simp only [C', SPFormula.polynomial_add, map_one, one_mul, hsub, ← map_sum]
      rw [← sum_wordPoly (K := K) (w := w), Fin.sum_univ_eq_sum_range]
    rw [hpoly]
    have hsm : ∀ τ : Fin m, (wordPoly K w τ.1).IsHomogeneous d := fun τ => by
      unfold wordPoly
      refine IsHomogeneous.sum _ _ _ fun x _ => ?_
      split_ifs
      · simpa using IsHomogeneous.prod Finset.univ
          (fun i : Fin d => (X ⟨i, x i⟩ : MvPolynomial (WordVar w) K))
          (fun _ => 1) fun i _ => isHomogeneous_X K _
      · exact isHomogeneous_zero _ _ _
    rw [← sum_wordPoly, map_sum]
    refine IsHomogeneous.sum _ _ _ fun τ hτ => ?_
    exact IsHomogeneous.rename_isHomogeneous (hsm ⟨τ, Finset.mem_range.mp hτ⟩)
  · intro T hupt
    refine ⟨fun τ => (hupt.1).subst (ρ τ), hupt.2.1, fun P hP => ?_⟩
    simp only [C', SPFormula.add, parseTrees_add_gate, Finset.mem_biUnion, Finset.mem_univ,
      true_and] at hP
    obtain ⟨τ, hτ⟩ := hP
    exact (hupt.subst (ρ τ)).2.2 P hτ

/-- Helper: `(X i).vars.card ≤ 1` over any commutative semiring. -/
private theorem card_vars_X_le_one [CommSemiring K] {σ : Type*} (i : σ) :
    (X i : MvPolynomial σ K).vars.card ≤ 1 := by
  by_cases hnt : Nontrivial K
  · rw [vars_X]; simp
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have h0 : (X i : MvPolynomial σ K) = 0 := Subsingleton.elim _ _
    simp [h0]

/-- Helper: variables occurring in `F.polynomial` have cardinality at most `F.nodeCount`. -/
theorem card_vars_polynomial_le_nodeCount [CommSemiring K] {n : ℕ} (F : SPFormula K n) :
    F.polynomial.vars.card ≤ F.nodeCount := by
  classical
  induction F with
  | input i =>
    rw [SPFormula.polynomial_input, Cslib.Circuits.Formula.nodeCount_input]
    exact card_vars_X_le_one i
  | gate op args ih =>
    rw [Cslib.Circuits.Formula.nodeCount_gate]
    cases op with
    | const a =>
      simp [SPFormula.polynomial, Cslib.Circuits.Formula.eval, sigmaPiInterpretationWith, vars_C]
    | add m c =>
      have hsub : (SPFormula.add c args).polynomial.vars ⊆
          Finset.univ.biUnion fun j => (SPFormula.polynomial (args j)).vars := by
        rw [SPFormula.polynomial_add]
        refine (vars_sum_subset _ _).trans ?_
        refine Finset.biUnion_mono fun j _ => ?_
        exact (vars_mul _ _).trans (by simp [vars_C])
      calc (SPFormula.add c args).polynomial.vars.card
          ≤ (Finset.univ.biUnion fun j => (SPFormula.polynomial (args j)).vars).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ j, (SPFormula.polynomial (args j)).vars.card := Finset.card_biUnion_le
        _ ≤ ∑ j, (args j).nodeCount := Finset.sum_le_sum fun j _ => ih j
        _ ≤ (∑ j, (args j).nodeCount) + 1 := Nat.le_succ _
    | mul m =>
      have hsub : (SPFormula.mul args).polynomial.vars ⊆
          Finset.univ.biUnion fun j => (SPFormula.polynomial (args j)).vars := by
        rw [SPFormula.polynomial_mul]
        exact vars_prod _
      calc (SPFormula.mul args).polynomial.vars.card
          ≤ (Finset.univ.biUnion fun j => (SPFormula.polynomial (args j)).vars).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ j, (SPFormula.polynomial (args j)).vars.card := Finset.card_biUnion_le
        _ ≤ ∑ j, (args j).nodeCount := Finset.sum_le_sum fun j _ => ih j
        _ ≤ (∑ j, (args j).nodeCount) + 1 := Nat.le_succ _

/-- **Formalization Note #1 counterexample** (`lem:imm-proj`, `sec_prelim.tex:302-308`):
when `∑ i, w i ≠ 0`, the literal bound `size(C') ≤ size(C)` fails for `d = 1`, `h = 1`,
`w = ![1]`, `n = 2`. Here `IMM_{2, 1} = x_{0, 0, 0}` has a homogeneous UPT formula of size `1`
and product-depth `0`, whereas `P_w = y₀ + y₁` depends on `2` distinct variables and therefore
requires `nodeCount ≥ 3 > 1` (confirming the size blow-up noted in the footnote at
`sec_prelim.tex:307` and resolved by `∑ i, w i = 0` in
`exists_formula_wordPolyAllSinks_of_imm_balanced`). -/
theorem imm_proj_size_counterexample [Field K] :
    let w : Fin 1 → ℤ := ![1]
    IsUnbiased w 1 ∧
      2 ^ 1 ≤ 2 ∧
      (∃ C : SPFormula K (1 * (2 * 2)),
        rename (immVarEquiv 2 1) C.polynomial = imm K 2 1 ∧
        C.productDepth = 0 ∧ C.nodeCount = 1 ∧
        IsHomogeneousFormula C ∧ IsUPTFormula C .leaf) ∧
      (∀ (f : WordVar w ≃ Fin (Fintype.card (WordVar w)))
          (C' : SPFormula K (Fintype.card (WordVar w))),
        C'.polynomial = rename f (wordPolyAllSinks K w) → 3 ≤ C'.nodeCount) := by
  classical
  dsimp only
  set w : Fin 1 → ℤ := ![1]
  refine ⟨?_, by norm_num, ?_, ?_⟩
  · intro t ht
    interval_cases t
    · simp
    · simp [w]
  · refine ⟨.input ((immVarEquiv 2 1).symm (0, 0, 0)), ?_, rfl, rfl,
      isHomogeneousFormula_input _,
      ⟨trivial, rfl, fun P hP => by
        simp only [parseTrees_input, Finset.mem_singleton] at hP
        subst hP; rfl⟩⟩
    rw [SPFormula.polynomial_input, rename_X, Equiv.apply_symm_apply]
    simp [imm, immMatrix]
  · intro f C' hC'
    have hvars : 2 ≤ (C'.polynomial.vars).card := by
      let v₀ : WordVar w := ⟨0, ⟨0, by simp [w]⟩⟩
      let v₁ : WordVar w := ⟨0, ⟨1, by simp [w]⟩⟩
      have hv01 : v₀ ≠ v₁ := by decide
      have hfv : f v₀ ≠ f v₁ := f.injective.ne hv01
      have hmem (v : WordVar w) : f v ∈ C'.polynomial.vars := by
        rcases v with ⟨i, β₀⟩
        fin_cases i
        rw [hC', mem_vars_iff_mem_support]
        refine ⟨Finsupp.single (f ⟨0, β₀⟩) 1, ?_, by simp⟩
        have hmap : Finsupp.mapDomain f (Finsupp.single (⟨0, β₀⟩ : WordVar w) 1) =
            Finsupp.single (f ⟨0, β₀⟩) 1 := by simp
        rw [mem_support_iff, ← hmap, coeff_rename_mapDomain _ f.injective]
        have hwp : (wordPolyAllSinks K w).coeff (Finsupp.single (⟨0, β₀⟩ : WordVar w) 1) = 1 := by
          rw [wordPolyAllSinks, coeff_sum]
          let x₀ : WordChoice w := fun j => Fin.cases β₀ (fun k => k.elim0) j
          have hsingle : Finsupp.single (⟨0, β₀⟩ : WordVar w) 1 = wordMono x₀ := by
            ext ⟨j, β⟩
            fin_cases j
            simp only [wordMono_apply, x₀, Finsupp.single_apply]
            by_cases hβ : β₀ = β
            · subst hβ; simp
            · have hvne : (⟨0, β₀⟩ : WordVar w) ≠ ⟨0, β⟩ := fun h => hβ (by simpa using h)
              simp [hvne, hβ]
          rw [Finset.sum_eq_single x₀]
          · have hrest : (wordRest w x₀).isSome = true := by
              unfold wordRest wordRestAt prefixRest
              simp [wordStringVal, wordStringLen, wordSeq, w]
              omega
            simp only [hrest, ↓reduceIte, prod_X_eq_monomial, hsingle, coeff_monomial]
          · intro x _ hx
            split_ifs
            · rw [prod_X_eq_monomial, coeff_monomial]
              refine ite_eq_right fun heq => ?_
              exact absurd (wordMono_injective (heq.trans hsingle)) hx
            · simp
          · simp
        rw [hwp]
        exact one_ne_zero
      have hsub : ({f v₀, f v₁} : Finset _) ⊆ C'.polynomial.vars := by
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl <;> exact hmem _
      have h2 : ({f v₀, f v₁} : Finset _).card = 2 := Finset.card_pair hfv
      calc 2 = ({f v₀, f v₁} : Finset _).card := h2.symm
        _ ≤ C'.polynomial.vars.card := Finset.card_le_card hsub
    cases C' with
    | input i =>
      have := card_vars_X_le_one (K := K) i
      rw [SPFormula.polynomial_input] at hvars
      omega
    | gate op args =>
      rw [Cslib.Circuits.Formula.nodeCount_gate]
      cases op with
      | const a =>
        simp [SPFormula.polynomial, Cslib.Circuits.Formula.eval,
          sigmaPiInterpretationWith, vars_C] at hvars
      | add m c =>
        have hsub : (SPFormula.add c args).polynomial.vars ⊆
            Finset.univ.biUnion fun j => (SPFormula.polynomial (args j)).vars := by
          rw [SPFormula.polynomial_add]
          exact (vars_sum_subset _ _).trans (Finset.biUnion_mono fun j _ =>
            (vars_mul _ _).trans (by simp [vars_C]))
        have h2 : 2 ≤ ∑ j, (args j).nodeCount := by
          calc 2 ≤ (SPFormula.add c args).polynomial.vars.card := hvars
            _ ≤ (Finset.univ.biUnion fun j => (SPFormula.polynomial (args j)).vars).card :=
              Finset.card_le_card hsub
            _ ≤ ∑ j, (SPFormula.polynomial (args j)).vars.card := Finset.card_biUnion_le
            _ ≤ ∑ j, (args j).nodeCount := Finset.sum_le_sum fun j _ =>
              card_vars_polynomial_le_nodeCount (args j)
        omega
      | mul m =>
        have hsub : (SPFormula.mul args).polynomial.vars ⊆
            Finset.univ.biUnion fun j => (SPFormula.polynomial (args j)).vars := by
          rw [SPFormula.polynomial_mul]
          exact vars_prod _
        have h2 : 2 ≤ ∑ j, (args j).nodeCount := by
          calc 2 ≤ (SPFormula.mul args).polynomial.vars.card := hvars
            _ ≤ (Finset.univ.biUnion fun j => (SPFormula.polynomial (args j)).vars).card :=
              Finset.card_le_card hsub
            _ ≤ ∑ j, (SPFormula.polynomial (args j)).vars.card := Finset.card_biUnion_le
            _ ≤ ∑ j, (args j).nodeCount := Finset.sum_le_sum fun j _ =>
              card_vars_polynomial_le_nodeCount (args j)
        omega

end IMMProjection

end Papers.arxiv_2211_07691
