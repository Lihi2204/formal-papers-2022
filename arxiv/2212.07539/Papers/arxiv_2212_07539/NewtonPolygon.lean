module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Cullinan, "On the Irreducibility of
   the Krawtchouck Polynomials", arXiv:2212.07539, https://arxiv.org/abs/2212.07539. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
public import Papers.arxiv_2212_07539.Defs
public import TauCeti.NumberTheory.NewtonPolygon.Basic
public import TauCeti.NumberTheory.NewtonPolygon.Slopes
public import TauCeti.NumberTheory.Padics.LogGauge

import Mathlib.Data.Nat.Digits.Lemmas
import TauCeti.Analysis.Convex.Sequence.Face
import TauCeti.Data.Nat.BitIndices
import TauCeti.NumberTheory.NewtonPolygon.Irreducible
import TauCeti.RingTheory.Polynomial.Pochhammer
import TauCeti.RingTheory.Valuation.AddValuation

/-!
# Newton Polygons and Prime-Power Irreducibility of Binary Krawtchouk Polynomials

Formalizes reflected `p`-adic Newton polygons on `ℚ[X]`, Legendre's factorial valuation formula,
degree-based `2`-adic Newton polygons, `K_{19}^{(19)}(x)`, the `2`-adic Newton polygon theorem
for `K_n^{(t)}(x)`, and `2`-Eisenstein irreducibility for `n = 2^k` under standard Lean axioms.

## Main declarations

* `padicAddValuation`, `twoAdicValuation`, `cullinanNewtonPolygon`, `cullinanNewtonSlopes`,
  `sub_one_mul_padicValNat_factorial_eq_sub_sum_digits`, `padicValRat_factorial_eq_div`,
  `padicValNat_two_factorial`, `binaryExponents`, `first_binaryExponent_eq_padicValNat`,
  `IsDegreeBasedTwoAdicNewtonPolygon`, `cullinanNewtonPolygon_binaryKrawtchouk_break`,
  `isDegreeBasedTwoAdicNewtonPolygon_binaryKrawtchouk`, `example_binaryKrawtchouk_19_valuations`,
  `example_binaryKrawtchouk_19_breaks`, `isDegreeBasedTwoAdicNewtonPolygon_binaryKrawtchouk_19`,
  `twoLocToRat`, `exists_reverse_lift_isEisensteinAt_binaryKrawtchouk_two_pow`,
  `irreducible_binaryKrawtchouk_two_pow`.

## Source correspondence
Formalizes John Cullinan, *"On the Irreducibility of the Krawtchouck Polynomials"*
(`arXiv:2212.07539v1`, `main.tex`), Secs. 1.2, 2, 3: Eqs. `(2.0.3)`–
`(2.0.4)`, Ex. `1.2.1`, Thm. `1.2.2` (`Ring.choose (t - s) (n - s)` kept in sum), Cor. `1.2.3`.
-/

public section

namespace Papers.arxiv_2212_07539

open Finset Polynomial TauCeti
attribute [local instance] TauCeti.moduleNNRat

/-! ### Additive `p`-Adic Valuation and Reflected Newton Polygons -/

/-- The additive `p`-adic valuation on `ℚ` taking values in `WithTop ℝ`. -/
noncomputable def padicAddValuation (p : ℕ) [Fact p.Prime] : AddValuation ℚ (WithTop ℝ) :=
  (TauCeti.padicRealValuation p).comap (algebraMap ℚ ℚ_[p])
/-- Definitional characterization of `padicAddValuation`. -/
theorem padicAddValuation_def (p : ℕ) [Fact p.Prime] :
    padicAddValuation p = (TauCeti.padicRealValuation p).comap (algebraMap ℚ ℚ_[p]) := by rfl
/-- Evaluation of `padicAddValuation p` on a rational number `q`. -/
@[simp] theorem padicAddValuation_apply (p : ℕ) [Fact p.Prime] (q : ℚ) :
    padicAddValuation p q = TauCeti.padicRealValuation p (q : ℚ_[p]) :=
  padicAddValuation_def p ▸ rfl
/-- The additive `2`-adic valuation on `ℚ` taking values in `WithTop ℝ`. -/
noncomputable def twoAdicValuation : AddValuation ℚ (WithTop ℝ) := padicAddValuation 2
/-- Definitional characterization of `twoAdicValuation`. -/
theorem twoAdicValuation_def : twoAdicValuation = padicAddValuation 2 := by rfl
/-- On any nonzero rational `q`, `padicAddValuation p q` equals `padicValRat p q`. -/
theorem padicAddValuation_eq_padicValRat (p : ℕ) [Fact p.Prime] {q : ℚ} (hq : q ≠ 0) :
    padicAddValuation p q = ((padicValRat p q : ℝ) : WithTop ℝ) := by
  rw [padicAddValuation_apply, TauCeti.padicRealValuation_eq_map,
    Padic.addValuation.apply (Rat.cast_ne_zero.mpr hq), Padic.valuation_ratCast, WithTop.map_coe]
private theorem twoAdicValuation_eq_padicValRat {q : ℚ} (hq : q ≠ 0) :
    twoAdicValuation q = ((padicValRat 2 q : ℝ) : WithTop ℝ) :=
  twoAdicValuation_def ▸ padicAddValuation_eq_padicValRat 2 hq
private theorem exists_int_padicAddValuation (p : ℕ) [Fact p.Prime] {q : ℚ} (hq : q ≠ 0) :
    ∃ z : ℤ, padicAddValuation p q = ↑(z : ℝ) := ⟨_, padicAddValuation_eq_padicValRat p hq⟩
/-- `padicAddValuation p q = ⊤` if and only if `q = 0`. -/
theorem padicAddValuation_eq_top_iff (p : ℕ) [Fact p.Prime] {q : ℚ} :
    padicAddValuation p q = ⊤ ↔ q = 0 :=
  ⟨AddValuation.eq_zero_of_eq_top_of_forall_ne_zero (fun _ ↦ exists_int_padicAddValuation p) q,
    fun h ↦ by simp [h]⟩
private theorem twoAdicValuation_eq_top_iff {q : ℚ} : twoAdicValuation q = ⊤ ↔ q = 0 := by
  rw [twoAdicValuation_def, padicAddValuation_eq_top_iff]
private theorem padicAddValuation_intCast_nonneg (p : ℕ) [Fact p.Prime] (z : ℤ) :
    0 ≤ padicAddValuation p (z : ℚ) := by
  rcases eq_or_ne z 0 with rfl | hz; · simp
  rw [padicAddValuation_eq_padicValRat p (Int.cast_ne_zero.mpr hz), padicValRat.of_int]
  exact WithTop.coe_le_coe.mpr (by exact_mod_cast Nat.zero_le (padicValInt p z))
/-- The reflected `p`-adic Newton polygon of `f ∈ ℚ[X]` on `(n - j, v_p(a_j))`. -/
noncomputable def cullinanNewtonPolygon (p : ℕ) [Fact p.Prime] (f : ℚ[X]) : ℕ → WithTop ℝ :=
  f.reverse.newtonPolygon (padicAddValuation p)
/-- Definitional expansion of `cullinanNewtonPolygon`. -/
theorem cullinanNewtonPolygon_def (p : ℕ) [Fact p.Prime] (f : ℚ[X]) : cullinanNewtonPolygon p f =
    (reflect f.natDegree f).newtonPolygon (padicAddValuation p) := by rfl
/-- Explicit reflection formula relating `cullinanNewtonPolygon p f` to `f.newtonPolygon`. -/
@[simp] theorem cullinanNewtonPolygon_apply (p : ℕ) [Fact p.Prime] (f : ℚ[X]) (u : ℕ) :
    cullinanNewtonPolygon p f u =
      if u ≤ f.natDegree then f.newtonPolygon (padicAddValuation p) (f.natDegree - u) else ⊤ :=
  congrFun (f.newtonPolygon_reverse (padicAddValuation p)) u
/-- The slope multiset of the reflected `p`-adic Newton polygon of `f ∈ ℚ[X]`. -/
noncomputable def cullinanNewtonSlopes (p : ℕ) [Fact p.Prime] (f : ℚ[X]) : Multiset ℝ :=
  f.reverse.newtonSlopes (padicAddValuation p)
/-- Definitional expansion of `cullinanNewtonSlopes`. -/
theorem cullinanNewtonSlopes_def (p : ℕ) [Fact p.Prime] (f : ℚ[X]) : cullinanNewtonSlopes p f =
    (reflect f.natDegree f).newtonSlopes (padicAddValuation p) := by rfl
/-- `cullinanNewtonSlopes p f` negates `f.newtonSlopes (padicAddValuation p)`. -/
@[simp] theorem cullinanNewtonSlopes_eq_map_neg (p : ℕ) [Fact p.Prime] (f : ℚ[X]) :
    cullinanNewtonSlopes p f = (f.newtonSlopes (padicAddValuation p)).map Neg.neg :=
  f.newtonSlopes_reverse (padicAddValuation p)

/-! ### Legendre's Formula for the `p`-Adic Valuation of Factorials -/
/-- Multiplicative form of Legendre's formula `(p - 1) v_p(n!) = n - ∑ c_j` in base `p`. -/
theorem sub_one_mul_padicValNat_factorial_eq_sub_sum_digits (p : ℕ) [hp : Fact p.Prime] (n : ℕ) :
    (p - 1) * padicValNat p n.factorial = n - (Nat.digits p n).sum :=
  Nat.padicValNat_def.symm ▸ hp.out.sub_one_mul_multiplicity_factorial
/-- Rational division form of Legendre's formula `v_p(n!) = (n - ∑ c_j) / (p - 1)`. -/
theorem padicValRat_factorial_eq_div (p : ℕ) [hp : Fact p.Prime] (n : ℕ) :
    (padicValRat p (n.factorial : ℚ) : ℚ) =
      ((n : ℚ) - ((Nat.digits p n).sum : ℚ)) / ((p : ℚ) - 1) := by
  have hcast : (((p - 1) * padicValNat p n.factorial : ℕ) : ℚ) = ↑(n - (Nat.digits p n).sum) := by
    exact_mod_cast sub_one_mul_padicValNat_factorial_eq_sub_sum_digits p n
  rw [padicValRat.of_nat, ← Nat.padicValNat_def,
    eq_div_iff (sub_ne_zero.mpr (by exact_mod_cast hp.out.one_lt.ne')), mul_comm]
  rwa [Nat.cast_mul, Nat.cast_sub hp.out.one_lt.le, Nat.cast_sub (Nat.digit_sum_le p n),
    Nat.cast_one] at hcast
/-- Base-`2` specialization of Legendre's formula: `v_2(n!) = n - s_2(n)`. -/
theorem padicValNat_two_factorial (n : ℕ) :
    padicValNat 2 n.factorial = n - (Nat.digits 2 n).sum := by
  simpa using sub_one_mul_padicValNat_factorial_eq_sub_sum_digits 2 n

/-! ### Binary Exponents and Degree-Based `2`-Adic Newton Polygons -/
/-- The finite set of `2`-adic bit positions `e` in the binary expansion `n = ∑ 2^e`. -/
def binaryExponents (n : ℕ) : Finset ℕ := (Finset.range n).filter (fun e ↦ n.testBit e)
/-- Definitional characterization of `binaryExponents`. -/
theorem binaryExponents_def (n : ℕ) :
    binaryExponents n = (Finset.range n).filter (fun e ↦ n.testBit e) := by rfl
/-- Membership in `binaryExponents n` holds if and only if bit `e` of `n` is `1`. -/
@[simp] theorem mem_binaryExponents_iff {n e : ℕ} :
    e ∈ binaryExponents n ↔ n.testBit e = true := by
  rw [binaryExponents_def, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Nat.lt_two_pow_self.trans_le (Nat.ge_two_pow_of_testBit h), h⟩⟩
private theorem binaryExponents_eq_bitIndices (n : ℕ) :
    binaryExponents n = n.bitIndices.toFinset := by ext e; simp [Nat.mem_bitIndices]
private theorem sum_two_pow_binaryExponents (n : ℕ) : ∑ e ∈ binaryExponents n, 2 ^ e = n :=
  binaryExponents_eq_bitIndices n ▸ Finset.sum_toFinset_bitIndices_two_pow n
private theorem padicValNat_two_eq_of_odd {m v q : ℕ} (hm : m = 2 ^ v * (2 * q + 1)) :
    padicValNat 2 m = v := by
  rw [Nat.padicValNat_def, hm]; refine multiplicity_eq_of_dvd_of_not_dvd (dvd_mul_right _ _) ?_
  change ¬ 2 ^ (v + 1) ∣ 2 ^ v * (2 * q + 1); rw [pow_succ, mul_dvd_mul_iff_left (by positivity)]
  omega
/-- If `n = ∑ i, 2 ^ j i` with `StrictMono j` and `0 < k`, then `j ⟨0, hk⟩ = padicValNat 2 n`. -/
theorem first_binaryExponent_eq_padicValNat {k n : ℕ} (hk : 0 < k) {j : Fin k → ℕ}
    (hj : StrictMono j) (hn : n = ∑ i : Fin k, 2 ^ j i) : j ⟨0, hk⟩ = padicValNat 2 n := by
  let i₀ : Fin k := ⟨0, hk⟩
  have hle (i : Fin k) : j i₀ ≤ j i := hj.monotone (show i₀ ≤ i from Nat.zero_le i.val)
  rcases Finset.dvd_sum (s := Finset.univ.erase i₀) (f := fun i ↦ 2 ^ (j i - j i₀)) (fun i hi ↦
    dvd_pow_self 2 (Nat.sub_pos_of_lt (hj (lt_of_le_of_ne (show i₀ ≤ i from Nat.zero_le i.val)
      (Finset.mem_erase.mp hi).1.symm))).ne') with ⟨q, hq⟩
  refine (padicValNat_two_eq_of_odd (q := q) ?_).symm
  rw [hn, ← Finset.add_sum_erase Finset.univ (2 ^ j ·) (Finset.mem_univ i₀),
    show 2 * q + 1 = 1 + 2 * q by ring, ← hq, mul_add, mul_one, Finset.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by rw [← pow_add, Nat.add_sub_of_le (hle i)])
/-- Nonzero `f ∈ ℚ[X]` has a *degree-based* `2`-adic Newton polygon when its slopes are `-2^{-e}`
with multiplicity `2^e` over the binary exponents `e` of `f.natDegree`. -/
def IsDegreeBasedTwoAdicNewtonPolygon (f : ℚ[X]) : Prop :=
  f ≠ 0 ∧ cullinanNewtonSlopes 2 f =
    ∑ e ∈ binaryExponents f.natDegree, Multiset.replicate (2 ^ e) (-(2 ^ e : ℝ)⁻¹)
/-- Definitional expansion of `IsDegreeBasedTwoAdicNewtonPolygon`. -/
theorem isDegreeBasedTwoAdicNewtonPolygon_def (f : ℚ[X]) :
    IsDegreeBasedTwoAdicNewtonPolygon f ↔ f ≠ 0 ∧ cullinanNewtonSlopes 2 f =
      ∑ e ∈ binaryExponents f.natDegree, Multiset.replicate (2 ^ e) (-(2 ^ e : ℝ)⁻¹) := by rfl
/-- Characterization of `IsDegreeBasedTwoAdicNewtonPolygon f` via `StrictMono j`. -/
theorem isDegreeBasedTwoAdicNewtonPolygon_iff_of_strictMono {f : ℚ[X]} {k : ℕ} {j : Fin k → ℕ}
    (hj : StrictMono j) (hn : f.natDegree = ∑ i : Fin k, 2 ^ j i) :
    IsDegreeBasedTwoAdicNewtonPolygon f ↔ f ≠ 0 ∧ cullinanNewtonSlopes 2 f =
      ∑ i : Fin k, Multiset.replicate (2 ^ j i) (-(2 ^ j i : ℝ)⁻¹) := by
  rw [isDegreeBasedTwoAdicNewtonPolygon_def, show binaryExponents f.natDegree =
    Finset.univ.image j by rw [binaryExponents_eq_bitIndices, hn, ← Finset.sum_image
      (fun _ _ _ _ h ↦ hj.injective h), Finset.toFinset_bitIndices_sum_two_pow],
    Finset.sum_image fun _ _ _ _ h ↦ hj.injective h]
private abbrev prefixPowSum {k : ℕ} (j : Fin k → ℕ) (r : ℕ) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.val < r), 2 ^ j i
private theorem cullinanNewtonPolygon_eq_and_isDegreeBased_of_bounds {f : ℚ[X]} (hf : f ≠ 0)
    {k : ℕ} {j : Fin k → ℕ} (hj : StrictMono j) (hn : f.natDegree = ∑ i : Fin k, 2 ^ j i)
    (hvert : ∀ r ≤ k, twoAdicValuation (f.coeff (f.natDegree - prefixPowSum j r)) =
      ((k - r : ℕ) : WithTop ℝ))
    (hinter : ∀ (r : Fin k) (u : ℕ), prefixPowSum j r.val < u → u < prefixPowSum j (r.val + 1) →
      ((k - r.val : ℕ) : WithTop ℝ) ≤ twoAdicValuation (f.coeff (f.natDegree - u))) :
    (∀ r ≤ k, cullinanNewtonPolygon 2 f (prefixPowSum j r) = ((k - r : ℕ) : WithTop ℝ)) ∧
      IsDegreeBasedTwoAdicNewtonPolygon f := by
  classical
  let useq := prefixPowSum j; have huseq_0 : useq 0 = 0 := by simp [useq, prefixPowSum]
  have hflt (r : Fin k) : Finset.univ.filter (fun i : Fin k ↦ i.val < r.val + 1) =
      insert r (Finset.univ.filter (fun i : Fin k ↦ i.val < r.val)) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_univ, true_and,
      Fin.ext_iff]; omega
  have huseq_succ (r : Fin k) : useq (r.val + 1) = useq r.val + 2 ^ j r := by
    dsimp only [useq, prefixPowSum]; rw [hflt r, Finset.sum_insert (by simp), add_comm]
  have huseq_k : useq k = f.natDegree := hn.symm ▸ congrArg (∑ i ∈ ·, 2 ^ j i) (by ext i; simp)
  have hcover (u : ℕ) (hu : u < f.natDegree) :
      ∃ r : Fin k, useq r.val ≤ u ∧ u < useq (r.val + 1) := by
    let S := (Finset.range (k + 1)).filter (fun r ↦ useq r ≤ u)
    have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨by simp, by simp [useq, prefixPowSum]⟩⟩
    let r₀ := S.max' hS; have hr₀ := Finset.mem_filter.mp (Finset.max'_mem S hS)
    have hr₀_lt : r₀ < k := (eq_or_lt_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr₀.1))).elim
      (fun heq ↦ absurd (heq ▸ hr₀.2 : useq k ≤ u) (by omega)) id
    refine ⟨⟨r₀, hr₀_lt⟩, hr₀.2, ?_⟩; by_contra hge; have := Finset.le_max' S (r₀ + 1)
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), not_lt.mp hge⟩); omega
  let g := f.reverse; let a (u : ℕ) : WithTop ℝ := twoAdicValuation (g.coeff u)
  let h := g.newtonPolygon twoAdicValuation
  have ha_le (u : ℕ) (hu : u ≤ f.natDegree) : a u = twoAdicValuation (f.coeff (f.natDegree - u)) :=
    by dsimp [a, g]; rw [coeff_reverse, revAt_le hu]
  have ha_gt (u : ℕ) (hu : f.natDegree < u) : a u = ⊤ := by
    dsimp [a, g]; rw [coeff_reverse, revAt_eq_self_of_lt hu, coeff_eq_zero_of_natDegree_lt hu]; simp
  have ha_vert (r : ℕ) (hr : r ≤ k) : a (useq r) = ((k - r : ℕ) : WithTop ℝ) := by
    rw [ha_le _ (huseq_k ▸ Finset.sum_le_sum_of_subset fun _ _ ↦ by simp), hvert r hr]
  let σ (r : Fin k) : ℝ := -(2 ^ j r : ℝ)⁻¹
  let c (r : Fin k) : ℝ := ((k - r.val : ℕ) : ℝ) - σ r * (useq r.val : ℝ)
  have hline_l (r : Fin k) : c r + σ r * (useq r.val : ℝ) = ↑(k - r.val) := by dsimp [c]; ring
  let φ (r : Fin k) (s : ℕ) : ℝ := ((k - s : ℕ) : ℝ) - (c r + σ r * (useq s : ℝ))
  have hstep (r t : Fin k) :
      (2 ^ j r : ℝ) * (φ r (t.val + 1) - φ r t.val) = (2 ^ j t : ℝ) - (2 ^ j r : ℝ) := by
    have hk_sub : ((k - t.val : ℕ) : ℝ) - 1 = ((k - (t.val + 1) : ℕ) : ℝ) := by
      have := t.isLt; rw [show k - t.val = k - (t.val + 1) + 1 by omega, Nat.cast_add]; simp
    dsimp [φ, σ]; rw [huseq_succ t, Nat.cast_add, ← hk_sub]; push_cast
    field_simp [show (2 : ℝ) ^ j r ≠ 0 by positivity]; ring
  have hline_r (r : Fin k) : c r + σ r * ↑(useq (r.val + 1)) = ↑(k - (r.val + 1)) := by
    have hst := hstep r r; have hp : (0 : ℝ) < 2 ^ j r := by positivity
    dsimp [φ] at hst; nlinarith [hline_l r]
  have hφ_nn (r : Fin k) (s : ℕ) (hs : s ≤ k) : 0 ≤ φ r s := by
    have hp : (0 : ℝ) < 2 ^ j r := by positivity
    rcases le_or_gt r.val s with hrs | hsr
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hrs; clear hrs; induction d with
      | zero => simp [φ, hline_l]
      | succ d ih =>
        let t : Fin k := ⟨r.val + d, by omega⟩; have hst := hstep r t; have := ih (by omega)
        have hpow : (2 ^ j r : ℝ) ≤ 2 ^ j t := by
          exact_mod_cast Nat.pow_le_pow_right (by decide) (hj.monotone (Nat.le_add_right _ _))
        dsimp [t] at hpow hst; rw [show r.val + (d + 1) = r.val + d + 1 by omega]; nlinarith
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hsr.le; rw [show s = r.val - d by omega]
      have hd_le : d ≤ r.val := by omega
      clear hs hsr hd; induction d with
      | zero => simp [φ, hline_l]
      | succ d ih =>
        let t : Fin k := ⟨r.val - (d + 1), by have := r.isLt; omega⟩; have hst := hstep r t
        have hpow : (2 ^ j t : ℝ) ≤ 2 ^ j r := by
          exact_mod_cast Nat.pow_le_pow_right (by decide) (hj.monotone (Nat.sub_le _ _))
        rw [show t.val + 1 = r.val - d by dsimp [t]; omega] at hst
        have := ih (by omega); dsimp [t] at hpow hst; nlinarith
  have hsupp_a (r : Fin k) : IsSupportingLine a (σ r) (c r) :=
    isSupportingLine_iff_forall.mpr fun u ↦ by
      rcases lt_trichotomy u f.natDegree with hlt | rfl | hgt
      · obtain ⟨s, hlo, hhi⟩ := hcover u hlt; rcases eq_or_lt_of_le hlo with rfl | hgt_s
        · rw [ha_vert s.val s.isLt.le]; exact WithTop.coe_le_coe.mpr (by
            have := hφ_nn r s.val s.isLt.le; dsimp [φ] at this; linarith)
        · refine le_trans (WithTop.coe_le_coe.mpr ?_)
            ((hinter s u hgt_s hhi).trans_eq (ha_le u hlt.le).symm)
          have hφs := hφ_nn r s.val s.isLt.le; dsimp [φ] at hφs
          nlinarith [neg_neg_of_pos (show (0 : ℝ) < (2 ^ j r)⁻¹ by positivity),
            show (useq s.val : ℝ) < u by exact_mod_cast hgt_s]
      · rw [← huseq_k, ha_vert k le_rfl]; exact WithTop.coe_le_coe.mpr (by
          have := hφ_nn r k le_rfl; dsimp [φ] at this; linarith)
      · rw [ha_gt u hgt]; exact le_top
  have hh_env := g.isLowerConvexEnvelope_newtonPolygon twoAdicValuation
  have hmem_l (r : Fin k) : useq r.val ∈ supportingFace h (σ r) (c r) :=
    hh_env.supportingFace_subset (hsupp_a r)
      (mem_supportingFace.mpr ((ha_vert r.val r.isLt.le).trans (congrArg _ (hline_l r).symm)))
  have hmem_r (r : Fin k) : useq (r.val + 1) ∈ supportingFace h (σ r) (c r) :=
    hh_env.supportingFace_subset (hsupp_a r) (mem_supportingFace.mpr
      ((ha_vert (r.val + 1) (Nat.succ_le_of_lt r.isLt)).trans (congrArg _ (hline_r r).symm)))
  have hseg (r : Fin k) (x : ℕ) (hx1 : useq r.val ≤ x) (hx2 : x ≤ useq (r.val + 1)) :
      h x = ((c r + σ r * x : ℝ) : WithTop ℝ) := mem_supportingFace.mp
    (((g.isConvexSeq_newtonPolygon twoAdicValuation).ordConnected_supportingFace
      (hh_env.isSupportingLine_iff.mpr (hsupp_a r))).out (hmem_l r) (hmem_r r) ⟨hx1, hx2⟩)
  refine ⟨fun r hr ↦ ?_, (isDegreeBasedTwoAdicNewtonPolygon_iff_of_strictMono hj hn).mpr ⟨hf, ?_⟩⟩
  · rw [cullinanNewtonPolygon_def, ← twoAdicValuation_def]; change h (useq r) = _
    rcases eq_or_lt_of_le hr with heq | hlt
    · rw [heq]; by_cases hk0 : k = 0
      · rw [hk0, huseq_0]; dsimp [h]; rw [g.newtonPolygon_apply_zero]
        simpa [hk0, huseq_0] using ha_vert 0 (Nat.zero_le k)
      · let r' : Fin k := ⟨k - 1, Nat.sub_lt (Nat.pos_of_ne_zero hk0) zero_lt_one⟩
        have hr' : r'.val + 1 = k := Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)
        have hm := mem_supportingFace.mp (hmem_r r'); rwa [hline_r r', hr'] at hm
    · have hm := mem_supportingFace.mp (hmem_l ⟨r, hlt⟩); rwa [hline_l ⟨r, hlt⟩] at hm
  · rw [cullinanNewtonSlopes_def, ← twoAdicValuation_def]
    change g.newtonSlopes twoAdicValuation = ∑ r : Fin k, Multiset.replicate (2 ^ j r) (σ r)
    have hmap_Ico (r : Fin k) : (Finset.Ico (useq r.val) (useq (r.val + 1))).val.map (unitSlope h) =
        Multiset.replicate (2 ^ j r) (σ r) := by
      rw [Multiset.map_congr rfl fun u hu ↦ show unitSlope h u = Function.const ℕ (σ r) u from by
          rcases Finset.mem_Ico.mp (Finset.mem_def.mpr hu) with ⟨hu1, hu2⟩
          rw [Function.const_apply, unitSlope_def, hseg r (u + 1) (by omega) (by omega),
            hseg r u hu1 hu2.le, WithTop.untop₀_coe, WithTop.untop₀_coe, Nat.cast_add]; simp; ring,
        Multiset.map_const, Finset.card_val, Nat.card_Ico, huseq_succ r, Nat.add_sub_cancel_left]
    have hrange_map (m : ℕ) (hm : m ≤ k) : (Finset.range (useq m)).val.map (unitSlope h) =
        ∑ r ∈ Finset.univ.filter (fun r : Fin k ↦ r.val < m),
          Multiset.replicate (2 ^ j r) (σ r) := by
      induction m with
      | zero => rw [huseq_0, Finset.filter_eq_empty_iff.mpr (by simp)]; simp
      | succ m ih =>
        let r : Fin k := ⟨m, hm⟩
        have hrng : Finset.range (useq (r.val + 1)) = (Finset.range (useq r.val)).disjUnion
            (Finset.Ico (useq r.val) (useq (r.val + 1))) (Finset.disjoint_left.mpr fun x h1 h2 ↦ by
              simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega) := by
          have := huseq_succ r; have := Nat.two_pow_pos (j r)
          ext x; simp only [Finset.mem_range, Finset.mem_disjUnion, Finset.mem_Ico]; omega
        change (Finset.range (useq (r.val + 1))).val.map (unitSlope h) = _
        rw [hrng, Finset.disjUnion_val, Multiset.map_add, ih r.isLt.le, hmap_Ico r, hflt r,
          Finset.sum_insert (by simp), add_comm]
    have hg_trail : g.natTrailingDegree = 0 := natTrailingDegree_eq_zero.mpr (Or.inr fun h0 ↦ by
      have hv0 := ha_vert 0 (Nat.zero_le k); rw [huseq_0] at hv0; dsimp [a] at hv0
      rw [h0, AddValuation.map_zero] at hv0; exact WithTop.top_ne_coe (a := ((k : ℕ) : ℝ)) hv0)
    have hg_deg : g.natDegree = f.natDegree := le_antisymm
      (natDegree_le_iff_coeff_eq_zero.mpr fun u hu ↦ twoAdicValuation_eq_top_iff.mp (ha_gt u hu))
      (le_natDegree_of_ne_zero fun h0 ↦ by
        have hvk := ha_vert k le_rfl; rw [huseq_k, Nat.sub_self, Nat.cast_zero] at hvk
        dsimp [a] at hvk; rw [h0, AddValuation.map_zero] at hvk; exact WithTop.top_ne_zero hvk)
    have htoFin : (g.finite_finiteEdges_newtonPolygon twoAdicValuation).toFinset =
        Finset.range f.natDegree := by
      ext u; simp [g.finiteEdges_newtonPolygon twoAdicValuation
        (fun _ hx ↦ twoAdicValuation_eq_top_iff.mp hx), hg_trail, hg_deg]
    rw [g.newtonSlopes_def, htoFin, ← huseq_k, hrange_map k le_rfl]
    exact congrArg (∑ r ∈ ·, Multiset.replicate (2 ^ j r) (σ r))
      (Finset.filter_true_of_mem fun r _ ↦ r.isLt)
/-! ### Degree-Based `2`-Adic Newton Polygons of Binary Krawtchouk Polynomials -/
private theorem sum_digits_two_add_two_pow_mul {d x q : ℕ} (hx : x < 2 ^ d) :
    (Nat.digits 2 (x + 2 ^ d * q)).sum = (Nat.digits 2 x).sum + (Nat.digits 2 q).sum := by
  rcases Nat.eq_zero_or_pos q with rfl | hq; · simp
  have := (Nat.digits_length_le_iff (by decide) x).mpr hx
  conv_lhs => rw [show d = (Nat.digits 2 x).length + (d - (Nat.digits 2 x).length) by omega]
  rw [← Nat.digits_append_zeroes_append_digits (by decide) hq]; simp
private theorem sum_digits_two_add_of_lt_of_dvd {d u M : ℕ} (hu : u < 2 ^ d) (hM : 2 ^ d ∣ M) :
    (Nat.digits 2 (u + M)).sum = (Nat.digits 2 u).sum + (Nat.digits 2 M).sum := by
  rcases hM with ⟨q, rfl⟩; have h0 := sum_digits_two_add_two_pow_mul (q := q) (Nat.two_pow_pos d)
  simp only [zero_add, Nat.digits_zero, List.sum_nil] at h0
  rw [sum_digits_two_add_two_pow_mul hu, h0]
private theorem digits_two_sum_eq_bitIndices_length (n : ℕ) :
    (Nat.digits 2 n).sum = n.bitIndices.length := by
  induction n using Nat.strong_induction_on with | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn; · simp
    rw [Nat.digits_of_two_le_of_pos (by decide) hn, List.sum_cons,
      ih (n / 2) (Nat.div_lt_self hn (by decide))]
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · conv_rhs => rw [show n = 2 * (n / 2) by omega, Nat.bitIndices_two_mul, List.length_map]
      omega
    · conv_rhs => rw [show n = 2 * (n / 2) + 1 by omega, Nat.bitIndices_two_mul_add_one]
      simp [h1, add_comm]
private theorem sum_digits_two_sum_two_pow (S : Finset ℕ) :
    (Nat.digits 2 (∑ e ∈ S, 2 ^ e)).sum = S.card := by
  rw [digits_two_sum_eq_bitIndices_length, ← List.toFinset_card_of_nodup Nat.bitIndices_nodup,
    Finset.toFinset_bitIndices_sum_two_pow]
private theorem padicValNat_two_choose_add_eq_zero {d ε u : ℕ} (hε : ε < 2 ^ d) (hu : 2 ^ d ∣ u) :
    padicValNat 2 ((ε + u).choose u) = 0 := by
  have hfac := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left u ε)
  rw [Nat.add_sub_cancel_right] at hfac; have hc0 := (Nat.choose_pos (Nat.le_add_left u ε)).ne'
  have hv := congrArg (multiplicity 2) hfac
  rw [Nat.multiplicity_mul (p := 2) (mul_ne_zero hc0 u.factorial_ne_zero) ε.factorial_ne_zero,
    Nat.multiplicity_mul (p := 2) hc0 u.factorial_ne_zero] at hv
  simp only [← Nat.padicValNat_def, padicValNat_two_factorial,
    sum_digits_two_add_of_lt_of_dvd hε hu] at hv
  have := Nat.digit_sum_le 2 ε; have := Nat.digit_sum_le 2 u; omega
private theorem twoAdicValuation_neg_two_pow_mul_inv_factorial (s : ℕ) :
    twoAdicValuation ((-2 : ℚ) ^ s * (s.factorial : ℚ)⁻¹) =
      (((Nat.digits 2 s).sum : ℕ) : WithTop ℝ) := by
  have h1 : (-2 : ℚ) ^ s ≠ 0 := pow_ne_zero s (by norm_num)
  have h2 : (s.factorial : ℚ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr s.factorial_ne_zero)
  rw [twoAdicValuation_eq_padicValRat (mul_ne_zero h1 h2), padicValRat.mul h1 h2, padicValRat.pow,
    padicValRat.neg, show padicValRat 2 (2 : ℚ) = 1 from padicValRat.self (by decide), mul_one,
    padicValRat.inv, padicValRat.of_nat, ← Nat.padicValNat_def, padicValNat_two_factorial]
  have := Nat.digit_sum_le 2 s; rw [← sub_eq_add_neg,
    show (s : ℤ) - ↑(s - (Nat.digits 2 s).sum) = ((Nat.digits 2 s).sum : ℤ) by omega]; rfl
private theorem le_twoAdicValuation_sum {ι : Type*} (S : Finset ι) (g : ι → ℚ) {c : WithTop ℝ}
    (hg : ∀ i ∈ S, c ≤ twoAdicValuation (g i)) : c ≤ twoAdicValuation (∑ i ∈ S, g i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty, AddValuation.map_zero]; exact le_top
  | @insert a S ha ih => rw [Finset.sum_insert ha]; exact (le_min (hg a (mem_insert_self a S))
      (ih fun i hi ↦ hg i (mem_insert_of_mem hi))).trans (twoAdicValuation.map_add _ _)
private theorem sum_two_pow_lt_two_pow {d : ℕ} {S : Finset ℕ} (hS : ∀ e ∈ S, e < d) :
    ∑ e ∈ S, 2 ^ e < 2 ^ d := by
  have hrange (m : ℕ) : ∑ e ∈ Finset.range m, 2 ^ e < 2 ^ m := by
    induction m with | zero => simp | succ m ih => rw [Finset.sum_range_succ, pow_succ]; omega
  exact (Finset.sum_le_sum_of_subset fun e he ↦ Finset.mem_range.mpr (hS e he)).trans_lt (hrange d)
private theorem digits_two_sum_pos {x : ℕ} (hx : 0 < x) : 0 < (Nat.digits 2 x).sum := by
  rw [digits_two_sum_eq_bitIndices_length, List.length_pos_iff_ne_nil]; intro h
  have := Finset.sum_toFinset_bitIndices_two_pow x; simp [h] at this; omega
private theorem binaryKrawtchouk_coeff_valuations {n k : ℕ} (hk : 0 < k) {j : Fin k → ℕ}
    (hj : StrictMono j) (hn : n = ∑ i : Fin k, 2 ^ j i) {t : ℤ} (ht_lo : (n : ℤ) ≤ t)
    (ht_hi : t < (n : ℤ) + (2 ^ j ⟨0, hk⟩ : ℤ)) :
    (∀ r ≤ k, twoAdicValuation ((binaryKrawtchouk n (t : ℚ)).coeff (n - prefixPowSum j r)) =
      ((k - r : ℕ) : WithTop ℝ)) ∧
    (∀ (r : Fin k) (u : ℕ), prefixPowSum j r.val < u → u < prefixPowSum j (r.val + 1) →
      ((k - r.val : ℕ) : WithTop ℝ) ≤
        twoAdicValuation ((binaryKrawtchouk n (t : ℚ)).coeff (n - u))) := by
  let useq := prefixPowSum j
  let hseq (r : ℕ) : ℕ := ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ r ≤ i.val), 2 ^ j i
  have hsplit_n (r : ℕ) (_ : r ≤ k) : useq r + hseq r = n := by
    dsimp [useq, prefixPowSum, hseq]; rw [hn, ← Finset.sum_union (Finset.disjoint_left.mpr
      fun i h1 h2 ↦ by simp at h1 h2; omega)]
    exact congrArg (∑ i ∈ ·, 2 ^ j i) (Finset.ext fun i ↦ by simp [lt_or_ge i.val r])
  have hhseq_digits (r : ℕ) (_ : r ≤ k) : (Nat.digits 2 (hseq r)).sum = k - r := by
    have hbij : (Finset.univ.filter (fun i : Fin k ↦ r ≤ i.val)).image Fin.val = Finset.Ico r k :=
      Finset.ext fun x ↦ by
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
        exact ⟨fun ⟨i, hi, hix⟩ ↦ ⟨hix ▸ hi, hix ▸ i.isLt⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨x, h2⟩, h1, rfl⟩⟩
    dsimp [hseq]; rw [← Finset.sum_image (f := (2 ^ ·)) (fun _ _ _ _ h ↦ hj.injective h),
      sum_digits_two_sum_two_pow, Finset.card_image_of_injective _ hj.injective,
      ← Finset.card_image_of_injective _ Fin.val_injective, hbij, Nat.card_Ico]
  have hs_digits (q : ℕ) (hq : q ≤ k) (s : ℕ) (hgt : hseq q < s) (hle : s ≤ n) :
      k - q + 1 ≤ (Nat.digits 2 s).sum := by
    rcases eq_or_lt_of_le hq with rfl | hlt
    · have hm0 : hseq q = 0 := Finset.sum_eq_zero fun i hi ↦ by
        have := (Finset.mem_filter.mp hi).2; have := i.isLt; omega
      have := digits_two_sum_pos (by omega : 0 < s); omega
    · let q' : Fin k := ⟨q, hlt⟩
      have hdvd : 2 ^ j q' ∣ hseq q := Finset.dvd_sum fun i hi ↦
        Nat.pow_dvd_pow 2 (hj.monotone (show q' ≤ i from (Finset.mem_filter.mp hi).2))
      have hu_lt : useq q < 2 ^ j q' := by
        rw [show useq q = ∑ e ∈ (univ.filter (fun i : Fin k ↦ i.val < q)).image j, 2 ^ e from
          (Finset.sum_image fun _ _ _ _ h ↦ hj.injective h).symm]
        exact sum_two_pow_lt_two_pow fun e he ↦ by
          rcases Finset.mem_image.mp he with ⟨i, hi, rfl⟩
          exact hj (show i < q' from (Finset.mem_filter.mp hi).2)
      have hsm_lt : s - hseq q < 2 ^ j q' := by have := hsplit_n q hq; omega
      have := digits_two_sum_pos (by omega : 0 < s - hseq q)
      rw [show s = (s - hseq q) + hseq q by omega, sum_digits_two_add_of_lt_of_dvd hsm_lt hdvd,
        hhseq_digits q hq]; omega
  let term (m s : ℕ) : ℚ := (-2 : ℚ) ^ s * Ring.choose ((t : ℚ) - (s : ℚ)) (n - s) *
    (s.factorial : ℚ)⁻¹ * ((descPochhammer ℤ s).coeff m : ℚ)
  have hcoeff_eq (m : ℕ) : (binaryKrawtchouk n (t : ℚ)).coeff m = ∑ s ∈ Ico m (n + 1), term m s :=
    (coeff_binaryKrawtchouk_eq_sum n _ m).trans (Finset.sum_congr rfl fun s _ ↦ by simp [term])
  have hterm_ge (m s : ℕ) :
      (((Nat.digits 2 s).sum : ℕ) : WithTop ℝ) ≤ twoAdicValuation (term m s) := by
    have hch_int : Ring.choose ((t : ℚ) - (s : ℚ)) (n - s) =
        ((Ring.choose (t - (s : ℤ)) (n - s) : ℤ) : ℚ) := by
      simpa using (Ring.map_choose (Int.castRingHom ℚ) (t - (s : ℤ)) (n - s)).symm
    rw [show term m s = ((-2 : ℚ) ^ s * (s.factorial : ℚ)⁻¹) *
        (Ring.choose ((t : ℚ) - (s : ℚ)) (n - s) * ((descPochhammer ℤ s).coeff m : ℚ)) by
          dsimp [term]; ring,
      twoAdicValuation.map_mul, twoAdicValuation_neg_two_pow_mul_inv_factorial,
      twoAdicValuation.map_mul, hch_int]
    exact le_add_of_nonneg_right
      (add_nonneg (padicAddValuation_intCast_nonneg 2 _) (padicAddValuation_intCast_nonneg 2 _))
  refine ⟨fun r hr ↦ ?_, fun r u hlo hhi ↦ ?_⟩
  · let m := hseq r; rw [show n - useq r = m by have := hsplit_n r hr; omega, hcoeff_eq m,
      show Finset.Ico m (n + 1) = insert m (Finset.Ico (m + 1) (n + 1)) by
        have := hsplit_n r hr; ext s; simp only [Finset.mem_insert, Finset.mem_Ico]; omega,
      Finset.sum_insert (by simp)]
    have hlead_val : twoAdicValuation (term m m) = ((k - r : ℕ) : WithTop ℝ) := by
      have hdp : (descPochhammer ℤ m).coeff m = 1 := by
        have hm1 := (TauCeti.monic_descPochhammer (R := ℤ) m).leadingCoeff
        rwa [leadingCoeff, TauCeti.descPochhammer_natDegree (R := ℤ) m] at hm1
      let ε : ℕ := (t - (n : ℤ)).toNat
      have ht_hi' : t < (n : ℤ) + ((2 ^ j ⟨0, hk⟩ : ℕ) : ℤ) := by simpa using ht_hi
      have hε_lt : ε < 2 ^ j ⟨0, hk⟩ := by omega
      have hsub_t : (t : ℚ) - (m : ℚ) = ((ε + useq r : ℕ) : ℚ) := by
        have : (n : ℚ) = (useq r : ℚ) + (m : ℚ) := by exact_mod_cast (hsplit_n r hr).symm
        push_cast [show t = (n : ℤ) + (ε : ℤ) by omega]; linarith
      have hdvd_u : 2 ^ j ⟨0, hk⟩ ∣ useq r := Finset.dvd_sum fun i _ ↦
        Nat.pow_dvd_pow 2 (hj.monotone (show ⟨0, hk⟩ ≤ i from Nat.zero_le i.val))
      have hch_val : twoAdicValuation (Ring.choose ((t : ℚ) - (m : ℚ)) (n - m)) = 0 := by
        rw [hsub_t, show n - m = useq r by have := hsplit_n r hr; omega, Ring.choose_natCast,
          twoAdicValuation_eq_padicValRat
            (Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_left _ _)).ne'), padicValRat.of_nat,
          ← Nat.padicValNat_def, padicValNat_two_choose_add_eq_zero hε_lt hdvd_u]; simp
      rw [show term m m = ((-2 : ℚ) ^ m * (m.factorial : ℚ)⁻¹) *
          Ring.choose ((t : ℚ) - (m : ℚ)) (n - m) by dsimp [term]; rw [hdp, Int.cast_one]; ring,
        twoAdicValuation.map_mul, twoAdicValuation_neg_two_pow_mul_inv_factorial, hch_val,
        add_zero, hhseq_digits r hr]
    have htail_gt := (WithTop.coe_lt_coe.mpr (by exact_mod_cast Nat.lt_succ_self (k - r)) :
      ((k - r : ℕ) : WithTop ℝ) < ((k - r + 1 : ℕ) : WithTop ℝ)).trans_le
      (le_twoAdicValuation_sum (Finset.Ico (m + 1) (n + 1)) (term m) fun s hs ↦ le_trans
        (WithTop.coe_le_coe.mpr (by
          rw [Finset.mem_Ico] at hs; exact_mod_cast hs_digits r hr s hs.1 (by omega)))
        (hterm_ge m s))
    rw [twoAdicValuation.map_add_eq_of_lt_left (hlead_val.symm ▸ htail_gt), hlead_val]
  · rw [hcoeff_eq (n - u)]
    refine le_twoAdicValuation_sum (Finset.Ico (n - u) (n + 1)) (term (n - u)) fun s hs ↦
      le_trans (WithTop.coe_le_coe.mpr ?_) (hterm_ge (n - u) s)
    rw [Finset.mem_Ico] at hs; exact_mod_cast (show k - r.val ≤ (Nat.digits 2 s).sum from by
      have hsp := hsplit_n (r.val + 1) (Nat.succ_le_of_lt r.isLt); dsimp [useq] at hsp
      have := hs_digits (r.val + 1) (Nat.succ_le_of_lt r.isLt) s (by omega) (by omega)
      have := r.isLt; omega)
private theorem binaryKrawtchouk_newtonPolygon_core {n k : ℕ} (hk : 0 < k) {j : Fin k → ℕ}
    (hj : StrictMono j) (hn : n = ∑ i : Fin k, 2 ^ j i) {t : ℤ}
    (ht_lo : (n : ℤ) ≤ t) (ht_hi : t < (n : ℤ) + (2 ^ j ⟨0, hk⟩ : ℤ)) :
    (∀ r ≤ k, cullinanNewtonPolygon 2 (binaryKrawtchouk n (t : ℚ)) (prefixPowSum j r) =
      ((k - r : ℕ) : WithTop ℝ)) ∧
    IsDegreeBasedTwoAdicNewtonPolygon (binaryKrawtchouk n (t : ℚ)) := by
  have hv := binaryKrawtchouk_coeff_valuations hk hj hn ht_lo ht_hi
  have hf_deg := natDegree_binaryKrawtchouk n (t : ℚ)
  exact cullinanNewtonPolygon_eq_and_isDegreeBased_of_bounds
    (binaryKrawtchouk_ne_zero n (t : ℚ)) hj (hf_deg.trans hn)
    (fun r hr ↦ by rw [hf_deg]; exact hv.1 r hr)
    (fun r u h1 h2 ↦ by rw [hf_deg]; exact hv.2 r u h1 h2)
/-- Break coordinates `(∑_{i < r} 2^{j_i}, k - r)` (`0 ≤ r ≤ k`) of `NP_2(K_n^{(t)}(x))`. -/
theorem cullinanNewtonPolygon_binaryKrawtchouk_break {n k : ℕ} (hk : 0 < k) (j : Fin k → ℕ)
    (hj : StrictMono j) (hn : n = ∑ i : Fin k, 2 ^ j i) (t : ℤ) (ht_lo : (n : ℤ) ≤ t)
    (ht_hi : t < (n : ℤ) + (2 ^ j ⟨0, hk⟩ : ℤ)) {r : ℕ} (hr : r ≤ k) :
    cullinanNewtonPolygon 2 (binaryKrawtchouk n (t : ℚ))
      (∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.val < r), 2 ^ j i) =
        ((k - r : ℕ) : WithTop ℝ) :=
  (binaryKrawtchouk_newtonPolygon_core hk hj hn ht_lo ht_hi).1 r hr
/-- For `n = ∑ 2^{j_i}` with `StrictMono j` and `t ∈ [n, n + 2^{j_1}) ∩ ℤ`, `K_n^{(t)}(x)` has a
degree-based `2`-adic Newton polygon. -/
theorem isDegreeBasedTwoAdicNewtonPolygon_binaryKrawtchouk_of_strictMono {n k : ℕ} (hk : 0 < k)
    (j : Fin k → ℕ) (hj : StrictMono j) (hn : n = ∑ i : Fin k, 2 ^ j i) (t : ℤ)
    (ht_lo : (n : ℤ) ≤ t) (ht_hi : t < (n : ℤ) + (2 ^ j ⟨0, hk⟩ : ℤ)) :
    IsDegreeBasedTwoAdicNewtonPolygon (binaryKrawtchouk n (t : ℚ)) :=
  (binaryKrawtchouk_newtonPolygon_core hk hj hn ht_lo ht_hi).2
/-- Intrinsic form: for every `n ≥ 1` and `t ∈ [n, n + 2^{v_2(n)}) ∩ ℤ`, `K_n^{(t)}(x)` has a
degree-based `2`-adic Newton polygon. -/
theorem isDegreeBasedTwoAdicNewtonPolygon_binaryKrawtchouk {n : ℕ} (hn : 1 ≤ n) (t : ℤ)
    (ht_lo : (n : ℤ) ≤ t) (ht_hi : t < (n : ℤ) + (2 ^ padicValNat 2 n : ℤ)) :
    IsDegreeBasedTwoAdicNewtonPolygon (binaryKrawtchouk n (t : ℚ)) := by
  let S := binaryExponents n; let j : Fin S.card → ℕ := fun i ↦ S.orderEmbOfFin rfl i
  have hj : StrictMono j := (S.orderEmbOfFin rfl).strictMono
  have himg : Finset.univ.image j = S := Finset.eq_of_subset_of_card_le
    (fun _ hx ↦ by rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact S.orderEmbOfFin_mem rfl i)
    (by rw [Finset.card_image_of_injective _ hj.injective, Finset.card_fin])
  have hsum : n = ∑ i : Fin S.card, 2 ^ j i := (sum_two_pow_binaryExponents n).symm.trans
    ((congrArg (∑ e ∈ ·, 2 ^ e) himg.symm).trans (Finset.sum_image fun _ _ _ _ h ↦ hj.injective h))
  have hk : 0 < S.card := Finset.card_pos.mpr (by
    by_contra h0; rw [Finset.not_nonempty_iff_eq_empty] at h0
    have := sum_two_pow_binaryExponents n; simp [S, h0] at this; omega)
  exact isDegreeBasedTwoAdicNewtonPolygon_binaryKrawtchouk_of_strictMono hk j hj hsum t ht_lo
    ((first_binaryExponent_eq_padicValNat hk hj hsum).symm ▸ ht_hi)
/-! ### Worked Specialization: `K_{19}^{(19)}(x)` -/
private theorem coeff_sum_range_C_mul_X_pow {R : Type*} [Semiring R] (N : ℕ) (c : ℕ → R) (u : ℕ) :
    (∑ i ∈ Finset.range N, C (c i) * X ^ i).coeff u = if u < N then c u else 0 := by
  rw [finsetSum_coeff, Finset.sum_congr rfl fun i _ ↦ (by
    rw [coeff_C_mul_X_pow]; rcases eq_or_ne u i with rfl | h <;> simp [*, Ne.symm] :
    (C (c i) * X ^ i).coeff u = if i = u then c u else 0)]; simp
private def k19C : List ℤ :=
  [1856156927625, -108981607956480000, 373409198737735680, -553898405393676288,
   480029724081303552, -275329329320269440, 111878828568129856, -33584241414500288,
   7652442809223264, -1347120195518760, 185197688224692, -19986742132968, 1693346619016,
   -112027226960, 5719340328, -220730448, 6222918, -120840, 1444, -8]
private def k19W : List (ℕ × ℕ) :=
  [(3, 0), (2, 180), (3, 7552), (1, 1555729), (4, 6897826), (3, 357458770), (4, 3500850842),
   (3, 105834163688), (3, 1249171383310), (2, 23149711028086), (3, 84195012219922),
   (5, 119569418894113), (6, 262376886050783), (6, 874053348188514), (7, 1075505192657302),
   (12, 58597378427893), (11, 135229102879315), (14, 11395544395072), (18, 207865920937),
   (0, 928078463812)]
private theorem k19C_eval_check : ∀ x ∈ List.range 20, ((List.range 20).map fun m ↦
    k19C.getD m 0 * (x : ℤ) ^ m).sum = 1856156927625 * (-1 : ℤ) ^ x := by decide
private theorem k19W_check : ∀ u ∈ List.range 20, k19C.getD (19 - u) 0 ≠ 0 ∧
    (k19C.getD (19 - u) 0).natAbs =
      2 ^ (k19W.getD u (0, 0)).1 * (2 * (k19W.getD u (0, 0)).2 + 1) := by decide
private theorem eval_binaryKrawtchouk_19_nat {x : ℕ} (hx : x ≤ 19) :
    (binaryKrawtchouk 19 (19 : ℚ)).eval (x : ℚ) = (-1 : ℚ) ^ x := by
  rw [eval_binaryKrawtchouk, krawtchoukEval_def,
    ← Finset.sum_subset (Finset.range_subset_range.mpr (by omega : x + 1 ≤ 20)) fun j _ hjx ↦ by
      rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by rw [Finset.mem_range] at hjx; omega),
        Nat.cast_zero, mul_zero], show (-1 : ℚ) ^ x = (-2 + 1 : ℚ) ^ x by ring, add_pow]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjx : j ≤ x := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [show (19 : ℚ) - (j : ℚ) = ((19 - j : ℕ) : ℚ) by
      exact_mod_cast (Nat.cast_sub (R := ℚ) (hjx.trans hx)).symm,
    Ring.choose_natCast, Nat.choose_self, Nat.cast_one, mul_one, Ring.choose_natCast,
    show (2 - 1 : ℚ) = 1 by ring, one_pow, mul_one, one_pow, mul_one]
private theorem coeff_binaryKrawtchouk_19 {m : ℕ} (hm : m < 20) :
    (binaryKrawtchouk 19 (19 : ℚ)).coeff m = (k19C.getD m 0 : ℚ) / 1856156927625 := by
  let D : ℚ := 1856156927625; let P : ℚ[X] := ∑ i ∈ range 20, C (k19C.getD i 0 : ℚ) * X ^ i
  have hPc (k : ℕ) := coeff_sum_range_C_mul_X_pow 20 (fun i ↦ (k19C.getD i 0 : ℚ)) k
  have hdiff_eq : C D * binaryKrawtchouk 19 (19 : ℚ) - P = 0 := by
    by_contra hne; have hdeg_P : P.natDegree ≤ 19 := natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦
      by rw [hPc k, ite_eq_right_iff.mpr (by omega)]
    have hdeg_diff : (C D * binaryKrawtchouk 19 (19 : ℚ) - P).natDegree ≤ 19 :=
      (natDegree_sub_le _ _).trans
        (max_le (natDegree_mul_le.trans (by simp [natDegree_binaryKrawtchouk])) hdeg_P)
    let S : Finset ℚ := (Finset.range 20).image Nat.cast
    have hsub : S ⊆ (C D * binaryKrawtchouk 19 (19 : ℚ) - P).roots.toFinset := fun q hq ↦ by
      rcases Finset.mem_image.mp hq with ⟨x, hx, rfl⟩
      rw [Multiset.mem_toFinset, mem_roots hne, IsRoot.def, eval_sub, eval_mul, eval_C,
        eval_binaryKrawtchouk_19_nat (by have := Finset.mem_range.mp hx; omega)]
      have hsum_r (r : ℕ) : (∑ i ∈ range r, C (k19C.getD i 0 : ℚ) * X ^ i).eval (x : ℚ) =
          ((((List.range r).map fun i ↦ k19C.getD i 0 * (x : ℤ) ^ i).sum : ℤ) : ℚ) := by
        induction r with | zero => simp | succ r ih =>
          rw [Finset.sum_range_succ, eval_add, eval_mul, eval_C, eval_pow, eval_X, ih,
            List.range_succ, List.map_append, List.sum_append, List.map_singleton,
            List.sum_singleton]; push_cast; ring
      rw [hsum_r 20, k19C_eval_check x (List.mem_range.mpr (Finset.mem_range.mp hx))]
      push_cast [D]; ring
    have hcardS : S.card = 20 := (Finset.card_image_of_injective _ Nat.cast_injective).trans
      (Finset.card_range 20)
    have := (Finset.card_le_card hsub).trans (Multiset.toFinset_card_le _)
    have := card_roots' (C D * binaryKrawtchouk 19 (19 : ℚ) - P); omega
  have hc := congrArg (·.coeff m) (sub_eq_zero.mp hdiff_eq)
  rw [coeff_C_mul, hPc m, ite_eq_left_iff.mpr fun h ↦ (h hm).elim] at hc
  exact eq_div_of_mul_eq (by positivity : D ≠ 0) (by linarith)
/-- Exact `2`-adic valuations `(j, v_2(a_{19 - j}))` for `j = 0, …, 19` of `K_{19}^{(19)}(x)`. -/
theorem example_binaryKrawtchouk_19_valuations :
    ((List.range 20).map fun u ↦
      (u, padicValRat 2 ((binaryKrawtchouk 19 (19 : ℚ)).coeff (19 - u)))) =
      [(0, 3), (1, 2), (2, 3), (3, 1), (4, 4), (5, 3), (6, 4), (7, 3), (8, 3), (9, 2), (10, 3),
       (11, 5), (12, 6), (13, 6), (14, 7), (15, 12), (16, 11), (17, 14), (18, 18), (19, 0)] := by
  have hD_val : padicValRat 2 (1856156927625 : ℚ) = 0 := by
    change padicValRat 2 ((1856156927625 : ℕ) : ℚ) = 0
    rw [padicValRat.of_nat, ← Nat.padicValNat_def,
      padicValNat_two_eq_of_odd (v := 0) (q := 928078463812) (by decide)]; rfl
  rw [List.map_congr_left fun u hu ↦ show (u, padicValRat 2 ((binaryKrawtchouk 19 (19 : ℚ)).coeff
      (19 - u))) = (u, ((k19W.getD u (0, 0)).1 : ℤ)) from congrArg (u, ·) (by
    have hu_lt := List.mem_range.mp hu; obtain ⟨hz_ne, hz_eq⟩ := k19W_check u hu
    rw [coeff_binaryKrawtchouk_19 (by omega),
      padicValRat.div (Int.cast_ne_zero.mpr hz_ne) (by norm_num), hD_val, sub_zero,
      padicValRat.of_int, padicValInt, ← Nat.padicValNat_def,
      padicValNat_two_eq_of_odd hz_eq])]; decide
/-- The four breaks `(0, 3)`, `(1, 2)`, `(3, 1)`, and `(19, 0)` of `NP_2(K_{19}^{(19)}(x))`. -/
theorem example_binaryKrawtchouk_19_breaks :
    cullinanNewtonPolygon 2 (binaryKrawtchouk 19 (19 : ℚ)) 0 = 3 ∧
      cullinanNewtonPolygon 2 (binaryKrawtchouk 19 (19 : ℚ)) 1 = 2 ∧
      cullinanNewtonPolygon 2 (binaryKrawtchouk 19 (19 : ℚ)) 3 = 1 ∧
      cullinanNewtonPolygon 2 (binaryKrawtchouk 19 (19 : ℚ)) 19 = 0 := by
  let j : Fin 3 → ℕ := ![0, 1, 4]
  have hj : StrictMono j := fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp [j] at hab ⊢
  have hbr (r u : ℕ) (hr : r ≤ 3)
      (hu : (∑ i ∈ Finset.univ.filter (fun i : Fin 3 ↦ i.val < r), 2 ^ j i) = u) :
      cullinanNewtonPolygon 2 (binaryKrawtchouk 19 (19 : ℚ)) u = ((3 - r : ℕ) : WithTop ℝ) :=
    hu ▸ cullinanNewtonPolygon_binaryKrawtchouk_break (by decide : 0 < 3) j hj (by decide) 19
      le_rfl (by simp [j]) hr
  exact ⟨by simpa using hbr 0 0 (by decide) (by decide),
    by simpa using hbr 1 1 (by decide) (by decide),
    by simpa using hbr 2 3 (by decide) (by decide),
    by simpa using hbr 3 19 (by decide) (by decide)⟩
/-- The specialization `K_{19}^{(19)}(x)` has a degree-based `2`-adic Newton polygon. -/
theorem isDegreeBasedTwoAdicNewtonPolygon_binaryKrawtchouk_19 :
    IsDegreeBasedTwoAdicNewtonPolygon (binaryKrawtchouk 19 (19 : ℚ)) := by
  refine isDegreeBasedTwoAdicNewtonPolygon_binaryKrawtchouk (by decide) 19 le_rfl ?_
  rw [padicValNat_two_eq_of_odd (v := 0) (q := 9) (by decide)]; norm_num
/-! ### Eisenstein Property and Irreducibility at `2`-Power Degrees -/
scoped instance instIsPrimeSpanTwo : (Ideal.span {(2 : ℤ)}).IsPrime :=
  (Ideal.span_singleton_prime (by decide)).mpr Int.prime_two
private abbrev spanTwo : Ideal ℤ := Ideal.span {(2 : ℤ)}
private abbrev TwoLoc := Localization.AtPrime spanTwo
private theorem primeCompl_span_two_ne_zero (y : spanTwo.primeCompl) : (y : ℤ) ≠ 0 :=
  fun h0 ↦ y.2 (h0 ▸ Ideal.zero_mem spanTwo)
/-- Canonical ring embedding `ℤ_{(2)} →+* ℚ` of the localization of `ℤ` at `(2)` into `ℚ`. -/
noncomputable def twoLocToRat : Localization.AtPrime (Ideal.span {(2 : ℤ)}) →+* ℚ :=
  IsLocalization.lift (M := (Ideal.span {(2 : ℤ)}).primeCompl) (g := Int.castRingHom ℚ) fun y ↦
    IsUnit.mk0 _ (Int.cast_ne_zero.mpr fun (h0 : (y : ℤ) = 0) ↦ y.2 (h0 ▸ Ideal.zero_mem _))
/-- Definitional expansion of `twoLocToRat`. -/
theorem twoLocToRat_def : twoLocToRat = IsLocalization.lift
    (M := (Ideal.span {(2 : ℤ)}).primeCompl) (g := Int.castRingHom ℚ) (fun y ↦ IsUnit.mk0 _
      (Int.cast_ne_zero.mpr fun (h0 : (y : ℤ) = 0) ↦ y.2 (h0 ▸ Ideal.zero_mem _))) := by rfl
/-- `twoLocToRat` agrees with integer casting on `algebraMap ℤ ℤ_{(2)}`. -/
theorem twoLocToRat_algebraMap (z : ℤ) :
    twoLocToRat (algebraMap ℤ (Localization.AtPrime (Ideal.span {(2 : ℤ)})) z) = (z : ℚ) := by
  rw [twoLocToRat_def, IsLocalization.lift_eq]; rfl
private theorem twoLocToRat_mk' (a : ℤ) (b : spanTwo.primeCompl) :
    twoLocToRat (IsLocalization.mk' TwoLoc a b) = (a : ℚ) / ((b : ℤ) : ℚ) := by
  rw [twoLocToRat_def, IsLocalization.lift_mk'_spec]
  exact (mul_div_cancel₀ (a : ℚ) (Int.cast_ne_zero.mpr (primeCompl_span_two_ne_zero b))).symm
private theorem twoAdicValuation_primeCompl_eq_zero (b : spanTwo.primeCompl) :
    twoAdicValuation ((b : ℤ) : ℚ) = 0 := by
  have hnot2 : ¬ 2 ∣ (b : ℤ).natAbs :=
    fun h2 ↦ b.2 (Ideal.mem_span_singleton.mpr (Int.natCast_dvd.mpr h2))
  rw [twoAdicValuation_eq_padicValRat (Int.cast_ne_zero.mpr (primeCompl_span_two_ne_zero b)),
    padicValRat.of_int, padicValInt,
    Nat.multiplicity_eq_zero_iff.mpr (Or.inr (Or.inr hnot2))]; simp
private theorem twoAdicValuation_two : twoAdicValuation (2 : ℚ) = 1 := by
  change twoAdicValuation ((2 : ℕ) : ℚ) = 1
  rw [twoAdicValuation_eq_padicValRat (by norm_num), padicValRat.self (by decide)]; simp
private theorem mem_primeCompl_of_twoAdicValuation_eq_zero {z : ℤ}
    (hz : twoAdicValuation (z : ℚ) = 0) : z ∈ spanTwo.primeCompl := fun hmem ↦ by
  rcases Ideal.mem_span_singleton.mp hmem with ⟨c, rfl⟩
  rw [Int.cast_mul, Int.cast_ofNat, twoAdicValuation.map_mul, twoAdicValuation_two] at hz
  exact absurd ((by simp : (1 : WithTop ℝ) = 1 + 0).trans_le
    ((add_le_add le_rfl (padicAddValuation_intCast_nonneg 2 c)).trans_eq hz)) (by norm_num)
private theorem reverse_binaryKrawtchouk_two_pow_valuations (k : ℕ) {t : ℤ}
    (ht_lo : (2 ^ k : ℤ) ≤ t) (ht_hi : t < (2 ^ (k + 1) : ℤ)) :
    twoAdicValuation ((binaryKrawtchouk (2 ^ k) (t : ℚ)).reverse.coeff 0) = 1 ∧
      twoAdicValuation ((binaryKrawtchouk (2 ^ k) (t : ℚ)).reverse.coeff (2 ^ k)) = 0 ∧
      (∀ u < 2 ^ k, 1 ≤ twoAdicValuation ((binaryKrawtchouk (2 ^ k) (t : ℚ)).reverse.coeff u)) ∧
      cullinanNewtonSlopes 2 (binaryKrawtchouk (2 ^ k) (t : ℚ)) =
        Multiset.replicate (2 ^ k) (-(2 ^ k : ℝ)⁻¹) := by
  let f := binaryKrawtchouk (2 ^ k) (t : ℚ); let g := f.reverse; let j : Fin 1 → ℕ := fun _ ↦ k
  have hj : StrictMono j := Subsingleton.strictMono j
  have ht_hi' : t < ((2 ^ k : ℕ) : ℤ) + ((2 ^ k : ℕ) : ℤ) := by
    linarith [show (2 : ℤ) ^ (k + 1) = ((2 ^ k : ℕ) : ℤ) + ((2 ^ k : ℕ) : ℤ) by push_cast; ring]
  have hv := binaryKrawtchouk_coeff_valuations (n := 2 ^ k) zero_lt_one hj (by simp [j])
    (by exact_mod_cast ht_lo) (by simpa [j] using ht_hi')
  have hdb := (isDegreeBasedTwoAdicNewtonPolygon_iff_of_strictMono hj (by simp [j])).mp
    (isDegreeBasedTwoAdicNewtonPolygon_binaryKrawtchouk_of_strictMono (n := 2 ^ k) zero_lt_one j hj
      (by simp [j]) t (by exact_mod_cast ht_lo) (by simpa [j] using ht_hi'))
  have hg_coeff (u : ℕ) (hu : u ≤ 2 ^ k) : g.coeff u = f.coeff (2 ^ k - u) := by
    rw [coeff_reverse, natDegree_binaryKrawtchouk, revAt_le hu]
  have hg0 : twoAdicValuation (g.coeff 0) = 1 := by
    have h := hv.1 0 (by decide)
    rw [show prefixPowSum j 0 = 0 by simp [prefixPowSum], ← hg_coeff 0 (by positivity)] at h
    simpa using h
  refine ⟨hg0, ?_, fun u hu ↦ ?_, by simpa [j] using hdb.2⟩
  · have h := hv.1 1 (by decide)
    rw [show prefixPowSum j 1 = 2 ^ k by simp [prefixPowSum, j], ← hg_coeff (2 ^ k) le_rfl] at h
    simpa using h
  · rcases Nat.eq_zero_or_pos u with rfl | hpos; · rw [hg0]
    have h := hv.2 ⟨0, zero_lt_one⟩ u (by simpa [prefixPowSum] using hpos)
      (by simpa [prefixPowSum, j] using hu); rw [← hg_coeff u hu.le] at h; simpa using h
/-- For `k ≥ 0` and `t ∈ [2^k, 2^{k+1}) ∩ ℤ`, the reversed polynomial of `K_{2^k}^{(t)}(x)` lifts
along `ℤ_{(2)} →+* ℚ` to an Eisenstein polynomial at the maximal ideal of `ℤ_{(2)}`. -/
theorem exists_reverse_lift_isEisensteinAt_binaryKrawtchouk_two_pow (k : ℕ) (t : ℤ)
    (ht_lo : (2 ^ k : ℤ) ≤ t) (ht_hi : t < (2 ^ (k + 1) : ℤ)) :
    ∃ P : (Localization.AtPrime (Ideal.span {(2 : ℤ)}))[X],
      P.map twoLocToRat = (binaryKrawtchouk (2 ^ k) (t : ℚ)).reverse ∧ P.IsEisensteinAt
        (IsLocalRing.maximalIdeal (Localization.AtPrime (Ideal.span {(2 : ℤ)}))) := by
  let f := binaryKrawtchouk (2 ^ k) (t : ℚ); let g := f.reverse
  have hf_deg : f.natDegree = 2 ^ k := natDegree_binaryKrawtchouk (2 ^ k) (t : ℚ)
  obtain ⟨hg0, hgn, hgp, _⟩ := reverse_binaryKrawtchouk_two_pow_valuations k ht_lo ht_hi
  have hg_nonneg (u : ℕ) : 0 ≤ twoAdicValuation (g.coeff u) := by
    rcases lt_trichotomy u (2 ^ k) with hlt | rfl | hgt
    · exact zero_le_one.trans (hgp u hlt)
    · rw [hgn]
    · rw [coeff_reverse, hf_deg, revAt_eq_self_of_lt hgt,
        coeff_eq_zero_of_natDegree_lt (hf_deg ▸ hgt), AddValuation.map_zero]; exact le_top
  have hnum_eq (q : ℚ) : ((q.num : ℤ) : ℚ) = q * (q.den : ℚ) := by
    rw [← div_mul_cancel₀ (q.num : ℚ) (Nat.cast_ne_zero.mpr q.den_nz), Rat.num_div_den]
  have hden_odd (u : ℕ) : ((g.coeff u).den : ℤ) ∈ spanTwo.primeCompl := fun hmem ↦ by
    rcases Ideal.mem_span_singleton.mp hmem with ⟨c, hc⟩
    have hnum_compl : (g.coeff u).num ∈ spanTwo.primeCompl := fun hnum ↦ by
      have hg := Nat.dvd_gcd (Int.natCast_dvd.mp (Ideal.mem_span_singleton.mp hnum))
        (Int.natCast_dvd_natCast.mp ⟨c, hc⟩)
      rw [(g.coeff u).reduced] at hg; exact absurd (Nat.le_of_dvd zero_lt_one hg) (by decide)
    have hvc := congrArg twoAdicValuation (hnum_eq (g.coeff u))
    rw [twoAdicValuation_primeCompl_eq_zero ⟨_, hnum_compl⟩,
      show ((g.coeff u).den : ℚ) = 2 * (c : ℚ) by exact_mod_cast hc,
      twoAdicValuation.map_mul, twoAdicValuation.map_mul, twoAdicValuation_two] at hvc
    exact absurd ((by simp : (1 : WithTop ℝ) = 0 + (1 + 0)).trans_le
      ((add_le_add (hg_nonneg u) (add_le_add (le_rfl : (1 : WithTop ℝ) ≤ 1)
        (padicAddValuation_intCast_nonneg 2 c))).trans_eq hvc.symm)) (by norm_num)
  have hnum_val (u : ℕ) : twoAdicValuation ↑(g.coeff u).num = twoAdicValuation (g.coeff u) := by
    rw [hnum_eq (g.coeff u), twoAdicValuation.map_mul,
      show ((g.coeff u).den : ℚ) = (((g.coeff u).den : ℤ) : ℚ) by norm_cast,
      twoAdicValuation_primeCompl_eq_zero ⟨_, hden_odd u⟩, add_zero]
  let liftCoeff (u : ℕ) : TwoLoc := IsLocalization.mk' TwoLoc (g.coeff u).num ⟨_, hden_odd u⟩
  let P : TwoLoc[X] := ∑ u ∈ Finset.range (2 ^ k + 1), C (liftCoeff u) * X ^ u
  have hP_coeff (u : ℕ) : P.coeff u = if u ≤ 2 ^ k then liftCoeff u else 0 := by
    simpa only [Nat.lt_succ_iff] using coeff_sum_range_C_mul_X_pow (2 ^ k + 1) liftCoeff u
  have hP_map : P.map twoLocToRat = g := by
    ext u; rw [coeff_map, hP_coeff u]; split_ifs with hu
    · dsimp [liftCoeff]; rw [twoLocToRat_mk']; exact Rat.num_div_den (g.coeff u)
    · have hgt := not_le.mp hu; rw [map_zero, coeff_reverse, hf_deg, revAt_eq_self_of_lt hgt,
        coeff_eq_zero_of_natDegree_lt (hf_deg ▸ hgt)]
  have hP_deg : P.natDegree = 2 ^ k := le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun u hu ↦
      by rw [hP_coeff u, ite_eq_right_iff.mpr (by omega)])
    (le_natDegree_of_ne_zero fun h0 ↦ by
      have hm := congrArg (·.coeff (2 ^ k)) hP_map; rw [coeff_map, h0, map_zero] at hm
      rw [← hm, AddValuation.map_zero] at hgn; exact WithTop.top_ne_zero hgn)
  refine ⟨P, hP_map, ⟨?_, fun {u} hu ↦ ?_, fun hmem2 ↦ ?_⟩⟩
  · rw [leadingCoeff, hP_deg, hP_coeff (2 ^ k), ite_eq_left_iff.mpr (fun h ↦ (h le_rfl).elim)]
    dsimp only [liftCoeff]; rw [IsLocalization.AtPrime.mk'_mem_maximal_iff TwoLoc spanTwo]
    exact mem_primeCompl_of_twoAdicValuation_eq_zero ((hnum_val (2 ^ k)).trans hgn)
  · rw [hP_deg] at hu; rw [hP_coeff u, ite_eq_left_iff.mpr (fun h ↦ (h hu.le).elim)]
    dsimp only [liftCoeff]; rw [IsLocalization.AtPrime.mk'_mem_maximal_iff TwoLoc spanTwo]
    by_contra hodd; have hvc := hnum_val u
    rw [twoAdicValuation_primeCompl_eq_zero ⟨_, hodd⟩] at hvc
    exact absurd ((hgp u hu).trans_eq hvc.symm) (by norm_num)
  · rw [← Localization.AtPrime.map_eq_maximalIdeal (I := spanTwo), Ideal.map_span,
      Set.image_singleton, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem2
    rcases hmem2 with ⟨y, hy_eq⟩; obtain ⟨w, hw⟩ := IsLocalization.surj spanTwo.primeCompl y
    have hrat := congrArg twoLocToRat (show P.coeff 0 * algebraMap ℤ TwoLoc (w.2 : ℤ) =
      (algebraMap ℤ TwoLoc 2) ^ 2 * algebraMap ℤ TwoLoc w.1 by rw [hy_eq, mul_assoc, hw])
    have hc0_map : twoLocToRat (P.coeff 0) = g.coeff 0 := by rw [← coeff_map, hP_map]
    simp only [map_mul, map_pow, hc0_map, twoLocToRat_algebraMap] at hrat
    have hvc := congrArg twoAdicValuation hrat
    rw [twoAdicValuation.map_mul, hg0, twoAdicValuation_primeCompl_eq_zero w.2, add_zero, sq,
      Int.cast_ofNat, twoAdicValuation.map_mul, twoAdicValuation.map_mul,
      twoAdicValuation_two] at hvc
    exact absurd (WithTop.coe_le_coe.mp ((show ((2 : ℝ) : WithTop ℝ) = 1 + 1 + 0 by
      rw [add_zero, ← WithTop.coe_one, ← WithTop.coe_add]; norm_num).trans_le
      ((add_le_add (le_rfl : (1 + 1 : WithTop ℝ) ≤ 1 + 1)
        (padicAddValuation_intCast_nonneg 2 w.1)).trans_eq hvc.symm))) (by norm_num)
/-- If `k ≥ 0` and `t ∈ [2^k, 2^{k+1}) ∩ ℤ`, then `K_{2^k}^{(t)}(x)` is irreducible in `ℚ[X]`. -/
theorem irreducible_binaryKrawtchouk_two_pow (k : ℕ) (t : ℤ)
    (ht_lo : (2 ^ k : ℤ) ≤ t) (ht_hi : t < (2 ^ (k + 1) : ℤ)) :
    Irreducible (binaryKrawtchouk (2 ^ k) (t : ℚ)) := by
  let f := binaryKrawtchouk (2 ^ k) (t : ℚ)
  have hf_deg : f.natDegree = 2 ^ k := natDegree_binaryKrawtchouk (2 ^ k) (t : ℚ)
  obtain ⟨_, hgn, _, hslopes⟩ := reverse_binaryKrawtchouk_two_pow_valuations k ht_lo ht_hi
  have hf0_ne : f.coeff 0 ≠ 0 := fun h0 ↦ WithTop.top_ne_zero (by
    rw [← hgn, coeff_reverse, hf_deg, revAt_le le_rfl, Nat.sub_self, h0, AddValuation.map_zero])
  refine Polynomial.irreducible_of_forall_mem_newtonSlopes_eq_div (v := twoAdicValuation)
    (fun _ hx ↦ exists_int_padicAddValuation 2 hx) hf0_ne (by rw [hf_deg]; positivity) (a := 1)
    (Nat.coprime_one_left _) fun m hm ↦ ?_
  have hneg : -m ∈ cullinanNewtonSlopes 2 f := (cullinanNewtonSlopes_eq_map_neg 2 f).symm ▸
    twoAdicValuation_def ▸ Multiset.mem_map.mpr ⟨m, hm, rfl⟩
  rw [hslopes, Multiset.mem_replicate] at hneg
  have hm_eq := hneg.2; rw [hf_deg]; push_cast at hm_eq ⊢; rw [one_div]; linarith
end Papers.arxiv_2212_07539
