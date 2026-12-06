module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shashi Bhushan Kotwal, Chinmoy Kundu,
   Sudhakar Modem, Mark F. Flanagan, "Transmitter Selection for Secrecy in Frequency-Selective
   Fading with Multiple Eavesdroppers and Wireless Backhaul Links", arXiv:2212.11543 (v1),
   https://arxiv.org/abs/2212.11543. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import Mathlib.NumberTheory.Harmonic.Defs

import Mathlib.Algebra.Polynomial.PartialFractions
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Combinatorial Expansions, Incomplete-Gamma Integrals, and Partial Fractions

Product-of-sums index expansions, Gamma-moment and incomplete-Gamma Laplace integrals on `(1, ∞)`,
single- and multi-pole partial fractions with scaling and high-SNR limits, pole-grouping partitions,
and Erlang tail bounds for `arXiv:2212.11543v1`. In Eq. (41) (`main.tex:555`), the printed
exponent of `(1 + a)` is `M_E + \widehat{m}_E^{(n)} - j - 1` instead of `\phi^{(k,n)} - j - 1`;
`integral_Ioi_one_pow_div_add_pow` establishes the exact formula with `\phi - j - 1`.
-/

public section
noncomputable section
namespace Papers.arxiv_2212_11543
open Filter MeasureTheory Set
open scoped Topology
open Real (exp log rpow_natCast rpow_neg rpow_intCast)
open Finset hiding Ioi Ici Ico Icc Nonempty mem_singleton mem_image ext mem_univ
private lemma sc {ι M : Type*} [AddCommMonoid M] {s : Finset ι} {f g : ι → M} (h : ∀ i ∈ s, f i = g
    i) : ∑ i ∈ s, f i = ∑ i ∈ s, g i := sum_congr rfl h
private lemma si {f g : ℝ → ℝ} (h : EqOn f g (Ioi 1)) : ∫ x in Ioi (1 : ℝ), f x = ∫ x in Ioi (1 :
    ℝ), g x := setIntegral_congr_fun measurableSet_Ioi h
private lemma ev0 {P : ℝ → Prop} (h : ∀ x > 0, P x) : ∀ᶠ x in atTop, P x := (eventually_gt_atTop
    0).mono h
private lemma tPowSub {α : Type*} {f : α → ℝ} {l : Filter α} {c : ℝ} (h : Tendsto f l (𝓝 c)) (m : ℕ)
    (k : ℝ) : Tendsto (fun x ↦ k * (f x ^ m - c ^ m)) l (𝓝 0) := by
  simpa using ((h.pow m).sub_const (c ^ m)).const_mul k
/-! ### Finite index types and product-of-sums expansions -/
/-- Dependent index triple `(mD, mu, l)` with `mD < MD`, `mu ≤ mD`, and `l ≤ mD - mu`. -/
abbrev MDTriple (MD : ℕ) : Type := Σ (mD : Fin MD) (mu : Fin (mD.1 + 1)), Fin (mD.1 - mu.1 + 1)
/-- Index tuple `(t, n, mE)` for the exact OS selection sum over transmitters. -/
abbrev OSTerm (MD N ME : ℕ) : Type := Σ (_t : MDTriple MD) (n : Fin N), (Fin n.1 → Fin ME)
/-- Index tuple `(mD, n, mE)` for the high-SNR OS selection sum over transmitters. -/
abbrev OSHighTerm (MD N ME : ℕ) : Type := Σ (_mD : Fin MD) (n : Fin N), (Fin n.1 → Fin ME)
/-- Expansion of `(∑ i : Fin M, f i) ^ n` as a sum of products over `Fin n → Fin M`. -/
theorem pow_sum_fin {R : Type*} [CommSemiring R] (M n : ℕ) (f : Fin M → R) : (∑ i : Fin M, f i) ^ n
    = ∑ v : Fin n → Fin M, ∏ p : Fin n, f (v p) := (Fin.prod_const n _).symm.trans (Fintype.prod_sum
    _)
/-- Expansion of the triple destination-index sum raised to the `k`-th power. -/
theorem pow_sum_mdTriple {R : Type*} [CommSemiring R] (MD k : ℕ) (f : (mD : Fin MD) → (mu : Fin
    (mD.1 + 1)) → Fin (mD.1 - mu.1 + 1) → R) : (∑ mD : Fin MD, ∑ mu : Fin (mD.1 + 1), ∑ l : Fin
    (mD.1 - mu.1 + 1), f mD mu l) ^ k = ∑ t : Fin k → MDTriple MD, ∏ q : Fin k, f (t q).1 (t q).2.1
    (t q).2.2 := by
  rw [show _ ^ k = (∑ t : MDTriple MD, f t.1 t.2.1 t.2.2) ^ k by simp only [Fintype.sum_sigma],
    ← Fin.prod_const k _, Fintype.prod_sum]
/-- Nested dependent-vector form of the `k`-th power triple-sum expansion. -/
theorem pow_sum_mdTriple_nested {R : Type*} [CommSemiring R] (MD k : ℕ) (f : (mD : Fin MD) → (mu :
    Fin (mD.1 + 1)) → Fin (mD.1 - mu.1 + 1) → R) : (∑ mD : Fin MD, ∑ mu : Fin (mD.1 + 1), ∑ l : Fin
    (mD.1 - mu.1 + 1), f mD mu l) ^ k = ∑ mD : Fin k → Fin MD, ∑ mu : (q : Fin k) → Fin ((mD q).1 +
    1), ∑ l : (q : Fin k) → Fin ((mD q).1 - (mu q).1 + 1), ∏ q : Fin k, f (mD q) (mu q) (l q) := by
  rw [← Fin.prod_const k _, Fintype.prod_sum]; refine sc fun mD _ ↦ ?_; rw [Fintype.prod_sum]
  exact sc fun mu _ ↦ Fintype.prod_sum _
/-- Expansion of the full OS index sum raised to the `k`-th power over `Fin k → OSTerm MD N ME`. -/
theorem pow_sum_osTerm {R : Type*} [CommSemiring R] (MD N ME k : ℕ) (h : (mD : Fin MD) → (mu : Fin
    (mD.1 + 1)) → Fin (mD.1 - mu.1 + 1) → (n : Fin N) → (Fin n.1 → Fin ME) → R) : (∑ mD : Fin MD, ∑
    mu : Fin (mD.1 + 1), ∑ l : Fin (mD.1 - mu.1 + 1), ∑ n : Fin N, ∑ mE : Fin n.1 → Fin ME, h mD mu
    l n mE) ^ k = ∑ t : Fin k → OSTerm MD N ME, ∏ q : Fin k, h (t q).1.1 (t q).1.2.1 (t q).1.2.2 (t
    q).2.1 (t q).2.2 := by
  rw [show _ ^ k = (∑ t : OSTerm MD N ME, h t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2) ^ k
    by simp only [Fintype.sum_sigma], ← Fin.prod_const k _, Fintype.prod_sum]
/-- Expansion of the high-SNR OS index sum raised to the `k`-th power. -/
theorem pow_sum_osHighTerm {R : Type*} [CommSemiring R] (MD N ME k : ℕ) (h : Fin MD → (n : Fin N) →
    (Fin n.1 → Fin ME) → R) : (∑ mD : Fin MD, ∑ n : Fin N, ∑ mE : Fin n.1 → Fin ME, h mD n mE) ^ k =
    ∑ t : Fin k → OSHighTerm MD N ME, ∏ q : Fin k, h (t q).1 (t q).2.1 (t q).2.2 := by
  rw [show _ ^ k = (∑ t : OSHighTerm MD N ME, h t.1 t.2.1 t.2.2) ^ k
    by simp only [Fintype.sum_sigma], ← Fin.prod_const k _, Fintype.prod_sum]
/-! ### Gamma-moment and incomplete-Gamma Laplace integrals -/
/-- Integrability of `y ^ m * exp (-(c * y))` on `(0, ∞)` for `m : ℕ` and `0 < c`. -/
theorem integrableOn_Ioi_zero_pow_mul_exp_neg_mul (m : ℕ) {c : ℝ} (hc : 0 < c) : IntegrableOn (fun y
    : ℝ ↦ y ^ m * Real.exp (-(c * y))) (Ioi 0) := (Real.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos
    (s := (m : ℝ) + 1) (by positivity) hc le_rfl).congr_fun (fun _ _ ↦ by simp [rpow_natCast])
    measurableSet_Ioi
/-- Exponential moment integral `∫ y in (0, ∞), y ^ m * exp (-(c * y)) = m! / c ^ (m + 1)`. -/
theorem integral_Ioi_zero_pow_mul_exp_neg_mul (m : ℕ) {c : ℝ} (hc : 0 < c) : ∫ y in Ioi (0 : ℝ), y ^
    m * Real.exp (-(c * y)) = (m.factorial : ℝ) / c ^ (m + 1) := by
  rw [setIntegral_congr_fun measurableSet_Ioi (fun y _ ↦ by simp [← rpow_natCast] : EqOn _
    (fun y ↦ y ^ ((m : ℝ) + 1 - 1) * exp (-(c * y))) _),
    Real.integral_Ioi_zero_rpow_mul_exp_neg_mul (by positivity) hc, Real.Gamma_nat_eq_factorial,
    ← Nat.cast_succ, rpow_neg hc.le, rpow_natCast, inv_mul_eq_div]
/-- Auxiliary scaled upper incomplete Gamma `b ^ Θ * exp (b * a) * Γ(-Θ, b * (1 + a))`. -/
@[expose] def wGamma (b a : ℝ) (Theta : ℤ) : ℝ := b ^ (Theta : ℝ) * Real.exp (b * a) *
    Real.upperIncompleteGamma (-(Theta : ℝ)) (b * (1 + a))
/-- Unfolding lemma for `wGamma`. -/
theorem wGamma_def (b a : ℝ) (Theta : ℤ) : wGamma b a Theta = b ^ (Theta : ℝ) * Real.exp (b * a) *
    Real.upperIncompleteGamma (-(Theta : ℝ)) (b * (1 + a)) := rfl
private lemma iShift (a : ℝ) (f g : ℝ → ℝ) (h : EqOn f (fun x ↦ g (x + a)) (Ioi 1)) : (IntegrableOn
    g (Ioi (1 + a)) → IntegrableOn f (Ioi 1)) ∧ ∫ x in Ioi 1, f x = ∫ u in Ioi (1 + a), g u := by
  have p : (· + a) ⁻¹' Ioi (1 + a) = Ioi 1 := (by ext; simp); have m := measurePreserving_add_right
    volume a; have e := (MeasurableEquiv.addRight a).measurableEmbedding; exact ⟨fun hg ↦ (p ▸
    (m.integrableOn_comp_preimage e).2 hg).congr_fun (fun _ hx ↦ (h hx).symm) measurableSet_Ioi,
    by rw [si h, ← p, m.setIntegral_preimage_emb e g _]⟩
private lemma sExp {b a : ℝ} (hb : 0 < b) (ha : 0 < a) (t : ℤ) : IntegrableOn (fun x ↦ exp (-(b *
    x)) / (x + a) ^ t) (Ioi 1) ∧ ∫ x in Ioi 1, exp (-(b * x)) / (x + a) ^ t = wGamma b a (t - 1)
    := by
  have hs := iShift a (fun x ↦ exp (-(b * x)) / (x + a) ^ t) (fun u ↦ exp (b * a) * (u ^ (1 - (t :
    ℝ) - 1) * exp (-(b * u)))) fun x _ ↦ by
      dsimp; rw [div_eq_mul_inv, ← zpow_neg, ← rpow_intCast _ (-t), Int.cast_neg,
        sub_sub_cancel_left (1 : ℝ) (t : ℝ), show -(b * x) = b * a + -(b * (x + a)) by ring,
        Real.exp_add]; ring
  refine ⟨hs.1 ((Real.integrableOn_rpow_mul_exp_neg_mul_Ioi (a := 1 + a) (s := 1 - (t : ℝ)) hb
    (by linarith)).const_mul _), ?_⟩; rw [hs.2, integral_const_mul,
    Real.integral_Ioi_rpow_mul_exp_neg_mul _ hb (by linarith), wGamma_def]; simp_rw [Int.cast_sub,
    Int.cast_one, neg_sub]; ring
/-- Integrability of `exp (-(b * x)) / (x + a) ^ t` on `(1, ∞)`. -/
theorem integrableOn_Ioi_one_exp_neg_div_add_zpow {b a : ℝ} (hb : 0 < b) (ha : 0 < a) (t : ℤ) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-(b * x)) / (x + a) ^ t) (Ioi 1) := (sExp hb ha t).1
/-- Shifted Laplace tail integral `∫ x in (1, ∞), exp (-(b * x)) / (x + a) ^ t`. -/
theorem integral_Ioi_one_exp_neg_div_add_zpow {b a : ℝ} (hb : 0 < b) (ha : 0 < a) (t : ℤ) : ∫ x in
    Ioi (1 : ℝ), Real.exp (-(b * x)) / (x + a) ^ t = wGamma b a (t - 1) := (sExp hb ha t).2
private lemma iSum {α} (s : Finset α) (g : ℝ → ℝ) (c : α → ℝ) (f : α → ℝ → ℝ) (hf : ∀ i ∈ s,
    IntegrableOn (f i) (Ioi 1)) (hg : EqOn g (fun x ↦ ∑ i ∈ s, c i * f i x) (Ioi 1)) : ∫ x in Ioi 1,
    g x = ∑ i ∈ s, c i * ∫ x in Ioi 1, f i x := (si hg).trans ((integral_finsetSum _ fun i hi ↦ (hf
    i hi).const_mul _).trans (sc fun _ _ ↦ integral_const_mul _ _))
private lemma iSub {α} (s : Finset α) {g f0 : ℝ → ℝ} {A I₀ : ℝ} {c I₁ : α → ℝ} {f : α → ℝ → ℝ} (hf0
    : IntegrableOn f0 (Ioi 1) ∧ ∫ x in Ioi 1, f0 x = I₀) (hf : ∀ i ∈ s, IntegrableOn (f i) (Ioi 1) ∧
    ∫ x in Ioi 1, f i x = I₁ i) (hg : EqOn g (fun x ↦ A * f0 x - ∑ i ∈ s, c i * f i x) (Ioi 1)) : ∫
    x in Ioi 1, g x = A * I₀ - ∑ i ∈ s, c i * I₁ i := by
  rw [si hg, integral_sub (hf0.1.const_mul _) (integrable_finsetSum _ fun i hi ↦ (hf i
    hi).1.const_mul _), integral_const_mul, hf0.2, iSum s _ c f (fun i hi ↦ (hf i hi).1) fun _ _ ↦
    rfl]; exact congrArg (_ - ·) (sc fun i hi ↦ by rw [(hf i hi).2])
private lemma expX {b : ℝ} (hb : 0 < b) : IntegrableOn (fun x : ℝ ↦ exp (-(b * x)) / x) (Ioi 1) ∧ ∫
    x in Ioi (1 : ℝ), exp (-(b * x)) / x = Real.upperIncompleteGamma 0 b := by
  have h x : exp (-(b * x)) / x = x ^ ((0 : ℝ) - 1) * exp (-(b * x)) :=
    (by simp [Real.rpow_neg_one, div_eq_inv_mul]); refine
    ⟨(Real.integrableOn_rpow_mul_exp_neg_mul_Ioi (s := 0) hb zero_lt_one).congr_fun (fun _ _ ↦ (h
    _).symm) measurableSet_Ioi, ?_⟩; simpa [Real.scaledUpperGamma_def] using (si fun _ _ ↦ h
    _).trans (Real.integral_Ioi_one_rpow_mul_exp_neg_mul 0 hb)
private lemma iDiv1 (f D g : ℝ → ℝ) (hf : IntegrableOn f (Ioi 1)) (hDc : ContinuousOn D (Ioi 1))
    (hnn : ∀ x ∈ Ioi 1, 0 ≤ f x) (hle : ∀ x ∈ Ioi 1, 1 ≤ D x) (hg : EqOn (fun x ↦ f x / D x) g (Ioi
    1)) : IntegrableOn g (Ioi 1) := IntegrableOn.congr_fun (hf.mono' (hf.1.div₀
    (hDc.aestronglyMeasurable measurableSet_Ioi)) ((ae_restrict_mem measurableSet_Ioi).mono fun x hx
    ↦ (Real.norm_of_nonneg (div_nonneg (hnn x hx) (zero_le_one.trans (hle x hx)))).symm ▸
    div_le_self (hnn x hx) (hle x hx))) hg measurableSet_Ioi
/-- Integrability of `exp (-(b * x)) / (x * (x + a) ^ theta)` on `(1, ∞)`. -/
theorem integrableOn_Ioi_one_exp_neg_div_x_mul_add_pow {b a : ℝ} (hb : 0 < b) (ha : 0 < a) (theta :
    ℕ) : IntegrableOn (fun x : ℝ ↦ Real.exp (-(b * x)) / (x * (x + a) ^ theta)) (Ioi 1) := iDiv1 _
    (fun x ↦ (x + a) ^ theta) _ (expX hb).1 (by fun_prop) (fun x (hx : 1 < x) ↦ by positivity) (fun
    x (hx : 1 < x) ↦ one_le_pow₀ (by linarith)) fun _ _ ↦ div_div _ _ _
private lemma sPF {a x : ℝ} (ha : a ≠ 0) (hx : x ≠ 0) (hxa : x + a ≠ 0) {k : ℕ} (hk : 1 ≤ k) : 1 /
    (x * (x + a) ^ k) = a⁻¹ ^ k / x - ∑ t ∈ Finset.Icc 1 k, a⁻¹ ^ (k - t + 1) / (x + a) ^ t := by
  induction k, hk using Nat.le_induction with
  | base => simp; field_simp; ring
  | succ k hk ih =>
    rw [show 1 / (x * (x + a) ^ (k + 1)) = a⁻¹ * (1 / (x * (x + a) ^ k)) - a⁻¹ / (x + a) ^ (k + 1)
      by rw [pow_succ]; field_simp; ring, ih, sum_Icc_succ_top (by omega), mul_sub, mul_sum];
      simp_rw [← mul_div_assoc, ← pow_succ']; rw [sc fun t ht
      ↦ by rw [← Nat.sub_add_comm (mem_Icc.1 ht).2], Nat.sub_self, zero_add, pow_one, sub_sub]
/-- Exact single-pole `\mathcal{I}_0` integral with exponential decay on `(1, ∞)`. -/
theorem integral_Ioi_one_exp_neg_div_x_mul_add_pow {b a : ℝ} (hb : 0 < b) (ha : 0 < a) {theta : ℕ}
    (htheta : 1 ≤ theta) : ∫ x in Ioi (1 : ℝ), Real.exp (-(b * x)) / (x * (x + a) ^ theta) = a ^
    (-(theta : ℤ)) * Real.upperIncompleteGamma 0 b - ∑ t ∈ Finset.Icc 1 theta, a ^ (-((theta - t + 1
    : ℕ) : ℤ)) * wGamma b a ((t : ℤ) - 1) :=
  iSub (Finset.Icc 1 theta) (expX hb) (fun t _ ↦ by simpa only [zpow_natCast] using sExp hb ha t)
    fun x (hx : 1 < x) ↦ by
      simp_rw [zpow_neg, zpow_natCast, ← inv_pow, div_eq_mul_inv (exp _), ← one_div, sPF ha.ne'
        (by linarith) (by linarith) htheta, mul_sub, mul_sum]
      exact congrArg₂ (· - ·) (by ring) (sc fun _ _ ↦ by ring)
private lemma iPowExp {b : ℝ} (hb : 0 < b) (m : ℕ) {D : ℝ → ℝ} (hDc : ContinuousOn D (Ioi 1)) (hD1 :
    ∀ x ∈ Ioi 1, 1 ≤ D x) : IntegrableOn (fun x ↦ x ^ m * exp (-(b * x)) / D x) (Ioi 1) := iDiv1 _ D
    _ ((integrableOn_Ioi_zero_pow_mul_exp_neg_mul m hb).mono_set (Ioi_subset_Ioi zero_le_one)) hDc
    (fun x (hx : 1 < x) ↦ by positivity) hD1 fun _ _ ↦ rfl
/-- Integrability of `x ^ m * exp (-(b * x)) / (x + a) ^ theta` on `(1, ∞)`. -/
theorem integrableOn_Ioi_one_pow_mul_exp_neg_div_add_pow {b a : ℝ} (hb : 0 < b) (ha : 0 < a) (m
    theta : ℕ) : IntegrableOn (fun x : ℝ ↦ x ^ m * Real.exp (-(b * x)) / (x + a) ^ theta) (Ioi 1) :=
    iPowExp hb m (by fun_prop) fun x (hx : 1 < x) ↦ one_le_pow₀ (by linarith)
private lemma sBin (a x : ℝ) {d : ℕ} (hd : 1 ≤ d) : x ^ (d - 1) = ∑ j ∈ range d, ((d - 1).choose j :
    ℝ) * (-a) ^ (d - 1 - j) * (x + a) ^ j := by
  rw [show x ^ (d - 1) = ((x + a) + -a) ^ (d - 1) by ring, add_pow, Nat.sub_add_cancel hd]
  exact sc fun _ _ ↦ by ring
/-- Exact single-pole `\mathcal{I}_1` integral with exponential decay on `(1, ∞)`. -/
theorem integral_Ioi_one_pow_mul_exp_neg_div_add_pow {b a : ℝ} (hb : 0 < b) (ha : 0 < a) {d : ℕ} (hd
    : 1 ≤ d) (theta : ℕ) : ∫ x in Ioi (1 : ℝ), x ^ (d - 1) * Real.exp (-(b * x)) / (x + a) ^ theta =
    ∑ j ∈ Finset.range d, ((d - 1).choose j : ℝ) * (-a) ^ (d - 1 - j) * wGamma b a ((theta : ℤ) - (j
    : ℤ) - 1) := by
  rw [iSum (range d) _ (fun j ↦ ((d - 1).choose j : ℝ) * (-a) ^ (d - 1 - j)) (fun j x ↦ exp (-(b *
    x)) / (x + a) ^ ((theta : ℤ) - (j : ℤ)))
    (fun _ _ ↦ integrableOn_Ioi_one_exp_neg_div_add_zpow hb ha _) fun x (hx : 1 < x) ↦ by
      have : 0 < x + a := (by linarith); rw [sBin a x hd, sum_mul, sum_div]; refine sc fun j _ ↦ ?_;
        rw [zpow_sub₀ this.ne', zpow_natCast, zpow_natCast]; field_simp]
  exact sc fun _ _ ↦ by rw [integral_Ioi_one_exp_neg_div_add_zpow hb ha _, mul_assoc]
/-! ### Single-pole high-SNR rational integrals and harmonic asymptotics -/
private lemma tInv1 (a : ℝ) : Tendsto (fun x : ℝ ↦ 1 + a / x) atTop (𝓝 1) := by
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_const_nhds.div_atTop tendsto_id)
private lemma tDiv1' : Tendsto (fun a : ℝ ↦ a / (1 + a)) atTop (𝓝 1) := (inv_one (G := ℝ) ▸ (tInv1
    1).inv₀ one_ne_zero).congr' (ev0 fun a ha ↦ by dsimp; field_simp [ha.ne']; ring)
private lemma tLog : Tendsto (fun a ↦ log (1 + a) - log a) atTop (𝓝 0) := (Real.log_one ▸
    (Real.continuousAt_log one_ne_zero).tendsto.comp (tInv1 1)).congr' (ev0 fun a ha ↦ by
  dsimp; rw [← Real.log_div (by positivity) ha.ne', add_div, div_self ha.ne', one_div, add_comm])
private lemma iDivX {a : ℝ} (ha : 0 < a) : IntegrableOn (fun x ↦ 1 / (x * (x + a))) (Ioi 1) ∧ ∫ x in
    Ioi 1, 1 / (x * (x + a)) = a⁻¹ * log (1 + a) := by
  have hF x (hx : 1 ≤ x) : HasDerivAt (fun x ↦ -(a⁻¹ * log (1 + a / x))) (1 / (x * (x + a))) x :=
    ((((Real.hasDerivAt_log (by positivity)).comp x (by simpa [div_eq_mul_inv] using
      ((hasDerivAt_inv (by linarith)).const_mul a).const_add 1)).const_mul a⁻¹).neg).congr_deriv
      (by have : 0 < x := (by linarith); field_simp)
  have ht : Tendsto (fun x ↦ -(a⁻¹ * log (1 + a / x))) atTop (𝓝 0) := by
    simpa using (((Real.continuousAt_log one_ne_zero).tendsto.comp (tInv1 a)).const_mul a⁻¹).neg
  exact ⟨integrableOn_Ioi_deriv_of_nonneg' hF (fun x (hx : 1 < x) ↦ by positivity) ht,
    by simpa using integral_Ioi_of_hasDerivAt_of_nonneg' hF (fun x (hx : 1 < x) ↦ by positivity) ht⟩
private lemma iDivP {a : ℝ} (ha : 0 < a) {t : ℕ} (ht : 2 ≤ t) : IntegrableOn (fun x ↦ 1 / (x + a) ^
    t) (Ioi 1) ∧ ∫ x in Ioi 1, 1 / (x + a) ^ t = 1 / ((t - 1 : ℝ) * (1 + a) ^ (t - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 2 := ⟨t - 2, by omega⟩
  have hs := iShift a (fun x ↦ 1 / (x + a) ^ (m + 2)) (fun u ↦ u ^ (-((m + 2 : ℕ) : ℝ)))
    fun x (hx : 1 < x) ↦ by dsimp; rw [one_div, rpow_neg (by linarith), rpow_natCast]
  refine ⟨hs.1 (integrableOn_Ioi_rpow_of_lt (by push_cast; linarith) (by linarith)), ?_⟩; rw [hs.2,
    integral_Ioi_rpow_of_lt (by push_cast; linarith) (by linarith), show -((m + 2 : ℕ) : ℝ) + 1 =
    -((m + 1 : ℕ) : ℝ) by push_cast; ring, rpow_neg (by linarith), rpow_natCast, show m + 2 - 1 = m
    + 1 by omega]; push_cast; field_simp [(by linarith : (m : ℝ) + 2 - 1 ≠ 0)]; ring
/-- Integrability of `1 / (x * (x + a) ^ phi)` on `(1, ∞)` for `0 < a` and `1 ≤ phi`. -/
theorem integrableOn_Ioi_one_div_x_mul_add_pow {a : ℝ} (ha : 0 < a) {phi : ℕ} (hphi : 1 ≤ phi) :
    IntegrableOn (fun x : ℝ ↦ 1 / (x * (x + a) ^ phi)) (Ioi 1) :=
  iDiv1 _ (fun x ↦ (x + a) ^ (phi - 1)) _ (iDivX ha).1 (by fun_prop) (fun x (hx : 1 < x)
    ↦ by positivity) (fun x (hx : 1 < x) ↦ one_le_pow₀ (by linarith))
    fun x _ ↦ by dsimp; rw [div_div, mul_assoc, ← pow_succ', Nat.sub_add_cancel hphi]
/-- Exact single-pole `\mathcal{I}_0` high-SNR integral on `(1, ∞)` without exponential decay. -/
theorem integral_Ioi_one_div_x_mul_add_pow {a : ℝ} (ha : 0 < a) {phi : ℕ} (hphi : 1 ≤ phi) : ∫ x in
    Ioi (1 : ℝ), 1 / (x * (x + a) ^ phi) = a ^ (-(phi : ℤ)) * Real.log (1 + a) - ∑ t ∈ Finset.Icc 2
    phi, a ^ (-((phi - t + 1 : ℕ) : ℤ)) / ((t - 1 : ℝ) * (1 + a) ^ (t - 1)) := by
  rw [iSub (Finset.Icc 2 phi) (A := a ^ (-(phi : ℤ)) * a)
    (c := fun t ↦ a ^ (-((phi - t + 1 : ℕ) : ℤ))) (iDivX ha) (fun t ht ↦ iDivP ha
    (mem_Icc.1 ht).1) fun x (hx : 1 < x) ↦ by
      simp_rw [zpow_neg, zpow_natCast, ← inv_pow]; have : 0 < x := (by linarith)
      rw [sPF ha.ne' this.ne' (by linarith) hphi, show Finset.Icc 1 phi = insert 1 (Finset.Icc 2
          phi) by ext t; simp; omega, sum_insert (by simp), pow_one, sub_add_eq_sub_sub,
        Nat.sub_add_cancel hphi]
      exact congrArg₂ (· - ·) (by field_simp; ring) (by simp_rw [mul_one_div]),
    ← mul_assoc, mul_inv_cancel_right₀ ha.ne']; simp_rw [mul_one_div]
private lemma iPowDiv {D : ℝ → ℝ} {m n : ℕ} (hmn : m + 1 < n) (hcD : ContinuousOn D (Ioi 1)) (hle :
    ∀ x ∈ Ioi (1 : ℝ), x ^ n ≤ D x) : IntegrableOn (fun x : ℝ ↦ x ^ m / D x) (Ioi 1) := by
  refine (integrableOn_Ioi_rpow_of_lt (a := -((n - m : ℕ) : ℝ)) (neg_lt_neg_iff.2
    (by exact_mod_cast (by omega : 1 < n - m))) zero_lt_one).mono' (((continuousOn_pow m).div hcD
    fun x (hx : 1 < x) ↦ ((pow_pos (by linarith) n).trans_le (hle x hx)).ne').aestronglyMeasurable
    measurableSet_Ioi)
    ((ae_restrict_mem measurableSet_Ioi).mono fun x (hx : 1 < x) ↦ by
      have hx0 : 0 < x := (by linarith); have hD := (pow_pos hx0 n).trans_le (hle x hx); rw
        [Real.norm_of_nonneg (by positivity), rpow_neg hx0.le, rpow_natCast, ← one_div,
        div_le_div_iff₀ hD (pow_pos hx0 _), one_mul, ← pow_add, Nat.add_sub_cancel' (by omega)];
        exact hle x hx)
/-- Integrability of `x ^ m / (x + a) ^ phi` on `(1, ∞)` whenever `0 < a` and `m + 1 < phi`. -/
theorem integrableOn_Ioi_one_pow_div_add_pow {a : ℝ} (ha : 0 < a) {m phi : ℕ} (hm : m + 1 < phi) :
    IntegrableOn (fun x : ℝ ↦ x ^ m / (x + a) ^ phi) (Ioi 1) := iPowDiv hm (by fun_prop) fun x (hx :
    1 < x) ↦ pow_le_pow_left₀ (by linarith) (by linarith) phi
/-- Exact single-pole `\mathcal{I}_1` high-SNR integral on `(1, ∞)` without exponential decay. -/
theorem integral_Ioi_one_pow_div_add_pow {a : ℝ} (ha : 0 < a) {d phi : ℕ} (hd : 1 ≤ d) (hdp : d <
    phi) : ∫ x in Ioi (1 : ℝ), x ^ (d - 1) / (x + a) ^ phi = ∑ j ∈ Finset.range d, ((d - 1).choose j
    : ℝ) * (-a) ^ (d - 1 - j) / ((phi - j - 1 : ℝ) * (1 + a) ^ (phi - j - 1)) := by
  rw [iSum (range d) _ (fun j ↦ ((d - 1).choose j : ℝ) * (-a) ^ (d - 1 - j)) (fun j x ↦ 1 / (x + a)
    ^ (phi - j)) (fun j hj ↦ (iDivP ha (by have := mem_range.1 hj; omega)).1)
    fun x (hx : 1 < x) ↦ by
      have : 0 < x + a := (by linarith); rw [sBin a x hd, sum_div]; refine sc fun j hj ↦ ?_; have :=
        mem_range.1 hj; rw [mul_div_assoc]; congr 1; rw [div_eq_div_iff (by positivity)
        (by positivity), one_mul, ← pow_add, Nat.add_sub_cancel' (by omega)]]
  exact sc fun j hj ↦ by have := mem_range.1 hj; rw [(iDivP ha (by omega)).2, mul_one_div,
    Nat.cast_sub (by omega)]
private lemma tSum {ι α : Type*} (s : Finset ι) {f : ι → α → ℝ} {l : Filter α} (hf : ∀ i ∈ s,
    Tendsto (f i) l (𝓝 0)) : Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 0) := (sum_fn s f).symm ▸
    sum_induction f (fun g ↦ Tendsto g l (𝓝 0)) (fun _ _ ha hb ↦ add_zero (0 : ℝ) ▸ ha.add hb)
    tendsto_const_nhds hf
/-- Rescaled single-pole `\mathcal{I}_0` high-SNR harmonic asymptotic limit as `a → ∞`. -/
theorem tendsto_singlePoleZero_highSNR_diff {phi : ℕ} (hphi : 1 ≤ phi) : Tendsto (fun a : ℝ ↦ a ^
    phi * (∫ x in Ioi (1 : ℝ), 1 / (x * (x + a) ^ phi)) - (Real.log a - (harmonic (phi - 1) : ℝ)))
    atTop (𝓝 0) := by
  have hharm : (harmonic (phi - 1) : ℝ) = ∑ t ∈ Finset.Icc 2 phi, ((t - 1 : ℝ))⁻¹ := by
    rw [← Finset.Ico_succ_right_eq_Icc, sum_Ico_eq_sum_range, Order.succ_eq_add_one, show phi + 1 -
      2 = phi - 1 by omega, harmonic, Rat.cast_sum]
    exact sc fun k _ ↦ by push_cast; ring
  refine (sub_zero (0 : ℝ) ▸ tLog.sub (tSum (Finset.Icc 2 phi) fun t _ ↦ by
    simpa [div_eq_inv_mul] using tPowSub tDiv1' (t - 1) (t - 1 : ℝ)⁻¹)).congr' (ev0 fun a ha ↦ ?_)
  dsimp; rw [integral_Ioi_one_div_x_mul_add_pow ha hphi, mul_sub, mul_sum, hharm, sub_sub_sub_comm,
    ← sum_sub_distrib]; simp_rw [zpow_neg, zpow_natCast]; rw [← mul_assoc, mul_inv_cancel₀
    (pow_ne_zero _ ha.ne'), one_mul]; refine congrArg (_ - ·) (sc fun t ht ↦ ?_); have := mem_Icc.1
    ht; rw [(congrArg (a ^ ·) (by omega : phi = phi - t + 1 + (t - 1))).trans (pow_add _ _ _),
    mul_pow, inv_pow]; field_simp [sub_ne_zero.2 (Nat.one_lt_cast.2 this.1).ne']
/-- Rescaled single-pole `\mathcal{I}_1` high-SNR asymptotic limit as `a → ∞`. -/
theorem tendsto_singlePolePow_highSNR_diff {d phi : ℕ} (hd : 1 ≤ d) (hdp : d < phi) : Tendsto (fun a
    : ℝ ↦ a ^ (phi - d) * (∫ x in Ioi (1 : ℝ), x ^ (d - 1) / (x + a) ^ phi) - ∑ j ∈ Finset.range d,
    ((d - 1).choose j : ℝ) * (-1 : ℝ) ^ (d - 1 - j) / ((phi : ℝ) - (j : ℝ) - 1)) atTop (𝓝 0) := by
  let c := fun j : ℕ ↦ ((d - 1).choose j : ℝ) * (-1 : ℝ) ^ (d - 1 - j) / ((phi : ℝ) - j - 1); refine
    (tSum (range d) (f := fun j a ↦ c j * ((a / (1 + a)) ^ (phi - j - 1) - 1)) fun j _
    ↦ by simpa only [one_pow] using tPowSub tDiv1' (phi - j - 1) (c j)).congr' (ev0 fun a ha ↦ ?_);
    dsimp; rw [integral_Ioi_one_pow_div_add_pow ha hd hdp, mul_sum, ← sum_sub_distrib]; refine sc
    fun j hj ↦ ?_; have hjlt := mem_range.1 hj; dsimp [c]; rw [mul_div_assoc', mul_left_comm (a ^
    (phi - d)), neg_eq_neg_one_mul a, mul_pow, mul_left_comm (a ^ (phi - d)), ← pow_add, show phi -
    d + (d - 1 - j) = phi - j - 1 by omega, div_pow]; have hpj : (j : ℝ) + 1 < phi :=
    (by exact_mod_cast (by omega : j + 1 < phi)); field_simp [show (phi : ℝ) - j - 1 ≠ 0
    by linarith]
/-! ### Multi-pole partial fractions, integrals, and high-SNR limits -/
section PartialFractions
open Polynomial
private lemma pDeg {ι : Type*} (s : Finset ι) (a : ι → ℝ) (p : ι → ℕ) : (∏ i ∈ s, (X + C (a i)) ^ p
    i).Monic ∧ (∏ i ∈ s, (X + C (a i)) ^ p i).natDegree = ∑ i ∈ s, p i :=
  ⟨monic_prod_of_monic _ _ fun i _ ↦ (monic_X_add_C _).pow _,
    by rw [natDegree_prod_of_monic _ _ fun k _ ↦ (monic_X_add_C _).pow _]; simp⟩
private lemma isCop {u v : ℝ} (huv : u ≠ v) : IsCoprime (X + C u) (X + C v) :=
  ⟨C (u - v)⁻¹, -C (u - v)⁻¹, by rw [neg_mul, ← sub_eq_add_neg, ← mul_sub, add_sub_add_left_eq_sub,
    ← C_sub, ← C_mul, inv_mul_cancel₀ (sub_ne_zero.2 huv), C_1]⟩
section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℝ) (p : ι → ℕ)
private abbrev pfE (i : ι) : ℝ[X] := ∏ k ∈ univ.erase i, (X + C (a k)) ^ p k
private lemma pEDeg (i : ι) (k : ℕ) : ((X + C (a i)) ^ k * pfE a p i).Monic ∧ ((X + C (a i)) ^ k *
    pfE a p i).natDegree = k + (∑ j, p j - p i) := by
  refine ⟨((monic_X_add_C (a i)).pow k).mul (pDeg _ a p).1, ?_⟩; rw [((monic_X_add_C (a i)).pow
    k).natDegree_mul' (pDeg _ a p).1.ne_zero, (monic_X_add_C _).natDegree_pow, natDegree_X_add_C,
    mul_one, (pDeg _ a p).2]; have := add_sum_erase univ p (Finset.mem_univ i); omega
private def pfP (B : ι → ℕ → ℝ) : ℝ[X] := ∑ i, ∑ t ∈ range (p i), C (B i t) * (X + C (a i)) ^ (p i -
    1 - t) * pfE a p i
private lemma pfRem (B : ι → ℕ → ℝ) : pfP a p B = ∑ i, ∑ j : Fin (p i), C (B i (p i - 1 - j.1)) * (X
    + C (a i)) ^ j.1 * pfE a p i := by
  refine sc fun i _ ↦ ?_; rw [Fin.sum_univ_eq_sum_range (fun j ↦ C (B i (p i - 1 - j)) * (X + C (a
    i)) ^ j * pfE a p i), ← sum_range_reflect _ (p i)]
  exact sc fun t ht ↦ by have := mem_range.1 ht; rw [show p i - 1 - (p i - 1 - t) = t by omega]
private lemma evalPf (B : ι → ℕ → ℝ) {x : ℝ} (hx : ∀ i, x + a i ≠ 0) : (pfP a p B).eval x = (∑ i, ∑
    t ∈ range (p i), B i t / (x + a i) ^ (t + 1)) * ∏ k, (x + a k) ^ p k := by
  simp only [pfP, eval_finsetSum, eval_mul, eval_pow, eval_add, eval_X, eval_C, eval_prod, sum_mul];
    refine sc fun i _ ↦ sc fun t ht ↦ ?_; have := mem_range.1 ht; rw [← mul_prod_erase univ (fun k ↦
    (x + a k) ^ p k) (Finset.mem_univ i), (congrArg ((x + a i) ^ ·)
    (by omega : p i = p i - 1 - t + (t + 1))).trans (pow_add _ _ _)]; field_simp [hx i]
private lemma eqPf (d : ℕ) (B : ι → ℕ → ℝ) (h : ∀ x, (∀ i, x + a i ≠ 0) → x ^ d / ∏ i, (x + a i) ^ p
    i = ∑ i, ∑ t ∈ range (p i), B i t / (x + a i) ^ (t + 1)) : (X ^ d : ℝ[X]) = pfP a p B := by
  refine eq_of_infinite_eval_eq _ _ ((Ioi_infinite (∑ i, |a i|)).mono fun x hx ↦ ?_)
  have hx' i : x + a i ≠ 0 := by
    linarith [hx.out, neg_le_abs (a i),
      single_le_sum (fun j _ ↦ abs_nonneg (a j)) (Finset.mem_univ i)]
  simpa [div_mul_cancel₀ _ (prod_ne_zero_iff.2 fun i _ ↦ pow_ne_zero (p i) (hx' i)), ← evalPf a p B
    hx'] using congrArg (· * ∏ i, (x + a i) ^ p i) (h x hx')
end
private lemma exPf {ι : Type*} [Fintype ι] (d : ℕ) {a : ι → ℝ} (ha : Function.Injective a) {p : ι →
    ℕ} (hd : d < ∑ i, p i) : ∃ B : ι → ℕ → ℝ, (∀ i t, p i ≤ t → B i t = 0) ∧ ∀ x, (∀ i, x + a i ≠ 0)
    → x ^ d / ∏ i, (x + a i) ^ p i = ∑ i, ∑ t ∈ range (p i), B i t / (x + a i) ^ (t + 1)
    := by classical
  obtain ⟨q, r, hr, hf⟩ := eq_quo_mul_prod_pow_add_sum_rem_mul_prod_pow (X ^ d : ℝ[X]) (fun i _ ↦
    monic_X_add_C (a i)) (fun i _ j _ hij ↦ isCop (ha.ne hij)) p
  have hrC i j : r i j = C ((r i j).coeff 0) := eq_C_of_degree_le_zero (by
    have h := degree_X_add_C (a i) ▸ hr i (Finset.mem_univ i) j
    cases h' : (r i j).degree <;> simp_all)
  have hrem : (∑ i, ∑ j : Fin (p i), r i j * (X + C (a i)) ^ j.1 * pfE a p i).natDegree ≤ ∑ i, p i
      - 1 := natDegree_sum_le_of_forall_le _ _ fun i _ ↦ natDegree_sum_le_of_forall_le _ _ fun j _
        ↦ by
    rw [mul_assoc, hrC i j]; refine natDegree_mul_le.trans ?_; have := j.isLt; have := single_le_sum
      (fun k _ ↦ (p k).zero_le) (Finset.mem_univ i); rw [natDegree_C, (pEDeg a p i j.1).2]; omega
  have hq0 : q = 0 := by_contra fun hq ↦ by
    have hqd := (pDeg univ a p).1.natDegree_mul' hq; rw [mul_comm, (pDeg univ a p).2] at hqd; have
      := congrArg natDegree hf; rw [natDegree_add_eq_left_of_natDegree_lt (hqd.symm ▸ hrem.trans_lt
      (by omega)), hqd, natDegree_X_pow] at this; omega
  let B : ι → ℕ → ℝ := fun i t ↦ if ht : t < p i then (r i ⟨p i - 1 - t, by omega⟩).coeff 0 else 0
  have hpf : (X ^ d : ℝ[X]) = pfP a p B := by
    rw [hf, hq0, zero_mul, zero_add, pfRem]; refine sc fun i _ ↦ sc fun j _ ↦ ?_; have := j.isLt;
      dsimp [B]; rw [dite_eq_left (by omega), show ⟨p i - 1 - (p i - 1 - j.1), _⟩ = j from Fin.ext
      (by dsimp; omega), ← hrC i j]
  refine ⟨B, fun i t ht ↦ dite_eq_right (not_lt.2 ht), fun x hx ↦ div_eq_of_eq_mul
    (prod_ne_zero_iff.2 fun k _ ↦ pow_ne_zero _ (hx k))
    (by simpa [evalPf a p B hx] using congrArg (eval x) hpf)⟩
/-- Canonical partial fraction coefficients `B i t` for `x ^ d / ∏ i, (x + a i) ^ p i`. -/
def pfCoeffProd {ι : Type*} [Fintype ι] (d : ℕ) (a : ι → ℝ) (p : ι → ℕ) (i : ι) (t : ℕ) : ℝ := by
  classical exact if h : Function.Injective a ∧ d < ∑ j, p j then (exPf d h.1 h.2).choose i t else 0
/-- Above the pole order `p i`, `pfCoeffProd` vanishes. -/
theorem pfCoeffProd_of_ge {ι : Type*} [Fintype ι] (d : ℕ) (a : ι → ℝ) (p : ι → ℕ) {i : ι} {t : ℕ}
    (ht : p i ≤ t) : pfCoeffProd d a p i t = 0 := by classical
  dsimp [pfCoeffProd]; split_ifs with h
  · exact (exPf d h.1 h.2).choose_spec.1 i t ht
  · rfl
/-- Evaluation of the multi-pole partial fraction decomposition for `d < ∑ i, p i`. -/
theorem eval_pfCoeffProd {ι : Type*} [Fintype ι] (d : ℕ) {a : ι → ℝ} (ha : Function.Injective a) {p
    : ι → ℕ} (hd : d < ∑ i, p i) {x : ℝ} (hx : ∀ i, x + a i ≠ 0) : x ^ d / ∏ i, (x + a i) ^ p i = ∑
    i, ∑ t ∈ Finset.range (p i), pfCoeffProd d a p i t / (x + a i) ^ (t + 1) := by classical
  dsimp [pfCoeffProd]; split_ifs with h
  · exact (exPf d h.1 h.2).choose_spec.2 x hx
  · exact absurd ⟨ha, hd⟩ h
/-- Uniqueness of the partial fraction coefficients by evaluation away from the poles. -/
theorem pfCoeffProd_unique {ι : Type*} [Fintype ι] (d : ℕ) {a : ι → ℝ} (ha : Function.Injective a)
    {p : ι → ℕ} (hd : d < ∑ i, p i) {B : ι → ℕ → ℝ} (hB0 : ∀ i t, p i ≤ t → B i t = 0) (heval : ∀ x
    : ℝ, (∀ i, x + a i ≠ 0) → x ^ d / ∏ i, (x + a i) ^ p i = ∑ i, ∑ t ∈ Finset.range (p i), B i t /
    (x + a i) ^ (t + 1)) : B = pfCoeffProd d a p := by classical
  have hf : pfP a p B = pfP a p (pfCoeffProd d a p) := (eqPf a p d B heval).symm.trans (eqPf a p d
    (pfCoeffProd d a p) fun _ hx ↦ eval_pfCoeffProd d ha hd hx); rw [pfRem, pfRem] at hf; have hr :=
    (quo_mul_prod_pow_add_sum_rem_mul_prod_pow_unique (fun i _ ↦ monic_X_add_C (a i)) (fun i _ j _
    hij ↦ isCop (ha.ne hij)) (fun _ _ _ ↦ by simp [degree_C_lt]) (fun _ _ _ ↦ by simp [degree_C_lt])
    (congrArg (0 * _ + ·) hf)).2; ext i t; by_cases ht : t < p i
  · simpa [show p i - 1 - (p i - 1 - t) = t by omega] using congrArg (fun q : ℝ[X] ↦ q.coeff 0)
      (congrFun (hr i (Finset.mem_univ i)) ⟨p i - 1 - t, by omega⟩)
  · rw [hB0 i t (not_lt.1 ht), pfCoeffProd_of_ge d a p (not_lt.1 ht)]
/-- Residue-sum cancellation: `∑ i, pfCoeffProd d a p i 0 = 0` when `d + 1 < ∑ i, p i`. -/
theorem sum_pfCoeffProd_zero_eq_zero {ι : Type*} [Fintype ι] (d : ℕ) {a : ι → ℝ} (ha :
    Function.Injective a) {p : ι → ℕ} (hp : ∀ i, 1 ≤ p i) (hd : d + 1 < ∑ i, p i) : ∑ i, pfCoeffProd
    d a p i 0 = 0 := by classical
  have hpoly := congrArg (fun q : ℝ[X] ↦ q.coeff (∑ j, p j - 1))
    (eqPf a p d (pfCoeffProd d a p) fun _ hx ↦
    eval_pfCoeffProd d ha (by omega) hx); rw [coeff_X_pow, ite_eq_right (by omega), pfP,
    finsetSum_coeff] at hpoly; refine (sc fun i _ ↦ ?_).trans hpoly.symm; have hs := single_le_sum
    (fun k _ ↦ (p k).zero_le) (Finset.mem_univ i); have := hp i; have h0 := pEDeg a p i (p i - 1);
    simp_rw [finsetSum_coeff, mul_assoc, coeff_C_mul]
  rw [sum_eq_single_of_mem 0 (mem_range.2 (hp i)) (fun t ht _ ↦ by
    have := mem_range.1 ht; rw [coeff_eq_zero_of_natDegree_lt (by rw [(pEDeg a p i _).2]; omega),
      mul_zero]), Nat.sub_zero, show ∑ j, p j - 1 = (p i - 1) + (∑ j, p j - p i) by omega, ← h0.2,
    coeff_natDegree, h0.1.leadingCoeff, mul_one]
end PartialFractions
/-- Homogeneous scaling law for `pfCoeffProd` under `a' i = lamD * c i`. -/
theorem pfCoeffProd_scale {ι : Type*} [Fintype ι] (d : ℕ) {c : ι → ℝ} (hc : Function.Injective c) {p
    : ι → ℕ} (hd : d < ∑ i, p i) {lamD : ℝ} (hlam : lamD ≠ 0) (i : ι) (t : ℕ) : pfCoeffProd d (fun j
    ↦ lamD * c j) p i t = lamD ^ ((d : ℤ) + (t : ℤ) + 1 - (∑ j, p j : ℤ)) * pfCoeffProd d c p i t
    := by
  refine (congrFun (congrFun (pfCoeffProd_unique d (fun _ _ h ↦ hc (mul_left_cancel₀ hlam h)) hd (B
    := fun j u ↦ lamD ^ ((d : ℤ) + (u : ℤ) + 1 - (∑ k, p k : ℤ)) * pfCoeffProd d c p j u) (fun j u
    hu ↦ mul_eq_zero_of_right _ (pfCoeffProd_of_ge d c p hu)) fun x hx ↦ ?_) i) t).symm; have hxa j
    : x + lamD * c j = lamD * (x / lamD + c j) := (by rw [mul_add, mul_div_cancel₀ _ hlam]); have
    hx' j : x / lamD + c j ≠ 0 := fun h0 ↦ hx j (by rw [hxa j, h0, mul_zero]); simp_rw [hxa,
    mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, show x ^ d = lamD ^ d * (x / lamD) ^ d
    by rw [← mul_pow, mul_div_cancel₀ _ hlam], ← div_mul_div_comm, eval_pfCoeffProd d hc hd hx',
    mul_sum]; refine sc fun j _ ↦ sc fun u _ ↦ ?_; rw [zpow_sub₀ hlam, show (d : ℤ) + u + 1 = ((d +
    u + 1 : ℕ) : ℤ) by omega, ← Nat.cast_sum, zpow_natCast, zpow_natCast]; field_simp [hlam]; ring
/-- Canonical partial fraction coefficients `(A, B)` for `(x * ∏ i, (x + a i) ^ p i)⁻¹`. -/
@[expose] def pfCoeffZero {ι : Type*} [Fintype ι] (a : ι → ℝ) (p : ι → ℕ) : ℝ × (ι → ℕ → ℝ) :=
    (pfCoeffProd 0 (fun o ↦ o.elim 0 a) (fun o ↦ o.elim 1 p) none 0, fun i t ↦ pfCoeffProd 0 (fun o
    ↦ o.elim 0 a) (fun o ↦ o.elim 1 p) (some i) t)
/-- Unfolding lemma for `pfCoeffZero`. -/
theorem pfCoeffZero_def {ι : Type*} [Fintype ι] (a : ι → ℝ) (p : ι → ℕ) : pfCoeffZero a p =
    (pfCoeffProd 0 (fun o ↦ o.elim 0 a) (fun o ↦ o.elim 1 p) none 0, fun i t ↦ pfCoeffProd 0 (fun o
    ↦ o.elim 0 a) (fun o ↦ o.elim 1 p) (some i) t) := rfl
private lemma injOpt {ι : Type*} {a : ι → ℝ} (ha : Function.Injective a) (ha0 : ∀ i, a i ≠ 0) :
    Function.Injective (fun o : Option ι ↦ o.elim (0 : ℝ) a) := by
  rintro (_ | i) (_ | j) h <;> simp_all [ha.eq_iff, Ne.symm]
private lemma optPos {ι : Type*} [Fintype ι] (p : ι → ℕ) : 0 < ∑ o : Option ι, o.elim 1 p :=
    (Fintype.sum_option (fun o : Option ι ↦ o.elim 1 p)).symm ▸ Nat.one_pos.trans_le
    (Nat.le_add_right _ _)
/-- Above the pole order `p i`, `(pfCoeffZero a p).2 i t = 0`. -/
theorem pfCoeffZero_snd_of_ge {ι : Type*} [Fintype ι] (a : ι → ℝ) (p : ι → ℕ) {i : ι} {t : ℕ} (ht :
    p i ≤ t) : (pfCoeffZero a p).2 i t = 0 := pfCoeffProd_of_ge 0 (fun o : Option ι ↦ o.elim 0 a)
    (fun o : Option ι ↦ o.elim 1 p) (i := some i) ht
/-- Evaluation of the multi-pole partial fraction decomposition with an extra `x` pole at `0`. -/
theorem eval_pfCoeffZero {ι : Type*} [Fintype ι] {a : ι → ℝ} (ha : Function.Injective a) (hap : ∀ i,
    0 < a i) (p : ι → ℕ) {x : ℝ} (hx0 : x ≠ 0) (hx : ∀ i, x + a i ≠ 0) : (x * ∏ i, (x + a i) ^ p
    i)⁻¹ = (pfCoeffZero a p).1 / x + ∑ i, ∑ t ∈ Finset.range (p i), (pfCoeffZero a p).2 i t / (x + a
    i) ^ (t + 1) := by
  simpa [pfCoeffZero_def, pow_zero, one_div, Fintype.prod_option, Fintype.sum_option] using
    eval_pfCoeffProd 0 (injOpt ha fun i ↦ (hap i).ne') (optPos p) fun o ↦ Option.casesOn o
    (by simpa) hx
/-- Residue-sum identity `(pfCoeffZero a p).1 + ∑ i, (pfCoeffZero a p).2 i 0 = 0`. -/
theorem sum_pfCoeffZero_eq_zero {ι : Type*} [Fintype ι] [Nonempty ι] {a : ι → ℝ} (ha :
    Function.Injective a) (hap : ∀ i, 0 < a i) {p : ι → ℕ} (hp : ∀ i, 1 ≤ p i) : (pfCoeffZero a p).1
    + ∑ i, (pfCoeffZero a p).2 i 0 = 0 := by
  simpa [pfCoeffZero_def, Fintype.sum_option] using sum_pfCoeffProd_zero_eq_zero 0 (injOpt ha fun i
    ↦ (hap i).ne') (fun o ↦ Option.casesOn o le_rfl hp) ((Fintype.sum_option (fun o : Option ι ↦
    o.elim 1 p)).symm ▸ Nat.lt_add_of_pos_right (sum_pos (fun i _ ↦ hp i) univ_nonempty))
private lemma scOpt {ι : Type*} [Fintype ι] {c : ι → ℝ} (hc : Function.Injective c) (hcp : ∀ i, 0 <
    c i) (p : ι → ℕ) {lamD : ℝ} (hlam : lamD ≠ 0) (o : Option ι) (t : ℕ) : pfCoeffProd 0 (fun u ↦
    u.elim 0 (fun i ↦ lamD * c i)) (fun u ↦ u.elim 1 p) o t = lamD ^ ((t : ℤ) - (∑ j, p j : ℤ)) *
    pfCoeffProd 0 (fun u ↦ u.elim 0 c) (fun u ↦ u.elim 1 p) o t := by
  have hsc := pfCoeffProd_scale 0 (injOpt hc fun i ↦ (hcp i).ne') (optPos p) hlam o t
  rw [show (fun u : Option ι ↦ lamD * u.elim 0 c) = fun u ↦ u.elim 0 fun i ↦ lamD * c i by
    ext u; cases u <;> simp, Fintype.sum_option] at hsc
  rw [hsc]; congr 2; simp; ring
/-- Homogeneous scaling law for `(pfCoeffZero a p).1` under `a' i = lamD * c i`. -/
theorem pfCoeffZero_fst_scale {ι : Type*} [Fintype ι] {c : ι → ℝ} (hc : Function.Injective c) (hcp :
    ∀ i, 0 < c i) (p : ι → ℕ) {lamD : ℝ} (hlam : lamD ≠ 0) : (pfCoeffZero (fun i ↦ lamD * c i) p).1
    = lamD ^ (-(∑ j, p j : ℤ)) * (pfCoeffZero c p).1 := by
  simpa [pfCoeffZero_def] using scOpt hc hcp p hlam none 0
/-- Homogeneous scaling law for `(pfCoeffZero a p).2` under `a' i = lamD * c i`. -/
theorem pfCoeffZero_snd_scale {ι : Type*} [Fintype ι] {c : ι → ℝ} (hc : Function.Injective c) (hcp :
    ∀ i, 0 < c i) (p : ι → ℕ) {lamD : ℝ} (hlam : lamD ≠ 0) (i : ι) (t : ℕ) : (pfCoeffZero (fun i ↦
    lamD * c i) p).2 i t = lamD ^ ((t : ℤ) - (∑ j, p j : ℤ)) * (pfCoeffZero c p).2 i t := scOpt hc
    hcp p hlam (some i) t
/-- Integrated partial-fraction value on `(1, ∞)` with `1 + a i` in logarithms and denominators. -/
@[expose] def pfHighSNRIntegral {ι : Type*} [Fintype ι] (a : ι → ℝ) (p : ι → ℕ) (B : ι → ℕ → ℝ) : ℝ
    := - ∑ i, B i 0 * Real.log (1 + a i) + ∑ i, ∑ t ∈ Finset.Ico 1 (p i), B i t / ((t : ℝ) * (1 + a
    i) ^ t)
/-- Unfolding lemma for `pfHighSNRIntegral`. -/
theorem pfHighSNRIntegral_def {ι : Type*} [Fintype ι] (a : ι → ℝ) (p : ι → ℕ) (B : ι → ℕ → ℝ) :
    pfHighSNRIntegral a p B = - ∑ i, B i 0 * Real.log (1 + a i) + ∑ i, ∑ t ∈ Finset.Ico 1 (p i), B i
    t / ((t : ℝ) * (1 + a i) ^ t) := rfl
/-- Asymptotic high-SNR approximation replacing `1 + a i` by `a i`. -/
@[expose] def pfHighSNRApprox {ι : Type*} [Fintype ι] (a : ι → ℝ) (p : ι → ℕ) (B : ι → ℕ → ℝ) : ℝ :=
    - ∑ i, B i 0 * Real.log (a i) + ∑ i, ∑ t ∈ Finset.Ico 1 (p i), B i t / ((t : ℝ) * (a i) ^ t)
/-- Unfolding lemma for `pfHighSNRApprox`. -/
theorem pfHighSNRApprox_def {ι : Type*} [Fintype ι] (a : ι → ℝ) (p : ι → ℕ) (B : ι → ℕ → ℝ) :
    pfHighSNRApprox a p B = - ∑ i, B i 0 * Real.log (a i) + ∑ i, ∑ t ∈ Finset.Ico 1 (p i), B i t /
    ((t : ℝ) * (a i) ^ t) := rfl
/-- Integrability of `exp (-(b * x)) / (x * ∏ i, (x + a i) ^ p i)` on `(1, ∞)`. -/
theorem integrableOn_Ioi_one_exp_neg_div_x_mul_prod_add_pow {ι : Type*} [Fintype ι] {b : ℝ} (hb : 0
    < b) {a : ι → ℝ} (hap : ∀ i, 0 < a i) (p : ι → ℕ) : IntegrableOn (fun x : ℝ ↦ Real.exp (-(b *
    x)) / (x * ∏ i, (x + a i) ^ p i)) (Ioi 1) := iDiv1 _ (fun x ↦ ∏ i, (x + a i) ^ p i) _ (expX
    hb).1 (by fun_prop) (fun x (hx : 1 < x) ↦ by positivity) (fun x (hx : 1 < x) ↦ one_le_prod₀ fun
    i _ ↦ one_le_pow₀ (by linarith [hap i])) fun _ _ ↦ div_div _ _ _
private lemma iDSum {ι} [Fintype ι] {s : ι → Finset ℕ} {g : ℝ → ℝ} {c : ι → ℕ → ℝ} {f : ι → ℕ → ℝ →
    ℝ} (hf : ∀ i, ∀ t ∈ s i, IntegrableOn (f i t) (Ioi 1)) (hg : EqOn g (fun x ↦ ∑ i, ∑ t ∈ s i, c i
    t * f i t x) (Ioi 1)) : ∫ x in Ioi 1, g x = ∑ i, ∑ t ∈ s i, c i t * ∫ x in Ioi 1, f i t x := by
  rw [si hg, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun t ht ↦ (hf i t ht).const_mul
    _]; exact sc fun i _ ↦ iSum (s i) _ (c i) (f i) (hf i) fun _ _ ↦ rfl
/-- Exact multi-pole `\mathcal{I}_0` integral with exponential decay on `(1, ∞)`. -/
theorem integral_Ioi_one_exp_neg_div_x_mul_prod_add_pow {ι : Type*} [Fintype ι] {b : ℝ} (hb : 0 < b)
    {a : ι → ℝ} (ha : Function.Injective a) (hap : ∀ i, 0 < a i) (p : ι → ℕ) : ∫ x in Ioi (1 : ℝ),
    Real.exp (-(b * x)) / (x * ∏ i, (x + a i) ^ p i) = (pfCoeffZero a p).1 *
    Real.upperIncompleteGamma 0 b + ∑ i, ∑ t ∈ Finset.range (p i), (pfCoeffZero a p).2 i t * wGamma
    b (a i) (t : ℤ) := by
  have hs i (t : ℕ) := add_sub_cancel_right (t : ℤ) 1 ▸ sExp hb (hap i) ((t : ℤ) + 1)
  rw [si (g := fun x ↦ (pfCoeffZero a p).1 * (exp (-(b * x)) / x) + ∑ i, ∑ t ∈ range (p i),
      (pfCoeffZero a p).2 i t * (exp (-(b * x)) / (x + a i) ^ ((t : ℤ) + 1))) fun x hx ↦ by
      rw [div_eq_mul_inv (exp _), eval_pfCoeffZero ha hap p (by linarith [hx.out]) fun i ↦ by
        linarith [hx.out, hap i], mul_add, mul_sum]
      exact congrArg₂ (· + ·) (by ring) (sc fun _ _ ↦ (mul_sum _ _ _).trans (sc fun _ _ ↦ by
        rw [← zpow_natCast]; push_cast; ring)),
    integral_add ((expX hb).1.const_mul _) (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _
      fun t _ ↦ (hs i t).1.const_mul _),
    integral_const_mul, (expX hb).2, iDSum (fun i t _ ↦ (hs i t).1) fun _ _ ↦ rfl]
  simp_rw [(hs _ _).2]
/-- Integrability of `x ^ m * exp (-(b * x)) / ∏ i, (x + a i) ^ p i` on `(1, ∞)`. -/
theorem integrableOn_Ioi_one_pow_mul_exp_neg_div_prod_add_pow {ι : Type*} [Fintype ι] {b : ℝ} (hb :
    0 < b) {a : ι → ℝ} (hap : ∀ i, 0 < a i) (p : ι → ℕ) (m : ℕ) : IntegrableOn (fun x : ℝ ↦ x ^ m *
    Real.exp (-(b * x)) / ∏ i, (x + a i) ^ p i) (Ioi 1) := iPowExp hb m (by fun_prop) fun x (hx : 1
    < x) ↦ one_le_prod₀ fun i _ ↦ one_le_pow₀ (by linarith [hap i])
/-- Exact multi-pole `\mathcal{I}_1` integral with exponential decay on `(1, ∞)`. -/
theorem integral_Ioi_one_pow_mul_exp_neg_div_prod_add_pow {ι : Type*} [Fintype ι] {b : ℝ} (hb : 0 <
    b) {a : ι → ℝ} (ha : Function.Injective a) (hap : ∀ i, 0 < a i) {p : ι → ℕ} (hsum : 0 < ∑ i, p
    i) {d : ℕ} (hd : 1 ≤ d) : ∫ x in Ioi (1 : ℝ), x ^ (d - 1) * Real.exp (-(b * x)) / ∏ i, (x + a i)
    ^ p i = ∑ i, ∑ t ∈ Finset.range (p i), pfCoeffProd 0 a p i t * ∑ j ∈ Finset.range d, ((d -
    1).choose j : ℝ) * (-a i) ^ (d - 1 - j) * wGamma b (a i) ((t : ℤ) - (j : ℤ)) := by
  rw [iDSum (fun i t _ ↦ integrableOn_Ioi_one_pow_mul_exp_neg_div_add_pow hb (hap i) _ (t + 1))
    fun x (hx : 1 < x) ↦ by
      have he := eval_pfCoeffProd 0 ha hsum fun i ↦ by linarith [hap i]
      rw [pow_zero] at he; rw [div_eq_mul_one_div, he, mul_sum]; exact sc fun _ _ ↦ (mul_sum _ _
        _).trans (sc fun _ _ ↦ by ring)]
  refine sc fun i _ ↦ sc fun t _ ↦ ?_; rw [integral_Ioi_one_pow_mul_exp_neg_div_add_pow hb (hap i)
    hd (t + 1)]; simp [Nat.cast_succ, add_sub_right_comm]
private theorem iRes {ι : Type*} [Fintype ι] {a : ι → ℝ} (hap : ∀ i, 0 < a i) {p : ι → ℕ} (hp : ∀ i,
    1 ≤ p i) (A : ℝ) {B : ι → ℕ → ℝ} (hres : A + ∑ i, B i 0 = 0) : ∫ x in Ioi 1, (A / x + ∑ i, ∑ t ∈
    range (p i), B i t / (x + a i) ^ (t + 1)) = pfHighSNRIntegral a p B := by
  have h0 i := iDivX (hap i)
  have h1 i t (ht : t ∈ Finset.Ico 1 (p i)) := iDivP (hap i) (Nat.succ_le_succ (mem_Ico.1 ht).1)
  rw [si (g := fun x ↦ (∑ i, B i 0 * (-a i) * (1 / (x * (x + a i)))) + ∑ i, ∑ t ∈ Finset.Ico 1
      (p i), B i t * (1 / (x + a i) ^ (t + 1))) fun x (hx : 1 < x) ↦ by
      have : 0 < x := (by linarith); simp_rw [← Nat.Ico_zero_eq_range, sum_eq_sum_Ico_succ_bot (hp
        _), zero_add, pow_one]; rw [sum_add_distrib, ← add_assoc, eq_neg_of_add_eq_zero_left hres,
        neg_div, sum_div, neg_add_eq_sub, ← sum_sub_distrib]
      exact congrArg₂ (· + ·) (sc fun i _ ↦ by have := hap i; field_simp; ring)
        (by simp_rw [mul_one_div]),
    integral_add (integrable_finsetSum _ fun i _ ↦ (h0 i).1.const_mul _) (integrable_finsetSum _ fun
      i _ ↦ integrable_finsetSum _ fun t ht ↦ (h1 i t ht).1.const_mul _),
    pfHighSNRIntegral, iSum univ _ _ _ (fun i _ ↦ (h0 i).1) fun _ _ ↦ rfl,
    iDSum (fun i t ht ↦ (h1 i t ht).1) fun _ _ ↦ rfl]
  refine congrArg₂ (· + ·) ?_ (sc fun i _ ↦ sc fun t ht ↦ by
    rw [(h1 i t ht).2, mul_one_div, Nat.succ_sub_one]; push_cast; ring)
  rw [← sum_neg_distrib]; exact sc fun i _ ↦ by rw [(h0 i).2]; have := hap i; field_simp
/-- Integrability of `(x * ∏ i, (x + a i) ^ p i)⁻¹` on `(1, ∞)`. -/
theorem integrableOn_Ioi_one_div_x_mul_prod_add_pow {ι : Type*} [Fintype ι] [Nonempty ι] {a : ι → ℝ}
    (hap : ∀ i, 0 < a i) {p : ι → ℕ} (hp : ∀ i, 1 ≤ p i) : IntegrableOn (fun x : ℝ ↦ 1 / (x * ∏ i,
    (x + a i) ^ p i)) (Ioi 1) := by classical
  let i₀ := Classical.arbitrary ι
  exact iDiv1 _ (fun x ↦ (x + a i₀) ^ (p i₀ - 1) * ∏ i ∈ univ.erase i₀, (x + a i) ^ p i) _ (iDivX
    (hap i₀)).1 (by fun_prop) (fun x (hx : 1 < x) ↦ by have := hap i₀; positivity) (fun x (hx : 1 <
    x) ↦ one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith [hap i₀]))
      (one_le_prod₀ fun i _ ↦ one_le_pow₀ (by linarith [hap i]))) fun x _ ↦ by
    dsimp; rw [div_div, mul_assoc, ← mul_assoc (x + a i₀), ← pow_succ', Nat.sub_add_cancel (hp i₀),
      mul_prod_erase _ (fun i ↦ (x + a i) ^ p i) (Finset.mem_univ i₀)]
/-- Exact multi-pole `\mathcal{I}_0` high-SNR integral on `(1, ∞)` without exponential decay. -/
theorem integral_Ioi_one_div_x_mul_prod_add_pow {ι : Type*} [Fintype ι] [Nonempty ι] {a : ι → ℝ} (ha
    : Function.Injective a) (hap : ∀ i, 0 < a i) {p : ι → ℕ} (hp : ∀ i, 1 ≤ p i) : ∫ x in Ioi (1 :
    ℝ), 1 / (x * ∏ i, (x + a i) ^ p i) = pfHighSNRIntegral a p (pfCoeffZero a p).2 :=
  (si fun x (hx : 1 < x) ↦ (one_div _).trans (eval_pfCoeffZero ha hap p (by linarith) fun i
    ↦ by linarith [hap i])).trans (iRes hap hp _ (sum_pfCoeffZero_eq_zero ha hap hp))
/-- Integrability of `x ^ d / ∏ i, (x + a i) ^ p i` on `(1, ∞)` when `d + 1 < ∑ i, p i`. -/
theorem integrableOn_Ioi_one_pow_div_prod_add_pow {ι : Type*} [Fintype ι] {d : ℕ} {a : ι → ℝ} (hap :
    ∀ i, 0 < a i) {p : ι → ℕ} (hd : d + 1 < ∑ i, p i) : IntegrableOn (fun x : ℝ ↦ x ^ d / ∏ i, (x +
    a i) ^ p i) (Ioi 1) := iPowDiv hd (by fun_prop) fun x (hx : 1 < x) ↦ (prod_pow_eq_pow_sum univ p
    x).symm ▸ prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ pow_le_pow_left₀ (by linarith)
    (by linarith [hap i]) _
/-- Exact multi-pole `\mathcal{I}_1` high-SNR integral on `(1, ∞)` without exponential decay. -/
theorem integral_Ioi_one_pow_div_prod_add_pow {ι : Type*} [Fintype ι] {d : ℕ} {a : ι → ℝ} (ha :
    Function.Injective a) (hap : ∀ i, 0 < a i) {p : ι → ℕ} (hp : ∀ i, 1 ≤ p i) (hd : d + 1 < ∑ i, p
    i) : ∫ x in Ioi (1 : ℝ), x ^ d / ∏ i, (x + a i) ^ p i = pfHighSNRIntegral a p (pfCoeffProd d a
    p) :=
  (si fun x (hx : 1 < x) ↦ by rw [zero_div, zero_add, eval_pfCoeffProd d ha (by omega) (p := p)
    fun i ↦ by linarith [hap i]]).trans (iRes hap hp 0 ((zero_add _).trans
    (sum_pfCoeffProd_zero_eq_zero d ha hp hd)))
private lemma tPfDiff {ι : Type*} [Fintype ι] {c : ι → ℝ} (hcp : ∀ i, 0 < c i) (p : ι → ℕ) (M : ℕ)
    (B₁ : ι → ℕ → ℝ) (B : ℝ → ι → ℕ → ℝ) (hB : ∀ lamD > 0, ∀ i t, B lamD i t = lamD ^ ((t : ℤ) - (M
    : ℤ)) * B₁ i t) : Tendsto (fun lamD : ℝ ↦ lamD ^ M * (pfHighSNRIntegral (fun i ↦ lamD * c i) p
    (B lamD) - pfHighSNRApprox (fun i ↦ lamD * c i) p (B lamD))) atTop (𝓝 0) := by
  have ht i := tendsto_id.atTop_mul_const (hcp i); refine (add_zero (0 : ℝ) ▸ (tSum univ fun i _
    ↦ by simpa [Function.comp_def] using ((tLog.comp (ht i)).const_mul (B₁ i 0)).neg).add (tSum univ
    fun i _ ↦ tSum (Finset.Ico 1 (p i)) fun t _ ↦ tPowSub (tDiv1'.comp (ht i)) t (B₁ i t / (t * c i
    ^ t)))).congr' (ev0 fun l hl ↦ ?_)
  have hB' i (t : ℕ) : l ^ M * B l i t = l ^ t * B₁ i t := (by rw [hB l hl, ← mul_assoc,
    ← zpow_natCast, ← zpow_add₀ hl.ne', add_sub_cancel, zpow_natCast])
  dsimp; rw [pfHighSNRIntegral_def, pfHighSNRApprox_def, add_sub_add_comm, neg_sub_neg, mul_add];
    simp_rw [← sum_sub_distrib, mul_sum]
  refine congrArg₂ (· + ·) (sc fun i _ ↦ by
      rw [← mul_sub, ← mul_assoc, hB' i 0, pow_zero, one_mul]; ring)
    (sc fun i _ ↦ sc fun t ht ↦ by
      rw [mul_sub (l ^ M), mul_div_assoc', mul_div_assoc', hB' i t, div_pow, mul_pow, one_pow]
      field_simp [(Nat.cast_pos.2 (mem_Ico.1 ht).1).ne', hl.ne', (hcp i).ne'])
/-- Rescaled multi-pole `\mathcal{I}_0` high-SNR asymptotic difference as `lamD → ∞`. -/
theorem tendsto_multiPoleZero_highSNR_diff {ι : Type*} [Fintype ι] [Nonempty ι] {c : ι → ℝ} (hc :
    Function.Injective c) (hcp : ∀ i, 0 < c i) {p : ι → ℕ} (hp : ∀ i, 1 ≤ p i) : Tendsto (fun lamD :
    ℝ ↦ lamD ^ (∑ i, p i) * (∫ x in Ioi (1 : ℝ), 1 / (x * ∏ i, (x + lamD * c i) ^ p i)) - lamD ^ (∑
    i, p i) * pfHighSNRApprox (fun i ↦ lamD * c i) p (pfCoeffZero (fun i ↦ lamD * c i) p).2) atTop
    (𝓝 0) :=
  (tPfDiff hcp p (∑ i, p i) (pfCoeffZero c p).2 (fun lamD ↦ (pfCoeffZero (fun i ↦ lamD * c i) p).2)
    fun lamD hlam i t ↦ by rw [pfCoeffZero_snd_scale hc hcp p hlam.ne' i t, Nat.cast_sum]).congr'
    (ev0 fun lamD hlam ↦ by dsimp; rw [integral_Ioi_one_div_x_mul_prod_add_pow (fun _ _ h ↦ hc
      (mul_left_cancel₀ hlam.ne' h)) (fun i ↦ mul_pos hlam (hcp i)) hp, mul_sub])
/-- Rescaled multi-pole `\mathcal{I}_1` high-SNR asymptotic difference as `lamD → ∞`. -/
theorem tendsto_multiPolePow_highSNR_diff {ι : Type*} [Fintype ι] {d : ℕ} {c : ι → ℝ} (hc :
    Function.Injective c) (hcp : ∀ i, 0 < c i) {p : ι → ℕ} (hp : ∀ i, 1 ≤ p i) (hd : d + 1 < ∑ i, p
    i) : Tendsto (fun lamD : ℝ ↦ lamD ^ (∑ i, p i - d - 1) * (∫ x in Ioi (1 : ℝ), x ^ d / ∏ i, (x +
    lamD * c i) ^ p i) - lamD ^ (∑ i, p i - d - 1) * pfHighSNRApprox (fun i ↦ lamD * c i) p
    (pfCoeffProd d (fun i ↦ lamD * c i) p)) atTop (𝓝 0) :=
  (tPfDiff hcp p (∑ i, p i - d - 1) (pfCoeffProd d c p)
    (fun lamD ↦ pfCoeffProd d (fun i ↦ lamD * c i) p) (fun lamD hlam i t ↦ by
      rw [pfCoeffProd_scale d hc (by omega) hlam.ne' i t]; congr 2
      rw [← Nat.cast_sum, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast;
        ring)).congr' (ev0 fun lamD hlam ↦ by
    dsimp; rw [integral_Ioi_one_pow_div_prod_add_pow (fun _ _ h ↦ hc (mul_left_cancel₀ hlam.ne' h))
      (fun i ↦ mul_pos hlam (hcp i)) hp hd, mul_sub])
/-! ### Grouping of repeated vs. distinct pole values -/
/-- Fiber of indices `q : Fin k` at which `n q = v`. -/
@[expose] def poleFiber {k N : ℕ} (n : Fin k → Fin N) (v : Fin N) : Finset (Fin k) := univ.filter
    fun q ↦ n q = v
/-- Unfolding lemma for `poleFiber`. -/
theorem poleFiber_def {k N : ℕ} (n : Fin k → Fin N) (v : Fin N) : poleFiber n v = Finset.univ.filter
    fun q ↦ n q = v := rfl
/-- Distinct pole values attained by `n : Fin k → Fin N`. -/
@[expose] def activePoleVals {k N : ℕ} (n : Fin k → Fin N) : Finset (Fin N) := univ.image n
/-- Unfolding lemma for `activePoleVals`. -/
theorem activePoleVals_def {k N : ℕ} (n : Fin k → Fin N) : activePoleVals n = Finset.univ.image n :=
    rfl
/-- Pole values attained strictly more than once by `n : Fin k → Fin N`. -/
@[expose] def repeatedPoleVals {k N : ℕ} (n : Fin k → Fin N) : Finset (Fin N) := univ.filter fun v ↦
    1 < (poleFiber n v).card
/-- Unfolding lemma for `repeatedPoleVals`. -/
theorem repeatedPoleVals_def {k N : ℕ} (n : Fin k → Fin N) : repeatedPoleVals n = Finset.univ.filter
    fun v ↦ 1 < (poleFiber n v).card := rfl
/-- Pole values attained exactly once by `n : Fin k → Fin N`. -/
@[expose] def uniquePoleVals {k N : ℕ} (n : Fin k → Fin N) : Finset (Fin N) := univ.filter fun v ↦
    (poleFiber n v).card = 1
/-- Unfolding lemma for `uniquePoleVals`. -/
theorem uniquePoleVals_def {k N : ℕ} (n : Fin k → Fin N) : uniquePoleVals n = Finset.univ.filter fun
    v ↦ (poleFiber n v).card = 1 := rfl
/-- Indices `q : Fin k` whose value `n q` occurs uniquely (`\bar{\mathcal{Q}}`). -/
@[expose] def uniquePoleIndices {k N : ℕ} (n : Fin k → Fin N) : Finset (Fin k) := univ.filter fun q
    ↦ (poleFiber n (n q)).card = 1
/-- Unfolding lemma for `uniquePoleIndices`. -/
theorem uniquePoleIndices_def {k N : ℕ} (n : Fin k → Fin N) : uniquePoleIndices n =
    Finset.univ.filter fun q ↦ (poleFiber n (n q)).card = 1 := rfl
/-- Membership characterization for `activePoleVals`. -/
theorem mem_activePoleVals_iff {k N : ℕ} (n : Fin k → Fin N) (v : Fin N) : v ∈ activePoleVals n ↔
    (poleFiber n v).Nonempty := by simp [activePoleVals_def, poleFiber_def, Finset.Nonempty]
private lemma apSplit {k N : ℕ} (n : Fin k → Fin N) : activePoleVals n = repeatedPoleVals n ∪
    uniquePoleVals n ∧ Disjoint (repeatedPoleVals n) (uniquePoleVals n) ∧ Set.InjOn n
    (uniquePoleIndices n) ∧ (uniquePoleIndices n).image n = uniquePoleVals n := by
  refine ⟨Finset.ext fun v ↦ by
      simp [mem_activePoleVals_iff, repeatedPoleVals_def, uniquePoleVals_def, ← card_pos]; omega,
    disjoint_left.2 fun v ↦ by simp [repeatedPoleVals_def, uniquePoleVals_def]; omega,
    fun q₁ h1 q₂ h2 h ↦ card_le_one.1 ((mem_filter.1 (mem_coe.1 h1)).2).le q₁ (mem_filter.2
      ⟨Finset.mem_univ _, rfl⟩) q₂ (mem_filter.2 ⟨Finset.mem_univ _, h.symm⟩),
    Finset.ext fun v ↦ by
      simp only [Finset.mem_image, uniquePoleIndices_def, uniquePoleVals_def, mem_filter,
        Finset.mem_univ]; refine ⟨fun ⟨_, hq, hqn⟩ ↦ hqn ▸ hq, fun hv ↦ ?_⟩; obtain ⟨q, hq⟩ :=
        card_pos.1 (hv.2 ▸ Nat.one_pos); rw [poleFiber_def, mem_filter] at hq; exact ⟨q, hq.2 ▸ hv,
        hq.2⟩⟩
/-- Splitting a sum over `activePoleVals n` into repeated values and unique indices. -/
theorem sum_activePoleVals_eq {k N : ℕ} {M : Type*} [AddCommMonoid M] (n : Fin k → Fin N) (F : Fin N
    → M) : ∑ v ∈ activePoleVals n, F v = (∑ v ∈ repeatedPoleVals n, F v) + ∑ q ∈ uniquePoleIndices
    n, F (n q) := by
  obtain ⟨hu, hd, hi, him⟩ := apSplit n
  rw [hu, sum_union hd, ← him, sum_image fun _ h1 _ h2 h ↦ hi h1 h2 h]
/-- Subtype-indexed version of `sum_activePoleVals_eq`. -/
theorem sum_activePoleSubtype_eq {k N : ℕ} {M : Type*} [AddCommMonoid M] (n : Fin k → Fin N) (F :
    Fin N → M) : ∑ v : {v : Fin N // v ∈ activePoleVals n}, F v.1 = (∑ v ∈ repeatedPoleVals n, F v)
    + ∑ q ∈ uniquePoleIndices n, F (n q) := by
  rw [sum_coe_sort (activePoleVals n) F, sum_activePoleVals_eq]
/-- Grouping a product of powers over `Fin k` by distinct pole values `activePoleVals n`. -/
theorem prod_fin_pow_eq_prod_activePoleVals {k N : ℕ} {M : Type*} [CommMonoid M] (n : Fin k → Fin N)
    (f : Fin N → M) (α : Fin k → ℕ) : ∏ q : Fin k, f (n q) ^ α q = ∏ v : {v : Fin N // v ∈
    activePoleVals n}, f v.1 ^ (∑ q ∈ poleFiber n v.1, α q) := by
  rw [prod_coe_sort (activePoleVals n) fun v ↦ f v ^ (∑ q ∈ poleFiber n v, α q),
    ← prod_fiberwise_of_maps_to (s := univ) (t := activePoleVals n) (g := n) (fun q _ ↦
    activePoleVals_def n ▸ mem_image_of_mem n (Finset.mem_univ q)) (fun q ↦ f (n q) ^ α q)]
  exact prod_congr rfl fun v _ ↦ by
    rw [poleFiber_def, ← prod_pow_eq_pow_sum]
    exact prod_congr rfl fun q hq ↦ (mem_filter.1 hq).2 ▸ rfl
/-- Grouping a product of powers over `Fin k` into repeated poles and unique indices. -/
theorem prod_fin_pow_eq_repeated_mul_unique {k N : ℕ} {M : Type*} [CommMonoid M] (n : Fin k → Fin N)
    (f : Fin N → M) (α : Fin k → ℕ) : ∏ q : Fin k, f (n q) ^ α q = (∏ v ∈ repeatedPoleVals n, f v ^
    (∑ q ∈ poleFiber n v, α q)) * (∏ q ∈ uniquePoleIndices n, f (n q) ^ α q) := by
  obtain ⟨hu, hd, hi, him⟩ := apSplit n; rw [prod_fin_pow_eq_prod_activePoleVals, prod_coe_sort
    (activePoleVals n) fun v ↦ f v ^ (∑ q ∈ poleFiber n v, α q), hu, prod_union hd, ← him,
    prod_image fun _ h1 _ h2 h ↦ hi h1 h2 h]; refine congrArg (_ * ·) (prod_congr rfl fun q hq ↦
    ?_); obtain ⟨w, h0⟩ := card_eq_one.1 (mem_filter.1 hq).2; rw [h0, (Finset.mem_singleton.1 (h0 ▸
    mem_filter.2 ⟨Finset.mem_univ _, rfl⟩) : q = w), sum_singleton]
/-! ### Elementary Erlang tail bounds -/
private lemma eDeriv (n : ℕ) (u : ℝ) : HasDerivAt (fun x : ℝ ↦ 1 - exp (-x) * ∑ m ∈ range (n + 1), x
    ^ m / (m.factorial : ℝ)) (exp (-u) * (u ^ n / (n.factorial : ℝ))) u := by
  induction n with
  | zero => simpa using (hasDerivAt_neg u).exp.const_sub 1
  | succ n ih =>
    refine ((ih.fun_sub ((hasDerivAt_neg u).exp.fun_mul ((hasDerivAt_pow (n + 1) u).div_const
      _))).congr_of_eventuallyEq (Eventually.of_forall fun x
      ↦ by rw [sum_range_succ]; ring)).congr_deriv ?_; rw [Nat.factorial_succ]; push_cast;
      field_simp; ring
private lemma ePow (m : ℕ) (u : ℝ) : HasDerivAt (fun x : ℝ ↦ x ^ (m + 1) / ((m + 1).factorial : ℝ))
    (u ^ m / (m.factorial : ℝ)) u := by
  simpa [Nat.factorial_succ, mul_comm, mul_div_mul_right _ _ (by positivity : (m : ℝ) + 1 ≠ 0)]
    using (hasDerivAt_pow (m + 1) u).div_const (((m + 1).factorial : ℝ))
private lemma eNonneg {F F' : ℝ → ℝ} (hF : ∀ x, HasDerivAt F (F' x) x) (h0 : F 0 = 0) (hnn : ∀ x >
    0, 0 ≤ F' x) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ F u := h0 ▸ (monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun x _ ↦ (hF x).continuousAt.continuousWithinAt) (fun x _ ↦ (hF
    x).differentiableAt.differentiableWithinAt) fun x hx ↦ (hF x).deriv.symm ▸ hnn x (Set.mem_Ioi.1
    (interior_Ici (a := (0 : ℝ)) ▸ hx))) (by simp : (0 : ℝ) ∈ Ici 0) hu hu
/-- Nonnegativity of the Erlang tail `1 - exp (-u) * ∑ m < M, u ^ m / m!` for `1 ≤ M`, `0 ≤ u`. -/
theorem erlangTail_nonneg {M : ℕ} (hM : 1 ≤ M) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ 1 - Real.exp (-u) * ∑ m ∈
    Finset.range M, u ^ m / (m.factorial : ℝ) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
  exact eNonneg (eDeriv n) (by simp [sum_range_succ']) (fun _ hx ↦ by positivity) hu
/-- Upper bound `1 - exp (-u) * ∑ m < M, u ^ m / m! ≤ u ^ M / M!` for `1 ≤ M` and `0 ≤ u`. -/
theorem erlangTail_upper_bound {M : ℕ} (hM : 1 ≤ M) {u : ℝ} (hu : 0 ≤ u) : 1 - Real.exp (-u) * ∑ m ∈
    Finset.range M, u ^ m / (m.factorial : ℝ) ≤ u ^ M / (M.factorial : ℝ) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
  exact sub_nonneg.1 (eNonneg (fun x ↦ (ePow n x).fun_sub (eDeriv n x)) (by simp [sum_range_succ'])
    (fun z hz ↦ (one_sub_mul (exp (-z)) _).symm ▸ mul_nonneg (sub_nonneg.2 (Real.exp_le_one_iff.2
    (by linarith))) (by positivity)) hu)
/-- Lower bound on `1 - exp (-u) * ∑ m < M, u ^ m / m!` for `1 ≤ M` and `0 ≤ u`. -/
theorem erlangTail_lower_bound {M : ℕ} (hM : 1 ≤ M) {u : ℝ} (hu : 0 ≤ u) : u ^ M / (M.factorial : ℝ)
    - u ^ (M + 1) / (((M - 1).factorial : ℝ) * (M + 1)) ≤ 1 - Real.exp (-u) * ∑ m ∈ Finset.range M,
    u ^ m / (m.factorial : ℝ) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
  exact sub_nonneg.1 (eNonneg (fun x ↦ (eDeriv n x).fun_sub ((ePow n x).fun_sub ((hasDerivAt_pow (n
    + 2) x).div_const ((n.factorial : ℝ) * ((n + 1 : ℕ) + 1))))) (by simp [sum_range_succ'])
    (fun z hz ↦ by
      convert mul_nonneg (sub_nonneg.2 (by linarith [Real.add_one_le_exp (-z)] : 1 - z ≤ exp (-z)))
        (by positivity : (0 : ℝ) ≤ z ^ n / n.factorial) using 2
      push_cast; rw [pow_succ']; field_simp; ring) hu)
end Papers.arxiv_2212_11543
end
