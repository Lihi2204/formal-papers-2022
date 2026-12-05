module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhihua Wang, Gongxiang Liu, Libin Li,
   "Invariants from the Sweedler power maps on integrals", arXiv:2201.10710v1,
   https://arxiv.org/abs/2201.10710, DOI: https://doi.org/10.1016/j.jalgebra.2022.05.022.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Papers.arxiv_2201_10710.ChevalleyAndHopfOrder
public import Papers.arxiv_2201_10710.GaugeInvariants
public import Papers.arxiv_2201_10710.PointedTwelveAlgebras
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
/-! # Indicators, Table 1 Relations, and Gauge Inequivalence (`arXiv:2201.10710v1`, Section 4)
Formalizes Section 4 (`main.tex` lines 394–420) for $\mathcal{A}_0,
\mathcal{A}_1, \mathcal{B}_0, \mathcal{B}_1$ over a characteristic-zero field $k$: classical
indicators (`PointedTwelve.nthIndicator_neg_one`, `PointedTwelve.nthIndicator_two`), Sweedler
powers & Table 1 relations (`pointedA0_sweedlerPower_repr_eq_pointedA1`), and pairwise
non-gauge-equivalence (`pointedTwelve_pairwise_not_isGaugeEquivalent`,
`exists_primSixthRoot_and_pointedTwelve_pairwise_not_isGaugeEquivalent`).
Formalization notes: None. -/
@[expose] public section
namespace Papers.arxiv_2201_10710
open Bialgebra Coalgebra HopfAlgebra TensorProduct
universe u
/-! ### 1. Coincidence of Classical Indicators $\nu_{-1} = -1$ and $\nu_2 = \mathrm{tr}(S) = 2$ -/
section ClassicalIndicators
/-- The $(-1)$-th indicator of `PointedTwelve k q c r` equals $-1$. -/
@[simp] theorem PointedTwelve.nthIndicator_neg_one {k : Type u} [Field k] {q c : k} {r : ℕ}
    [PointedTwelveParams q c r] : nthIndicator k (PointedTwelve k q c r) (-1) = -1 := by
  obtain ⟨φ₀, hφ₀_inv, hφ₀_ne⟩ := exists_ne_zero_isRightInvariantIntegral
    (k := k) (H := PointedTwelve k q c r)
  obtain ⟨⟨Λ₀, hΛ₀⟩, hpair₀, _⟩ := (hφ₀_inv.isFrobeniusFunctional hφ₀_ne
    ).existsUnique_leftIntegral_apply_eq_one
  have hΛ₀_ne : (⟨Λ₀, hΛ₀⟩ : TauCeti.leftIntegral k (PointedTwelve k q c r)) ≠ 0 := fun h ↦ by
    have h0 : Λ₀ = 0 := congrArg Subtype.val h; exact one_ne_zero (hpair₀.symm.trans (by simp [h0]))
  obtain ⟨a, ha⟩ := ((finrank_eq_one_iff_of_ne_zero'
    (⟨Λ₀, hΛ₀⟩ : TauCeti.leftIntegral k (PointedTwelve k q c r)) hΛ₀_ne).mp
      (HopfAlgebra.finrank_leftIntegral k _)) ⟨PointedTwelve.leftInt,
        PointedTwelve.leftInt_mem_leftIntegral⟩
  have ha_val : a • Λ₀ = PointedTwelve.leftInt := congrArg Subtype.val ha
  have ha0 : a ≠ 0 := fun h0 ↦ PointedTwelve.leftInt_ne_zero (by rw [← ha_val, h0, zero_smul])
  let φ : Module.Dual k (PointedTwelve k q c r) := a⁻¹ • φ₀
  have hφ : TauCeti.IsRightCointegral φ := (TauCeti.mem_rightCointegrals φ).mp <|
    (TauCeti.rightCointegrals k _).smul_mem a⁻¹ <| (TauCeti.mem_rightCointegrals φ₀).mpr <|
      (LinearMap.isRightInvariantIntegral_iff_isRightCointegral φ₀).mp hφ₀_inv
  have hpair : φ PointedTwelve.leftInt = 1 := by
    change a⁻¹ * φ₀ PointedTwelve.leftInt = 1
    rw [← ha_val, map_smul, smul_eq_mul, hpair₀, mul_one, inv_mul_cancel₀ ha0]
  rw [Papers.arxiv_2201_10710.nthIndicator_neg_one hφ PointedTwelve.leftInt_mem_leftIntegral
    hpair, PointedTwelve.antipode_sq_leftInt, map_neg, hpair]
/-- The second indicator $\nu_2$ of `PointedTwelve k q c r` equals $\mathrm{tr}(S) = 2$. -/
@[simp] theorem PointedTwelve.nthIndicator_two {k : Type u} [Field k] {q c : k}
    {r : ℕ} [PointedTwelveParams q c r] : nthIndicator k (PointedTwelve k q c r) 2 = 2 := by
  rw [← trace_antipode_eq_nthIndicator_two, PointedTwelve.trace_antipode]
end ClassicalIndicators
/-! ### 2. Explicit Sweedler Power Formulas and $\mathcal{A}_0$/$\mathcal{A}_1$ Coincidence -/
section SweedlerPowerFormulas
open PointedTwelve (g x leftInt)
section Helpers
variable {k : Type u} [Field k] {q c : k} {r : ℕ}
private lemma q_inv_pow_five [hp : PointedTwelveParams q c r] : (q⁻¹ : k) ^ 5 = q :=
  mul_left_cancel₀ (pow_ne_zero 5 (PointedTwelve.q_ne_zero hp)) (by
    rw [← mul_pow, mul_inv_cancel₀ (PointedTwelve.q_ne_zero hp), one_pow, ← pow_succ, hp.q_pow_six])
private lemma q_pow_three [hp : PointedTwelveParams q c r] : (q : k) ^ 3 = -1 := by
  rcases hp.r_odd with rfl | rfl
  · rw [show q = -1 by simpa using hp.q_pow_r_eq_neg_one]; norm_num
  · exact hp.q_pow_r_eq_neg_one
private lemma g_pow_x_mul_g_pow [PointedTwelveParams q c r] (a b : ℕ) :
    ((g : PointedTwelve k q c r) ^ a * x) * g ^ b = (q⁻¹) ^ b • (g ^ (a + b) * x) := by
  rw [mul_assoc, PointedTwelve.x_mul_g_pow, mul_smul_comm, ← mul_assoc, ← pow_add]
private lemma antipode_g_pow [PointedTwelveParams q c r] (m : ℕ) :
    antipode k ((g : PointedTwelve k q c r) ^ m) = g ^ (5 * m) := by
  rw [PointedTwelve.antipode_pow, PointedTwelve.antipode_g, ← pow_mul]
private lemma antipode_g_pow_mul_x [hp : PointedTwelveParams q c r] (m : ℕ) :
    antipode k ((g : PointedTwelve k q c r) ^ m * x) = -((q ^ m) • (g ^ (5 * m + 5 * r) * x)) := by
  have h6r : (g : PointedTwelve k q c r) ^ (6 - r) = g ^ (5 * r) := by
    rcases hp.r_odd with rfl | rfl
    · rw [PointedTwelve.g_pow_mod (6 - 1), PointedTwelve.g_pow_mod (5 * 1)]
    · rw [PointedTwelve.g_pow_mod (6 - 3), PointedTwelve.g_pow_mod (5 * 3)]
  rw [antipode_mul_antidistrib, PointedTwelve.antipode_x, antipode_g_pow, neg_mul, h6r,
    g_pow_x_mul_g_pow, pow_mul, q_inv_pow_five (q := q) (c := c) (r := r),
    add_comm (5 * r) (5 * m)]
private lemma comul_g_pow' [PointedTwelveParams q c r] (m : ℕ) :
    Coalgebra.comul (R := k) ((g : PointedTwelve k q c r) ^ m) = (g ^ m) ⊗ₜ[k] (g ^ m) := by
  rw [← Bialgebra.comulAlgHom_apply, map_pow, Bialgebra.comulAlgHom_apply, PointedTwelve.comul_g,
    Algebra.TensorProduct.tmul_pow]
private lemma comul_g_pow_mul_x [PointedTwelveParams q c r] (m : ℕ) :
    Coalgebra.comul (R := k) ((g : PointedTwelve k q c r) ^ m * x) =
      ((g ^ m * x) ⊗ₜ[k] (g ^ m)) + ((g ^ (m + r)) ⊗ₜ[k] (g ^ m * x)) := by
  rw [Bialgebra.comul_mul, comul_g_pow', PointedTwelve.comul_x, mul_add,
    Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← pow_add]
private lemma sweedlerPower_natCast_g_pow [PointedTwelveParams q c r] (d m : ℕ) :
    sweedlerPower k (PointedTwelve k q c r) (d : ℤ) (g ^ m) = g ^ (d * m) := by
  induction d with
  | zero => rw [Nat.cast_zero, sweedlerPower_zero, ← Bialgebra.counitAlgHom_apply, map_pow,
      Bialgebra.counitAlgHom_apply, PointedTwelve.counit_g, one_pow, one_smul, zero_mul, pow_zero]
  | succ d ih =>
    let rg : Coalgebra.Repr k ((g : PointedTwelve k q c r) ^ m) Unit :=
      ⟨{()}, fun _ ↦ g ^ m, fun _ ↦ g ^ m, by rw [Finset.sum_singleton, ← comul_g_pow']⟩
    rw [Nat.cast_add, Nat.cast_one, sweedlerPower_add_one_sum _ rg]
    exact (Finset.sum_singleton _ _).trans (by rw [ih, ← pow_add, add_mul, one_mul])
private lemma sweedlerPower_neg_natCast_g_pow [PointedTwelveParams q c r] (d m : ℕ) :
    sweedlerPower k (PointedTwelve k q c r) (-(d : ℤ)) (g ^ m) = g ^ (5 * d * m) := by
  induction d with
  | zero => rw [Nat.cast_zero, neg_zero, sweedlerPower_zero, ← Bialgebra.counitAlgHom_apply,
      map_pow, Bialgebra.counitAlgHom_apply, PointedTwelve.counit_g, one_pow, one_smul, mul_zero,
      zero_mul, pow_zero]
  | succ d ih =>
    let rg : Coalgebra.Repr k ((g : PointedTwelve k q c r) ^ m) Unit :=
      ⟨{()}, fun _ ↦ g ^ m, fun _ ↦ g ^ m, by rw [Finset.sum_singleton, ← comul_g_pow']⟩
    rw [show -((d + 1 : ℕ) : ℤ) = -(d : ℤ) - 1 by omega, sweedlerPower_sub_one_sum _ rg]
    refine (Finset.sum_singleton _ _).trans ?_
    rw [ih, antipode_g_pow, ← pow_add]; congr 1; ring
private lemma sweedlerPower_natCast_g_pow_mul_x [PointedTwelveParams q c r] (d m : ℕ) :
    sweedlerPower k (PointedTwelve k q c r) (d : ℤ) (g ^ m * x) =
      ∑ j ∈ Finset.range d, ((q⁻¹) ^ ((d - 1 - j) * m)) • (g ^ (d * m + j * r) * x) := by
  induction d with
  | zero => rw [Nat.cast_zero, sweedlerPower_zero, Bialgebra.counit_mul, PointedTwelve.counit_x,
      mul_zero, zero_smul, Finset.range_zero, Finset.sum_empty]
  | succ d ih =>
    let rgx : Coalgebra.Repr k ((g : PointedTwelve k q c r) ^ m * x) Bool :=
      ⟨Finset.univ, fun b ↦ if b then g ^ m * x else g ^ (m + r),
        fun b ↦ if b then g ^ m else g ^ m * x, by
        simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, comul_g_pow_mul_x]⟩
    rw [Nat.cast_add, Nat.cast_one, sweedlerPower_add_one_sum _ rgx, Fintype.sum_bool]
    dsimp [rgx]; rw [ih, sweedlerPower_natCast_g_pow, Finset.sum_mul, ← mul_assoc, ← pow_add]
    have hhead : ∑ j ∈ Finset.range d, (((q⁻¹) ^ ((d - 1 - j) * m)) • ((g : PointedTwelve k q c r) ^
        (d * m + j * r) * x)) * g ^ m = ∑ j ∈ Finset.range d, ((q⁻¹) ^ ((d - j) * m)) •
        (g ^ ((d + 1) * m + j * r) * x) := Finset.sum_congr rfl fun j hj ↦ by
      have hjd : j < d := Finset.mem_range.mp hj
      rw [smul_mul_assoc, g_pow_x_mul_g_pow, smul_smul, ← pow_add,
        show (d - 1 - j) * m + m = (d - j) * m by
          rw [← Nat.succ_mul, Nat.succ_eq_add_one, show d - 1 - j + 1 = d - j by omega],
        show d * m + j * r + m = (d + 1) * m + j * r by ring]
    have htail : (g : PointedTwelve k q c r) ^ (d * (m + r) + m) * x = ((q⁻¹) ^ ((d - d) * m)) •
        (g ^ ((d + 1) * m + d * r) * x) := by
      rw [Nat.sub_self, zero_mul, pow_zero, one_smul]; congr 2; ring
    rw [hhead, htail, Finset.sum_range_succ]
private lemma sweedlerPower_neg_natCast_g_pow_mul_x [hp : PointedTwelveParams q c r] (d m : ℕ) :
    sweedlerPower k (PointedTwelve k q c r) (-(d : ℤ)) (g ^ m * x) =
      - ∑ j ∈ Finset.range d, (q ^ ((d - j) * m)) • (g ^ (5 * d * m + 5 * (j + 1) * r) * x) := by
  induction d with
  | zero => rw [Nat.cast_zero, neg_zero, sweedlerPower_zero, Bialgebra.counit_mul,
      PointedTwelve.counit_x, mul_zero, zero_smul, Finset.range_zero, Finset.sum_empty, neg_zero]
  | succ d ih =>
    let rgx : Coalgebra.Repr k ((g : PointedTwelve k q c r) ^ m * x) Bool :=
      ⟨Finset.univ, fun b ↦ if b then g ^ m * x else g ^ (m + r),
        fun b ↦ if b then g ^ m else g ^ m * x, by
        simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, comul_g_pow_mul_x]⟩
    rw [show -((d + 1 : ℕ) : ℤ) = -(d : ℤ) - 1 by omega, sweedlerPower_sub_one_sum _ rgx,
      Fintype.sum_bool]
    dsimp [rgx]; rw [ih, sweedlerPower_neg_natCast_g_pow, neg_mul, antipode_g_pow,
      antipode_g_pow_mul_x]
    have hhead : (∑ j ∈ Finset.range d, (q ^ ((d - j) * m) • ((g : PointedTwelve k q c r) ^
        (5 * d * m + 5 * (j + 1) * r) * x))) * g ^ (5 * m) = ∑ j ∈ Finset.range d,
        q ^ ((d + 1 - j) * m) • (g ^ (5 * (d + 1) * m + 5 * (j + 1) * r) * x) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjd : j < d := Finset.mem_range.mp hj
      rw [smul_mul_assoc, g_pow_x_mul_g_pow, pow_mul (q⁻¹ : k), q_inv_pow_five (q := q) (c := c)
        (r := r), smul_smul, ← pow_add, show (d - j) * m + m = (d + 1 - j) * m by
          rw [← Nat.succ_mul, Nat.sub_add_comm (Nat.le_of_lt hjd)],
        show 5 * d * m + 5 * (j + 1) * r + 5 * m = 5 * (d + 1) * m + 5 * (j + 1) * r by ring]
    have htail : (g : PointedTwelve k q c r) ^ (5 * d * (m + r)) *
        -(q ^ m • (g ^ (5 * m + 5 * r) * x)) =
        -(q ^ ((d + 1 - d) * m) • (g ^ (5 * (d + 1) * m + 5 * (d + 1) * r) * x)) := by
      rw [mul_neg, mul_smul_comm, ← mul_assoc, ← pow_add, show d + 1 - d = 1 by omega, one_mul]
      congr 4; ring
    rw [hhead, htail, ← neg_add, Finset.sum_range_succ]
private lemma leftInt_eq_sum [PointedTwelveParams q c r] :
    (leftInt : PointedTwelve k q c r) = ∑ m : Fin 6, g ^ m.val * x := by
  simp only [leftInt, Fin.sum_univ_six, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
    Fin.val_two, add_mul, one_mul]; rfl
end Helpers
/-- Explicit Sweedler power formula $P_d(\Lambda)$ for every natural number $d \in \mathbb{N}$
in `PointedTwelve k q c r`. -/
theorem PointedTwelve.sweedlerPower_natCast_leftInt {k : Type u} [Field k] {q c : k} {r : ℕ}
    [PointedTwelveParams q c r] (d : ℕ) : sweedlerPower k (PointedTwelve k q c r) (d : ℤ) leftInt =
    ∑ m : Fin 6, ∑ j ∈ Finset.range d, ((q⁻¹) ^ ((d - 1 - j) * m.val)) •
      (g ^ (d * m.val + j * r) * x) := by
  rw [leftInt_eq_sum, map_sum]
  exact Finset.sum_congr rfl fun m _ ↦ sweedlerPower_natCast_g_pow_mul_x d m.val
/-- Explicit Sweedler power formula $P_{-d}(\Lambda)$ for every natural number $d \in \mathbb{N}$
in `PointedTwelve k q c r`. -/
theorem PointedTwelve.sweedlerPower_neg_natCast_leftInt {k : Type u} [Field k] {q c : k}
    {r : ℕ} [PointedTwelveParams q c r] (d : ℕ) : sweedlerPower k (PointedTwelve k q c r) (-(d : ℤ))
    leftInt = - ∑ m : Fin 6, ∑ j ∈ Finset.range d, (q ^ ((d - j) * m.val)) •
      (g ^ (5 * d * m.val + 5 * (j + 1) * r) * x) := by
  rw [leftInt_eq_sum, map_sum, Finset.sum_congr rfl fun m _ ↦
      sweedlerPower_neg_natCast_g_pow_mul_x d m.val, Finset.sum_neg_distrib]
/-- The basis representation of $P_n(\Lambda)$ in `PointedTwelve k q c r` is independent of the
linking parameter $c$ for every $n \in \mathbb{Z}$. -/
theorem PointedTwelve.sweedlerPower_leftInt_basis_repr_congr_c {k : Type u} [Field k]
    {q c₁ c₂ : k} {r : ℕ} [PointedTwelveParams q c₁ r] [PointedTwelveParams q c₂ r] (n : ℤ) :
    PointedTwelve.basis.repr (sweedlerPower k (PointedTwelve k q c₁ r) n leftInt) =
      PointedTwelve.basis.repr (sweedlerPower k (PointedTwelve k q c₂ r) n leftInt) := by
  have heq : ∀ (u : PointedTwelve k q c₁ r) (v : PointedTwelve k q c₂ r),
      u.e0 = v.e0 → u.e1 = v.e1 → PointedTwelve.basis.repr u = PointedTwelve.basis.repr v
    | ⟨_, _⟩, ⟨_, _⟩, rfl, rfl => rfl
  have he0 {c : k} [PointedTwelveParams q c r] (m : ℕ) :
      ((g : PointedTwelve k q c r) ^ m * x).e0 = 0 := by rw [PointedTwelve.g_pow_mul_x_coords]
  have he1 {c : k} [PointedTwelveParams q c r] (m : ℕ) : ((g : PointedTwelve k q c r) ^ m * x).e1 =
      CyclicSix.single (m : ZMod 6) 1 := by rw [PointedTwelve.g_pow_mul_x_coords]
  cases n with
  | ofNat d =>
    refine heq _ _ ?_ ?_ <;> simp only [Int.ofNat_eq_natCast, PointedTwelve.sum_e0,
      PointedTwelve.sweedlerPower_natCast_leftInt, PointedTwelve.smul_e0, he0, smul_zero,
      Finset.sum_const_zero, PointedTwelve.sum_e1, PointedTwelve.smul_e1, he1]
  | negSucc d =>
    refine heq _ _ ?_ ?_ <;> simp only [Int.negSucc_eq, ← Nat.cast_add_one,
      PointedTwelve.sweedlerPower_neg_natCast_leftInt, PointedTwelve.neg_e0, PointedTwelve.sum_e0,
      PointedTwelve.smul_e0, he0, smul_zero, Finset.sum_const_zero, neg_zero, PointedTwelve.neg_e1,
      PointedTwelve.sum_e1, PointedTwelve.smul_e1, he1]
/-- For every $n \in \mathbb{Z}$, $P_n(\Lambda)$ has identical coordinates in $\mathcal{A}_0$ and
$\mathcal{A}_1$ with respect to the ordered basis `{g^i x^j}`. -/
theorem pointedA0_sweedlerPower_repr_eq_pointedA1 {k : Type u} [Field k] [CharZero k] (n : ℤ) :
    PointedTwelve.basis.repr (sweedlerPower k (PointedA0 k) n leftInt) =
      PointedTwelve.basis.repr (sweedlerPower k (PointedA1 k) n leftInt) :=
  PointedTwelve.sweedlerPower_leftInt_basis_repr_congr_c n
end SweedlerPowerFormulas
/-! ### 3. Explicit Evaluations at $n = 2, -2, 3, -3$ and Table 1 Relations -/
section Table1Evaluations
open PointedTwelve (g x leftInt)
section EvalHelpers
variable {k : Type u} [Field k] {q c : k} {r : ℕ} [PointedTwelveParams q c r]
private lemma fin6_sum {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ m : Fin 6, f m.val = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by rw [Fin.sum_univ_six]; rfl
private lemma g_pow_add_six (a p : ℕ) : (g : PointedTwelve k q c r) ^ (a + 6 * p) = g ^ a := by
  rw [pow_add, pow_mul, PointedTwelve.g_pow_six, one_pow, mul_one]
private lemma g_pow_period (s d t : ℕ) (hd : 6 ∣ s * d) (m : ℕ) :
    (g : PointedTwelve k q c r) ^ (s * (m + d) + t) = g ^ (s * m + t) := by
  obtain ⟨p, hp⟩ := hd
  rw [show s * (m + d) + t = (s * m + t) + 6 * p by rw [mul_add, ← hp]; ring, g_pow_add_six]
private lemma sum_fin6_p3_anti {a : k} (ha : a ^ 3 = -1) (s t : ℕ) (hs : 6 ∣ s * 3) :
    (∑ m : Fin 6, a ^ m.val • ((g : PointedTwelve k q c r) ^ (s * m.val + t) * x)) = 0 := by
  rw [fin6_sum (fun m ↦ a ^ m • ((g : PointedTwelve k q c r) ^ (s * m + t) * x))]
  have h3 := g_pow_period (k := k) (q := q) (c := c) (r := r) s 3 t hs
  rw [h3 0, h3 1, h3 2, pow_zero, pow_one, ha, show a ^ 4 = -a by
      rw [show (4 : ℕ) = 3 + 1 from rfl, pow_add, ha, neg_one_mul, pow_one], show a ^ 5 = -(a ^ 2)
      by rw [show (5 : ℕ) = 3 + 2 from rfl, pow_add, ha, neg_one_mul],
    one_smul, neg_one_smul, neg_smul, neg_smul]; abel
private lemma sum_fin6_p3_symm {b : k} (hb : b ^ 3 = 1) (s t : ℕ) (hs : 6 ∣ s * 3) :
    (∑ m : Fin 6, b ^ m.val • ((g : PointedTwelve k q c r) ^ (s * m.val + t) * x)) =
      (2 : k) • ((g ^ t + b • g ^ (s + t) + b ^ 2 • g ^ (2 * s + t)) * x) := by
  rw [fin6_sum (fun m ↦ b ^ m • ((g : PointedTwelve k q c r) ^ (s * m + t) * x))]
  have h3 := g_pow_period (k := k) (q := q) (c := c) (r := r) s 3 t hs
  rw [h3 0, h3 1, h3 2, pow_zero, pow_one, hb, show b ^ 4 = b by
      rw [show (4 : ℕ) = 3 + 1 from rfl, pow_add, hb, one_mul, pow_one], show b ^ 5 = b ^ 2 by
      rw [show (5 : ℕ) = 3 + 2 from rfl, pow_add, hb, one_mul], mul_zero, zero_add, mul_one,
    show s * 2 + t = 2 * s + t by ring, one_smul, add_mul, add_mul, smul_mul_assoc,
    smul_mul_assoc, two_smul]; abel
private lemma sum_fin6_p2 {ε : k} (hε : ε ^ 2 = 1) (s t : ℕ) (hs : 6 ∣ s * 2) :
    (∑ m : Fin 6, ε ^ m.val • ((g : PointedTwelve k q c r) ^ (s * m.val + t) * x)) =
      (3 : k) • ((g ^ t + ε • g ^ (s + t)) * x) := by
  rw [fin6_sum (fun m ↦ ε ^ m • ((g : PointedTwelve k q c r) ^ (s * m + t) * x))]
  have h2 := g_pow_period (k := k) (q := q) (c := c) (r := r) s 2 t hs
  have hε4 : ε ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hε, one_pow]
  rw [h2 0, h2 1, (h2 2).trans (h2 0), (h2 3).trans (h2 1), pow_zero, pow_one, hε, hε4,
    show ε ^ 3 = ε by rw [pow_succ', hε, mul_one],
    show ε ^ 5 = ε by rw [pow_succ', hε4, mul_one], mul_zero, zero_add, mul_one, one_smul,
    add_mul, smul_mul_assoc, show (3 : k) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]
  abel
end EvalHelpers
private lemma sum_fin6_neg1_p2 {k : Type u} [Field k] {c : k} {r : ℕ}
    [PointedTwelveParams (-1 : k) c r] (e s t : ℕ) (hs : 6 ∣ s * 2) :
    (∑ m : Fin 6, ((-1 : k) ^ (e * m.val)) •
      ((g : PointedTwelve k (-1) c r) ^ (s * m.val + t) * x)) =
      (3 : k) • ((g ^ t + (-1 : k) ^ e • g ^ (s + t)) * x) := by
  simp_rw [pow_mul (-1 : k) e]
  exact sum_fin6_p2 (by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]) s t hs
/-- Explicit value of $P_2(\Lambda)$ in `PointedTwelve k q c r`. -/
theorem PointedTwelve.sweedlerPower_two_leftInt {k : Type u} [Field k] {q c : k} {r : ℕ}
    [hp : PointedTwelveParams q c r] : sweedlerPower k (PointedTwelve k q c r) 2 leftInt =
    (2 : k) • ((g + g ^ 3 + g ^ 5) * x) := by
  rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, PointedTwelve.sweedlerPower_natCast_leftInt 2]
  simp_rw [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Finset.sum_add_distrib]
  have hj0 : (∑ m : Fin 6, ((q⁻¹) ^ ((2 - 1 - 0) * m.val)) • ((g : PointedTwelve k q c r) ^
      (2 * m.val + 0 * r) * x)) = 0 := by
    simp only [Nat.sub_zero, zero_mul, add_zero]
    exact sum_fin6_p3_anti (by rw [inv_pow, q_pow_three (q := q) (c := c) (r := r), inv_neg,
      inv_one]) 2 0 ⟨1, rfl⟩
  have hj1 : (∑ m : Fin 6, ((q⁻¹) ^ ((2 - 1 - 1) * m.val)) • ((g : PointedTwelve k q c r) ^
      (2 * m.val + 1 * r) * x)) = (2 : k) • ((g + g ^ 3 + g ^ 5) * x) := by
    simp only [Nat.sub_self, zero_mul, pow_zero, one_smul, one_mul]
    rw [show (∑ m : Fin 6, (g : PointedTwelve k q c r) ^ (2 * m.val + r) * x) = ∑ m : Fin 6,
      (1 : k) ^ m.val • ((g : PointedTwelve k q c r) ^ (2 * m.val + r) * x) by
      simp_rw [one_pow, one_smul], sum_fin6_p3_symm (one_pow 3) 2 r ⟨1, rfl⟩, one_pow, one_smul,
      one_smul]
    rcases hp.r_odd with rfl | rfl
    · rw [pow_one]
    · rw [show 2 * 2 + 3 = 1 + 6 * 1 from rfl, g_pow_add_six, pow_one]; congr 2; abel
  rw [hj0, hj1, zero_add]
/-- Explicit value of $P_{-2}(\Lambda)$ in `PointedTwelve k q c r`. -/
theorem PointedTwelve.sweedlerPower_neg_two_leftInt {k : Type u} [Field k] {q c : k} {r : ℕ}
    [hp : PointedTwelveParams q c r] : sweedlerPower k (PointedTwelve k q c r) (-2) leftInt =
    -((2 : k) • ((q ^ 2 • g ^ (5 * r + 4) + g ^ (5 * r) + q ^ 4 • g ^ (5 * r + 2)) * x)) := by
  rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, PointedTwelve.sweedlerPower_neg_natCast_leftInt 2]
  simp_rw [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Finset.sum_add_distrib]; congr 1
  have hj0 : (∑ m : Fin 6, (q ^ ((2 - 0) * m.val)) • ((g : PointedTwelve k q c r) ^
      (5 * 2 * m.val + 5 * (0 + 1) * r) * x)) = (2 : k) • ((q ^ 2 • g ^ (5 * r + 4) +
      g ^ (5 * r) + q ^ 4 • g ^ (5 * r + 2)) * x) := by
    simp only [Nat.sub_zero, Nat.zero_add, mul_one]; simp_rw [pow_mul q 2]
    have hq23 : (q ^ 2) ^ 3 = 1 := by rw [← pow_mul, show 2 * 3 = 6 from rfl, hp.q_pow_six]
    rw [sum_fin6_p3_symm hq23 (5 * 2) (5 * r) ⟨5, rfl⟩, ← pow_mul,
      show 5 * 2 + 5 * r = (5 * r + 4) + 6 * 1 by omega,
      show 2 * (5 * 2) + 5 * r = (5 * r + 2) + 6 * 3 by omega, g_pow_add_six, g_pow_add_six]
    congr 2; abel
  have hj1 : (∑ m : Fin 6, (q ^ ((2 - 1) * m.val)) • ((g : PointedTwelve k q c r) ^
      (5 * 2 * m.val + 5 * (1 + 1) * r) * x)) = 0 := by
    simp only [Nat.reduceSub, one_mul]
    exact sum_fin6_p3_anti (q_pow_three (q := q) (c := c) (r := r)) (5 * 2) _ ⟨5, rfl⟩
  rw [hj0, hj1, add_zero]
/-- Explicit value of $P_{-2}(\Lambda)$ when $q = -1$. -/
theorem PointedTwelve.sweedlerPower_neg_two_leftInt_neg_one {k : Type u} [Field k] {c : k}
    {r : ℕ} [hp : PointedTwelveParams (-1 : k) c r] : sweedlerPower k (PointedTwelve k (-1) c r)
    (-2) leftInt = -((2 : k) • ((g + g ^ 3 + g ^ 5) * x)) := by
  rw [PointedTwelve.sweedlerPower_neg_two_leftInt, show (-1 : k) ^ 2 = 1 by norm_num,
    show (-1 : k) ^ 4 = 1 by norm_num, one_smul, one_smul]
  rcases hp.r_odd with rfl | rfl
  · rw [show 5 * 1 + 4 = 3 + 6 * 1 from rfl, show 5 * 1 + 2 = 1 + 6 * 1 from rfl,
      g_pow_add_six, g_pow_add_six, mul_one, pow_one]; congr 2; rw [add_comm _ g, add_assoc]
  · rw [show 5 * 3 + 4 = 1 + 6 * 3 from rfl, show 5 * 3 = 3 + 6 * 2 from rfl,
      show 5 * 3 + 2 = 5 + 6 * 2 from rfl, g_pow_add_six, g_pow_add_six, g_pow_add_six, pow_one]
/-- Explicit value of $P_{-2}(\Lambda)$ in $\mathcal{B}_1$. -/
theorem pointedB1_sweedlerPower_neg_two_leftInt {k : Type u} [Field k] (ω : k)
    [Fact (IsPrimitiveRoot ω 6)] : sweedlerPower k (PointedB1 k ω) (-2) leftInt =
    -((2 : k) • ((ω ^ 2 • g + g ^ 3 + ω ^ 4 • g ^ 5) * x)) := by
  rw [PointedTwelve.sweedlerPower_neg_two_leftInt, show 5 * 3 + 4 = 1 + 6 * 3 from rfl,
    show 5 * 3 = 3 + 6 * 2 from rfl, show 5 * 3 + 2 = 5 + 6 * 2 from rfl, g_pow_add_six,
    g_pow_add_six, g_pow_add_six, pow_one]
private lemma sweedlerPower_three_neg_one {k : Type u} [Field k] {c : k} {r : ℕ}
    [PointedTwelveParams (-1 : k) c r] :
    sweedlerPower k (PointedTwelve k (-1) c r) 3 leftInt =
      (3 : k) • ((1 + g ^ 3 + g ^ r - g ^ (3 + r) + g ^ (2 * r) + g ^ (3 + 2 * r)) * x) := by
  rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, PointedTwelve.sweedlerPower_natCast_leftInt 3]
  simp_rw [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Finset.sum_add_distrib]
  simp only [inv_neg, inv_one, Nat.sub_zero, Nat.reduceSub, Nat.sub_self, zero_mul, add_zero,
    pow_zero, one_smul, one_mul]
  have h1 : (∑ m : Fin 6, (-1 : k) ^ m.val • ((g : PointedTwelve k (-1) c r) ^
      (3 * m.val + r) * x)) = ∑ m : Fin 6, (-1 : k) ^ (1 * m.val) •
      (g ^ (3 * m.val + r) * x) := by simp_rw [one_mul]
  have h2 : (∑ m : Fin 6, (g : PointedTwelve k (-1) c r) ^ (3 * m.val + 2 * r) * x) =
      ∑ m : Fin 6, (-1 : k) ^ (0 * m.val) • (g ^ (3 * m.val + 2 * r) * x) := by
    simp_rw [zero_mul, pow_zero, one_smul]
  rw [show (∑ m : Fin 6, (-1 : k) ^ (2 * m.val) • ((g : PointedTwelve k (-1) c r) ^
      (3 * m.val) * x)) = ∑ m : Fin 6, (-1 : k) ^ (2 * m.val) • (g ^ (3 * m.val + 0) * x) from
      rfl, sum_fin6_neg1_p2 2 3 0 ⟨1, rfl⟩, h1, sum_fin6_neg1_p2 1 3 r ⟨1, rfl⟩, h2,
    sum_fin6_neg1_p2 0 3 (2 * r) ⟨1, rfl⟩]
  simp only [pow_zero, pow_one, neg_one_sq, one_smul, neg_one_smul, add_zero, ← smul_add,
    ← sub_eq_add_neg, add_mul, sub_mul, one_mul]; congr 1; abel
private lemma sweedlerPower_neg_three_neg_one {k : Type u} [Field k] {c : k} {r : ℕ}
    [PointedTwelveParams (-1 : k) c r] :
    sweedlerPower k (PointedTwelve k (-1) c r) (-3) leftInt =
      (3 : k) • ((-g ^ (5 * r) + g ^ (5 * r + 3) - g ^ (10 * r) - g ^ (10 * r + 3) -
        g ^ (15 * r) + g ^ (15 * r + 3)) * x) := by
  rw [show (-3 : ℤ) = -((3 : ℕ) : ℤ) from rfl, PointedTwelve.sweedlerPower_neg_natCast_leftInt 3]
  simp_rw [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Finset.sum_add_distrib]
  simp only [Nat.sub_zero, Nat.reduceSub, one_mul]
  have h15 : (∑ m : Fin 6, (-1 : k) ^ m.val • ((g : PointedTwelve k (-1) c r) ^
      (15 * m.val + 15 * r) * x)) =
      ∑ m : Fin 6, (-1 : k) ^ (1 * m.val) • (g ^ (15 * m.val + 15 * r) * x) := by simp_rw [one_mul]
  rw [show 5 * 3 = 15 from rfl, show 5 * (0 + 1) * r = 5 * r by ring,
    show 5 * (1 + 1) * r = 10 * r by ring, show 5 * (2 + 1) * r = 15 * r by ring,
    sum_fin6_neg1_p2 3 15 (5 * r) ⟨5, rfl⟩, sum_fin6_neg1_p2 2 15 (10 * r) ⟨5, rfl⟩, h15,
    sum_fin6_neg1_p2 1 15 (15 * r) ⟨5, rfl⟩, show (-1 : k) ^ 3 = -1 by norm_num, neg_one_sq,
    pow_one, neg_one_smul, one_smul, add_comm 15 (5 * r), add_comm 15 (10 * r),
    add_comm 15 (15 * r), show 5 * r + 15 = (5 * r + 3) + 6 * 2 by omega,
    show 10 * r + 15 = (10 * r + 3) + 6 * 2 by omega,
    show 15 * r + 15 = (15 * r + 3) + 6 * 2 by omega, g_pow_add_six, g_pow_add_six, g_pow_add_six,
    ← smul_add, ← smul_add, ← smul_neg]; congr 1
  simp only [neg_add, neg_smul, one_smul, add_mul, sub_mul, neg_mul, ← sub_eq_add_neg]; abel
/-- Explicit value of $P_3(\Lambda)$ when $q = -1$ and $r = 1$. -/
theorem PointedTwelve.sweedlerPower_three_leftInt_r_one {k : Type u} [Field k] {c : k}
    [PointedTwelveParams (-1 : k) c 1] : sweedlerPower k (PointedTwelve k (-1) c 1) 3 leftInt =
    (3 : k) • ((1 + g + g ^ 2 + g ^ 3 - g ^ 4 + g ^ 5) * x) := by
  rw [sweedlerPower_three_neg_one, show (3 : ℕ) + 2 * 1 = 5 from rfl,
    show (2 : ℕ) * 1 = 2 from rfl, show (3 : ℕ) + 1 = 4 from rfl, pow_one]
  simp only [add_mul, sub_mul, one_mul]; congr 1; abel
/-- Explicit value of $P_{-3}(\Lambda)$ when $q = -1$ and $r = 1$. -/
theorem PointedTwelve.sweedlerPower_neg_three_leftInt_r_one {k : Type u} [Field k] {c : k}
    [PointedTwelveParams (-1 : k) c 1] : sweedlerPower k (PointedTwelve k (-1) c 1) (-3) leftInt =
    (3 : k) • ((1 - g + g ^ 2 - g ^ 3 - g ^ 4 - g ^ 5) * x) := by
  rw [sweedlerPower_neg_three_neg_one, show 5 * 1 + 3 = 2 + 6 * 1 from rfl,
    show 10 * 1 = 4 + 6 * 1 from rfl, show 10 * 1 + 3 = 1 + 6 * 2 from rfl,
    show 15 * 1 = 3 + 6 * 2 from rfl, show 15 * 1 + 3 = 0 + 6 * 3 from rfl,
    show 5 * 1 = 5 from rfl, g_pow_add_six, g_pow_add_six, g_pow_add_six, g_pow_add_six,
    g_pow_add_six, pow_zero, pow_one]
  simp only [add_mul, sub_mul, neg_mul, one_mul]; congr 1; abel
/-- Explicit value of $P_3(\Lambda)$ when $q = -1$ and $r = 3$. -/
theorem PointedTwelve.sweedlerPower_three_leftInt_r_three {k : Type u} [Field k] {c : k}
    [PointedTwelveParams (-1 : k) c 3] : sweedlerPower k (PointedTwelve k (-1) c 3) 3 leftInt =
    (3 : k) • ((1 + (3 : k) • g ^ 3) * x) := by
  rw [sweedlerPower_three_neg_one, show (3 : ℕ) + 2 * 3 = 3 + 6 * 1 from rfl, g_pow_add_six,
    show (3 : ℕ) + 3 = 0 + 6 * 1 from rfl, g_pow_add_six, pow_zero]
  simp only [add_mul, sub_mul, one_mul, smul_mul_assoc]; congr 1; module
/-- Explicit value of $P_{-3}(\Lambda)$ when $q = -1$ and $r = 3$. -/
theorem PointedTwelve.sweedlerPower_neg_three_leftInt_r_three {k : Type u} [Field k] {c : k}
    [PointedTwelveParams (-1 : k) c 3] : sweedlerPower k (PointedTwelve k (-1) c 3) (-3) leftInt =
    (3 : k) • ((1 - (3 : k) • g ^ 3) * x) := by
  have gp (m p : ℕ) (hm : m % 6 = p) : (g : PointedTwelve k (-1) c 3) ^ m = g ^ p := by
    rw [PointedTwelve.g_pow_mod, hm]
  rw [sweedlerPower_neg_three_neg_one, gp (5 * 3 + 3) 0 rfl, gp (10 * 3 + 3) 3 rfl,
    gp (15 * 3 + 3) 0 rfl, gp (5 * 3) 3 rfl, gp (10 * 3) 0 rfl, gp (15 * 3) 3 rfl, pow_zero]
  simp only [add_mul, sub_mul, neg_mul, one_mul, smul_mul_assoc]; congr 1; module
section Table1Identities
private lemma coeff1_g_pow_mul_x_of_ne {k : Type u} [Field k] {q c : k} {r : ℕ}
    [PointedTwelveParams q c r] {m : ℕ} (hm : (1 : ZMod 6) ≠ m) :
    ((g : PointedTwelve k q c r) ^ m * x).e1.coeff 1 = 0 := by
  rw [PointedTwelve.g_pow_mul_x_coords, CyclicSix.single_coeff, ite_eq_right hm]
private lemma coeff1_g_mul_x {k : Type u} [Field k] {q c : k} {r : ℕ}
    [PointedTwelveParams q c r] : ((g : PointedTwelve k q c r) * x).e1.coeff 1 = 1 := by
  rw [← pow_one (g : PointedTwelve k q c r), PointedTwelve.g_pow_mul_x_coords,
    CyclicSix.single_coeff]; simp
private lemma table1_col1_neg_one {k : Type u} [Field k] {c : k} {r : ℕ}
    [PointedTwelveParams (-1 : k) c r] : sweedlerPower k (PointedTwelve k (-1) c r) 2 leftInt +
    sweedlerPower k (PointedTwelve k (-1) c r) (-2) leftInt = 0 := by
  rw [PointedTwelve.sweedlerPower_two_leftInt, PointedTwelve.sweedlerPower_neg_two_leftInt_neg_one,
    add_neg_cancel]
private lemma table1_col2_r_one {k : Type u} [Field k] {c : k}
    [PointedTwelveParams (-1 : k) c 1] : sweedlerPower k (PointedTwelve k (-1) c 1) 3 leftInt -
    (3 : k) • sweedlerPower k (PointedTwelve k (-1) c 1) 2 leftInt -
    sweedlerPower k (PointedTwelve k (-1) c 1) (-3) leftInt = 0 := by
  rw [PointedTwelve.sweedlerPower_three_leftInt_r_one, PointedTwelve.sweedlerPower_two_leftInt,
    PointedTwelve.sweedlerPower_neg_three_leftInt_r_one, ← smul_sub, ← smul_sub,
    two_smul, ← add_mul, ← sub_mul, ← sub_mul,
    show (1 + g + g ^ 2 + g ^ 3 - g ^ 4 + g ^ 5 - ((g + g ^ 3 + g ^ 5) + (g + g ^ 3 + g ^ 5)) -
      (1 - g + g ^ 2 - g ^ 3 - g ^ 4 - g ^ 5) : PointedTwelve k (-1) c 1) = 0 by abel,
    zero_mul, smul_zero]
private lemma table1_col2_r_three_ne {k : Type u} [Field k] [CharZero k] {c : k}
    [PointedTwelveParams (-1 : k) c 3] : sweedlerPower k (PointedTwelve k (-1) c 3) 3 leftInt -
    (3 : k) • sweedlerPower k (PointedTwelve k (-1) c 3) 2 leftInt -
    sweedlerPower k (PointedTwelve k (-1) c 3) (-3) leftInt ≠ 0 := by
  rw [PointedTwelve.sweedlerPower_three_leftInt_r_three, PointedTwelve.sweedlerPower_two_leftInt,
    PointedTwelve.sweedlerPower_neg_three_leftInt_r_three]
  intro h; have hc := congrArg (fun u : PointedTwelve k (-1) c 3 ↦ u.e1.coeff 1) h
  simp only [add_mul, sub_mul, one_mul, smul_mul_assoc, PointedTwelve.sub_e1,
    PointedTwelve.smul_e1, PointedTwelve.add_e1, PointedTwelve.zero_e1, CyclicSix.sub_coeff,
    CyclicSix.smul_coeff, CyclicSix.add_coeff, CyclicSix.zero_coeff, smul_eq_mul] at hc
  rw [coeff1_g_mul_x, coeff1_g_pow_mul_x_of_ne (m := 3) (by decide),
    coeff1_g_pow_mul_x_of_ne (m := 5) (by decide),
    show (x : PointedTwelve k (-1) c 3).e1.coeff 1 = 0 by
      simpa using coeff1_g_pow_mul_x_of_ne (q := (-1 : k)) (c := c) (r := 3) (m := 0) (by decide)]
    at hc
  norm_num at hc
private lemma sp_A0 {k : Type u} [Field k] [CharZero k] (n : ℤ) : sweedlerPower k (PointedA0 k) n
    leftInt = sweedlerPower k (PointedTwelve k (-1) 0 1) n leftInt := rfl
private lemma sp_A1 {k : Type u} [Field k] [CharZero k] (n : ℤ) : sweedlerPower k (PointedA1 k) n
    leftInt = sweedlerPower k (PointedTwelve k (-1) 1 1) n leftInt := rfl
private lemma sp_B0 {k : Type u} [Field k] [CharZero k] (n : ℤ) : sweedlerPower k (PointedB0 k) n
    leftInt = sweedlerPower k (PointedTwelve k (-1) 0 3) n leftInt := rfl
private lemma sp_B1 {k : Type u} [Field k] {ω : k} [Fact (IsPrimitiveRoot ω 6)]
    (n : ℤ) : sweedlerPower k (PointedB1 k ω) n leftInt =
      sweedlerPower k (PointedTwelve k ω 0 3) n leftInt := rfl
variable {k : Type u} [Field k] [CharZero k]
/-- First Table 1 relation for $\mathcal{A}_0$: $P_2(\Lambda) + P_{-2}(\Lambda) = 0$. -/
theorem pointedA0_table1_col1 : sweedlerPower k (PointedA0 k) 2 leftInt +
    sweedlerPower k (PointedA0 k) (-2) leftInt = 0 := by
  rw [sp_A0 2, sp_A0 (-2)]; exact table1_col1_neg_one
/-- Second Table 1 relation for $\mathcal{A}_0$: $P_3(\Lambda)-3P_2(\Lambda)-P_{-3}(\Lambda)=0$. -/
theorem pointedA0_table1_col2 : sweedlerPower k (PointedA0 k) 3 leftInt -
    (3 : k) • sweedlerPower k (PointedA0 k) 2 leftInt -
    sweedlerPower k (PointedA0 k) (-3) leftInt = 0 := by
  rw [sp_A0 3, sp_A0 2, sp_A0 (-3)]; exact table1_col2_r_one
/-- First Table 1 relation for $\mathcal{A}_1$: $P_2(\Lambda) + P_{-2}(\Lambda) = 0$. -/
theorem pointedA1_table1_col1 : sweedlerPower k (PointedA1 k) 2 leftInt +
    sweedlerPower k (PointedA1 k) (-2) leftInt = 0 := by
  rw [sp_A1 2, sp_A1 (-2)]; exact table1_col1_neg_one
/-- Second Table 1 relation for $\mathcal{A}_1$: $P_3(\Lambda)-3P_2(\Lambda)-P_{-3}(\Lambda)=0$. -/
theorem pointedA1_table1_col2 : sweedlerPower k (PointedA1 k) 3 leftInt -
    (3 : k) • sweedlerPower k (PointedA1 k) 2 leftInt -
    sweedlerPower k (PointedA1 k) (-3) leftInt = 0 := by
  rw [sp_A1 3, sp_A1 2, sp_A1 (-3)]; exact table1_col2_r_one
/-- First Table 1 relation for $\mathcal{B}_0$: $P_2(\Lambda) + P_{-2}(\Lambda) = 0$. -/
theorem pointedB0_table1_col1 : sweedlerPower k (PointedB0 k) 2 leftInt +
    sweedlerPower k (PointedB0 k) (-2) leftInt = 0 := by
  rw [sp_B0 2, sp_B0 (-2)]; exact table1_col1_neg_one
/-- Second Table 1 non-vanishing for $\mathcal{B}_0$ ($P_3 - 3P_2 - P_{-3} \neq 0$). -/
theorem pointedB0_table1_col2 : sweedlerPower k (PointedB0 k) 3 leftInt -
    (3 : k) • sweedlerPower k (PointedB0 k) 2 leftInt -
    sweedlerPower k (PointedB0 k) (-3) leftInt ≠ 0 := by
  rw [sp_B0 3, sp_B0 2, sp_B0 (-3)]; exact table1_col2_r_three_ne
/-- First Table 1 non-vanishing for $\mathcal{B}_1$: $P_2(\Lambda) + P_{-2}(\Lambda) \neq 0$. -/
theorem pointedB1_table1_col1 (ω : k) [Fact (IsPrimitiveRoot ω 6)] :
    sweedlerPower k (PointedB1 k ω) 2 leftInt +
      sweedlerPower k (PointedB1 k ω) (-2) leftInt ≠ 0 := by
  rw [sp_B1 2, PointedTwelve.sweedlerPower_two_leftInt, pointedB1_sweedlerPower_neg_two_leftInt ω]
  intro h; have hc := congrArg (fun u : PointedTwelve k ω 0 3 ↦ u.e1.coeff 1) h
  simp only [add_mul, smul_mul_assoc, PointedTwelve.add_e1, PointedTwelve.neg_e1,
    PointedTwelve.smul_e1, PointedTwelve.zero_e1, CyclicSix.add_coeff, CyclicSix.neg_coeff,
    CyclicSix.smul_coeff, CyclicSix.zero_coeff, smul_eq_mul] at hc
  rw [coeff1_g_mul_x, coeff1_g_pow_mul_x_of_ne (m := 3) (by decide),
    coeff1_g_pow_mul_x_of_ne (m := 5) (by decide)] at hc
  have hsq : ω ^ 2 = 1 :=
    (sub_eq_zero.mp (mul_left_cancel₀ (two_ne_zero : (2 : k) ≠ 0) (by linear_combination hc))).symm
  exact (Fact.out : IsPrimitiveRoot ω 6).pow_ne_one_of_pos_of_lt (by decide) (by decide) hsq
end Table1Identities
end Table1Evaluations
/-! ### 4. Pairwise Gauge Inequivalence -/
section GaugeInequivalence
open PointedTwelve (leftInt)
private lemma not_ge_col1 {k A₁ A₂ : Type u} [Field k] [Ring A₁] [HopfAlgebra k A₁]
    [FiniteDimensional k A₁] [Ring A₂] [HopfAlgebra k A₂] [FiniteDimensional k A₂]
    {Λ₁ : A₁} (h₁ : Λ₁ ∈ TauCeti.leftIntegral k A₁) (h₁0 : Λ₁ ≠ 0)
    {Λ₂ : A₂} (h₂ : Λ₂ ∈ TauCeti.leftIntegral k A₂) (h₂0 : Λ₂ ≠ 0)
    (hne : sweedlerPower k A₁ 2 Λ₁ + sweedlerPower k A₁ (-2) Λ₁ ≠ 0)
    (heq : sweedlerPower k A₂ 2 Λ₂ + sweedlerPower k A₂ (-2) Λ₂ = 0) :
    ¬ IsGaugeEquivalent k A₁ A₂ := fun hGE ↦ hne (by
  simpa [Fin.sum_univ_two] using (sum_smul_sweedlerPower_eq_zero_iff_of_isGaugeEquivalent hGE
    h₁ h₁0 h₂ h₂0 (![1, 1] : Fin 2 → k) (![2, -2] : Fin 2 → ℤ)).mpr
      (by simpa [Fin.sum_univ_two] using heq))
private lemma not_ge_col2 {k A₁ A₂ : Type u} [Field k] [Ring A₁] [HopfAlgebra k A₁]
    [FiniteDimensional k A₁] [Ring A₂] [HopfAlgebra k A₂] [FiniteDimensional k A₂]
    {Λ₁ : A₁} (h₁ : Λ₁ ∈ TauCeti.leftIntegral k A₁) (h₁0 : Λ₁ ≠ 0)
    {Λ₂ : A₂} (h₂ : Λ₂ ∈ TauCeti.leftIntegral k A₂) (h₂0 : Λ₂ ≠ 0)
    (hne : sweedlerPower k A₁ 3 Λ₁ - (3 : k) • sweedlerPower k A₁ 2 Λ₁ -
      sweedlerPower k A₁ (-3) Λ₁ ≠ 0) (heq : sweedlerPower k A₂ 3 Λ₂ -
      (3 : k) • sweedlerPower k A₂ 2 Λ₂ - sweedlerPower k A₂ (-3) Λ₂ = 0) :
    ¬ IsGaugeEquivalent k A₁ A₂ := fun hGE ↦ hne (by
  simpa [Fin.sum_univ_three, sub_eq_add_neg, add_assoc, neg_smul] using
    (sum_smul_sweedlerPower_eq_zero_iff_of_isGaugeEquivalent hGE h₁ h₁0 h₂ h₂0
      (![1, -3, -1] : Fin 3 → k) (![3, 2, -3] : Fin 3 → ℤ)).mpr
      (by simpa [Fin.sum_univ_three, sub_eq_add_neg, add_assoc, neg_smul] using heq))
section PairwiseOverCharZero
variable {k : Type u} [Field k] [CharZero k]
/-- $\mathcal{B}_1$ and $\mathcal{A}_0$ are not gauge equivalent over $k$. -/
theorem not_isGaugeEquivalent_pointedB1_pointedA0 (ω : k) [Fact (IsPrimitiveRoot ω 6)] :
    ¬ IsGaugeEquivalent k (PointedB1 k ω) (PointedA0 k) :=
  not_ge_col1 PointedTwelve.leftInt_mem_leftIntegral PointedTwelve.leftInt_ne_zero
    PointedTwelve.leftInt_mem_leftIntegral PointedTwelve.leftInt_ne_zero
    (pointedB1_table1_col1 ω) pointedA0_table1_col1
/-- $\mathcal{A}_0$ and $\mathcal{B}_1$ are not gauge equivalent over $k$. -/
theorem not_isGaugeEquivalent_pointedA0_pointedB1 (ω : k) [Fact (IsPrimitiveRoot ω 6)] : ¬
    IsGaugeEquivalent k (PointedA0 k) (PointedB1 k ω) :=
  fun h ↦ not_isGaugeEquivalent_pointedB1_pointedA0 ω h.symm
/-- $\mathcal{B}_1$ and $\mathcal{A}_1$ are not gauge equivalent over $k$. -/
theorem not_isGaugeEquivalent_pointedB1_pointedA1 (ω : k) [Fact (IsPrimitiveRoot ω 6)] : ¬
    IsGaugeEquivalent k (PointedB1 k ω) (PointedA1 k) :=
  not_ge_col1 PointedTwelve.leftInt_mem_leftIntegral PointedTwelve.leftInt_ne_zero
    PointedTwelve.leftInt_mem_leftIntegral PointedTwelve.leftInt_ne_zero
    (pointedB1_table1_col1 ω) pointedA1_table1_col1
/-- $\mathcal{A}_1$ and $\mathcal{B}_1$ are not gauge equivalent over $k$. -/
theorem not_isGaugeEquivalent_pointedA1_pointedB1 (ω : k) [Fact (IsPrimitiveRoot ω 6)] : ¬
    IsGaugeEquivalent k (PointedA1 k) (PointedB1 k ω) :=
  fun h ↦ not_isGaugeEquivalent_pointedB1_pointedA1 ω h.symm
/-- $\mathcal{B}_1$ and $\mathcal{B}_0$ are not gauge equivalent over $k$. -/
theorem not_isGaugeEquivalent_pointedB1_pointedB0 (ω : k) [Fact (IsPrimitiveRoot ω 6)] : ¬
    IsGaugeEquivalent k (PointedB1 k ω) (PointedB0 k) :=
  not_ge_col1 PointedTwelve.leftInt_mem_leftIntegral PointedTwelve.leftInt_ne_zero
    PointedTwelve.leftInt_mem_leftIntegral PointedTwelve.leftInt_ne_zero
    (pointedB1_table1_col1 ω) pointedB0_table1_col1
/-- $\mathcal{B}_0$ and $\mathcal{B}_1$ are not gauge equivalent over $k$. -/
theorem not_isGaugeEquivalent_pointedB0_pointedB1 (ω : k) [Fact (IsPrimitiveRoot ω 6)] : ¬
    IsGaugeEquivalent k (PointedB0 k) (PointedB1 k ω) :=
  fun h ↦ not_isGaugeEquivalent_pointedB1_pointedB0 ω h.symm
/-- $\mathcal{B}_0$ and $\mathcal{A}_0$ are not gauge equivalent over $k$. -/
theorem not_isGaugeEquivalent_pointedB0_pointedA0 : ¬ IsGaugeEquivalent k (PointedB0 k)
    (PointedA0 k) :=
  not_ge_col2 PointedTwelve.leftInt_mem_leftIntegral PointedTwelve.leftInt_ne_zero
    PointedTwelve.leftInt_mem_leftIntegral PointedTwelve.leftInt_ne_zero
    pointedB0_table1_col2 pointedA0_table1_col2
/-- $\mathcal{A}_0$ and $\mathcal{B}_0$ are not gauge equivalent over $k$. -/
theorem not_isGaugeEquivalent_pointedA0_pointedB0 : ¬ IsGaugeEquivalent k (PointedA0 k)
    (PointedB0 k) := fun h ↦ not_isGaugeEquivalent_pointedB0_pointedA0 h.symm
/-- $\mathcal{B}_0$ and $\mathcal{A}_1$ are not gauge equivalent over $k$. -/
theorem not_isGaugeEquivalent_pointedB0_pointedA1 : ¬ IsGaugeEquivalent k (PointedB0 k)
    (PointedA1 k) :=
  not_ge_col2 PointedTwelve.leftInt_mem_leftIntegral PointedTwelve.leftInt_ne_zero
    PointedTwelve.leftInt_mem_leftIntegral PointedTwelve.leftInt_ne_zero
    pointedB0_table1_col2 pointedA1_table1_col2
/-- $\mathcal{A}_1$ and $\mathcal{B}_0$ are not gauge equivalent over $k$. -/
theorem not_isGaugeEquivalent_pointedA1_pointedB0 : ¬ IsGaugeEquivalent k (PointedA1 k)
    (PointedB0 k) := fun h ↦ not_isGaugeEquivalent_pointedB0_pointedA1 h.symm
/-- $\mathcal{A}_0$ and $\mathcal{A}_1$ are not gauge equivalent over $k$. -/
theorem not_isGaugeEquivalent_pointedA0_pointedA1 : ¬ IsGaugeEquivalent k (PointedA0 k)
    (PointedA1 k) := fun h ↦ by
  obtain ⟨e⟩ := nonempty_algEquiv_of_isGaugeEquivalent h
  exact (isEmpty_pointedA1_algEquiv_pointedA0 (k := k)).false e
/-- $\mathcal{A}_1$ and $\mathcal{A}_0$ are not gauge equivalent over $k$. -/
theorem not_isGaugeEquivalent_pointedA1_pointedA0 : ¬ IsGaugeEquivalent k (PointedA1 k)
    (PointedA0 k) := fun h ↦ not_isGaugeEquivalent_pointedA0_pointedA1 h.symm
/-- All six unordered pairs among $\mathcal{A}_0, \mathcal{A}_1, \mathcal{B}_0, \mathcal{B}_1$
are mutually non-gauge-equivalent over $k$ containing a primitive $6$-th root of unity $\omega$. -/
theorem pointedTwelve_pairwise_not_isGaugeEquivalent (ω : k) [Fact (IsPrimitiveRoot ω 6)] :
    ¬ IsGaugeEquivalent k (PointedA0 k) (PointedA1 k) ∧
    ¬ IsGaugeEquivalent k (PointedA0 k) (PointedB0 k) ∧
    ¬ IsGaugeEquivalent k (PointedA0 k) (PointedB1 k ω) ∧
    ¬ IsGaugeEquivalent k (PointedA1 k) (PointedB0 k) ∧
    ¬ IsGaugeEquivalent k (PointedA1 k) (PointedB1 k ω) ∧
    ¬ IsGaugeEquivalent k (PointedB0 k) (PointedB1 k ω) :=
  ⟨not_isGaugeEquivalent_pointedA0_pointedA1, not_isGaugeEquivalent_pointedA0_pointedB0,
    not_isGaugeEquivalent_pointedA0_pointedB1 ω, not_isGaugeEquivalent_pointedA1_pointedB0,
    not_isGaugeEquivalent_pointedA1_pointedB1 ω, not_isGaugeEquivalent_pointedB0_pointedB1 ω⟩
/-- Over any algebraically closed char-$0$ field $k$, there exists $\omega \in k$ with
$\mathcal{A}_0, \mathcal{A}_1, \mathcal{B}_0, \mathcal{B}_1$ mutually non-gauge-equivalent. -/
theorem exists_primSixthRoot_and_pointedTwelve_pairwise_not_isGaugeEquivalent [IsAlgClosed k] :
    ∃ ω : k, IsPrimitiveRoot ω 6 ∧ ∀ [Fact (IsPrimitiveRoot ω 6)],
      ¬ IsGaugeEquivalent k (PointedA0 k) (PointedA1 k) ∧
      ¬ IsGaugeEquivalent k (PointedA0 k) (PointedB0 k) ∧
      ¬ IsGaugeEquivalent k (PointedA0 k) (PointedB1 k ω) ∧
      ¬ IsGaugeEquivalent k (PointedA1 k) (PointedB0 k) ∧
      ¬ IsGaugeEquivalent k (PointedA1 k) (PointedB1 k ω) ∧
      ¬ IsGaugeEquivalent k (PointedB0 k) (PointedB1 k ω) := by
  obtain ⟨ω, hω, hω6, -⟩ := exists_prim_sixth (k := k)
  refine ⟨ω, IsPrimitiveRoot.mk_of_lt ω (by decide) hω6 fun l hl0 hl6 hl1 ↦ ?_,
    fun {_} ↦ pointedTwelve_pairwise_not_isGaugeEquivalent ω⟩
  have h2 : (2 : k) ≠ 0 := two_ne_zero
  interval_cases l
  · rw [pow_one] at hl1; subst hl1; norm_num at hω
  · rw [show ω = 2 by linear_combination hl1 - hω] at hl1; norm_num at hl1
  · exact h2 (by linear_combination -hl1 + (ω + 1) * hω)
  · have hω3 : ω ^ 3 = -1 := by linear_combination (ω + 1) * hω
    rw [show ω = -1 by linear_combination -(hl1 - ω * hω3)] at hω; norm_num at hω
  · rw [show ω = 1 by linear_combination hω6 - ω * hl1] at hω; norm_num at hω
end PairwiseOverCharZero
/-- Concrete witness over $\overline{\mathbb{Q}}$ (`AlgebraicClosure ℚ`) for indicators,
coordinate coincidence, and pairwise gauge inequivalence. -/
theorem algebraicClosure_rat_pointedTwelve_witness :
    ∃ ω : AlgebraicClosure ℚ, IsPrimitiveRoot ω 6 ∧ ∀ [Fact (IsPrimitiveRoot ω 6)],
      nthIndicator (AlgebraicClosure ℚ) (PointedA0 (AlgebraicClosure ℚ)) (-1) = -1 ∧
      nthIndicator (AlgebraicClosure ℚ) (PointedA0 (AlgebraicClosure ℚ)) 2 = 2 ∧
      nthIndicator (AlgebraicClosure ℚ) (PointedB1 (AlgebraicClosure ℚ) ω) (-1) = -1 ∧
      nthIndicator (AlgebraicClosure ℚ) (PointedB1 (AlgebraicClosure ℚ) ω) 2 = 2 ∧
      (∀ n : ℤ, PointedTwelve.basis.repr (sweedlerPower (AlgebraicClosure ℚ)
        (PointedA0 (AlgebraicClosure ℚ)) n (leftInt : PointedA0 (AlgebraicClosure ℚ))) =
        PointedTwelve.basis.repr (sweedlerPower (AlgebraicClosure ℚ)
          (PointedA1 (AlgebraicClosure ℚ)) n (leftInt : PointedA1 (AlgebraicClosure ℚ)))) ∧
      ¬ IsGaugeEquivalent (AlgebraicClosure ℚ) (PointedA0 (AlgebraicClosure ℚ))
        (PointedA1 (AlgebraicClosure ℚ)) ∧
      ¬ IsGaugeEquivalent (AlgebraicClosure ℚ) (PointedA0 (AlgebraicClosure ℚ))
        (PointedB0 (AlgebraicClosure ℚ)) ∧
      ¬ IsGaugeEquivalent (AlgebraicClosure ℚ) (PointedA0 (AlgebraicClosure ℚ))
        (PointedB1 (AlgebraicClosure ℚ) ω) ∧
      ¬ IsGaugeEquivalent (AlgebraicClosure ℚ) (PointedA1 (AlgebraicClosure ℚ))
        (PointedB0 (AlgebraicClosure ℚ)) ∧
      ¬ IsGaugeEquivalent (AlgebraicClosure ℚ) (PointedA1 (AlgebraicClosure ℚ))
        (PointedB1 (AlgebraicClosure ℚ) ω) ∧
      ¬ IsGaugeEquivalent (AlgebraicClosure ℚ) (PointedB0 (AlgebraicClosure ℚ))
        (PointedB1 (AlgebraicClosure ℚ) ω) := by
  obtain ⟨ω, hω, hpair⟩ :=
    exists_primSixthRoot_and_pointedTwelve_pairwise_not_isGaugeEquivalent (k := AlgebraicClosure ℚ)
  exact ⟨ω, hω, fun {_} ↦ ⟨PointedTwelve.nthIndicator_neg_one, PointedTwelve.nthIndicator_two,
    PointedTwelve.nthIndicator_neg_one, PointedTwelve.nthIndicator_two,
    pointedA0_sweedlerPower_repr_eq_pointedA1, hpair⟩⟩
end GaugeInequivalence
end Papers.arxiv_2201_10710
