module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Umberto Martínez-Peñas, "Doubly and triply
   extended MSRD codes", arXiv:2212.05528 (v1), https://arxiv.org/abs/2212.05528. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2212_05528.Defs

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Extended Moore Matrices, Theorem 2, Lemma 1, and Finite-Field Norm Lemmas

Core Section 4 theory of Umberto Martínez-Peñas, *Doubly and triply extended MSRD codes*
(`arXiv:2212.05528v1`), proved under standard Lean axioms:

1. **Finite-field norm and Hilbert's Theorem 90**: `fieldNorm_eq_zero_iff`,
   `fieldNorm_pow_card_sub_one`, `fieldNorm_mem_range_algebraMap`,
   `pow_card_eq_self_iff_mem_range_algebraMap`,
   `pow_card_sq_eq_self_iff_mem_range_algebraMap_of_odd`,
   `exists_pow_sub_one_eq_of_fieldNorm_eq`, `exists_pow_eq_mul_of_fieldNorm_eq`,
   `exists_pow_sq_sub_one_eq_of_fieldNorm_eq_of_odd`,
   `exists_pow_sq_eq_mul_of_fieldNorm_eq_of_odd`, `fieldNorm_surjective_of_card_sub_one`.
2. **Twisted Ore evaluation and root bound**: `evalTwistedQPoly`, `polyOfVec`,
   `vecMul_extendedMooreMatrix_apply`, `blockSumRankWeight_vecMul_extendedMooreMatrix`,
   and `sum_finrank_ker_evalTwistedQPoly_le`.
3. **Theorem 2 (`\label{th extended moore matrix is msrd sufficient}`, `main.tex:256-269`)**:
   `mooreMSRDConditions_mono`, `linearIndependent_row_extendedMooreMatrix_of_mooreMSRDConditions`,
   `finrank_extendedMooreCode_of_mooreMSRDConditions`,
   `isBlockMSRD_extendedMooreCode_of_mooreMSRDConditions`,
   `mooreMSRDConditions_of_isBlockMSRD_extendedMooreCode`, `isBlockMSRD_extendedMooreCode_iff`.
4. **Inclusion lattice (`main.tex:282-289`) and Lemma 1 (`main.tex:292-305`)**:
   `extendedMooreCode_mono`, `shiftedMooreCode_le_extendedMooreCode`,
   `shiftedMooreCode_le_extendedMooreCode_pred`, `shiftedMooreCode_mono`,
   `extendedMooreCode_sup_shiftedMooreCode`, `extendedMooreCode_inf_shiftedMooreCode`,
   `semilinearShiftEquiv`, `blockSumRankWeight_semilinearShiftEquiv`,
   `shiftedMooreMatrix_row_eq_semilinearShiftEquiv`, `finrank_shiftedMooreCode_eq`,
   `minWeight_shiftedMooreCode_eq`, and `isBlockMSRD_extendedMooreCode_iff_shiftedMooreCode`.
-/

public section

noncomputable section

open scoped Matrix BigOperators

namespace Papers.arxiv_2212_05528

/-! ### Part 1: Finite-Field Norm and Hilbert's Theorem 90 Lemmas -/

section FiniteFieldNorm

variable (K L : Type*) [Field K] [Field L] [Algebra K L] [Fintype K] [Finite L]

/-- For positive `s`, `qGeomSum q s` is strictly positive. -/
private lemma qGeomSum_pos_of_pos {q s : ℕ} (hs : 0 < s) : 0 < qGeomSum q s := by
  rw [← Nat.sub_add_cancel hs, qGeomSum_succ]
  omega

/-- For odd `m`, `q + 1` is coprime to `qGeomSum q m`. -/
private lemma coprime_add_one_qGeomSum_of_odd {q m : ℕ} (hm : Odd m) :
    Nat.Coprime (q + 1) (qGeomSum q m) := by
  rcases hm with ⟨k, rfl⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : qGeomSum q (2 * (k + 1) + 1) =
        qGeomSum q (2 * k + 1) + q ^ (2 * k + 1) * (q + 1) := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 1 + 1) + 1 by omega, qGeomSum_add_one, qGeomSum_add_one]
      ring
    rw [hstep, Nat.coprime_comm, Nat.coprime_add_mul_right_left, Nat.coprime_comm]
    exact ih

/-- The relative norm $N_{L/K}(a)$ vanishes if and only if $a = 0$. -/
@[simp]
theorem fieldNorm_eq_zero_iff (a : L) : fieldNorm K L a = 0 ↔ a = 0 := by
  have hpos : qGeomSum (Fintype.card K) (Module.finrank K L) ≠ 0 :=
    (qGeomSum_pos_of_pos (Module.finrank_pos (R := K) (M := L))).ne'
  rw [fieldNorm_eq_pow_qGeomSum, pow_eq_zero_iff hpos]

/-- Every $(q - 1)$-th power of a nonzero element in $L$ has relative norm $1$. -/
theorem fieldNorm_pow_card_sub_one {x : L} (hx : x ≠ 0) :
    fieldNorm K L (x ^ (Fintype.card K - 1)) = 1 := by
  let _ : Fintype L := Fintype.ofFinite L
  rw [fieldNorm_eq_pow_qGeomSum, ← pow_mul, mul_qGeomSum_eq_pow_sub_one Fintype.card_pos,
    ← Module.card_eq_pow_finrank (K := K) (V := L)]
  exact FiniteField.pow_card_sub_one_eq_one x hx

omit [Finite L] in
/-- An element $x \in L$ satisfies $x^q = x$ if and only if $x$ lies in the base field $K$. -/
theorem pow_card_eq_self_iff_mem_range_algebraMap (x : L) :
    x ^ Fintype.card K = x ↔ x ∈ Set.range (algebraMap K L) := by
  classical
  constructor
  · intro hx
    let q := Fintype.card K
    let S : Finset L := Finset.univ.image (algebraMap K L)
    have hS_card : S.card = q := by
      rw [Finset.card_image_of_injective _ (algebraMap K L).injective, Finset.card_univ]
    let f : Polynomial L := Polynomial.X ^ q - Polynomial.X
    have hf_ne : f ≠ 0 := by
      intro h0
      have h1 : f.coeff 1 = 0 := by simp [h0]
      have hq_ne1 : q ≠ 1 := (Fintype.one_lt_card (α := K)).ne'
      simp only [f, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X_one] at h1
      split_ifs at h1 with h
      · exact hq_ne1 h.symm
      · simp at h1
    have hq_pos : 1 ≤ q := Fintype.card_pos
    have hdeg : f.natDegree ≤ q := (Polynomial.natDegree_sub_le _ _).trans (by simp [hq_pos])
    by_contra hnot
    have hx_not : x ∉ S := by simpa [S] using hnot
    have hcard_le : (insert x S).card ≤ f.natDegree := by
      refine Polynomial.card_le_degree_of_subset_roots (p := f) (Z := insert x S) fun w hw ↦ ?_
      rw [Polynomial.mem_roots hf_ne]
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · simp only [f, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
          Polynomial.eval_X]
        exact sub_eq_zero.mpr hx
      · rcases Finset.mem_image.mp hw' with ⟨c, _, rfl⟩
        simp only [f, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
          Polynomial.eval_X, ← map_pow]
        rw [FiniteField.pow_card, sub_self]
    rw [Finset.card_insert_of_notMem hx_not, hS_card] at hcard_le; omega
  · rintro ⟨c, rfl⟩; rw [← map_pow, FiniteField.pow_card]

/-- When $[L:K]$ is odd, $x^{q^2} = x$ holds if and only if $x \in \mathrm{range}(K \to L)$. -/
theorem pow_card_sq_eq_self_iff_mem_range_algebraMap_of_odd (hm : Odd (Module.finrank K L))
    (x : L) :
    x ^ (Fintype.card K ^ 2) = x ↔ x ∈ Set.range (algebraMap K L) := by
  let _ : Fintype L := Fintype.ofFinite L
  constructor
  · intro hx
    let q := Fintype.card K
    have hiter : ∀ t : ℕ, x ^ (q ^ (2 * t)) = x := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        have hpow : q ^ (2 * (t + 1)) = q ^ (2 * t) * q ^ 2 := by rw [← pow_add]; ring_nf
        rw [hpow, pow_mul, ih]
        exact hx
    rcases hm with ⟨k, hk⟩
    have h2 : x ^ (q ^ (2 * (k + 1))) = x := hiter (k + 1)
    have hpow : q ^ (2 * (k + 1)) = Fintype.card L * q := by
      dsimp only [q]
      rw [Module.card_eq_pow_finrank (K := K) (V := L), hk, ← pow_succ]; ring_nf
    rw [hpow, pow_mul, FiniteField.pow_card] at h2
    exact (pow_card_eq_self_iff_mem_range_algebraMap K L x).mp h2
  · intro hx
    have hq := (pow_card_eq_self_iff_mem_range_algebraMap K L x).mpr hx
    rw [sq, pow_mul, hq, hq]

/-- The relative norm $N_{L/K}(a)$ lies in the base field $K$. -/
theorem fieldNorm_mem_range_algebraMap (a : L) :
    fieldNorm K L a ∈ Set.range (algebraMap K L) := by
  let _ : Fintype L := Fintype.ofFinite L
  rw [← pow_card_eq_self_iff_mem_range_algebraMap]
  by_cases ha : a = 0
  · subst ha; rw [(fieldNorm_eq_zero_iff K L 0).mpr rfl]; exact zero_pow Fintype.card_ne_zero
  · have hq : 1 ≤ Fintype.card K := Fintype.card_pos
    have hexp : qGeomSum (Fintype.card K) (Module.finrank K L) * Fintype.card K =
        qGeomSum (Fintype.card K) (Module.finrank K L) + (Fintype.card L - 1) := by
      rw [Module.card_eq_pow_finrank (K := K) (V := L), ← mul_qGeomSum_eq_pow_sub_one hq]
      zify [hq]; ring
    rw [fieldNorm_eq_pow_qGeomSum, ← pow_mul, hexp, pow_add,
      FiniteField.pow_card_sub_one_eq_one a ha, mul_one]

/-- Hilbert's Theorem 90 in norm-equality form: if nonzero $a, b \in L$ have equal relative norm
over $K$, then there exists $\beta \in L^*$ with $a \beta^{q - 1} = b$. -/
theorem exists_pow_sub_one_eq_of_fieldNorm_eq {a b : L} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : fieldNorm K L a = fieldNorm K L b) :
    ∃ β : L, β ≠ 0 ∧ a * β ^ (Fintype.card K - 1) = b := by
  classical
  let _ : Fintype L := Fintype.ofFinite L
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Lˣ)
  have hord : orderOf g = Fintype.card L - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]
  let u : Lˣ := Units.mk0 (b * a⁻¹) (mul_ne_zero hb (inv_ne_zero ha))
  obtain ⟨t, ht⟩ := (isOfFinOrder_of_finite g).mem_powers_iff_mem_zpowers.mpr (hg u)
  dsimp only at ht
  have hnorm_u : fieldNorm K L (u : L) = 1 := by
    refine mul_right_cancel₀ ((fieldNorm_eq_zero_iff K L a).not.mpr ha) ?_
    rw [← fieldNorm_mul, one_mul]
    change fieldNorm K L (b * a⁻¹ * a) = fieldNorm K L a
    rw [inv_mul_cancel_right₀ ha, h]
  let q := Fintype.card K
  let m := Module.finrank K L
  have hpow_one : g ^ (t * qGeomSum q m) = 1 := by
    apply Units.ext; push_cast
    rw [pow_mul, ← Units.val_pow_eq_pow_val, ht]
    simpa [fieldNorm_eq_pow_qGeomSum] using hnorm_u
  have hdiv : orderOf g ∣ t * qGeomSum q m := orderOf_dvd_iff_pow_eq_one.mpr hpow_one
  rw [hord, Module.card_eq_pow_finrank (K := K) (V := L),
    ← mul_qGeomSum_eq_pow_sub_one Fintype.card_pos] at hdiv
  obtain ⟨s, hs⟩ := Nat.dvd_of_mul_dvd_mul_right
    (qGeomSum_pos_of_pos (Module.finrank_pos (R := K) (M := L))) hdiv
  refine ⟨((g ^ s : Lˣ) : L), Units.ne_zero _, ?_⟩
  have hβpow : (((g ^ s : Lˣ) : L)) ^ (q - 1) = b * a⁻¹ := by
    rw [← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm s (q - 1), ← hs, ht]; rfl
  rw [hβpow, mul_comm a, inv_mul_cancel_right₀ ha]

/-- Multiplicative form of Hilbert's Theorem 90: if nonzero $a, b \in L$ have equal relative norm,
then there exists $\beta \in L^*$ with $a \beta^q = b \beta$. -/
theorem exists_pow_eq_mul_of_fieldNorm_eq {a b : L} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : fieldNorm K L a = fieldNorm K L b) :
    ∃ β : L, β ≠ 0 ∧ a * β ^ Fintype.card K = b * β := by
  obtain ⟨β, hβ0, hβ⟩ := exists_pow_sub_one_eq_of_fieldNorm_eq K L ha hb h
  refine ⟨β, hβ0, ?_⟩
  rw [show Fintype.card K = (Fintype.card K - 1) + 1 from
    (Nat.sub_add_cancel Fintype.card_pos).symm, pow_succ, ← mul_assoc, hβ]

/-- Odd-degree quadratic Hilbert's Theorem 90: when $[L:K]$ is odd and nonzero $a, b \in L$ have
equal relative norm, there exists $\beta \in L^*$ with $a \beta^{q^2 - 1} = b$. -/
theorem exists_pow_sq_sub_one_eq_of_fieldNorm_eq_of_odd (hm : Odd (Module.finrank K L))
    {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) (h : fieldNorm K L a = fieldNorm K L b) :
    ∃ β : L, β ≠ 0 ∧ a * β ^ (Fintype.card K ^ 2 - 1) = b := by
  obtain ⟨γ, hγ0, hγ⟩ := exists_pow_sub_one_eq_of_fieldNorm_eq K L ha hb h
  let q := Fintype.card K
  let N := qGeomSum q (Module.finrank K L)
  let uγ : Lˣ := Units.mk0 γ hγ0
  let w : Lˣ := uγ ^ (q - 1)
  have hwN : w ^ N = 1 := by
    apply Units.ext; push_cast [w, uγ]
    rw [← fieldNorm_eq_pow_qGeomSum]
    exact fieldNorm_pow_card_sub_one K L hγ0
  have hbez : (1 : ℤ) = (q + 1 : ℤ) * Nat.gcdA (q + 1) N + (N : ℤ) * Nat.gcdB (q + 1) N := by
    have hg := Nat.gcd_eq_gcd_ab (q + 1) N
    rw [(coprime_add_one_qGeomSum_of_odd (q := q) hm).gcd_eq_one] at hg
    simpa [Nat.cast_add, Nat.cast_one] using hg
  let e : ℤ := Nat.gcdA (q + 1) N
  let f : ℤ := Nat.gcdB (q + 1) N
  have hq1 : 1 ≤ q := Fintype.card_pos
  have hq2 : q ^ 2 - 1 = (q - 1) * (q + 1) := by
    zify [hq1, Nat.one_le_pow 2 q hq1]; ring
  refine ⟨((uγ ^ e : Lˣ) : L), Units.ne_zero _, ?_⟩
  have hβpow : ((uγ ^ e : Lˣ) : L) ^ (q ^ 2 - 1) = (w : L) := by
    rw [← Units.val_pow_eq_pow_val]
    congr 1
    calc
      (uγ ^ e) ^ (q ^ 2 - 1) = (uγ ^ e) ^ ((q ^ 2 - 1 : ℕ) : ℤ) := (zpow_natCast _ _).symm
      _ = uγ ^ (e * ((q ^ 2 - 1 : ℕ) : ℤ)) := (zpow_mul uγ e _).symm
      _ = uγ ^ (((q - 1 : ℕ) : ℤ) * ((q + 1 : ℤ) * e)) := by
          congr 1; rw [hq2]; push_cast; ring
      _ = w ^ ((q + 1 : ℤ) * e) := by rw [zpow_mul, zpow_natCast]
      _ = w ^ ((1 : ℤ) - (N : ℤ) * f) := by congr 1; linarith [hbez]
      _ = w * ((w ^ N) ^ f)⁻¹ := by rw [zpow_sub, zpow_one, zpow_mul, zpow_natCast]
      _ = w := by rw [hwN, one_zpow, inv_one, mul_one]
  rw [hβpow]; simpa [w, uγ] using hγ

/-- Multiplicative odd-degree quadratic Hilbert's Theorem 90: when $[L:K]$ is odd and nonzero
$a, b \in L$ have equal relative norm, there exists $\beta \in L^*$ with
$a \beta^{q^2} = b \beta$. -/
theorem exists_pow_sq_eq_mul_of_fieldNorm_eq_of_odd (hm : Odd (Module.finrank K L))
    {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) (h : fieldNorm K L a = fieldNorm K L b) :
    ∃ β : L, β ≠ 0 ∧ a * β ^ (Fintype.card K ^ 2) = b * β := by
  obtain ⟨β, hβ0, hβ⟩ := exists_pow_sq_sub_one_eq_of_fieldNorm_eq_of_odd K L hm ha hb h
  refine ⟨β, hβ0, ?_⟩
  rw [show Fintype.card K ^ 2 = (Fintype.card K ^ 2 - 1) + 1 from
    (Nat.sub_add_cancel (Nat.one_le_pow 2 (Fintype.card K) Fintype.card_pos)).symm,
    pow_succ, ← mul_assoc, hβ]

/-- Pigeonhole surjectivity of norms: if $a_1, \ldots, a_{q-1} \in L^*$ have pairwise distinct
relative norms, then their norms cover every nonzero relative norm. -/
theorem fieldNorm_surjective_of_card_sub_one {a : Fin (Fintype.card K - 1) → L}
    (ha_ne : ∀ i, a i ≠ 0) (ha_norm : Function.Injective fun i ↦ fieldNorm K L (a i))
    (b : L) (hb : b ≠ 0) :
    ∃ i, fieldNorm K L (a i) = fieldNorm K L b := by
  classical
  let Kimg : Finset L := Finset.univ.image (algebraMap K L)
  let T : Finset L := Kimg.erase 0
  let S : Finset L := Finset.univ.image (fun i ↦ fieldNorm K L (a i))
  have hmemT : ∀ x : L, x ≠ 0 → fieldNorm K L x ∈ T := fun x hx ↦ by
    refine Finset.mem_erase.mpr ⟨(fieldNorm_eq_zero_iff K L x).not.mpr hx, ?_⟩
    rcases fieldNorm_mem_range_algebraMap K L x with ⟨c, hc⟩
    exact Finset.mem_image.mpr ⟨c, Finset.mem_univ c, hc⟩
  have hT_card : T.card = Fintype.card K - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, map_zero _⟩),
      Finset.card_image_of_injective _ (algebraMap K L).injective, Finset.card_univ]
  have hS_card : S.card = Fintype.card K - 1 := by
    rw [Finset.card_image_of_injective _ ha_norm, Finset.card_univ, Fintype.card_fin]
  have hST : S ⊆ T := fun y hy ↦ by
    rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
    exact hmemT (a i) (ha_ne i)
  have hSeqT : S = T := Finset.eq_of_subset_of_card_le hST (by rw [hT_card, hS_card])
  rcases Finset.mem_image.mp (hSeqT ▸ hmemT b hb) with ⟨i, _, hi⟩
  exact ⟨i, hi⟩

end FiniteFieldNorm

/-! ### Part 2: Twisted Ore Evaluation and Twisted Root Bound -/

section TwistedOreEvaluation

variable (K L : Type*) [Field K] [Field L] [Algebra K L] [Fintype K]

/-- The $a$-twisted Ore evaluation ring homomorphism
$\mathrm{QPoly}\ K\ L \to+* \mathrm{End}_K(L)$ sending $C(c)$ to left multiplication by $c$
and $X$ to $x \mapsto a \cdot x^q$. -/
def evalTwistedQPoly (a : L) : RankMetric.QPoly K L →+* (L →ₗ[K] L) :=
  TauCeti.OreExtension.lift
    (Algebra.lsmul K K L).toRingHom
    ((Algebra.lsmul K K L a).comp (FiniteField.frobeniusAlgHom K L).toLinearMap)
    fun c ↦ LinearMap.ext fun x ↦ by
      simp only [LinearMap.add_apply, mul_apply_eq_comp, LinearMap.comp_apply]
      change a * (FiniteField.frobeniusAlgHom K L) (c * x) =
        (FiniteField.frobeniusAlgHom K L) c * (a * (FiniteField.frobeniusAlgHom K L) x) + 0 * x
      rw [map_mul, zero_mul, add_zero]; ring

/-- Evaluation of a constant $C(c)$ under `evalTwistedQPoly`. -/
@[simp]
theorem evalTwistedQPoly_C (a c x : L) :
    evalTwistedQPoly K L a (TauCeti.OreExtension.C c) x = c * x := by
  simp [evalTwistedQPoly, TauCeti.OreExtension.lift_C]

/-- Evaluation of $X$ under `evalTwistedQPoly`. -/
@[simp]
theorem evalTwistedQPoly_X (a x : L) :
    evalTwistedQPoly K L a TauCeti.OreExtension.X x = a * x ^ Fintype.card K := by
  simp [evalTwistedQPoly, TauCeti.OreExtension.lift_X, FiniteField.coe_frobeniusAlgHom]

/-- Evaluation of a monomial $c X^s$ under `evalTwistedQPoly`. -/
@[simp]
theorem evalTwistedQPoly_monomial (a : L) (s : ℕ) (c x : L) :
    evalTwistedQPoly K L a (TauCeti.OreExtension.monomial s c) x =
      c * a ^ qGeomSum (Fintype.card K) s * x ^ (Fintype.card K ^ s) := by
  simp only [evalTwistedQPoly, TauCeti.OreExtension.lift_apply,
    TauCeti.OreExtension.eval₂_monomial]
  let T : L →ₗ[K] L :=
    (Algebra.lsmul K K L a).comp (FiniteField.frobeniusAlgHom K L).toLinearMap
  change ((Algebra.lsmul K K L c) * T ^ s) x = _
  rw [mul_apply_eq_comp]
  change c * (T ^ s) x = _
  have hTpow : ∀ n : ℕ, (T ^ n) x = a ^ qGeomSum (Fintype.card K) n * x ^ (Fintype.card K ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih]
      change a * (a ^ qGeomSum (Fintype.card K) n * x ^ (Fintype.card K ^ n)) ^ Fintype.card K = _
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_succ, qGeomSum_succ, mul_comm (qGeomSum _ n),
        pow_add, pow_one]; ring
  rw [hTpow s]; ring

/-- Evaluation of an $L$-scalar multiple $c \cdot P$ under `evalTwistedQPoly`. -/
@[simp]
theorem evalTwistedQPoly_smul (a c : L) (P : RankMetric.QPoly K L) (x : L) :
    evalTwistedQPoly K L a (c • P) x = c * evalTwistedQPoly K L a P x := by
  have h : c • P = TauCeti.OreExtension.C c * P := by
    ext i; simp [TauCeti.OreExtension.coeff_C_mul]
  rw [h, map_mul, mul_apply_eq_comp, evalTwistedQPoly_C]

/-- The skew linearized polynomial $\sum_{s < k} f_s X^s$ associated to a coefficient vector
$f : \mathrm{Fin}\,k \to L$. -/
def polyOfVec {k : ℕ} (f : Fin k → L) : RankMetric.QPoly K L :=
  ∑ s : Fin k, TauCeti.OreExtension.monomial (s : ℕ) (f s)

/-- Definition equation for `polyOfVec`. -/
theorem polyOfVec_def {k : ℕ} (f : Fin k → L) :
    polyOfVec K L f = ∑ s : Fin k, TauCeti.OreExtension.monomial (s : ℕ) (f s) := by rfl

/-- Coefficient of a finite sum of Ore polynomials. -/
private lemma coeff_finset_sum {ι : Type*} (S : Finset ι) (P : ι → RankMetric.QPoly K L)
    (n : ℕ) :
    TauCeti.OreExtension.coeff (∑ s ∈ S, P s) n = ∑ s ∈ S, TauCeti.OreExtension.coeff (P s) n := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert s S hs ih =>
    rw [Finset.sum_insert hs, Finset.sum_insert hs, TauCeti.OreExtension.coeff_add, ih]

/-- Coefficient extraction for `polyOfVec`. -/
theorem coeff_polyOfVec {k : ℕ} (f : Fin k → L) (n : ℕ) :
    TauCeti.OreExtension.coeff (polyOfVec K L f) n =
      if h : n < k then f ⟨n, h⟩ else 0 := by
  classical
  rw [polyOfVec_def, coeff_finset_sum]
  split_ifs with hn
  · rw [Finset.sum_eq_single ⟨n, hn⟩]
    · simp [TauCeti.OreExtension.coeff_monomial]
    · intro s _ hs
      have hne : (s : ℕ) ≠ n := fun h ↦ hs (Fin.ext h)
      simp [TauCeti.OreExtension.coeff_monomial, hne]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · exact Finset.sum_eq_zero fun s _ ↦ by
      have hne : (s : ℕ) ≠ n := by omega
      simp [TauCeti.OreExtension.coeff_monomial, hne]

/-- `polyOfVec K L f` is zero if and only if $f = 0$. -/
@[simp]
theorem polyOfVec_eq_zero_iff {k : ℕ} (f : Fin k → L) :
    polyOfVec K L f = 0 ↔ f = 0 := by
  constructor
  · intro h; ext s
    have hs := congrArg (fun P ↦ TauCeti.OreExtension.coeff P (s : ℕ)) h
    rw [coeff_polyOfVec, TauCeti.OreExtension.coeff_zero] at hs
    split_ifs at hs with hlt
    · exact hs
    · exact (hlt s.isLt).elim
  · rintro rfl; simp [polyOfVec_def]

/-- For nonzero $f : \mathrm{Fin}\,k \to L$, `(polyOfVec K L f).natDegree < k`. -/
theorem natDegree_polyOfVec_lt {k : ℕ} {f : Fin k → L} (hf : f ≠ 0) :
    (polyOfVec K L f).natDegree < k := by
  have hk : 0 < k := by
    by_contra hk0
    have hk' : k = 0 := by omega
    subst hk'; exact hf (Subsingleton.elim f 0)
  have hle : (polyOfVec K L f).natDegree ≤ k - 1 := by
    refine TauCeti.OreExtension.natDegree_le_iff.mpr fun n hn ↦ ?_
    rw [coeff_polyOfVec]; split_ifs with hlt
    · omega
    · rfl
  omega

/-- Encoding a message vector $f : \mathrm{Fin}\,k \to L$ by `extendedMooreMatrix` evaluates
`polyOfVec K L f` under the twisted Ore homomorphisms `evalTwistedQPoly K L (a i)`. -/
theorem vecMul_extendedMooreMatrix_apply {ℓ μ r k : ℕ} (a : Fin ℓ → L) (β : Fin μ × Fin r → L)
    (f : Fin k → L) (i : Fin ℓ) (u : Fin μ) (v : Fin r) :
    (f ᵥ* extendedMooreMatrix K L k a β) ((i, u), v) =
      evalTwistedQPoly K L (a i) (polyOfVec K L f) (β (u, v)) := by
  simp only [Matrix.vecMul, dotProduct, extendedMooreMatrix_apply, polyOfVec_def, map_sum,
    LinearMap.sum_apply, evalTwistedQPoly_monomial]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The block sum-rank weight of a codeword $f \cdot M_k(\mathbf{a}, \boldsymbol\beta)$ equals
$\sum_{i, u} (\dim_K \mathcal{H}_u - \dim_K (\ker D_{a_i}^P \cap \mathcal{H}_u))$. -/
theorem blockSumRankWeight_vecMul_extendedMooreMatrix [FiniteDimensional K L] {ℓ μ r k : ℕ}
    (a : Fin ℓ → L) (β : Fin μ × Fin r → L) (f : Fin k → L) :
    blockSumRankWeight K L ℓ μ r (f ᵥ* extendedMooreMatrix K L k a β) =
      ∑ i : Fin ℓ, ∑ u : Fin μ,
        (Module.finrank K (blockSubspace K L β u) -
          Module.finrank K
            ((LinearMap.ker (evalTwistedQPoly K L (a i) (polyOfVec K L f)) ⊓
              blockSubspace K L β u : Submodule K L))) := by
  rw [blockSumRankWeight_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  let T : L →ₗ[K] L := evalTwistedQPoly K L (a i) (polyOfVec K L f)
  let H : Submodule K L := blockSubspace K L β u
  have hcol : RankMetric.colSupport K L
      (fun v : Fin r ↦ (f ᵥ* extendedMooreMatrix K L k a β) ((i, u), v)) =
      LinearMap.range (T.domRestrict H) := by
    rw [RankMetric.colSupport_def, LinearMap.range_domRestrict]
    dsimp only [H]
    rw [blockSubspace_def, Submodule.map_span, ← Set.range_comp]
    congr 1; ext x
    simp only [Set.mem_range, Function.comp_apply]
    exact ⟨fun ⟨v, hv⟩ ↦ ⟨v, (vecMul_extendedMooreMatrix_apply K L a β f i u v).symm.trans hv⟩,
      fun ⟨v, hv⟩ ↦ ⟨v, (vecMul_extendedMooreMatrix_apply K L a β f i u v).trans hv⟩⟩
  have hker_eq : Submodule.map H.subtype (LinearMap.ker (T.domRestrict H)) =
      LinearMap.ker T ⊓ H := by
    ext x
    simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.domRestrict_apply,
      Submodule.coe_subtype, Submodule.mem_inf]
    exact ⟨fun ⟨⟨y, hy⟩, hTy, hx⟩ ↦ by subst hx; exact ⟨hTy, hy⟩,
      fun ⟨hTx, hx⟩ ↦ ⟨⟨x, hx⟩, hTx, rfl⟩⟩
  have hker_dim : Module.finrank K (LinearMap.ker (T.domRestrict H)) =
      Module.finrank K (LinearMap.ker T ⊓ H : Submodule K L) := by
    rw [← hker_eq]
    exact (Submodule.finrank_map_subtype_eq H (LinearMap.ker (T.domRestrict H))).symm
  have hrn := LinearMap.finrank_range_add_finrank_ker (T.domRestrict H)
  rw [RankMetric.rankWeight_def, hcol]
  dsimp only [T, H] at hrn hker_dim ⊢
  omega

/-- The degree of a linear twisted factor `X - C b` is `1`. -/
private lemma natDegree_X_sub_C (b : L) :
    (TauCeti.OreExtension.X - TauCeti.OreExtension.C b : RankMetric.QPoly K L).natDegree = 1 := by
  refine le_antisymm ?_ (TauCeti.OreExtension.le_natDegree_of_ne_zero (by simp))
  refine TauCeti.OreExtension.natDegree_le_iff.mpr fun i hi ↦ ?_
  match i with
  | 0 => omega
  | 1 => omega
  | _ + 2 => simp

/-- **Twisted Root Bound**: for nonzero elements $a_1, \ldots, a_\ell \in L^*$ with pairwise
distinct relative norms over $K$ and any nonzero $P \in \mathrm{QPoly}\ K\ L$,
$\sum_{i=1}^\ell \dim_K \ker(D_{a_i}^P) \le \deg_q(P)$. -/
theorem sum_finrank_ker_evalTwistedQPoly_le [Finite L] {ℓ : ℕ}
    {a : Fin ℓ → L} (ha_ne : ∀ i, a i ≠ 0)
    (ha_norm : Function.Injective fun i ↦ fieldNorm K L (a i))
    {P : RankMetric.QPoly K L} (hP : P ≠ 0) :
    ∑ i : Fin ℓ, Module.finrank K (LinearMap.ker (evalTwistedQPoly K L (a i) P)) ≤ P.natDegree := by
  classical
  have hσ_inj : Function.Injective (FiniteField.frobeniusAlgHom K L) :=
    (FiniteField.frobeniusAlgHom K L).injective
  suffices h : ∀ n : ℕ, ∀ P : RankMetric.QPoly K L, P ≠ 0 → P.natDegree = n →
      ∑ i : Fin ℓ, Module.finrank K (LinearMap.ker (evalTwistedQPoly K L (a i) P)) ≤ n from
    h P.natDegree P hP rfl
  intro n; induction n with
  | zero =>
    intro P hP hdeg
    have hP_eq : P = TauCeti.OreExtension.C (TauCeti.OreExtension.coeff P 0) := by
      ext i; cases i with
      | zero => simp
      | succ i =>
        rw [TauCeti.OreExtension.coeff_eq_zero_of_natDegree_lt
          (lt_of_eq_of_lt hdeg (Nat.zero_lt_succ i))]; simp
    have hc0 : TauCeti.OreExtension.coeff P 0 ≠ 0 := by
      simpa [TauCeti.OreExtension.leadingCoeff_def, hdeg] using
        TauCeti.OreExtension.leadingCoeff_eq_zero.not.mpr hP
    have hzero : ∀ i : Fin ℓ, LinearMap.ker (evalTwistedQPoly K L (a i) P) = ⊥ := fun i ↦ by
      rw [eq_bot_iff]; intro x hx
      rw [LinearMap.mem_ker, hP_eq, evalTwistedQPoly_C, mul_eq_zero] at hx
      rcases hx with h0 | rfl
      · exact (hc0 h0).elim
      · exact Submodule.zero_mem _
    simp [hzero]
  | succ n ih =>
    intro P hP hdeg
    by_cases hall : ∀ i : Fin ℓ, LinearMap.ker (evalTwistedQPoly K L (a i) P) = ⊥
    · rw [Finset.sum_eq_zero fun i _ ↦ by rw [hall i, finrank_bot]]; exact Nat.zero_le _
    push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    obtain ⟨x, hx_mem, hx_ne⟩ := (Submodule.ne_bot_iff _).mp hi₀
    rw [LinearMap.mem_ker] at hx_mem
    let q := Fintype.card K
    have hq_pos : 1 ≤ q := Fintype.card_pos
    let B : RankMetric.QPoly K L :=
      TauCeti.OreExtension.X - TauCeti.OreExtension.C (a i₀ * x ^ (q - 1))
    have hB_deg : B.natDegree = 1 := natDegree_X_sub_C K L _
    have hB_ne : B ≠ 0 := fun h0 ↦ by simp [h0] at hB_deg
    have hB_x : evalTwistedQPoly K L (a i₀) B x = 0 := by
      simp only [B, map_sub, LinearMap.sub_apply, evalTwistedQPoly_X, evalTwistedQPoly_C]
      rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hq_pos, sub_self]
    obtain ⟨Q, R, hdecomp, hR⟩ := RankMetric.exists_rightDivMod K L (A := P) hB_ne
    have hR_eq : R = TauCeti.OreExtension.C (TauCeti.OreExtension.coeff R 0) := by
      rcases hR with rfl | hlt
      · simp
      · ext i; cases i with
        | zero => simp
        | succ i =>
          rw [TauCeti.OreExtension.coeff_eq_zero_of_natDegree_lt
            (lt_of_lt_of_le hlt (by omega))]; simp
    have hR_zero : R = 0 := by
      have hev := congrArg (fun f : L →ₗ[K] L ↦ f x)
        (congrArg (evalTwistedQPoly K L (a i₀)) hdecomp)
      rw [hx_mem, map_add, map_mul, LinearMap.add_apply, mul_apply_eq_comp, hB_x,
        map_zero, zero_add, hR_eq, evalTwistedQPoly_C, zero_eq_mul] at hev
      rcases hev with hcR | rfl
      · rw [hR_eq, hcR, map_zero]
      · exact (hx_ne rfl).elim
    rw [hR_zero, add_zero] at hdecomp
    have hQ_ne : Q ≠ 0 := fun h0 ↦ hP (by simp [hdecomp, h0])
    have hQ_deg : Q.natDegree = n := by
      have hmul := TauCeti.OreExtension.natDegree_mul hσ_inj hQ_ne hB_ne
      rw [← hdecomp, hdeg, hB_deg] at hmul; omega
    let kerDim (i : Fin ℓ) (R : RankMetric.QPoly K L) : ℕ :=
      Module.finrank K (LinearMap.ker (evalTwistedQPoly K L (a i) R))
    have hstep_i : ∀ i : Fin ℓ, kerDim i P ≤ kerDim i Q + kerDim i B := by
      intro i
      let res : LinearMap.ker (evalTwistedQPoly K L (a i) P) →ₗ[K]
          LinearMap.ker (evalTwistedQPoly K L (a i) Q) :=
        { toFun := fun ⟨y, hy⟩ ↦ ⟨evalTwistedQPoly K L (a i) B y, by
            rw [LinearMap.mem_ker] at hy ⊢
            rw [hdecomp, map_mul, mul_apply_eq_comp] at hy; exact hy⟩
          map_add' := fun _ _ ↦ by ext; simp
          map_smul' := fun _ _ ↦ by ext; simp }
      have hrn := LinearMap.finrank_range_add_finrank_ker res
      have hrange_le : Module.finrank K (LinearMap.range res) ≤ kerDim i Q := Submodule.finrank_le _
      let emb : LinearMap.ker res →ₗ[K] LinearMap.ker (evalTwistedQPoly K L (a i) B) :=
        { toFun := fun ⟨⟨y, _⟩, hy⟩ ↦
            ⟨y, by rw [LinearMap.mem_ker, Subtype.ext_iff] at hy; exact hy⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      have hker_le : Module.finrank K (LinearMap.ker res) ≤ kerDim i B :=
        LinearMap.finrank_le_finrank_of_injective fun u v huv ↦ by
          have hval : (emb u).1 = (emb v).1 := congrArg Subtype.val huv
          exact Subtype.ext (Subtype.ext hval)
      dsimp only [kerDim] at hrange_le hker_le ⊢; omega
    have hB_sum : ∑ i : Fin ℓ, kerDim i B ≤ 1 := by
      rw [Finset.sum_eq_single i₀]
      · have hle : LinearMap.ker (evalTwistedQPoly K L (a i₀) B) ≤
            Submodule.span K ({x} : Set L) := by
          intro y hy
          by_cases hy0 : y = 0
          · subst hy0; exact Submodule.zero_mem _
          · rw [LinearMap.mem_ker] at hy
            simp only [B, map_sub, LinearMap.sub_apply, evalTwistedQPoly_X, evalTwistedQPoly_C,
              sub_eq_zero] at hy
            have hyq : y ^ q = x ^ (q - 1) * y :=
              mul_left_cancel₀ (ha_ne i₀) (by simpa [mul_assoc] using hy)
            have hxq : x ^ q = x ^ (q - 1) * x := by rw [← pow_succ, Nat.sub_add_cancel hq_pos]
            have hz : (y * x⁻¹) ^ q = y * x⁻¹ := by
              rw [mul_pow, hyq, inv_pow, hxq]; field_simp [hx_ne]
            rcases (pow_card_eq_self_iff_mem_range_algebraMap K L (y * x⁻¹)).mp hz with ⟨c, hc⟩
            rw [Submodule.mem_span_singleton]
            exact ⟨c, by rw [Algebra.smul_def, hc, inv_mul_cancel_right₀ hx_ne]⟩
        exact (Submodule.finrank_mono hle).trans (finrank_span_singleton hx_ne).le
      · intro i _ hne
        have hker : LinearMap.ker (evalTwistedQPoly K L (a i) B) = ⊥ := by
          rw [eq_bot_iff]; intro y hy; by_contra hy0
          rw [Submodule.mem_bot] at hy0; rw [LinearMap.mem_ker] at hy
          simp only [B, map_sub, LinearMap.sub_apply, evalTwistedQPoly_X, evalTwistedQPoly_C,
            sub_eq_zero] at hy
          have hyq : a i * y ^ (q - 1) * y = a i₀ * x ^ (q - 1) * y := by
            rw [mul_assoc (a i), ← pow_succ, Nat.sub_add_cancel hq_pos]; exact hy
          have hnorm := congrArg (fieldNorm K L) (mul_right_cancel₀ hy0 hyq)
          rw [fieldNorm_mul, fieldNorm_mul, fieldNorm_pow_card_sub_one K L hy0,
            fieldNorm_pow_card_sub_one K L hx_ne, mul_one, mul_one] at hnorm
          exact hne (ha_norm hnorm)
        dsimp only [kerDim]; rw [hker, finrank_bot]
      · intro hmem; exact (hmem (Finset.mem_univ i₀)).elim
    calc
      ∑ i : Fin ℓ, kerDim i P ≤ ∑ i : Fin ℓ, (kerDim i Q + kerDim i B) :=
        Finset.sum_le_sum fun i _ ↦ hstep_i i
      _ = (∑ i : Fin ℓ, kerDim i Q) + ∑ i : Fin ℓ, kerDim i B := Finset.sum_add_distrib
      _ ≤ n + 1 := Nat.add_le_add (ih Q hQ_ne hQ_deg) hB_sum

end TwistedOreEvaluation

/-! ### Part 3: Theorem 2 -/

section TheoremTwo

variable (K L : Type*) [Field K] [Field L] [Algebra K L]

/-- `MooreMSRDConditions` is monotone (downward-closed) in the code dimension $k$. -/
theorem mooreMSRDConditions_mono {μ r k₁ k₂ : ℕ} {β : Fin μ × Fin r → L} (hk : k₁ ≤ k₂)
    (h : MooreMSRDConditions K L k₂ β) :
    MooreMSRDConditions K L k₁ β where
  finrank_eq := h.finrank_eq
  disjoint_sup u Γ hu hcard := h.disjoint_sup u Γ hu (by omega)

/-- Under Condition 2 of Theorem 2, for any subset $S \subseteq [\mu]$ with $|S| \le \min(k, \mu)$
and any $K$-subspace $W \le L$, the intersections $W \cap \mathcal{H}_u$ ($u \in S$) form a direct
sum inside $W$. -/
private lemma sum_finrank_inf_blockSubspace_le [FiniteDimensional K L] {μ r k : ℕ}
    {β : Fin μ × Fin r → L} (hcond : MooreMSRDConditions K L k β) (W : Submodule K L)
    (S : Finset (Fin μ)) (hS : S.card ≤ min k μ) :
    ∑ u ∈ S, Module.finrank K (W ⊓ blockSubspace K L β u : Submodule K L) ≤
      Module.finrank K W := by
  classical
  have heq : ∀ T : Finset (Fin μ), T.card ≤ min k μ →
      ∑ u ∈ T, Module.finrank K (W ⊓ blockSubspace K L β u : Submodule K L) =
        Module.finrank K (T.sup (fun u ↦ W ⊓ blockSubspace K L β u) : Submodule K L) := by
    intro T; induction T using Finset.induction_on with
    | empty => intro _; rw [Finset.sum_empty, Finset.sup_empty, finrank_bot]
    | @insert u T hu ih =>
      intro hcard; rw [Finset.card_insert_of_notMem hu] at hcard
      have hdisj : (W ⊓ blockSubspace K L β u) ⊓
          (T.sup fun j ↦ W ⊓ blockSubspace K L β j) = ⊥ := by
        rw [eq_bot_iff]
        have h2 : (T.sup fun j ↦ W ⊓ blockSubspace K L β j) ≤
            T.sup fun j ↦ blockSubspace K L β j := Finset.sup_mono_fun fun _ _ ↦ inf_le_right
        exact (inf_le_inf inf_le_right h2).trans_eq (hcond.disjoint_sup u T hu (by omega))
      rw [Finset.sum_insert hu, ih (by omega), Finset.sup_insert]
      have hmod := Submodule.finrank_sup_add_finrank_inf_eq
        (W ⊓ blockSubspace K L β u) (T.sup fun j ↦ W ⊓ blockSubspace K L β j)
      rw [hdisj, finrank_bot, add_zero] at hmod; exact hmod.symm
  rw [heq S hS]
  exact Submodule.finrank_mono (Finset.sup_le fun _ _ ↦ inf_le_left)

/-- Every element of a finite supremum of submodules is a finite sum of elements from the
summands. -/
private lemma exists_sum_of_mem_finset_sup {ι : Type*} {S : Finset ι}
    {H : ι → Submodule K L} {x : L} (hx : x ∈ S.sup H) :
    ∃ g : ι → L, (∀ j ∈ S, g j ∈ H j) ∧ ∑ j ∈ S, g j = x := by
  classical
  induction S using Finset.induction_on generalizing x with
  | empty =>
    rw [Finset.sup_empty, Submodule.mem_bot] at hx
    exact ⟨0, fun _ h ↦ (Finset.notMem_empty _ h).elim, by simp [hx]⟩
  | @insert a S ha ih =>
    rw [Finset.sup_insert, Submodule.mem_sup] at hx
    rcases hx with ⟨y, hy, z, hz, rfl⟩
    obtain ⟨g, hg_mem, hg_sum⟩ := ih hz
    refine ⟨Function.update g a y, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hjS
      · simpa using hy
      · have hne : j ≠ a := fun h ↦ ha (h ▸ hjS)
        simpa [Function.update_of_ne hne] using hg_mem j hjS
    · rw [Finset.sum_insert ha, Function.update_self]
      have hcongr : ∑ j ∈ S, Function.update g a y j = ∑ j ∈ S, g j :=
        Finset.sum_congr rfl fun j hj ↦
          Function.update_of_ne (show j ≠ a from fun h ↦ ha (h ▸ hj)) y g
      rw [hcongr, hg_sum]

variable [Fintype K]

/-- Total kernel drop $\sum_{i, u} \dim_K(\ker D_{a_i}^P \cap \mathcal{H}_u)$. -/
private def kernelDrop {ℓ μ r : ℕ} (a : Fin ℓ → L) (β : Fin μ × Fin r → L)
    (P : RankMetric.QPoly K L) : ℕ :=
  ∑ i : Fin ℓ, ∑ u : Fin μ,
    Module.finrank K
      (LinearMap.ker (evalTwistedQPoly K L (a i) P) ⊓ blockSubspace K L β u : Submodule K L)

/-- Sum of block sum-rank weight and `kernelDrop` equals $\ell \mu r$ under Condition 1. -/
private lemma blockSumRankWeight_add_kernelDrop [FiniteDimensional K L] {ℓ μ r k : ℕ}
    (a : Fin ℓ → L) (β : Fin μ × Fin r → L)
    (hcond1 : ∀ u, Module.finrank K (blockSubspace K L β u) = r) (f : Fin k → L) :
    blockSumRankWeight K L ℓ μ r (f ᵥ* extendedMooreMatrix K L k a β) +
      kernelDrop K L a β (polyOfVec K L f) = ℓ * μ * r := by
  rw [blockSumRankWeight_vecMul_extendedMooreMatrix, kernelDrop, ← Finset.sum_add_distrib]
  have hrow : ∀ i : Fin ℓ,
      (∑ u : Fin μ, (Module.finrank K (blockSubspace K L β u) -
        Module.finrank K (LinearMap.ker (evalTwistedQPoly K L (a i) (polyOfVec K L f)) ⊓
          blockSubspace K L β u : Submodule K L))) +
      ∑ u : Fin μ, Module.finrank K (LinearMap.ker (evalTwistedQPoly K L (a i) (polyOfVec K L f)) ⊓
        blockSubspace K L β u : Submodule K L) = ∑ u : Fin μ, r := fun i ↦ by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ ↦ by
      rw [Nat.sub_add_cancel (Submodule.finrank_mono (inf_le_right : _ ≤ blockSubspace K L β u)),
        hcond1 u]
  simp [hrow, mul_assoc]

/-- Left-multiplying a nonzero $P \in \mathrm{QPoly}\ K\ L$ by a linear twisted annihilator at
$z = D_{a_i}^P(y)$ raises `natDegree` by $1$, preserves all twisted kernels, and adds $y$ to
$\ker D_{a_i}^{P'}$. -/
private lemma exists_twisted_annihilator_step {ℓ : ℕ} {a : Fin ℓ → L} (i : Fin ℓ)
    {P : RankMetric.QPoly K L} (hP : P ≠ 0) (y : L) :
    ∃ P' : RankMetric.QPoly K L, P' ≠ 0 ∧ P'.natDegree = P.natDegree + 1 ∧
      (∀ j : Fin ℓ, LinearMap.ker (evalTwistedQPoly K L (a j) P) ≤
        LinearMap.ker (evalTwistedQPoly K L (a j) P')) ∧
      evalTwistedQPoly K L (a i) P' y = 0 := by
  have hσ_inj := (FiniteField.frobeniusAlgHom K L).injective
  let z := evalTwistedQPoly K L (a i) P y
  let B : RankMetric.QPoly K L :=
    TauCeti.OreExtension.X - TauCeti.OreExtension.C (a i * z ^ (Fintype.card K - 1))
  have hB_deg : B.natDegree = 1 := natDegree_X_sub_C K L _
  have hB_ne : B ≠ 0 := fun h0 ↦ by simp [h0] at hB_deg
  have : NoZeroDivisors (RankMetric.QPoly K L) :=
    TauCeti.OreExtension.noZeroDivisors
      (δ := (0 : TauCeti.SigmaDerivation (FiniteField.frobeniusAlgHom K L))) hσ_inj
  refine ⟨B * P, mul_ne_zero hB_ne hP, ?_, ?_, ?_⟩
  · rw [TauCeti.OreExtension.natDegree_mul hσ_inj hB_ne hP, hB_deg, add_comm]
  · intro j w hw; rw [LinearMap.mem_ker] at hw ⊢; rw [map_mul, mul_apply_eq_comp, hw, map_zero]
  · rw [map_mul, mul_apply_eq_comp]; change evalTwistedQPoly K L (a i) B z = 0
    simp only [B, map_sub, LinearMap.sub_apply, evalTwistedQPoly_X, evalTwistedQPoly_C]
    rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel Fintype.card_pos, sub_self]

/-- Constructing a nonzero twisted polynomial of degree at most $|S|$ annihilating a finite family
of vectors $\{g(j) \mid j \in S\}$ under `evalTwistedQPoly K L (a i₀)`. -/
private lemma exists_twisted_annihilator_finset {ℓ μ : ℕ} {a : Fin ℓ → L} (i₀ : Fin ℓ)
    (g : Fin μ → L) (S : Finset (Fin μ)) :
    ∃ P : RankMetric.QPoly K L, P ≠ 0 ∧ P.natDegree ≤ S.card ∧
      ∀ j ∈ S, evalTwistedQPoly K L (a i₀) P (g j) = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  | @insert j S hj ih =>
    obtain ⟨P, hP_ne, hP_deg, hP_van⟩ := ih
    rw [Finset.card_insert_of_notMem hj]
    obtain ⟨P', hP'_ne, hP'_deg, hP'_ker, hP'_j⟩ :=
      exists_twisted_annihilator_step K L i₀ hP_ne (g j)
    refine ⟨P', hP'_ne, by omega, fun w hw ↦ ?_⟩
    rcases Finset.mem_insert.mp hw with rfl | hwS
    · exact hP'_j
    · exact LinearMap.mem_ker.mp (hP'_ker i₀ (LinearMap.mem_ker.mpr (hP_van w hwS)))

/-- Core weight lower bound for sufficiency of Theorem 2: under `MooreMSRDConditions`, every
nonzero message vector $f : \mathrm{Fin}\,k \to L$ encodes to a codeword of block sum-rank weight
at least $\ell \mu r - k + 1$. -/
private lemma le_blockSumRankWeight_vecMul_of_mooreMSRDConditions [Finite L] {ℓ μ r k : ℕ}
    (hk : 1 ≤ k) (hkle : k ≤ ℓ * μ * r)
    {a : Fin ℓ → L} (ha_ne : ∀ i, a i ≠ 0)
    (ha_norm : Function.Injective fun i ↦ fieldNorm K L (a i))
    {β : Fin μ × Fin r → L} (hcond : MooreMSRDConditions K L k β)
    {f : Fin k → L} (hf : f ≠ 0) :
    ℓ * μ * r - k + 1 ≤ blockSumRankWeight K L ℓ μ r (f ᵥ* extendedMooreMatrix K L k a β) := by
  classical
  let P := polyOfVec K L f
  have hP_ne : P ≠ 0 := (polyOfVec_eq_zero_iff K L f).not.mpr hf
  have hP_deg : P.natDegree ≤ k - 1 := by
    have hlt : P.natDegree < k := natDegree_polyOfVec_lt K L hf; omega
  have hroot : ∑ i : Fin ℓ, Module.finrank K (LinearMap.ker (evalTwistedQPoly K L (a i) P)) ≤
      k - 1 := (sum_finrank_ker_evalTwistedQPoly_le K L ha_ne ha_norm hP_ne).trans hP_deg
  have hblock_le : ∀ i : Fin ℓ,
      ∑ u : Fin μ, Module.finrank K
        (LinearMap.ker (evalTwistedQPoly K L (a i) P) ⊓ blockSubspace K L β u : Submodule K L) ≤
      Module.finrank K (LinearMap.ker (evalTwistedQPoly K L (a i) P)) := by
    intro i
    let W : Submodule K L := LinearMap.ker (evalTwistedQPoly K L (a i) P)
    let S : Finset (Fin μ) := Finset.univ.filter fun u : Fin μ ↦ W ⊓ blockSubspace K L β u ≠ ⊥
    have hS_card : S.card ≤ min k μ := by
      by_contra hgt; push Not at hgt
      have hS_le_μ : S.card ≤ μ := by simpa [Fintype.card_fin] using Finset.card_le_univ S
      obtain ⟨T, hTS, hT_card⟩ := Finset.exists_subset_card_eq (by omega : k ≤ S.card)
      have hk_le_W : k ≤ Module.finrank K W := by
        calc k = ∑ _u ∈ T, 1 := by simp [hT_card]
          _ ≤ ∑ u ∈ T, Module.finrank K (W ⊓ blockSubspace K L β u : Submodule K L) :=
            Finset.sum_le_sum fun u hu ↦ Nat.pos_of_ne_zero fun h0 ↦
              (Finset.mem_filter.mp (hTS hu)).2 (Submodule.finrank_eq_zero.mp h0)
          _ ≤ Module.finrank K W := sum_finrank_inf_blockSubspace_le K L hcond W T (by omega)
      have hW_le : Module.finrank K W ≤ k - 1 :=
        (Finset.single_le_sum (f := fun j : Fin ℓ ↦
          Module.finrank K (LinearMap.ker (evalTwistedQPoly K L (a j) P)))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hroot
      omega
    have hsum_eq : ∑ u : Fin μ, Module.finrank K (W ⊓ blockSubspace K L β u : Submodule K L) =
        ∑ u ∈ S, Module.finrank K (W ⊓ blockSubspace K L β u : Submodule K L) := by
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      intro u _ hu
      have hbot : W ⊓ blockSubspace K L β u = ⊥ := by
        by_contra hne; exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hne⟩)
      rw [hbot, finrank_bot]
    rw [hsum_eq]; exact sum_finrank_inf_blockSubspace_le K L hcond W S hS_card
  have htotal_drop : kernelDrop K L a β P ≤ k - 1 :=
    (Finset.sum_le_sum fun i _ ↦ hblock_le i).trans hroot
  have hwt_add := blockSumRankWeight_add_kernelDrop K L a β hcond.finrank_eq f
  dsimp only [P] at htotal_drop; omega

/-- Under Conditions 1 and 2 of Theorem 2, the rows of $M_k(\mathbf{a}, \boldsymbol\beta)$ are
$L$-linearly independent. -/
theorem linearIndependent_row_extendedMooreMatrix_of_mooreMSRDConditions [Finite L] {ℓ μ r k : ℕ}
    (hk : 1 ≤ k) (hkle : k ≤ ℓ * μ * r)
    {a : Fin ℓ → L} (ha_ne : ∀ i, a i ≠ 0)
    (ha_norm : Function.Injective fun i ↦ fieldNorm K L (a i))
    {β : Fin μ × Fin r → L} (hcond : MooreMSRDConditions K L k β) :
    LinearIndependent L (extendedMooreMatrix K L k a β).row := by
  rw [Fintype.linearIndependent_iff]; intro f hf; by_contra hf_ne
  have hvec : f ᵥ* extendedMooreMatrix K L k a β = 0 := by
    ext p; simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
      congrFun hf p
  have hlb := le_blockSumRankWeight_vecMul_of_mooreMSRDConditions K L hk hkle ha_ne ha_norm
    hcond fun h0 ↦ hf_ne (fun s ↦ congrFun h0 s)
  rw [hvec, (isWeightFn_blockSumRankWeight K L ℓ μ r).map_zero] at hlb; omega

/-- Under Conditions 1 and 2 of Theorem 2, $\dim_L \mathcal{C}_k(\mathbf{a}, \boldsymbol\beta) =
k$. -/
theorem finrank_extendedMooreCode_of_mooreMSRDConditions [Finite L] {ℓ μ r k : ℕ}
    (hk : 1 ≤ k) (hkle : k ≤ ℓ * μ * r)
    {a : Fin ℓ → L} (ha_ne : ∀ i, a i ≠ 0)
    (ha_norm : Function.Injective fun i ↦ fieldNorm K L (a i))
    {β : Fin μ × Fin r → L} (hcond : MooreMSRDConditions K L k β) :
    Module.finrank L (extendedMooreCode K L k a β) = k := by
  have hli := linearIndependent_row_extendedMooreMatrix_of_mooreMSRDConditions K L hk hkle ha_ne
    ha_norm hcond
  have hcard := TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
    (Matrix.isGeneratorMatrix_generatedBy (extendedMooreMatrix K L k a β)) hli
  rw [extendedMooreCode_def, ← hcard, Fintype.card_fin]

/-- Sufficiency direction of Theorem 2 (`\label{th extended moore matrix is msrd sufficient}`,
`main.tex:256-269`): under Conditions 1 and 2, $\mathcal{C}_k(\mathbf{a}, \boldsymbol\beta)$ is
MSRD for the length partition $(\ell \mu, r)$. -/
theorem isBlockMSRD_extendedMooreCode_of_mooreMSRDConditions [Finite L] {ℓ μ r k : ℕ}
    (hk : 1 ≤ k) (hkle : k ≤ ℓ * μ * r)
    {a : Fin ℓ → L} (ha_ne : ∀ i, a i ≠ 0)
    (ha_norm : Function.Injective fun i ↦ fieldNorm K L (a i))
    {β : Fin μ × Fin r → L} (hcond : MooreMSRDConditions K L k β) :
    IsBlockMSRD K L ℓ μ r (extendedMooreCode K L k a β) := by
  have hdim := finrank_extendedMooreCode_of_mooreMSRDConditions K L hk hkle ha_ne ha_norm hcond
  have hne : extendedMooreCode K L k a β ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hdim; omega
  have hmin_ge : ℓ * μ * r - k + 1 ≤
      minWeight (blockSumRankWeight K L ℓ μ r) (extendedMooreCode K L k a β) := by
    rw [le_minWeight_iff hne]; intro c hc hc0
    rw [extendedMooreCode_def, Matrix.mem_generatedBy_iff] at hc; rcases hc with ⟨f, rfl⟩
    exact le_blockSumRankWeight_vecMul_of_mooreMSRDConditions K L hk hkle ha_ne ha_norm hcond
      fun h0 ↦ hc0 (by simp [h0])
  have hsing := (satisfiesSingletonBound_iff _).mp
    (satisfiesSingletonBound_blockSumRankWeight K L ℓ μ r) (extendedMooreCode K L k a β) hne
  have hcard : Fintype.card ((Fin ℓ × Fin μ) × Fin r) = ℓ * μ * r := by
    simp [Fintype.card_prod, Fintype.card_fin]
  rw [isBlockMSRD_iff, attainsSingletonBound_iff]; exact ⟨hne, by omega⟩

/-- Condition 1 part of necessity in Theorem 2: if $\mathcal{C}_k(\mathbf{a}, \boldsymbol\beta)$
has dimension $k$ and minimum block sum-rank weight at least $\ell \mu r - k + 1$, then every
block subspace $\mathcal{H}_u$ has dimension $r$. -/
private lemma blockSubspace_finrank_eq_of_wt_lb {ℓ μ r k : ℕ}
    (hℓ : 1 ≤ ℓ) (hμ : 1 ≤ μ) (hr : 1 ≤ r) (hk : 1 ≤ k) (hkle : k ≤ ℓ * μ * r)
    {a : Fin ℓ → L} {β : Fin μ × Fin r → L}
    (hdim : Module.finrank L (extendedMooreCode K L k a β) = k)
    (hwt_lb : ∀ c ∈ extendedMooreCode K L k a β, c ≠ 0 →
      ℓ * μ * r - k + 1 ≤ blockSumRankWeight K L ℓ μ r c)
    (u₀ : Fin μ) :
    Module.finrank K (blockSubspace K L β u₀) = r := by
  classical
  have hcard : Fintype.card ((Fin ℓ × Fin μ) × Fin r) = ℓ * μ * r := by
    simp [Fintype.card_prod, Fintype.card_fin]
  have hle_r : Module.finrank K (blockSubspace K L β u₀) ≤ r := by
    rw [blockSubspace_def]
    refine (finrank_span_le_card (R := K) (Set.range fun v : Fin r ↦ β (u₀, v))).trans ?_
    simpa [Fintype.card_fin] using
      (Finset.card_image_le (s := (Finset.univ : Finset (Fin r))) (f := fun v ↦ β (u₀, v)))
  by_contra hne_r
  have hnot_li : ¬ LinearIndependent K (fun v : Fin r ↦ β (u₀, v)) := fun hli_β ↦ by
    have hspan := finrank_span_eq_card hli_β
    rw [Fintype.card_fin, ← blockSubspace_def] at hspan; omega
  rw [Fintype.linearIndependent_iff] at hnot_li; push Not at hnot_li
  obtain ⟨g, hg_sum, v₀, hv₀⟩ := hnot_li
  let coeffK : Fin r → K := fun v ↦ -(g v₀)⁻¹ * g v
  have hβ_rel : β (u₀, v₀) = ∑ v ∈ Finset.univ.erase v₀, coeffK v • β (u₀, v) := by
    have hsplit : g v₀ • β (u₀, v₀) + ∑ v ∈ Finset.univ.erase v₀, g v • β (u₀, v) = 0 := by
      rw [Finset.add_sum_erase Finset.univ (fun v ↦ g v • β (u₀, v)) (Finset.mem_univ v₀)]
      exact hg_sum
    have hmul := congrArg ((g v₀)⁻¹ • ·) (eq_neg_of_add_eq_zero_left hsplit)
    rw [inv_smul_smul₀ hv₀, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib] at hmul
    rw [hmul]; exact Finset.sum_congr rfl fun v _ ↦ by simp [coeffK, smul_smul]
  have hc_rel : ∀ c ∈ extendedMooreCode K L k a β, ∀ i : Fin ℓ,
      c ((i, u₀), v₀) = ∑ v ∈ Finset.univ.erase v₀, coeffK v • c ((i, u₀), v) := by
    intro c hc i; rw [extendedMooreCode_def, Matrix.mem_generatedBy_iff] at hc
    rcases hc with ⟨f, rfl⟩; simp only [vecMul_extendedMooreMatrix_apply]
    rw [hβ_rel, map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ map_smul _ _ _
  let I := {p : (Fin ℓ × Fin μ) × Fin r // p.1.2 ≠ u₀ ∨ p.2 ≠ v₀}
  let π : extendedMooreCode K L k a β →ₗ[L] (I → L) :=
    { toFun := fun c p ↦ c.1 p.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hπ_inj : Function.Injective π := by
    intro c₁ c₂ hπ; apply Subtype.ext; ext ⟨⟨i, u⟩, v⟩
    by_cases hbad : u = u₀ ∧ v = v₀
    · rw [hbad.1, hbad.2, hc_rel c₁.1 c₁.2 i, hc_rel c₂.1 c₂.2 i]
      exact Finset.sum_congr rfl fun w hw ↦ congrArg (coeffK w • ·)
        (congrFun hπ ⟨((i, u₀), w), Or.inr (Finset.ne_of_mem_erase hw)⟩)
    · exact congrFun hπ ⟨((i, u), v), by tauto⟩
  have hcard_I : Fintype.card I = ℓ * μ * r - ℓ := by
    let bad : Finset ((Fin ℓ × Fin μ) × Fin r) := Finset.univ.filter fun p ↦ p.1.2 = u₀ ∧ p.2 = v₀
    have hbad_card : bad.card = ℓ := by
      have hbij : bad = Finset.univ.image (fun i : Fin ℓ ↦ ((i, u₀), v₀)) := by
        ext ⟨⟨i, u⟩, v⟩
        simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Prod.mk.injEq]
        exact ⟨fun ⟨hu, hv⟩ ↦ ⟨i, ⟨rfl, hu.symm⟩, hv.symm⟩,
          fun ⟨_, ⟨_, hu⟩, hv⟩ ↦ ⟨hu.symm, hv.symm⟩⟩
      rw [hbij, Finset.card_image_of_injective _ fun _ _ h ↦ by
        simpa using congrArg (fun p : (Fin ℓ × Fin μ) × Fin r ↦ p.1.1) h,
        Finset.card_univ, Fintype.card_fin]
    have hcompl : Fintype.card I = (Finset.univ \ bad).card := by
      rw [Fintype.card_subtype]; congr 1; ext p
      simp only [bad, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
    rw [hcompl, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcard, hbad_card]
  have hwt_le_ham : ∀ c : extendedMooreCode K L k a β,
      blockSumRankWeight K L ℓ μ r c.1 ≤ hammingNorm (π c) := by
    intro c; rw [blockSumRankWeight_apply, Fintype.sum_prod_type]
    let gI : (Fin ℓ × Fin μ) × Fin r → ℕ :=
      fun p ↦ if (p.1.2 ≠ u₀ ∨ p.2 ≠ v₀) ∧ c.1 p ≠ 0 then 1 else 0
    have hham_eq : hammingNorm (π c) =
        ∑ i : Fin ℓ, ∑ u : Fin μ, ∑ v : Fin r, gI ((i, u), v) := by
      have hprod : ∑ p : (Fin ℓ × Fin μ) × Fin r, gI p =
          ∑ i : Fin ℓ, ∑ u : Fin μ, ∑ v : Fin r, gI ((i, u), v) := by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      rw [← hprod]
      simp only [hammingNorm, Finset.card_filter, gI]
      have hsub : (∑ p : I, if π c p ≠ 0 then 1 else 0) =
          ∑ p ∈ Finset.univ.filter (fun p : (Fin ℓ × Fin μ) × Fin r ↦ p.1.2 ≠ u₀ ∨ p.2 ≠ v₀),
            if c.1 p ≠ 0 then 1 else 0 :=
        (Finset.sum_subtype _ (fun _ ↦ by simp) (fun p ↦ if c.1 p ≠ 0 then 1 else 0)).symm
      rw [hsub, Finset.sum_filter]
      exact Finset.sum_congr rfl fun p _ ↦ by
        by_cases h1 : p.1.2 ≠ u₀ ∨ p.2 ≠ v₀ <;> by_cases h2 : c.1 p ≠ 0 <;> simp [h1, h2]
    rw [hham_eq]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun u _ ↦ ?_
    by_cases hu : u = u₀
    · rw [hu]
      let S : Finset L :=
        ((Finset.univ.erase v₀).filter fun v ↦ c.1 ((i, u₀), v) ≠ 0).image fun v ↦ c.1 ((i, u₀), v)
      have hcol_le : RankMetric.colSupport K L (fun v : Fin r ↦ c.1 ((i, u₀), v)) ≤
          Submodule.span K (S : Set L) := by
        rw [RankMetric.colSupport_def, Submodule.span_le]
        rintro x ⟨v, rfl⟩
        dsimp only
        by_cases hv : v = v₀
        · rw [hv, hc_rel c.1 c.2 i]
          refine Submodule.sum_mem _ fun w hw ↦ Submodule.smul_mem _ _ ?_
          by_cases hcw : c.1 ((i, u₀), w) = 0
          · rw [hcw]; exact Submodule.zero_mem _
          · exact Submodule.subset_span (Finset.mem_coe.mpr
              (Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, hcw⟩, rfl⟩))
        · by_cases hcv : c.1 ((i, u₀), v) = 0
          · rw [hcv]; exact Submodule.zero_mem _
          · exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr
              ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩, hcv⟩, rfl⟩))
      calc
        RankMetric.rankWeight K L (fun v : Fin r ↦ c.1 ((i, u₀), v))
          ≤ Module.finrank K (Submodule.span K (S : Set L)) := Submodule.finrank_mono hcol_le
        _ ≤ S.card := by simpa [Finset.toFinset_coe] using finrank_span_le_card (R := K) (S : Set L)
        _ ≤ ((Finset.univ.erase v₀).filter fun v ↦ c.1 ((i, u₀), v) ≠ 0).card :=
            Finset.card_image_le
        _ = ∑ v : Fin r, gI ((i, u₀), v) := by
            rw [Finset.card_filter, ← Finset.sum_subset (Finset.erase_subset v₀ Finset.univ)]
            · exact Finset.sum_congr rfl fun v hv ↦ by simp [gI, Finset.ne_of_mem_erase hv]
            · intro v _ hv
              have heq : v = v₀ := by
                by_contra hne; exact hv (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ v⟩)
              simp [gI, heq]
    · exact (rankWeight_le_hammingNorm K L _).trans
        (by simp [hammingNorm, Finset.card_filter, gI, hu])
  let C' : TauCeti.LinearCode L I := LinearMap.range π
  have hC'_dim : Module.finrank L C' = k := by rw [LinearMap.finrank_range_of_inj hπ_inj, hdim]
  have hC'_ne : C' ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hC'_dim; omega
  obtain ⟨c', hc'_mem, hc'_ne, hmin'⟩ := exists_mem_ne_zero_wt_eq_minWeight hammingNorm hC'_ne
  rcases hc'_mem with ⟨c, rfl⟩
  have hc_ne : c.1 ≠ 0 := fun h0 ↦ hc'_ne (by ext p; exact congrFun h0 p.1)
  have hlb : ℓ * μ * r - k + 1 ≤ hammingNorm (π c) :=
    (hwt_lb c.1 c.2 hc_ne).trans (hwt_le_ham c)
  have hsing' := (satisfiesSingletonBound_iff _).mp satisfiesSingletonBound_hammingNorm C' hC'_ne
  rw [hC'_dim, hcard_I, ← hmin'] at hsing'
  have hℓ_le : ℓ ≤ ℓ * μ * r := by
    calc ℓ = ℓ * 1 := (mul_one ℓ).symm
      _ ≤ ℓ * (μ * r) := Nat.mul_le_mul_left ℓ (Nat.mul_pos hμ hr)
      _ = ℓ * μ * r := (mul_assoc ℓ μ r).symm
  omega

/-- Necessity direction of Theorem 2 (`\label{th extended moore matrix is msrd sufficient}`,
`main.tex:256-269`): if $\mathcal{C}_k(\mathbf{a}, \boldsymbol\beta)$ has dimension $k$ and is
MSRD for $(\ell \mu, r)$, then Conditions 1 and 2 hold. -/
theorem mooreMSRDConditions_of_isBlockMSRD_extendedMooreCode [FiniteDimensional K L] {ℓ μ r k : ℕ}
    (hℓ : 1 ≤ ℓ) (hμ : 1 ≤ μ) (hr : 1 ≤ r) (hk : 1 ≤ k) (hkle : k ≤ ℓ * μ * r)
    {a : Fin ℓ → L} {β : Fin μ × Fin r → L}
    (hdim : Module.finrank L (extendedMooreCode K L k a β) = k)
    (hmsrd : IsBlockMSRD K L ℓ μ r (extendedMooreCode K L k a β)) :
    MooreMSRDConditions K L k β := by
  classical
  have hcard : Fintype.card ((Fin ℓ × Fin μ) × Fin r) = ℓ * μ * r := by
    simp [Fintype.card_prod, Fintype.card_fin]
  have hli : LinearIndependent L (extendedMooreMatrix K L k a β).row := by
    have hker : LinearMap.ker (extendedMooreMatrix K L k a β).vecMulLinear = ⊥ := by
      have hrn := LinearMap.finrank_range_add_finrank_ker
        (extendedMooreMatrix K L k a β).vecMulLinear
      have hrange : LinearMap.range (extendedMooreMatrix K L k a β).vecMulLinear =
          extendedMooreCode K L k a β := by rw [extendedMooreCode_def, Matrix.generatedBy_def]
      rw [hrange, hdim, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
      exact Submodule.finrank_eq_zero.mp (by omega)
    rw [Fintype.linearIndependent_iff]; intro f hf
    have hmem : f ∈ LinearMap.ker (extendedMooreMatrix K L k a β).vecMulLinear := by
      rw [LinearMap.mem_ker]; ext p
      simpa [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul] using congrFun hf p
    rw [hker, Submodule.mem_bot] at hmem; exact fun s ↦ congrFun hmem s
  have hwt_lb_code : ∀ c ∈ extendedMooreCode K L k a β, c ≠ 0 →
      ℓ * μ * r - k + 1 ≤ blockSumRankWeight K L ℓ μ r c := fun c hc hc0 ↦ by
    rw [isBlockMSRD_iff, attainsSingletonBound_iff, hdim, hcard] at hmsrd
    have hmin_le := minWeight_le (wt := blockSumRankWeight K L ℓ μ r) hc hc0; omega
  have hcond1 := blockSubspace_finrank_eq_of_wt_lb K L hℓ hμ hr hk hkle hdim hwt_lb_code
  refine ⟨hcond1, ?_⟩
  intro u Γ hu hΓ_card; by_contra hne_bot
  obtain ⟨x, hx_mem, hx_ne⟩ := (Submodule.ne_bot_iff _).mp hne_bot
  rcases Submodule.mem_inf.mp hx_mem with ⟨hx_u, hx_sup⟩
  obtain ⟨g, hg_mem, hg_sum⟩ := exists_sum_of_mem_finset_sup K L hx_sup
  let Γ' : Finset (Fin μ) := Γ.filter fun j ↦ g j ≠ 0
  have hu_not_Γ' : u ∉ Γ' := fun h ↦ hu (Finset.mem_filter.mp h).1
  have hΓ'_card : Γ'.card ≤ k - 1 :=
    (Finset.card_le_card (Finset.filter_subset _ Γ)).trans (by omega)
  have hx_sum' : ∑ j ∈ Γ', g j = x := by
    rw [← hg_sum, Finset.sum_filter]
    exact Finset.sum_congr rfl fun j _ ↦ by by_cases hj : g j = 0 <;> simp [hj]
  let i₀ : Fin ℓ := ⟨0, by omega⟩
  obtain ⟨P₀, hP₀_ne, hP₀_deg, hP₀_van⟩ := exists_twisted_annihilator_finset K L i₀ g Γ'
  have hP₀_x : evalTwistedQPoly K L (a i₀) P₀ x = 0 := by
    rw [← hx_sum', map_sum]; exact Finset.sum_eq_zero fun j hj ↦ hP₀_van j hj
  let dTerm : RankMetric.QPoly K L → Fin ℓ → Fin μ → ℕ := fun P i w ↦
    Module.finrank K
      (LinearMap.ker (evalTwistedQPoly K L (a i) P) ⊓ blockSubspace K L β w : Submodule K L)
  have hP₀_drop : P₀.natDegree + 1 ≤ kernelDrop K L a β P₀ := by
    have h1 : ∀ w ∈ insert u Γ', 1 ≤ dTerm P₀ i₀ w := fun w hw ↦ Nat.pos_of_ne_zero fun h0 ↦ by
      have hne_w : LinearMap.ker (evalTwistedQPoly K L (a i₀) P₀) ⊓ blockSubspace K L β w ≠ ⊥ := by
        rw [Submodule.ne_bot_iff]
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · exact ⟨x, ⟨LinearMap.mem_ker.mpr hP₀_x, hx_u⟩, hx_ne⟩
        · have hwΓ := Finset.mem_filter.mp hw'
          exact ⟨g w, ⟨LinearMap.mem_ker.mpr (hP₀_van w hw'), hg_mem w hwΓ.1⟩, hwΓ.2⟩
      exact hne_w (Submodule.finrank_eq_zero.mp h0)
    have hle_i₀ : Γ'.card + 1 ≤ ∑ w : Fin μ, dTerm P₀ i₀ w := by
      calc Γ'.card + 1 = ∑ _w ∈ insert u Γ', 1 := by simp [Finset.card_insert_of_notMem hu_not_Γ']
        _ ≤ ∑ w ∈ insert u Γ', dTerm P₀ i₀ w := Finset.sum_le_sum h1
        _ ≤ ∑ w : Fin μ, dTerm P₀ i₀ w := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    have hle_drop : ∑ w : Fin μ, dTerm P₀ i₀ w ≤ kernelDrop K L a β P₀ := by
      rw [kernelDrop]
      exact Finset.single_le_sum (f := fun i : Fin ℓ ↦ ∑ w : Fin μ, dTerm P₀ i w)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
    omega
  have hclimb : ∀ m : ℕ, ∀ P : RankMetric.QPoly K L,
      P ≠ 0 → P.natDegree ≤ k - 1 → P.natDegree + 1 ≤ kernelDrop K L a β P →
      k - kernelDrop K L a β P ≤ m →
      ∃ P' : RankMetric.QPoly K L, P' ≠ 0 ∧ P'.natDegree ≤ k - 1 ∧ k ≤ kernelDrop K L a β P' := by
    intro m; induction m with
    | zero => intro P hP_ne hP_deg _ hm0; exact ⟨P, hP_ne, hP_deg, by omega⟩
    | succ m ih =>
      intro P hP_ne hP_deg hP_drop hm
      by_cases hdone : k ≤ kernelDrop K L a β P
      · exact ⟨P, hP_ne, hP_deg, hdone⟩
      push Not at hdone
      have htotal_H : ∑ _i : Fin ℓ, ∑ w : Fin μ, Module.finrank K (blockSubspace K L β w) =
          ℓ * μ * r := by simp [hcond1, mul_assoc]
      have hstrict : ∃ i : Fin ℓ, ∃ w : Fin μ,
          dTerm P i w < Module.finrank K (blockSubspace K L β w) := by
        by_contra hnot; push Not at hnot
        have hge : ℓ * μ * r ≤ kernelDrop K L a β P := by
          rw [← htotal_H, kernelDrop]
          exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun w _ ↦ hnot i w
        omega
      rcases hstrict with ⟨i₁, w₁, hlt_dim⟩
      have hnot_le : ¬ (blockSubspace K L β w₁ ≤
          LinearMap.ker (evalTwistedQPoly K L (a i₁) P)) := fun hle ↦ by
        dsimp only [dTerm] at hlt_dim
        rw [inf_eq_right.mpr hle] at hlt_dim; exact lt_irrefl _ hlt_dim
      rw [IsConcreteLE.not_le_iff_exists] at hnot_le
      rcases hnot_le with ⟨y, hy_H, hy_not_ker⟩
      obtain ⟨P₁, hP₁_ne, hP₁_deg, hP₁_ker, hP₁_y⟩ :=
        exists_twisted_annihilator_step K L i₁ hP_ne y
      have hdrop_mono : ∀ i w, dTerm P i w ≤ dTerm P₁ i w :=
        fun i w ↦ Submodule.finrank_mono (inf_le_inf_right _ (hP₁_ker i))
      have hdrop_strict : dTerm P i₁ w₁ + 1 ≤ dTerm P₁ i₁ w₁ := by
        refine Submodule.finrank_lt_finrank_of_lt
          (lt_of_le_of_ne (inf_le_inf_right _ (hP₁_ker i₁)) fun heq ↦ ?_)
        have hy1 : y ∈ LinearMap.ker (evalTwistedQPoly K L (a i₁) P₁) ⊓ blockSubspace K L β w₁ :=
          ⟨LinearMap.mem_ker.mpr hP₁_y, hy_H⟩
        rw [← heq] at hy1; exact hy_not_ker hy1.1
      have hdrop_step : kernelDrop K L a β P + 1 ≤ kernelDrop K L a β P₁ := by
        have hrow_strict : (∑ w : Fin μ, dTerm P i₁ w) + 1 ≤ ∑ w : Fin μ, dTerm P₁ i₁ w := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w₁),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ w₁)]
          have hrest := Finset.sum_le_sum (s := Finset.univ.erase w₁) fun w _ ↦ hdrop_mono i₁ w
          omega
        change (∑ i : Fin ℓ, ∑ w : Fin μ, dTerm P i w) + 1 ≤ ∑ i : Fin ℓ, ∑ w : Fin μ, dTerm P₁ i w
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ i₁)]
        have hrest_i := Finset.sum_le_sum (s := Finset.univ.erase i₁) fun i _ ↦
          Finset.sum_le_sum (s := Finset.univ) fun w _ ↦ hdrop_mono i w
        omega
      exact ih P₁ hP₁_ne (by omega) (by omega) (by omega)
  obtain ⟨Pstar, hPstar_ne, hPstar_deg, hPstar_drop⟩ :=
    hclimb (k - kernelDrop K L a β P₀) P₀ hP₀_ne (by omega) hP₀_drop le_rfl
  let f : Fin k → L := fun s ↦ TauCeti.OreExtension.coeff Pstar (s : ℕ)
  have hf_poly : polyOfVec K L f = Pstar := by
    ext n; rw [coeff_polyOfVec]; split_ifs with hn
    · rfl
    · exact (TauCeti.OreExtension.coeff_eq_zero_of_natDegree_lt (by omega)).symm
  have hf_ne : f ≠ 0 := fun h0 ↦
    hPstar_ne (by rw [← hf_poly, h0, (polyOfVec_eq_zero_iff K L 0).mpr rfl])
  have hc_mem : f ᵥ* extendedMooreMatrix K L k a β ∈ extendedMooreCode K L k a β := by
    rw [extendedMooreCode_def, Matrix.mem_generatedBy_iff]; exact ⟨f, rfl⟩
  have hc_ne : f ᵥ* extendedMooreMatrix K L k a β ≠ 0 := fun h0 ↦
    hf_ne (funext fun s ↦ Fintype.linearIndependent_iff.mp hli f (by
      ext p; simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
        congrFun h0 p) s)
  have hwt_add := blockSumRankWeight_add_kernelDrop K L a β hcond1 f
  rw [hf_poly] at hwt_add
  have hlb := hwt_lb_code _ hc_mem hc_ne
  omega

/-- **Theorem 2** (`\label{th extended moore matrix is msrd sufficient}`, `main.tex:256-269`):
$\mathcal{C}_k(\mathbf{a}, \boldsymbol\beta)$ is a $k$-dimensional MSRD code over $K$ for the
length partition $(\ell \mu, r)$ if and only if Conditions 1 and 2 (`MooreMSRDConditions`) hold. -/
theorem isBlockMSRD_extendedMooreCode_iff [Finite L] {ℓ μ r k : ℕ}
    (hℓ : 1 ≤ ℓ) (hμ : 1 ≤ μ) (hr : 1 ≤ r) (hk : 1 ≤ k) (hkle : k ≤ ℓ * μ * r)
    {a : Fin ℓ → L} (ha_ne : ∀ i, a i ≠ 0)
    (ha_norm : Function.Injective fun i ↦ fieldNorm K L (a i))
    {β : Fin μ × Fin r → L} :
    (Module.finrank L (extendedMooreCode K L k a β) = k ∧
      IsBlockMSRD K L ℓ μ r (extendedMooreCode K L k a β)) ↔
      MooreMSRDConditions K L k β :=
  ⟨fun ⟨hdim, hmsrd⟩ ↦ mooreMSRDConditions_of_isBlockMSRD_extendedMooreCode K L hℓ hμ hr hk hkle
      hdim hmsrd,
   fun hcond ↦ ⟨finrank_extendedMooreCode_of_mooreMSRDConditions K L hk hkle ha_ne ha_norm hcond,
      isBlockMSRD_extendedMooreCode_of_mooreMSRDConditions K L hk hkle ha_ne ha_norm hcond⟩⟩

end TheoremTwo

/-! ### Part 4: Inclusion Lattice and Lemma 1 -/

section InclusionLattice

variable (K L : Type*) [Field L] [Fintype K]

/-- Monotonicity of `extendedMooreCode` in the dimension parameter $k$. -/
theorem extendedMooreCode_mono {ℓ μ r k₁ k₂ : ℕ} (a : Fin ℓ → L) (β : Fin μ × Fin r → L)
    (hk : k₁ ≤ k₂) :
    extendedMooreCode K L k₁ a β ≤ extendedMooreCode K L k₂ a β := by
  rw [extendedMooreCode_def, extendedMooreCode_def, Matrix.generatedBy_le_iff]; intro s
  have hrow : (extendedMooreMatrix K L k₁ a β).row s =
      (extendedMooreMatrix K L k₂ a β).row (Fin.castLE hk s) := by ext ⟨⟨i, u⟩, v⟩; simp
  rw [hrow]; exact Matrix.row_mem_generatedBy _ _

/-- Inclusion $\mathcal{D}_{k - 1}(\mathbf{a}, \boldsymbol\beta) \le
\mathcal{C}_k(\mathbf{a}, \boldsymbol\beta)$ (`main.tex:283-289`). -/
theorem shiftedMooreCode_le_extendedMooreCode {ℓ μ r k : ℕ} (a : Fin ℓ → L)
    (β : Fin μ × Fin r → L) (hk : 1 ≤ k) :
    shiftedMooreCode K L (k - 1) a β ≤ extendedMooreCode K L k a β := by
  rw [shiftedMooreCode_def, extendedMooreCode_def, Matrix.generatedBy_le_iff]; intro s
  have hrow : (shiftedMooreMatrix K L (k - 1) a β).row s =
      (extendedMooreMatrix K L k a β).row ⟨(s : ℕ) + 1, by omega⟩ := by ext ⟨⟨i, u⟩, v⟩; simp
  rw [hrow]; exact Matrix.row_mem_generatedBy _ _

/-- Inclusion $\mathcal{D}_{k - 2}(\mathbf{a}, \boldsymbol\beta) \le
\mathcal{C}_{k - 1}(\mathbf{a}, \boldsymbol\beta)$ (`main.tex:283-289`). -/
theorem shiftedMooreCode_le_extendedMooreCode_pred {ℓ μ r k : ℕ} (a : Fin ℓ → L)
    (β : Fin μ × Fin r → L) (hk : 2 ≤ k) :
    shiftedMooreCode K L (k - 2) a β ≤ extendedMooreCode K L (k - 1) a β := by
  simpa [Nat.sub_sub] using shiftedMooreCode_le_extendedMooreCode K L a β (k := k - 1) (by omega)

/-- Monotonicity of `shiftedMooreCode` in the dimension parameter $k$. -/
theorem shiftedMooreCode_mono {ℓ μ r k₁ k₂ : ℕ} (a : Fin ℓ → L) (β : Fin μ × Fin r → L)
    (hk : k₁ ≤ k₂) :
    shiftedMooreCode K L k₁ a β ≤ shiftedMooreCode K L k₂ a β := by
  rw [shiftedMooreCode_def, shiftedMooreCode_def, Matrix.generatedBy_le_iff]; intro s
  have hrow : (shiftedMooreMatrix K L k₁ a β).row s =
      (shiftedMooreMatrix K L k₂ a β).row (Fin.castLE hk s) := by ext ⟨⟨i, u⟩, v⟩; simp
  rw [hrow]; exact Matrix.row_mem_generatedBy _ _

/-- Lattice join $\mathcal{C}_{k - 1} \sqcup \mathcal{D}_{k - 1} = \mathcal{C}_k$ for $k \ge 2$
(`main.tex:283-289`). -/
theorem extendedMooreCode_sup_shiftedMooreCode {ℓ μ r k : ℕ} (a : Fin ℓ → L)
    (β : Fin μ × Fin r → L) (hk : 2 ≤ k) :
    extendedMooreCode K L (k - 1) a β ⊔ shiftedMooreCode K L (k - 1) a β =
      extendedMooreCode K L k a β := by
  refine le_antisymm (sup_le (extendedMooreCode_mono K L a β (by omega))
    (shiftedMooreCode_le_extendedMooreCode K L a β (by omega))) ?_
  rw [extendedMooreCode_def, Matrix.generatedBy_le_iff]; intro s
  by_cases hs : (s : ℕ) < k - 1
  · refine Submodule.mem_sup_left ?_
    have hrow : (extendedMooreMatrix K L k a β).row s =
        (extendedMooreMatrix K L (k - 1) a β).row ⟨(s : ℕ), hs⟩ := by ext ⟨⟨i, u⟩, v⟩; simp
    rw [hrow, extendedMooreCode_def]; exact Matrix.row_mem_generatedBy _ _
  · refine Submodule.mem_sup_right ?_
    have hs_eq : (s : ℕ) = (k - 2) + 1 := by omega
    have hrow : (extendedMooreMatrix K L k a β).row s =
        (shiftedMooreMatrix K L (k - 1) a β).row ⟨k - 2, by omega⟩ := by
      ext ⟨⟨i, u⟩, v⟩; simp [hs_eq]
    rw [hrow, shiftedMooreCode_def]; exact Matrix.row_mem_generatedBy _ _

/-- Lattice meet $\mathcal{C}_{k - 1} \sqcap \mathcal{D}_{k - 1} = \mathcal{D}_{k - 2}$ for
$k \ge 2$ when the rows of $M_k(\mathbf{a}, \boldsymbol\beta)$ are $L$-linearly independent
(`main.tex:283-289`). -/
theorem extendedMooreCode_inf_shiftedMooreCode {ℓ μ r k : ℕ} (a : Fin ℓ → L)
    (β : Fin μ × Fin r → L) (hk : 2 ≤ k)
    (hli : LinearIndependent L (extendedMooreMatrix K L k a β).row) :
    extendedMooreCode K L (k - 1) a β ⊓ shiftedMooreCode K L (k - 1) a β =
      shiftedMooreCode K L (k - 2) a β := by
  refine le_antisymm ?_ (le_inf (shiftedMooreCode_le_extendedMooreCode_pred K L a β hk)
    (shiftedMooreCode_mono K L a β (by omega)))
  intro x hx; rcases Submodule.mem_inf.mp hx with ⟨hxC, hxD⟩
  rw [extendedMooreCode_def, Matrix.mem_generatedBy_iff] at hxC
  rw [shiftedMooreCode_def, Matrix.mem_generatedBy_iff] at hxD
  rcases hxC with ⟨f, rfl⟩; rcases hxD with ⟨g, hg⟩
  let f' : Fin k → L := fun s ↦ if h : (s : ℕ) < k - 1 then f ⟨(s : ℕ), h⟩ else 0
  let g' : Fin k → L := fun s ↦ if h : 0 < (s : ℕ) then g ⟨(s : ℕ) - 1, by omega⟩ else 0
  have hf'_eq :
      f' ᵥ* extendedMooreMatrix K L k a β = f ᵥ* extendedMooreMatrix K L (k - 1) a β := by
    ext ⟨⟨i, u⟩, v⟩; simp only [Matrix.vecMul, dotProduct, extendedMooreMatrix_apply]
    rw [← Finset.sum_subset (Finset.subset_univ
      (Finset.univ.image (Fin.castLE (by omega : k - 1 ≤ k))))]
    · rw [Finset.sum_image fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)]
      exact Finset.sum_congr rfl fun s _ ↦ by simp [f', s.isLt]
    · intro s _ hs
      have hge : ¬ (s : ℕ) < k - 1 := fun hlt ↦
        hs (Finset.mem_image.mpr ⟨⟨(s : ℕ), hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      simp [f', hge]
  have hg'_eq :
      g' ᵥ* extendedMooreMatrix K L k a β = g ᵥ* shiftedMooreMatrix K L (k - 1) a β := by
    ext ⟨⟨i, u⟩, v⟩
    simp only [Matrix.vecMul, dotProduct, extendedMooreMatrix_apply, shiftedMooreMatrix_apply]
    let emb : Fin (k - 1) → Fin k := fun s ↦ ⟨(s : ℕ) + 1, by omega⟩
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
    · rw [Finset.sum_image fun _ _ _ _ h ↦
        Fin.ext (by have := congrArg Fin.val h; dsimp [emb] at this; omega)]
      exact Finset.sum_congr rfl fun s _ ↦ by simp [g', emb]
    · intro s _ hs
      have h0 : ¬ 0 < (s : ℕ) := fun hpos ↦
        hs (Finset.mem_image.mpr ⟨⟨(s : ℕ) - 1, by omega⟩, Finset.mem_univ _,
          Fin.ext (by simp [emb]; omega)⟩)
      simp [g', h0]
  have hfg' : f' = g' := by
    have hzero : ∑ s : Fin k, (f' s - g' s) • (extendedMooreMatrix K L k a β).row s = 0 := by
      ext p
      have hsub := sub_eq_zero.mpr (congrFun (hf'_eq.trans (hg.symm.trans hg'_eq.symm)) p)
      simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        sub_mul, Finset.sum_sub_distrib] using hsub
    ext s; exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli (fun t ↦ f' t - g' t) hzero s)
  have hglast : g ⟨k - 2, by omega⟩ = 0 := by
    have hlast := congrFun hfg' ⟨k - 1, by omega⟩
    simp only [f', g', lt_irrefl, dite_false] at hlast
    split_ifs at hlast with hpos
    · have hidx : (⟨k - 1 - 1, by omega⟩ : Fin (k - 1)) = ⟨k - 2, by omega⟩ :=
        Fin.ext (show k - 1 - 1 = k - 2 by omega)
      rw [hidx] at hlast; exact hlast.symm
    · omega
  rw [shiftedMooreCode_def, Matrix.mem_generatedBy_iff]
  refine ⟨fun s : Fin (k - 2) ↦ g ⟨(s : ℕ), by omega⟩, ?_⟩
  rw [← hg]; ext ⟨⟨i, u⟩, v⟩; simp only [Matrix.vecMul, dotProduct, shiftedMooreMatrix_apply]
  let emb₂ : Fin (k - 2) → Fin (k - 1) := Fin.castLE (by omega)
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb₂))]
  · rw [Finset.sum_image fun _ _ _ _ h ↦ Fin.ext (by simpa [emb₂] using congrArg Fin.val h)]; rfl
  · intro s _ hs
    have hs_eq : s = ⟨k - 2, by omega⟩ := by
      apply Fin.ext; dsimp only; by_contra hne
      exact hs (Finset.mem_image.mpr ⟨⟨(s : ℕ), by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    rw [hs_eq, hglast, zero_mul]

end InclusionLattice

section LemmaOne

variable (K L : Type*) [Field K] [Field L] [Algebra K L] [Fintype K] [Finite L]

/-- Scoped inverse-pair instance for the $K$-Frobenius automorphism on a finite field $L$. -/
scoped instance instRingHomInvPairFrobenius :
    RingHomInvPair (FiniteField.frobeniusAlgHom K L).toRingHom
      (FiniteField.frobeniusAlgEquivOfAlgebraic K L).symm.toRingHom where
  comp_eq := by ext x; exact (FiniteField.frobeniusAlgEquivOfAlgebraic K L).symm_apply_apply x
  comp_eq₂ := by ext x; exact (FiniteField.frobeniusAlgEquivOfAlgebraic K L).apply_symm_apply x

/-- Scoped reverse inverse-pair instance for $K$-Frobenius on a finite field $L$. -/
scoped instance instRingHomInvPairFrobeniusSymm :
    RingHomInvPair (FiniteField.frobeniusAlgEquivOfAlgebraic K L).symm.toRingHom
      (FiniteField.frobeniusAlgHom K L).toRingHom where
  comp_eq := by ext x; exact (FiniteField.frobeniusAlgEquivOfAlgebraic K L).apply_symm_apply x
  comp_eq₂ := by ext x; exact (FiniteField.frobeniusAlgEquivOfAlgebraic K L).symm_apply_apply x

/-- The $\sigma$-semilinear shift isometry
$\phi(c)_{(i, u), v} = c_{(i, u), v}^q \cdot a_i$ of Lemma 1 (`main.tex:302-304`), where
$\sigma = \mathrm{FiniteField.frobeniusAlgHom}\ K\ L$. -/
def semilinearShiftEquiv {ℓ μ r : ℕ} (a : Fin ℓ → L) (ha_ne : ∀ i, a i ≠ 0) :
    ((Fin ℓ × Fin μ) × Fin r → L) ≃ₛₗ[(FiniteField.frobeniusAlgHom K L).toRingHom]
      ((Fin ℓ × Fin μ) × Fin r → L) where
  toFun c p := c p ^ Fintype.card K * a p.1.1
  invFun c p := (FiniteField.frobeniusAlgEquivOfAlgebraic K L).symm (c p * (a p.1.1)⁻¹)
  map_add' c₁ c₂ := by
    ext p
    have hadd : (c₁ p + c₂ p) ^ Fintype.card K =
        c₁ p ^ Fintype.card K + c₂ p ^ Fintype.card K := by
      simpa [FiniteField.coe_frobeniusAlgHom] using
        map_add (FiniteField.frobeniusAlgHom K L) (c₁ p) (c₂ p)
    rw [Pi.add_apply, hadd, add_mul]; rfl
  map_smul' r c := by
    ext p
    change (r * c p) ^ Fintype.card K * a p.1.1 =
      (FiniteField.frobeniusAlgHom K L r) * (c p ^ Fintype.card K * a p.1.1)
    rw [mul_pow, mul_assoc]; rfl
  left_inv c := by
    ext p; dsimp only; rw [mul_inv_cancel_right₀ (ha_ne p.1.1)]
    exact (FiniteField.frobeniusAlgEquivOfAlgebraic K L).symm_apply_apply (c p)
  right_inv c := by
    ext p
    change ((FiniteField.frobeniusAlgEquivOfAlgebraic K L)
      ((FiniteField.frobeniusAlgEquivOfAlgebraic K L).symm (c p * (a p.1.1)⁻¹))) * a p.1.1 = c p
    rw [AlgEquiv.apply_symm_apply, inv_mul_cancel_right₀ (ha_ne p.1.1)]

/-- Entry formula for `semilinearShiftEquiv`. -/
@[simp]
theorem semilinearShiftEquiv_apply {ℓ μ r : ℕ} (a : Fin ℓ → L) (ha_ne : ∀ i, a i ≠ 0)
    (c : (Fin ℓ × Fin μ) × Fin r → L) (p : (Fin ℓ × Fin μ) × Fin r) :
    semilinearShiftEquiv K L a ha_ne c p = c p ^ Fintype.card K * a p.1.1 := by rfl

/-- `semilinearShiftEquiv` is an isometry for `blockSumRankWeight` (`main.tex:302-304`). -/
theorem blockSumRankWeight_semilinearShiftEquiv {ℓ μ r : ℕ} (a : Fin ℓ → L) (ha_ne : ∀ i, a i ≠ 0)
    (c : (Fin ℓ × Fin μ) × Fin r → L) :
    blockSumRankWeight K L ℓ μ r (semilinearShiftEquiv K L a ha_ne c) =
      blockSumRankWeight K L ℓ μ r c := by
  rw [blockSumRankWeight_apply, blockSumRankWeight_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  let ψ : L ≃ₗ[K] L :=
    { toFun := fun x ↦ x ^ Fintype.card K * a p.1
      invFun := fun y ↦ (FiniteField.frobeniusAlgEquivOfAlgebraic K L).symm (y * (a p.1)⁻¹)
      map_add' := fun x y ↦ by
        have hadd : (x + y) ^ Fintype.card K = x ^ Fintype.card K + y ^ Fintype.card K := by
          simpa [FiniteField.coe_frobeniusAlgHom] using
            map_add (FiniteField.frobeniusAlgHom K L) x y
        rw [hadd, add_mul]
      map_smul' := fun s x ↦ by
        simp only [Algebra.smul_def, RingHom.id_apply, mul_pow, ← map_pow, FiniteField.pow_card,
          mul_assoc]
      left_inv := fun x ↦ by
        dsimp only; rw [mul_inv_cancel_right₀ (ha_ne p.1)]
        exact (FiniteField.frobeniusAlgEquivOfAlgebraic K L).symm_apply_apply x
      right_inv := fun y ↦ by
        change (FiniteField.frobeniusAlgEquivOfAlgebraic K L)
          ((FiniteField.frobeniusAlgEquivOfAlgebraic K L).symm (y * (a p.1)⁻¹)) * a p.1 = y
        rw [AlgEquiv.apply_symm_apply, inv_mul_cancel_right₀ (ha_ne p.1)] }
  have hcol : RankMetric.colSupport K L
      (fun v : Fin r ↦ semilinearShiftEquiv K L a ha_ne c (p, v)) =
      Submodule.map ψ.toLinearMap (RankMetric.colSupport K L (fun v : Fin r ↦ c (p, v))) := by
    rw [RankMetric.colSupport_def, RankMetric.colSupport_def, Submodule.map_span,
      ← Set.range_comp]
    rfl
  rw [RankMetric.rankWeight_def, RankMetric.rankWeight_def, hcol]
  exact LinearEquiv.finrank_map_eq ψ _

/-- `semilinearShiftEquiv` maps each row of $M_k(\mathbf{a}, \boldsymbol\beta)$ to the
corresponding row of $M'_k(\mathbf{a}, \boldsymbol\beta)$ (`main.tex:296-299`). -/
theorem shiftedMooreMatrix_row_eq_semilinearShiftEquiv {ℓ μ r k : ℕ} (a : Fin ℓ → L)
    (ha_ne : ∀ i, a i ≠ 0) (β : Fin μ × Fin r → L) (s : Fin k) :
    (shiftedMooreMatrix K L k a β).row s =
      semilinearShiftEquiv K L a ha_ne ((extendedMooreMatrix K L k a β).row s) := by
  ext ⟨⟨i, u⟩, v⟩
  simp only [Matrix.row_apply, shiftedMooreMatrix_apply, semilinearShiftEquiv_apply,
    extendedMooreMatrix_apply]
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_succ, mul_assoc, ← pow_succ,
    mul_comm (qGeomSum _ _), ← qGeomSum_succ]

/-- `semilinearShiftEquiv` maps $\mathcal{C}_k(\mathbf{a}, \boldsymbol\beta)$ onto
$\mathcal{D}_k(\mathbf{a}, \boldsymbol\beta)$ (`main.tex:300-301`). -/
theorem map_extendedMooreCode_semilinearShiftEquiv {ℓ μ r k : ℕ} (a : Fin ℓ → L)
    (ha_ne : ∀ i, a i ≠ 0) (β : Fin μ × Fin r → L) :
    Submodule.map (semilinearShiftEquiv K L (μ := μ) (r := r) a ha_ne).toLinearMap
      (extendedMooreCode K L k a β) = shiftedMooreCode K L k a β := by
  rw [extendedMooreCode_def, shiftedMooreCode_def, Matrix.generatedBy_eq_span_rows,
    Matrix.generatedBy_eq_span_rows, LinearMap.map_span, ← Set.range_comp]
  congr 1; ext x
  simp only [Set.mem_range, Function.comp_apply, LinearEquiv.coe_toLinearMap]
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨s, (shiftedMooreMatrix_row_eq_semilinearShiftEquiv K L a ha_ne β s).trans hs⟩
  · rintro ⟨s, hs⟩
    exact ⟨s, (shiftedMooreMatrix_row_eq_semilinearShiftEquiv K L a ha_ne β s).symm.trans hs⟩

/-- $\mathcal{D}_k(\mathbf{a}, \boldsymbol\beta) = \bot$ if and only if
$\mathcal{C}_k(\mathbf{a}, \boldsymbol\beta) = \bot$. -/
theorem shiftedMooreCode_eq_bot_iff {ℓ μ r k : ℕ} (a : Fin ℓ → L) (ha_ne : ∀ i, a i ≠ 0)
    (β : Fin μ × Fin r → L) :
    shiftedMooreCode K L k a β = ⊥ ↔ extendedMooreCode K L k a β = ⊥ := by
  let φ := semilinearShiftEquiv K L (μ := μ) (r := r) a ha_ne
  rw [← map_extendedMooreCode_semilinearShiftEquiv K L a ha_ne β]
  constructor
  · intro h; rw [eq_bot_iff]; intro c hc
    have hmem : φ c ∈ Submodule.map φ.toLinearMap (extendedMooreCode K L k a β) := ⟨c, hc, rfl⟩
    rw [h, Submodule.mem_bot] at hmem; exact φ.injective (hmem.trans (map_zero φ).symm)
  · intro h; rw [h, Submodule.map_bot]

/-- $\mathcal{D}_k(\mathbf{a}, \boldsymbol\beta)$ and
$\mathcal{C}_k(\mathbf{a}, \boldsymbol\beta)$ have the same $L$-dimension (`main.tex:300-304`). -/
theorem finrank_shiftedMooreCode_eq {ℓ μ r k : ℕ} (a : Fin ℓ → L) (ha_ne : ∀ i, a i ≠ 0)
    (β : Fin μ × Fin r → L) :
    Module.finrank L (shiftedMooreCode K L k a β) =
      Module.finrank L (extendedMooreCode K L k a β) := by
  classical
  let _ : Fintype L := Fintype.ofFinite L
  let φ := semilinearShiftEquiv K L (μ := μ) (r := r) a ha_ne
  let e : extendedMooreCode K L k a β ≃ shiftedMooreCode K L k a β :=
    { toFun := fun ⟨c, hc⟩ ↦ ⟨φ c, by
        rw [← map_extendedMooreCode_semilinearShiftEquiv K L a ha_ne β]; exact ⟨c, hc, rfl⟩⟩
      invFun := fun ⟨d, hd⟩ ↦ ⟨φ.symm d, by
        rw [← map_extendedMooreCode_semilinearShiftEquiv K L a ha_ne β] at hd
        rcases hd with ⟨c, hc, rfl⟩
        change φ.symm (φ c) ∈ extendedMooreCode K L k a β; rw [φ.symm_apply_apply]; exact hc⟩
      left_inv := fun ⟨c, _⟩ ↦ Subtype.ext (φ.symm_apply_apply c)
      right_inv := fun ⟨d, _⟩ ↦ Subtype.ext (φ.apply_symm_apply d) }
  have hcard : Fintype.card (shiftedMooreCode K L k a β) =
      Fintype.card (extendedMooreCode K L k a β) := (Fintype.card_congr e).symm
  rw [Module.card_eq_pow_finrank (K := L) (V := shiftedMooreCode K L k a β),
    Module.card_eq_pow_finrank (K := L) (V := extendedMooreCode K L k a β)] at hcard
  exact Nat.pow_right_injective (Fintype.one_lt_card (α := L)) hcard

/-- $\mathcal{D}_k(\mathbf{a}, \boldsymbol\beta)$ and
$\mathcal{C}_k(\mathbf{a}, \boldsymbol\beta)$ have the same minimum block sum-rank weight
(`main.tex:302-304`). -/
theorem minWeight_shiftedMooreCode_eq {ℓ μ r k : ℕ} (a : Fin ℓ → L) (ha_ne : ∀ i, a i ≠ 0)
    (β : Fin μ × Fin r → L) :
    minWeight (blockSumRankWeight K L ℓ μ r) (shiftedMooreCode K L k a β) =
      minWeight (blockSumRankWeight K L ℓ μ r) (extendedMooreCode K L k a β) := by
  let φ := semilinearShiftEquiv K L (μ := μ) (r := r) a ha_ne
  rw [minWeight_def, minWeight_def]; congr 1; ext d
  constructor
  · rintro ⟨y, hy, hy0, rfl⟩
    rw [← map_extendedMooreCode_semilinearShiftEquiv K L a ha_ne β] at hy
    rcases hy with ⟨c, hc, rfl⟩
    exact ⟨c, hc, fun h0 ↦ hy0 (by subst h0; exact map_zero _),
      (blockSumRankWeight_semilinearShiftEquiv K L a ha_ne c).symm⟩
  · rintro ⟨c, hc, hc0, rfl⟩
    have hmem : φ c ∈ shiftedMooreCode K L k a β := by
      rw [← map_extendedMooreCode_semilinearShiftEquiv K L a ha_ne β]; exact ⟨c, hc, rfl⟩
    exact ⟨φ c, hmem, fun h0 ↦ hc0 (φ.injective (h0.trans (map_zero φ).symm)),
      blockSumRankWeight_semilinearShiftEquiv K L a ha_ne c⟩

/-- **Lemma 1** (`\label{lemma for doubly extended lin RS codes}`, `main.tex:292-305`):
$\mathcal{C}_k(\mathbf{a}, \boldsymbol\beta)$ is MSRD over $K$ for the length partition
$(\ell \mu, r)$ if and only if $\mathcal{D}_k(\mathbf{a}, \boldsymbol\beta)$ is. -/
theorem isBlockMSRD_extendedMooreCode_iff_shiftedMooreCode {ℓ μ r k : ℕ} (a : Fin ℓ → L)
    (ha_ne : ∀ i, a i ≠ 0) (β : Fin μ × Fin r → L) :
    IsBlockMSRD K L ℓ μ r (extendedMooreCode K L k a β) ↔
      IsBlockMSRD K L ℓ μ r (shiftedMooreCode K L k a β) := by
  rw [isBlockMSRD_iff, isBlockMSRD_iff, attainsSingletonBound_iff, attainsSingletonBound_iff,
    ne_eq, ne_eq, shiftedMooreCode_eq_bot_iff K L a ha_ne β,
    finrank_shiftedMooreCode_eq K L a ha_ne β, minWeight_shiftedMooreCode_eq K L a ha_ne β]

end LemmaOne

end Papers.arxiv_2212_05528
