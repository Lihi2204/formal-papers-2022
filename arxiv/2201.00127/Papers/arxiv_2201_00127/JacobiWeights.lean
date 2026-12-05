module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santanu Mondal, Krishnendu Paul, Shameek
   Paul, "Extremal sequences related to the Jacobi symbol", arXiv:2201.00127,
   https://arxiv.org/abs/2201.00127. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.WeightedZeroSum.Units
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# Jacobi Symbol Weight Sets $S(n)$ and $L(n; p)$ over $\mathbb{Z}/n\mathbb{Z}$

Theory of the Jacobi symbol on $\mathbb{Z}/n\mathbb{Z}$, canonical prime-power component projections
$x^{(p)} \in \mathbb{Z}/p^{v_p(n)}\mathbb{Z}$, and the two Jacobi-symbol unit weight sets studied by
Mondal, Paul, and Paul (`arXiv:2201.00127`):
* $S(n) = \{x \in U(n) : (x / n) = 1\}$ (`jacobiOneSet`), its unit-subgroup structure and
  index-two dichotomy (`jacobiOneSubgroup`), its coincidence with $U(p)^2$ modulo primes, and
  surjectivity of natural reduction onto $U(n / d)$ for coprime non-square divisors $d \mid n$;
* $L(n; p) = \{a \in U(n) : (a / n) = (a / p)\}$ (`jacobiEqPrimeSet`) for prime divisors
  $p \mid n$, its unit-subgroup structure and index-two dichotomy (`jacobiEqPrimeSubgroup`),
  natural-map inclusions from $S(n / p)$ and $U(p')$, Chinese Remainder characterization and
  weighted zero-sum decoupling on odd squarefree moduli, and natural-map surjectivity onto
  $U(n / p)$ when $n = p' p q$ is a product of three distinct odd primes.

## Main declarations

* **Jacobi symbol on $\mathbb{Z}/n\mathbb{Z}$ and prime-power projection**:
  `jacobiSym`, `jacobiSym_intCast`, `jacobiSym_natCast`, `jacobiSym_one`,
  `jacobiSym_mul`, `jacobiSym_pow`, `jacobiSym_inv`,
  `jacobiSym_eq_one_or_neg_one_of_mem_unitSet`, `jacobiSym_mul_mod`,
  `jacobiSym_prime_eq_legendreSym`, `jacobiUnitsHom`, `primePartHom`,
  `primePartHom_eq_castHom_of_squarefree`,
  `isWeightedZeroSumSeq_unitSet_map_primePartHom_iff_of_squarefree`.
* **Jacobi-one weight set $S(n)$**:
  `jacobiOneSet`, `unitSquareSet_subset_jacobiOneSet`, `mul_mem_jacobiOneSet`,
  `inv_mem_jacobiOneSet`, `zero_mem_jacobiOneSet_iff`,
  `neg_one_mem_jacobiOneSet_iff`,
  `exists_mem_unitSet_jacobiSym_eq_neg_one_of_not_isSquare`,
  `jacobiOneSet_eq_unitSet_iff_isSquare`, `jacobiOneSubgroup`,
  `index_jacobiOneSubgroup_of_not_isSquare`, `jacobiOneSet_prime_eq_unitSquareSet`,
  `unitSet_subset_image_jacobiOneSet`.
* **Prime-relative Jacobi weight set $L(n; p)$**:
  `jacobiEqPrimeSet`, `mem_jacobiEqPrimeSet_iff_castHom`, `one_mem_jacobiEqPrimeSet`,
  `mul_mem_jacobiEqPrimeSet`, `inv_mem_jacobiEqPrimeSet`, `jacobiEqPrimeSet_self`,
  `zero_mem_jacobiEqPrimeSet_iff`, `image_castHom_jacobiEqPrimeSet_subset_jacobiOneSet`,
  `jacobiEqPrimeSet_eq_unitSet_iff`, `isSquare_div_prime_iff_odd_factorization`,
  `jacobiEqPrimeSet_eq_unitSet_iff_odd_factorization`, `jacobiEqPrimeSubgroup`,
  `index_jacobiEqPrimeSubgroup_of_not_isSquare`,
  `jacobiOneSet_subset_image_jacobiEqPrimeSet`,
  `unitSet_subset_image_jacobiEqPrimeSet`,
  `mem_jacobiEqPrimeSet_iff_castHom_and_castHom`,
  `prod_jacobiOneSet_subset_image_chineseRemainderUnits`,
  `prod_jacobiOneSet_subset_image_jacobiEqPrimeSet_units`,
  `isWeightedZeroSumSeq_jacobiEqPrimeSet_iff`,
  `unitSet_subset_image_jacobiEqPrimeSet_of_mul_three_primes`,
  `jacobiWeights_composite_witness`.

## Source correspondence

Sections 1, 2, 5, and 6 of `main.tex` (`arXiv:2201.00127`):
* Section  (p. 2, prime-power component $x^{(p)}$ and sequence $S^{(p)}$) —
  `primePartHom`, `primePartHom_eq_castHom_of_squarefree`,
  `isWeightedZeroSumSeq_unitSet_map_primePartHom_iff_of_squarefree`.
*  (Definition 2.1) and Remark 2.2 — `jacobiSym`, `jacobiOneSet`,
  `exists_mem_unitSet_jacobiSym_eq_neg_one_of_not_isSquare`,
  `jacobiOneSet_eq_unitSet_iff_isSquare`, `jacobiOneSubgroup`,
  `index_jacobiOneSubgroup_of_not_isSquare`, `jacobiOneSet_prime_eq_unitSquareSet`.
*  (Lemma 2.3) — `unitSet_subset_image_jacobiOneSet`.
*  (Definition 5.1) and Remark 5.2 — `jacobiEqPrimeSet`,
  `image_castHom_jacobiEqPrimeSet_subset_jacobiOneSet`,
  `jacobiEqPrimeSet_eq_unitSet_iff`, `isSquare_div_prime_iff_odd_factorization`,
  `jacobiEqPrimeSet_eq_unitSet_iff_odd_factorization`, `jacobiEqPrimeSubgroup`,
  `index_jacobiEqPrimeSubgroup_of_not_isSquare`.
*  (Lemma 5.3) — `jacobiOneSet_subset_image_jacobiEqPrimeSet`.
*  (Lemma 5.4) — `unitSet_subset_image_jacobiEqPrimeSet`.
*  (Lemma 5.5) and  (Observation 5.7) —
  `mem_jacobiEqPrimeSet_iff_castHom_and_castHom`,
  `prod_jacobiOneSet_subset_image_chineseRemainderUnits`,
  `prod_jacobiOneSet_subset_image_jacobiEqPrimeSet_units`,
  `isWeightedZeroSumSeq_jacobiEqPrimeSet_iff`.
*  (Lemma 6.3) —
  `unitSet_subset_image_jacobiEqPrimeSet_of_mul_three_primes`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_00127

open ZMod AddCommMonoid

private lemma exists_prime_odd_factorization {n : ℕ} (hn0 : n ≠ 0) (hsq : ¬ IsSquare n) :
    ∃ p : ℕ, p.Prime ∧ Odd (n.factorization p) := by
  revert hn0 hsq
  refine Nat.strong_induction_on n fun k ih hk0 hsq ↦ ?_
  have hk1 : 1 < k := (Nat.one_le_iff_ne_zero.mpr hk0).lt_of_ne' fun h1 ↦ hsq (h1 ▸ IsSquare.one)
  let p := k.minFac
  have hp : p.Prime := Nat.minFac_prime hk1.ne'
  by_cases hrodd : Odd (k.factorization p)
  · exact ⟨p, hp, hrodd⟩
  · obtain ⟨t, ht⟩ := Nat.not_odd_iff_even.mp hrodd
    have hk_eq := (Nat.ordProj_mul_ordCompl_eq_self k p).symm
    have hpr_sq : IsSquare (p ^ k.factorization p) := ⟨p ^ t, by rw [ht, pow_add]⟩
    have hm0 : ordCompl[p] k ≠ 0 := (Nat.ordCompl_pos p hk0).ne'
    have hr1 : 1 ≤ k.factorization p := (hp.dvd_iff_one_le_factorization hk0).mp (Nat.minFac_dvd k)
    have hmk : ordCompl[p] k < k := by
      conv_rhs => rw [hk_eq]
      exact lt_mul_of_one_lt_left (Nat.ordCompl_pos p hk0) (one_lt_pow₀ hp.one_lt (by omega))
    obtain ⟨q, hq, hq_odd⟩ := ih _ hmk hm0 fun hmsq ↦ hsq (hk_eq ▸ hpr_sq.mul hmsq)
    rw [Nat.factorization_ordCompl] at hq_odd
    have hqp : q ≠ p := fun h ↦ by simp [h] at hq_odd
    exact ⟨q, hq, by simpa [Finsupp.erase_ne hqp] using hq_odd⟩

private lemma isSquare_nat_iff_forall_prime_even_factorization {n : ℕ} (hn0 : n ≠ 0) :
    IsSquare n ↔ ∀ q : ℕ, q.Prime → Even (n.factorization q) := by
  refine ⟨fun ⟨k, hk⟩ q _ ↦ ?_, fun hall ↦ ?_⟩
  · subst hk
    have hk0 : k ≠ 0 := fun h0 ↦ hn0 (by simp [h0])
    rw [Nat.factorization_mul hk0 hk0, Finsupp.add_apply]
    exact ⟨k.factorization q, rfl⟩
  · by_contra hsq
    obtain ⟨p, hp, hr⟩ := exists_prime_odd_factorization hn0 hsq
    exact (Nat.not_even_iff_odd.mpr hr) (hall p hp)

private lemma coprime_div_of_squarefree {n d : ℕ} (hsq : Squarefree n) (hdvd : d ∣ n) :
    (n / d).Coprime d :=
  Nat.coprime_of_squarefree_mul ((Nat.div_mul_cancel hdvd).symm ▸ hsq)

private lemma exists_unit_castHom_eq_of_coprime_mul {n m₁ m₂ : ℕ} (hn : n = m₁ * m₂)
    (hcop : m₁.Coprime m₂) {hm₁ : m₁ ∣ n} {hm₂ : m₂ ∣ n} (u₁ : (ZMod m₁)ˣ) (u₂ : (ZMod m₂)ˣ) :
    ∃ u : (ZMod n)ˣ,
      ZMod.castHom hm₁ (ZMod m₁) (u : ZMod n) = (u₁ : ZMod m₁) ∧
        ZMod.castHom hm₂ (ZMod m₂) (u : ZMod n) = (u₂ : ZMod m₂) := by
  let u_prod : (ZMod (m₁ * m₂))ˣ := (chineseRemainderUnits hcop).symm (u₁, u₂)
  let e : ZMod (m₁ * m₂) ≃+* ZMod n := ZMod.ringEquivCongr hn.symm
  have hprod_eq : chineseRemainderUnits hcop u_prod = (u₁, u₂) :=
    (chineseRemainderUnits hcop).apply_symm_apply (u₁, u₂)
  refine ⟨Units.map e.toRingHom.toMonoidHom u_prod, ?_, ?_⟩
  · have hcomp : (ZMod.castHom hm₁ (ZMod m₁)).comp e.toRingHom =
        ZMod.castHom (dvd_mul_right m₁ m₂) (ZMod m₁) := RingHom.ext_zmod _ _
    have h1 : ZMod.castHom hm₁ (ZMod m₁) (e (u_prod : ZMod (m₁ * m₂))) =
        ZMod.castHom (dvd_mul_right m₁ m₂) (ZMod m₁) (u_prod : ZMod (m₁ * m₂)) :=
      RingHom.congr_fun hcomp (u_prod : ZMod (m₁ * m₂))
    have h2 := (fst_chineseRemainderUnits_val hcop (hm₁ := dvd_mul_right m₁ m₂) u_prod).symm
    exact h1.trans (h2.trans (congrArg (fun p ↦ (p.1 : ZMod m₁)) hprod_eq))
  · have hcomp : (ZMod.castHom hm₂ (ZMod m₂)).comp e.toRingHom =
        ZMod.castHom (dvd_mul_left m₂ m₁) (ZMod m₂) := RingHom.ext_zmod _ _
    have h1 : ZMod.castHom hm₂ (ZMod m₂) (e (u_prod : ZMod (m₁ * m₂))) =
        ZMod.castHom (dvd_mul_left m₂ m₁) (ZMod m₂) (u_prod : ZMod (m₁ * m₂)) :=
      RingHom.congr_fun hcomp (u_prod : ZMod (m₁ * m₂))
    have h2 := (snd_chineseRemainderUnits_val hcop (hm₂ := dvd_mul_left m₂ m₁) u_prod).symm
    exact h1.trans (h2.trans (congrArg (fun p ↦ (p.2 : ZMod m₂)) hprod_eq))

/-! ### 1. Jacobi symbol on $\mathbb{Z}/n\mathbb{Z}$ and prime-power projection -/

/-- The Jacobi symbol $(x / n) \in \mathbb{Z}$ of a residue class $x \in \mathbb{Z}/n\mathbb{Z}$,
defined via its canonical representative `x.val`. -/
def jacobiSym {n : ℕ} (x : ZMod n) : ℤ :=
  _root_.jacobiSym (x.val : ℤ) n

theorem jacobiSym_def {n : ℕ} (x : ZMod n) :
    jacobiSym x = _root_.jacobiSym (x.val : ℤ) n := by rfl

@[simp, grind =] theorem jacobiSym_intCast {n : ℕ} (z : ℤ) :
    jacobiSym (z : ZMod n) = _root_.jacobiSym z n := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [jacobiSym_def, _root_.jacobiSym.zero_right, _root_.jacobiSym.zero_right]
  · have : NeZero n := ⟨hn⟩
    rw [jacobiSym_def, ZMod.val_intCast, ← _root_.jacobiSym.mod_left]

@[simp] theorem jacobiSym_natCast {n : ℕ} (k : ℕ) :
    jacobiSym (k : ZMod n) = _root_.jacobiSym (k : ℤ) n := by
  simpa using jacobiSym_intCast (n := n) (k : ℤ)

@[simp] theorem jacobiSym_one {n : ℕ} : jacobiSym (1 : ZMod n) = 1 := by
  simpa using jacobiSym_intCast (n := n) 1

@[simp] theorem jacobiSym_mul {n : ℕ} (x y : ZMod n) :
    jacobiSym (x * y) = jacobiSym x * jacobiSym y := by
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
  obtain ⟨b, rfl⟩ := ZMod.intCast_surjective y
  rw [← Int.cast_mul, jacobiSym_intCast, jacobiSym_intCast, jacobiSym_intCast,
    _root_.jacobiSym.mul_left]

/-- Multiplicativity of `jacobiSym` under natural-number powers. -/
theorem jacobiSym_pow {n : ℕ} (x : ZMod n) (k : ℕ) :
    jacobiSym (x ^ k) = jacobiSym x ^ k := by
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
  rw [← Int.cast_pow, jacobiSym_intCast, jacobiSym_intCast, _root_.jacobiSym.pow_left]

/-- For every unit $x \in U(n)$, the Jacobi symbol $(x / n)$ equals $1$ or $-1$. -/
theorem jacobiSym_eq_one_or_neg_one_of_mem_unitSet {n : ℕ} {x : ZMod n} (hx : x ∈ unitSet n) :
    jacobiSym x = 1 ∨ jacobiSym x = -1 := by
  have hmul : jacobiSym x * jacobiSym x⁻¹ = 1 := by
    rw [← jacobiSym_mul, mul_inv_of_mem_unitSet hx, jacobiSym_one]
  exact Int.isUnit_iff.mp
    ⟨⟨jacobiSym x, jacobiSym x⁻¹, hmul,
      mul_comm (jacobiSym x) (jacobiSym x⁻¹) ▸ hmul⟩, rfl⟩

/-- Inversion invariance of `jacobiSym` on `ZMod.unitSet n`. -/
theorem jacobiSym_inv {n : ℕ} {x : ZMod n} (hx : x ∈ unitSet n) :
    jacobiSym x⁻¹ = jacobiSym x := by
  have hmul : jacobiSym x * jacobiSym x⁻¹ = 1 := by
    rw [← jacobiSym_mul, mul_inv_of_mem_unitSet hx, jacobiSym_one]
  rcases jacobiSym_eq_one_or_neg_one_of_mem_unitSet hx with h | h <;> rw [h] at hmul ⊢ <;> omega

/-- Every unit square has Jacobi symbol $1$. -/
theorem jacobiSym_sq_of_mem_unitSet {n : ℕ} {x : ZMod n} (hx : x ∈ unitSet n) :
    jacobiSym (x ^ 2) = 1 := by
  rw [jacobiSym_pow]
  rcases jacobiSym_eq_one_or_neg_one_of_mem_unitSet hx with h | h <;> simp [h]

/-- Multiplicativity of `jacobiSym` in the modulus across nonzero factors $n = m_1 m_2$. -/
theorem jacobiSym_mul_mod {n m₁ m₂ : ℕ} (hn : n = m₁ * m₂) (hm₁0 : m₁ ≠ 0) (hm₂0 : m₂ ≠ 0)
    {hm₁ : m₁ ∣ n} {hm₂ : m₂ ∣ n} (x : ZMod n) :
    jacobiSym x =
      jacobiSym (ZMod.castHom hm₁ (ZMod m₁) x) *
        jacobiSym (ZMod.castHom hm₂ (ZMod m₂) x) := by
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
  rw [map_intCast, map_intCast, jacobiSym_intCast, jacobiSym_intCast, jacobiSym_intCast, hn,
    _root_.jacobiSym.mul_right' z hm₁0 hm₂0]

/-- Prime-power modulus identity for `jacobiSym` along reduction modulo $p$. -/
theorem jacobiSym_prime_pow_mod {p r : ℕ} {hdiv : p ∣ p ^ r} (x : ZMod (p ^ r)) :
    jacobiSym x = jacobiSym (ZMod.castHom hdiv (ZMod p) x) ^ r := by
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
  rw [map_intCast, jacobiSym_intCast, jacobiSym_intCast, _root_.jacobiSym.pow_right]

/-- Modulo a prime $p$, `jacobiSym` coincides with the Legendre symbol `legendreSym p`. -/
theorem jacobiSym_prime_eq_legendreSym (p : ℕ) [Fact p.Prime] (x : ZMod p) :
    jacobiSym x = legendreSym p (x.val : ℤ) := by
  rw [jacobiSym_def, ← _root_.jacobiSym.legendreSym.to_jacobiSym]

/-- The group homomorphism $(\mathbb{Z}/n\mathbb{Z})^\times \to \mathbb{Z}^\times$ induced by the
Jacobi symbol. -/
def jacobiUnitsHom (n : ℕ) : (ZMod n)ˣ →* ℤˣ where
  toFun u :=
    { val := jacobiSym (u : ZMod n)
      inv := jacobiSym (↑u⁻¹ : ZMod n)
      val_inv := by rw [← jacobiSym_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        jacobiSym_one]
      inv_val := by rw [← jacobiSym_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        jacobiSym_one] }
  map_one' := Units.ext jacobiSym_one
  map_mul' u v := Units.ext (jacobiSym_mul (u : ZMod n) (v : ZMod n))

theorem jacobiUnitsHom_def (n : ℕ) (u : (ZMod n)ˣ) :
    (jacobiUnitsHom n u : ℤ) = jacobiSym (u : ZMod n) := by rfl

@[simp, grind =] theorem val_jacobiUnitsHom (n : ℕ) (u : (ZMod n)ˣ) :
    (jacobiUnitsHom n u : ℤ) = jacobiSym (u : ZMod n) := by rfl

/-- Canonical ring homomorphism $x \mapsto x^{(p)}$ projecting $\mathbb{Z}/n\mathbb{Z}$ onto its
$p$-primary component $\mathbb{Z}/p^{v_p(n)}\mathbb{Z}$ (with sequence pushforward
`S.map (primePartHom n p)`). -/
def primePartHom (n p : ℕ) : ZMod n →+* ZMod (p ^ n.factorization p) :=
  ZMod.castHom (Nat.ordProj_dvd n p) (ZMod (p ^ n.factorization p))

theorem primePartHom_def (n p : ℕ) :
    primePartHom n p = ZMod.castHom (Nat.ordProj_dvd n p) (ZMod (p ^ n.factorization p)) := by rfl

@[simp, grind =] theorem primePartHom_apply (n p : ℕ) (x : ZMod n) :
    primePartHom n p x = (x.cast : ZMod (p ^ n.factorization p)) := by rfl

/-- For a squarefree modulus $n$ and a prime divisor $p \mid n$ (where $v_p(n) = 1$), composing
`primePartHom n p` with the canonical congruence $\mathbb{Z}/p^{v_p(n)}\mathbb{Z} \simeq
\mathbb{Z}/p\mathbb{Z}$ yields `ZMod.castHom hdvd (ZMod p)`. -/
theorem primePartHom_eq_castHom_of_squarefree {n p : ℕ} (hsq : Squarefree n) (hp : p.Prime)
    (hdvd : p ∣ n) :
    (ZMod.ringEquivCongr
        (show p ^ n.factorization p = p by
          rw [Nat.factorization_eq_one_of_squarefree hsq hp hdvd, pow_one])).toRingHom.comp
      (primePartHom n p) = ZMod.castHom hdvd (ZMod p) :=
  RingHom.ext_zmod _ _

/-- Pointwise evaluation of `primePartHom_eq_castHom_of_squarefree`. -/
theorem ringEquivCongr_primePartHom_of_squarefree {n p : ℕ} (hsq : Squarefree n)
    (hp : p.Prime) (hdvd : p ∣ n) (x : ZMod n) :
    ZMod.ringEquivCongr
        (show p ^ n.factorization p = p by
          rw [Nat.factorization_eq_one_of_squarefree hsq hp hdvd, pow_one])
      (primePartHom n p x) = ZMod.castHom hdvd (ZMod p) x :=
  RingHom.congr_fun (primePartHom_eq_castHom_of_squarefree hsq hp hdvd) x

/-- For a squarefree modulus $n$ and prime divisor $p \mid n$, the $p$-primary projection sequence
`S.map (primePartHom n p)` is $U(p^{v_p(n)})$-weighted zero-sum if and only if
`S.map (ZMod.castHom hdvd (ZMod p))` is $U(p)$-weighted zero-sum. -/
theorem isWeightedZeroSumSeq_unitSet_map_primePartHom_iff_of_squarefree {n p : ℕ}
    (hsq : Squarefree n) (hp : p.Prime) (hdvd : p ∣ n) {S : List (ZMod n)} :
    AddCommMonoid.IsWeightedZeroSumSeq (unitSet (p ^ n.factorization p))
        (S.map (primePartHom n p)) ↔
      AddCommMonoid.IsWeightedZeroSumSeq (unitSet p) (S.map (ZMod.castHom hdvd (ZMod p))) := by
  let hpow : p ^ n.factorization p = p := by
    rw [Nat.factorization_eq_one_of_squarefree hsq hp hdvd, pow_one]
  let e : ZMod (p ^ n.factorization p) ≃+* ZMod p := ZMod.ringEquivCongr hpow
  have himg : (⇑e '' unitSet (p ^ n.factorization p)) = unitSet p := by
    ext y
    simp only [Set.mem_image, mem_unitSet_iff]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hx.map e,
      fun hy ↦ ⟨e.symm y, hy.map e.symm, e.apply_symm_apply y⟩⟩
  have hmap : (S.map (primePartHom n p)).map ⇑e = S.map (ZMod.castHom hdvd (ZMod p)) := by
    rw [List.map_map]
    exact List.map_congr_left fun x _ ↦ ringEquivCongr_primePartHom_of_squarefree hsq hp hdvd x
  rw [← RingEquiv.isWeightedZeroSumSeq_map_iff e, himg, hmap]

/-! ### 2. The Jacobi-one weight set $S(n)$ -/

/-- The Jacobi-one weight set $S(n) = \{x \in U(n) : (x / n) = 1\}$ in $\mathbb{Z}/n\mathbb{Z}$. -/
def jacobiOneSet (n : ℕ) : Set (ZMod n) :=
  {x ∈ unitSet n | jacobiSym x = 1}

theorem jacobiOneSet_def (n : ℕ) :
    jacobiOneSet n = {x ∈ unitSet n | jacobiSym x = 1} := by rfl

@[grind =] theorem mem_jacobiOneSet_iff {n : ℕ} {x : ZMod n} :
    x ∈ jacobiOneSet n ↔ x ∈ unitSet n ∧ jacobiSym x = 1 := by rfl

/-- Inclusion $S(n) \subseteq U(n)$. -/
theorem jacobiOneSet_subset_unitSet (n : ℕ) : jacobiOneSet n ⊆ unitSet n :=
  fun _ hx ↦ hx.1

/-- Every unit square lies in $S(n)$: $U(n)^2 \subseteq S(n)$. -/
theorem unitSquareSet_subset_jacobiOneSet (n : ℕ) : unitSquareSet n ⊆ jacobiOneSet n := by
  intro x hx
  obtain ⟨u, hu, rfl⟩ := mem_unitSquareSet_iff.mp hx
  exact ⟨pow_mem_unitSet hu 2, jacobiSym_sq_of_mem_unitSet hu⟩

@[simp] theorem one_mem_jacobiOneSet (n : ℕ) : (1 : ZMod n) ∈ jacobiOneSet n :=
  ⟨one_mem_unitSet n, jacobiSym_one⟩

/-- The weight set $S(n)$ is nonempty for every $n \in \mathbb{N}$. -/
theorem jacobiOneSet_nonempty (n : ℕ) : (jacobiOneSet n).Nonempty :=
  ⟨1, one_mem_jacobiOneSet n⟩

/-- Closure of `jacobiOneSet n` under multiplication. -/
theorem mul_mem_jacobiOneSet {n : ℕ} {x y : ZMod n} (hx : x ∈ jacobiOneSet n)
    (hy : y ∈ jacobiOneSet n) : x * y ∈ jacobiOneSet n :=
  ⟨mul_mem_unitSet hx.1 hy.1, by rw [jacobiSym_mul, hx.2, hy.2, mul_one]⟩

/-- Closure of `jacobiOneSet n` under `ZMod` inversion `x⁻¹`. -/
theorem inv_mem_jacobiOneSet {n : ℕ} {x : ZMod n} (hx : x ∈ jacobiOneSet n) :
    x⁻¹ ∈ jacobiOneSet n :=
  ⟨inv_mem_unitSet hx.1, (jacobiSym_inv hx.1).trans hx.2⟩

/-- A unit outside $S(n)$ has Jacobi symbol $-1$. -/
theorem jacobiSym_eq_neg_one_of_mem_unitSet_of_notMem_jacobiOneSet {n : ℕ} {x : ZMod n}
    (hx : x ∈ unitSet n) (hnot : x ∉ jacobiOneSet n) : jacobiSym x = -1 :=
  (jacobiSym_eq_one_or_neg_one_of_mem_unitSet hx).resolve_left fun h1 ↦ hnot ⟨hx, h1⟩

/-- The product of two units both outside $S(n)$ belongs to $S(n)$. -/
theorem mul_mem_jacobiOneSet_of_notMem {n : ℕ} {x y : ZMod n} (hx : x ∈ unitSet n)
    (hy : y ∈ unitSet n) (hx_not : x ∉ jacobiOneSet n) (hy_not : y ∉ jacobiOneSet n) :
    x * y ∈ jacobiOneSet n :=
  ⟨mul_mem_unitSet hx hy, by
    rw [jacobiSym_mul, jacobiSym_eq_neg_one_of_mem_unitSet_of_notMem_jacobiOneSet hx hx_not,
      jacobiSym_eq_neg_one_of_mem_unitSet_of_notMem_jacobiOneSet hy hy_not]
    norm_num⟩

/-- Zero belongs to $S(n)$ if and only if $n = 1$. -/
@[simp] theorem zero_mem_jacobiOneSet_iff {n : ℕ} : (0 : ZMod n) ∈ jacobiOneSet n ↔ n = 1 := by
  refine ⟨fun h ↦ zero_mem_unitSet_iff.mp h.1, ?_⟩
  rintro rfl
  exact Subsingleton.elim (1 : ZMod 1) 0 ▸ one_mem_jacobiOneSet 1

/-- For odd $n$, $-1 \in S(n)$ holds if and only if $n \equiv 1 \pmod{4}$. -/
theorem neg_one_mem_jacobiOneSet_iff {n : ℕ} (hn : Odd n) :
    (-1 : ZMod n) ∈ jacobiOneSet n ↔ n % 4 = 1 := by
  rw [mem_jacobiOneSet_iff, and_iff_right (neg_one_mem_unitSet n),
    show (-1 : ZMod n) = ((-1 : ℤ) : ZMod n) by norm_cast, jacobiSym_intCast,
    _root_.jacobiSym.at_neg_one hn]
  rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hn) with h1 | h3
  · rw [ZMod.χ₄_nat_one_mod_four h1]
    exact ⟨fun _ ↦ h1, fun _ ↦ rfl⟩
  · rw [ZMod.χ₄_nat_three_mod_four h3]
    omega

/-- For every odd non-square modulus $n$, there exists a unit $u \in U(n)$ with $(u / n) = -1$. -/
theorem exists_mem_unitSet_jacobiSym_eq_neg_one_of_not_isSquare {n : ℕ} (hn : Odd n)
    (hsq : ¬ IsSquare n) : ∃ u ∈ unitSet n, jacobiSym u = -1 := by
  obtain ⟨p, hp, hr⟩ := exists_prime_odd_factorization hn.pos.ne' hsq
  let r := n.factorization p
  let m := ordCompl[p] n
  have hn_eq : n = p ^ r * m := (Nat.ordProj_mul_ordCompl_eq_self n p).symm
  have : Fact p.Prime := ⟨hp⟩
  have hp_dvd_pr : p ∣ p ^ r := dvd_pow_self p hr.pos.ne'
  have hp_odd : Odd p := hn.of_dvd_nat (hn_eq ▸ dvd_mul_of_dvd_left hp_dvd_pr m)
  have hp2 : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    rintro rfl
    exact (Nat.not_odd_iff_even.mpr even_two) hp_odd
  obtain ⟨u₀, hu₀⟩ := quadraticChar_exists_neg_one' (F := ZMod p) hp2
  have hu₀_jac : jacobiSym (u₀ : ZMod p) = -1 := by
    rw [jacobiSym_prime_eq_legendreSym p (u₀ : ZMod p), legendreSym, Int.cast_natCast,
      ZMod.natCast_zmod_val, hu₀]
  obtain ⟨u₁, hu₁⟩ := ZMod.unitsMap_surjective hp_dvd_pr u₀
  have hu₁_jac : jacobiSym (u₁ : ZMod (p ^ r)) = -1 := by
    rw [jacobiSym_prime_pow_mod (hdiv := hp_dvd_pr) (u₁ : ZMod (p ^ r)),
      show ZMod.castHom hp_dvd_pr (ZMod p) (u₁ : ZMod (p ^ r)) = (u₀ : ZMod p) from
        congrArg Units.val hu₁, hu₀_jac, hr.neg_one_pow]
  have hcop : (p ^ r).Coprime m := (Nat.coprime_ordCompl hp hn.pos.ne').pow_left r
  have hm₁ : p ^ r ∣ n := Nat.ordProj_dvd n p
  have hm₂ : m ∣ n := Nat.ordCompl_dvd n p
  obtain ⟨u, hfst, hsnd⟩ :=
    exists_unit_castHom_eq_of_coprime_mul hn_eq hcop (hm₁ := hm₁) (hm₂ := hm₂) u₁ 1
  refine ⟨(u : ZMod n), mem_unitSet_iff.mpr u.isUnit, ?_⟩
  rw [jacobiSym_mul_mod hn_eq (pow_ne_zero r hp.ne_zero) (Nat.ordCompl_pos p hn.pos.ne').ne'
    (hm₁ := hm₁) (hm₂ := hm₂) (u : ZMod n), hfst, hsnd, hu₁_jac, Units.val_one, jacobiSym_one,
    mul_one]

private lemma exists_unit_jacobiSym_eq_of_not_isSquare {d : ℕ} (hd : Odd d) (hsq : ¬ IsSquare d)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) : ∃ u : (ZMod d)ˣ, jacobiSym (u : ZMod d) = ε := by
  rcases hε with rfl | rfl
  · exact ⟨1, by rw [Units.val_one, jacobiSym_one]⟩
  · obtain ⟨c, hc_unit, hc_jac⟩ := exists_mem_unitSet_jacobiSym_eq_neg_one_of_not_isSquare hd hsq
    obtain ⟨u, rfl⟩ := mem_unitSet_iff.mp hc_unit
    exact ⟨u, hc_jac⟩

/-- For odd $n$, the Jacobi-one weight set $S(n)$ equals the full unit set $U(n)$ if and only if
$n$ is a square. -/
theorem jacobiOneSet_eq_unitSet_iff_isSquare {n : ℕ} (hn : Odd n) :
    jacobiOneSet n = unitSet n ↔ IsSquare n := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · by_contra hsq
    obtain ⟨u, hu, hjac⟩ := exists_mem_unitSet_jacobiSym_eq_neg_one_of_not_isSquare hn hsq
    have hu1 : u ∈ jacobiOneSet n := heq ▸ hu
    have := hu1.2
    omega
  · rintro ⟨k, rfl⟩
    refine Set.Subset.antisymm (jacobiOneSet_subset_unitSet _) fun x hx ↦ ⟨hx, ?_⟩
    rcases jacobiSym_eq_one_or_neg_one_of_mem_unitSet hx with h1 | hm1
    · exact h1
    · exfalso
      obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
      rw [jacobiSym_intCast, ← sq k, _root_.jacobiSym.pow_right] at hm1
      have := sq_nonneg (_root_.jacobiSym z k)
      omega

/-- The subgroup of $(\mathbb{Z}/n\mathbb{Z})^\times$ consisting of units with Jacobi symbol $1$. -/
def jacobiOneSubgroup (n : ℕ) : Subgroup (ZMod n)ˣ where
  carrier := {u : (ZMod n)ˣ | (u : ZMod n) ∈ jacobiOneSet n}
  mul_mem' {u v} hu hv := by
    change ((u * v : (ZMod n)ˣ) : ZMod n) ∈ jacobiOneSet n
    rw [Units.val_mul]
    exact mul_mem_jacobiOneSet hu hv
  one_mem' := by
    change ((1 : (ZMod n)ˣ) : ZMod n) ∈ jacobiOneSet n
    rw [Units.val_one]
    exact one_mem_jacobiOneSet n
  inv_mem' {u} hu := by
    change ((u⁻¹ : (ZMod n)ˣ) : ZMod n) ∈ jacobiOneSet n
    rw [← ZMod.inv_coe_unit]
    exact inv_mem_jacobiOneSet hu

theorem jacobiOneSubgroup_def (n : ℕ) :
    (jacobiOneSubgroup n : Set (ZMod n)ˣ) =
      {u : (ZMod n)ˣ | (u : ZMod n) ∈ jacobiOneSet n} := by rfl

@[simp, grind =] theorem mem_jacobiOneSubgroup_iff {n : ℕ} {u : (ZMod n)ˣ} :
    u ∈ jacobiOneSubgroup n ↔ (u : ZMod n) ∈ jacobiOneSet n := by rfl

theorem jacobiOneSubgroup_eq_ker (n : ℕ) :
    jacobiOneSubgroup n = (jacobiUnitsHom n).ker := by
  ext u
  simp [MonoidHom.mem_ker, Units.ext_iff, mem_jacobiOneSet_iff, mem_unitSet_iff]

/-- For every odd non-square modulus $n$, $S(n)$ has index $2$ as a subgroup of $U(n)$. -/
theorem index_jacobiOneSubgroup_of_not_isSquare {n : ℕ} (hn : Odd n) (hsq : ¬ IsSquare n) :
    (jacobiOneSubgroup n).index = 2 := by
  rw [jacobiOneSubgroup_eq_ker, Subgroup.index_ker]
  obtain ⟨u₀, hu₀⟩ := exists_unit_jacobiSym_eq_of_not_isSquare hn hsq (Or.inr rfl)
  have hrange : (jacobiUnitsHom n).range = ⊤ := by
    rw [eq_top_iff]
    intro z _
    rcases Int.units_eq_one_or z with rfl | rfl
    · exact ⟨1, map_one _⟩
    · exact ⟨u₀, Units.ext hu₀⟩
  rw [hrange]
  simp

/-- For every prime $p$, $S(p)$ coincides with the unit-square set $U(p)^2$ (equal to $Q_p$ for odd
primes $p$). -/
theorem jacobiOneSet_prime_eq_unitSquareSet {p : ℕ} (hp : p.Prime) :
    jacobiOneSet p = unitSquareSet p := by
  have : Fact p.Prime := ⟨hp⟩
  refine Set.Subset.antisymm ?_ (unitSquareSet_subset_jacobiOneSet p)
  intro x ⟨hx_unit, hx_jac⟩
  have hx0 : x ≠ 0 := (mem_unitSet_prime_iff hp).mp hx_unit
  have hcast : ((x.val : ℤ) : ZMod p) = x := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hsq : IsSquare x := by
    rw [← hcast]
    refine (legendreSym.eq_one_iff p (hcast.symm ▸ hx0)).mp ?_
    rwa [← jacobiSym_prime_eq_legendreSym p x]
  exact mem_unitSquareSet_iff_isUnit_and_isSquare.mpr ⟨mem_unitSet_iff.mp hx_unit, hsq⟩

/-- For an odd modulus $n$ and any non-square divisor $d \mid n$ coprime to $n / d$ (including
$d = n$), every unit in $U(n / d)$ is the image of an element of $S(n)$ under the natural
projection $f_{n \mid (n / d)} : \mathbb{Z}/n\mathbb{Z} \to \mathbb{Z}/(n / d)\mathbb{Z}$. -/
theorem unitSet_subset_image_jacobiOneSet {n d : ℕ} (hn : Odd n) (hd : d ∣ n)
    (hsq : ¬ IsSquare d) (hcop : d.Coprime (n / d)) {hm : n / d ∣ n} :
    unitSet (n / d) ⊆ ZMod.castHom hm (ZMod (n / d)) '' jacobiOneSet n := by
  intro b hb
  obtain ⟨u_b, rfl⟩ := mem_unitSet_iff.mp hb
  have hd_odd : Odd d := hn.of_dvd_nat hd
  have hn_eq : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  have hd0 : d ≠ 0 := hd_odd.pos.ne'
  have hnd0 : n / d ≠ 0 := fun h0 ↦ hn.pos.ne' (by rw [hn_eq, h0, mul_zero])
  have hub_mem : (u_b : ZMod (n / d)) ∈ unitSet (n / d) := mem_unitSet_iff.mpr u_b.isUnit
  obtain ⟨u_d, hu_d⟩ := exists_unit_jacobiSym_eq_of_not_isSquare hd_odd hsq
    (jacobiSym_eq_one_or_neg_one_of_mem_unitSet hub_mem)
  obtain ⟨u, hfst, hsnd⟩ :=
    exists_unit_castHom_eq_of_coprime_mul hn_eq hcop (hm₁ := hd) (hm₂ := hm) u_d u_b
  refine ⟨(u : ZMod n), ⟨mem_unitSet_iff.mpr u.isUnit, ?_⟩, hsnd⟩
  rw [jacobiSym_mul_mod hn_eq hd0 hnd0 (hm₁ := hd) (hm₂ := hm) (u : ZMod n), hfst, hsnd, hu_d]
  rcases jacobiSym_eq_one_or_neg_one_of_mem_unitSet hub_mem with h | h <;> simp [h]

/-! ### 3. The prime-relative Jacobi weight set $L(n; p)$ -/

/-- The weight set $L(n; p) = \{a \in U(n) : (a / n) = (a / p)\}$ in $\mathbb{Z}/n\mathbb{Z}$. -/
def jacobiEqPrimeSet (n p : ℕ) : Set (ZMod n) :=
  {a ∈ unitSet n | jacobiSym a = _root_.jacobiSym (a.val : ℤ) p}

theorem jacobiEqPrimeSet_def (n p : ℕ) :
    jacobiEqPrimeSet n p =
      {a ∈ unitSet n | jacobiSym a = _root_.jacobiSym (a.val : ℤ) p} := by rfl

@[grind =] theorem mem_jacobiEqPrimeSet_iff {n p : ℕ} {a : ZMod n} :
    a ∈ jacobiEqPrimeSet n p ↔
      a ∈ unitSet n ∧ jacobiSym a = _root_.jacobiSym (a.val : ℤ) p := by rfl

/-- For $n \ne 0$ and $p \mid n$, membership in `jacobiEqPrimeSet n p` is characterized via
`jacobiSym` of the canonical projection modulo $p$. -/
theorem mem_jacobiEqPrimeSet_iff_castHom {n p : ℕ} [NeZero n] (hp : p ∣ n) {a : ZMod n} :
    a ∈ jacobiEqPrimeSet n p ↔
      a ∈ unitSet n ∧ jacobiSym a = jacobiSym (ZMod.castHom hp (ZMod p) a) := by
  refine and_congr_right fun _ ↦ ?_
  have hcast : ZMod.castHom hp (ZMod p) a = (a.val : ZMod p) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val a]
    exact map_natCast _ a.val
  rw [hcast, jacobiSym_natCast]

/-- Inclusion $L(n; p) \subseteq U(n)$. -/
theorem jacobiEqPrimeSet_subset_unitSet (n p : ℕ) : jacobiEqPrimeSet n p ⊆ unitSet n :=
  fun _ ha ↦ ha.1

/-- For any divisor $p \mid n$, $1 \in L(n; p)$. -/
@[simp] theorem one_mem_jacobiEqPrimeSet {n p : ℕ} (hdvd : p ∣ n) :
    (1 : ZMod n) ∈ jacobiEqPrimeSet n p := by
  rcases eq_or_ne n 0 with rfl | hn0
  · exact ⟨one_mem_unitSet 0, by simp [jacobiSym_def, ZMod.val]⟩
  · have : NeZero n := ⟨hn0⟩
    exact (mem_jacobiEqPrimeSet_iff_castHom hdvd).mpr
      ⟨one_mem_unitSet n, by rw [map_one, jacobiSym_one, jacobiSym_one]⟩

/-- For any divisor $p \mid n$, the weight set $L(n; p)$ is nonempty. -/
theorem jacobiEqPrimeSet_nonempty {n p : ℕ} (hdvd : p ∣ n) : (jacobiEqPrimeSet n p).Nonempty :=
  ⟨1, one_mem_jacobiEqPrimeSet hdvd⟩

/-- Closure of `jacobiEqPrimeSet n p` under multiplication when $n \ne 0$ and $p \mid n$. -/
theorem mul_mem_jacobiEqPrimeSet {n p : ℕ} [NeZero n] (hdvd : p ∣ n) {a b : ZMod n}
    (ha : a ∈ jacobiEqPrimeSet n p) (hb : b ∈ jacobiEqPrimeSet n p) :
    a * b ∈ jacobiEqPrimeSet n p := by
  obtain ⟨ha_u, ha_j⟩ := (mem_jacobiEqPrimeSet_iff_castHom hdvd).mp ha
  obtain ⟨hb_u, hb_j⟩ := (mem_jacobiEqPrimeSet_iff_castHom hdvd).mp hb
  exact (mem_jacobiEqPrimeSet_iff_castHom hdvd).mpr
    ⟨mul_mem_unitSet ha_u hb_u, by rw [map_mul, jacobiSym_mul, jacobiSym_mul, ha_j, hb_j]⟩

/-- Closure of `jacobiEqPrimeSet n p` under `ZMod` inversion when $n \ne 0$ and $p \mid n$. -/
theorem inv_mem_jacobiEqPrimeSet {n p : ℕ} [NeZero n] (hdvd : p ∣ n) {a : ZMod n}
    (ha : a ∈ jacobiEqPrimeSet n p) : a⁻¹ ∈ jacobiEqPrimeSet n p := by
  obtain ⟨ha_u, ha_j⟩ := (mem_jacobiEqPrimeSet_iff_castHom hdvd).mp ha
  let π := ZMod.castHom hdvd (ZMod p)
  have hπu : π a ∈ unitSet p := mem_unitSet_iff.mpr ((mem_unitSet_iff.mp ha_u).map π)
  have hπ_inv : π a⁻¹ = (π a)⁻¹ := by
    have hmul : π a * π a⁻¹ = 1 := by rw [← map_mul, mul_inv_of_mem_unitSet ha_u, map_one]
    exact left_inv_eq_right_inv (inv_mul_of_mem_unitSet hπu) hmul |>.symm
  exact (mem_jacobiEqPrimeSet_iff_castHom hdvd).mpr
    ⟨inv_mem_unitSet ha_u, by rw [jacobiSym_inv ha_u, ha_j, hπ_inv, jacobiSym_inv hπu]⟩

@[simp] theorem jacobiEqPrimeSet_self (n : ℕ) : jacobiEqPrimeSet n n = unitSet n := by
  ext a
  simp [mem_jacobiEqPrimeSet_iff, jacobiSym_def]

/-- For every prime divisor $p \mid n$, $0 \notin L(n; p)$. -/
@[simp] theorem zero_mem_jacobiEqPrimeSet_iff {n p : ℕ} (hp : p.Prime) (hdvd : p ∣ n) :
    (0 : ZMod n) ∈ jacobiEqPrimeSet n p ↔ False := by
  refine iff_false_intro fun h0 ↦ ?_
  have hn1 : n = 1 := zero_mem_unitSet_iff.mp (jacobiEqPrimeSet_subset_unitSet n p h0)
  exact hp.not_dvd_one (hn1 ▸ hdvd)

/-- Quotient-factor characterization of $L(n; p)$ for $n \ne 0$ and nonzero divisor $p \mid n$:
an element $a \in \mathbb{Z}/n\mathbb{Z}$ lies in $L(n; p)$ if and only if $a \in U(n)$ and its
projection modulo $n / p$ lies in $S(n / p)$. -/
theorem mem_jacobiEqPrimeSet_iff_mem_unitSet_and_castHom_div {n p : ℕ} [NeZero n] (hp0 : p ≠ 0)
    (hdvd : p ∣ n) {hm : n / p ∣ n} {a : ZMod n} :
    a ∈ jacobiEqPrimeSet n p ↔
      a ∈ unitSet n ∧ ZMod.castHom hm (ZMod (n / p)) a ∈ jacobiOneSet (n / p) := by
  rw [mem_jacobiEqPrimeSet_iff_castHom hdvd, mem_jacobiOneSet_iff]
  refine and_congr_right fun ha ↦ ?_
  have hdiv_u : ZMod.castHom hm (ZMod (n / p)) a ∈ unitSet (n / p) :=
    mem_unitSet_iff.mpr ((mem_unitSet_iff.mp ha).map _)
  have hp_u : ZMod.castHom hdvd (ZMod p) a ∈ unitSet p :=
    mem_unitSet_iff.mpr ((mem_unitSet_iff.mp ha).map _)
  have hn_eq : n = (n / p) * p := (Nat.div_mul_cancel hdvd).symm
  have hnp0 : n / p ≠ 0 := fun h0 ↦ NeZero.ne n (by rw [hn_eq, h0, zero_mul])
  rw [and_iff_right hdiv_u, jacobiSym_mul_mod hn_eq hnp0 hp0 (hm₁ := hm) (hm₂ := hdvd) a]
  rcases jacobiSym_eq_one_or_neg_one_of_mem_unitSet hp_u with h | h <;> rw [h] <;> omega

/-- For odd $n$ and prime divisor $p \mid n$, the natural projection modulo $n / p$ maps
$L(n; p)$ into $S(n / p)$. -/
theorem image_castHom_jacobiEqPrimeSet_subset_jacobiOneSet {n p : ℕ} (hn : Odd n) (hp : p.Prime)
    (hdvd : p ∣ n) {hm : n / p ∣ n} :
    ZMod.castHom hm (ZMod (n / p)) '' jacobiEqPrimeSet n p ⊆ jacobiOneSet (n / p) := by
  have : NeZero n := ⟨hn.pos.ne'⟩
  rintro _ ⟨a, ha, rfl⟩
  exact ((mem_jacobiEqPrimeSet_iff_mem_unitSet_and_castHom_div hp.ne_zero hdvd).mp ha).2

/-- For odd $n$ and prime divisor $p \mid n$, $L(n; p) = U(n)$ holds if and only if $n / p$ is a
square. -/
theorem jacobiEqPrimeSet_eq_unitSet_iff {n p : ℕ} (hn : Odd n) (hp : p.Prime) (hdvd : p ∣ n) :
    jacobiEqPrimeSet n p = unitSet n ↔ IsSquare (n / p) := by
  have : NeZero n := ⟨hn.pos.ne'⟩
  have hm : n / p ∣ n := Nat.div_dvd_of_dvd hdvd
  have hodd_div : Odd (n / p) := hn.of_dvd_nat hm
  rw [← jacobiOneSet_eq_unitSet_iff_isSquare hodd_div]
  refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
  · refine Set.Subset.antisymm (jacobiOneSet_subset_unitSet _) fun y hy ↦ ?_
    rw [← image_castHom_unitSet hm, ← heq] at hy
    exact image_castHom_jacobiEqPrimeSet_subset_jacobiOneSet hn hp hdvd hy
  · refine Set.Subset.antisymm (jacobiEqPrimeSet_subset_unitSet n p) fun a ha ↦ ?_
    refine (mem_jacobiEqPrimeSet_iff_mem_unitSet_and_castHom_div hp.ne_zero hdvd
      (hm := hm)).mpr ⟨ha, ?_⟩
    rw [heq]
    exact mem_unitSet_iff.mpr ((mem_unitSet_iff.mp ha).map _)

/-- For $n \ne 0$ and prime divisor $p \mid n$, the quotient $n / p$ is a square if and only if
$p$ is the unique prime with odd $p$-adic valuation in $n$. -/
theorem isSquare_div_prime_iff_odd_factorization {n p : ℕ} (hn0 : n ≠ 0) (hp : p.Prime)
    (hdvd : p ∣ n) :
    IsSquare (n / p) ↔
      Odd (n.factorization p) ∧ ∀ q : ℕ, q.Prime → q ∣ n → Odd (n.factorization q) → q = p := by
  have hn_eq : n = (n / p) * p := (Nat.div_mul_cancel hdvd).symm
  have hnp0 : n / p ≠ 0 := fun h0 ↦ hn0 (by rw [hn_eq, h0, zero_mul])
  have hfac : ∀ q : ℕ, n.factorization q = (n / p).factorization q + p.factorization q := fun q ↦ by
    conv_lhs => rw [hn_eq]
    rw [Nat.factorization_mul hnp0 hp.ne_zero, Finsupp.add_apply]
  rw [isSquare_nat_iff_forall_prime_even_factorization hnp0]
  refine ⟨fun hall ↦ ⟨?_, fun q hq _ hq_odd ↦ ?_⟩, fun ⟨hp_odd, huniq⟩ q hq ↦ ?_⟩
  · obtain ⟨k, hk⟩ := hall p hp
    rw [hfac p, hk, hp.factorization_self]
    exact ⟨k, by ring⟩
  · by_contra hqp
    have hpq0 : p.factorization q = 0 :=
      Nat.factorization_eq_zero_of_not_dvd fun h ↦ hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp h)
    have hev : Even (n.factorization q) := by
      rw [hfac q, hpq0, add_zero]
      exact hall q hq
    exact (Nat.not_even_iff_odd.mpr hq_odd) hev
  · by_cases hqp : q = p
    · subst hqp
      obtain ⟨k, hk⟩ := hp_odd
      have h1 := hfac q
      rw [hp.factorization_self] at h1
      exact ⟨k, by omega⟩
    · have hpq0 : p.factorization q = 0 :=
        Nat.factorization_eq_zero_of_not_dvd fun h ↦ hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp h)
      by_contra hnot_ev
      have hq_odd : Odd (n.factorization q) := by
        rw [hfac q, hpq0, add_zero]
        exact Nat.not_even_iff_odd.mp hnot_ev
      have hq_dvd : q ∣ n := by
        rw [hq.dvd_iff_one_le_factorization hn0]
        exact hq_odd.pos
      exact hqp (huniq q hq hq_dvd hq_odd)

/-- Valuation form of `jacobiEqPrimeSet_eq_unitSet_iff`: for odd $n$ and prime divisor
$p \mid n$, $L(n; p) = U(n)$ holds if and only if $v_p(n)$ is odd and $p$ is the unique prime
divisor of $n$ with odd valuation. -/
theorem jacobiEqPrimeSet_eq_unitSet_iff_odd_factorization {n p : ℕ} (hn : Odd n) (hp : p.Prime)
    (hdvd : p ∣ n) :
    jacobiEqPrimeSet n p = unitSet n ↔
      Odd (n.factorization p) ∧ ∀ q : ℕ, q.Prime → q ∣ n → Odd (n.factorization q) → q = p :=
  (jacobiEqPrimeSet_eq_unitSet_iff hn hp hdvd).trans
    (isSquare_div_prime_iff_odd_factorization hn.pos.ne' hp hdvd)

/-- The subgroup of $(\mathbb{Z}/n\mathbb{Z})^\times$ ($n \ne 0$, $p \mid n$) with underlying
unit set $L(n; p)$. -/
def jacobiEqPrimeSubgroup {n p : ℕ} [NeZero n] (hdvd : p ∣ n) : Subgroup (ZMod n)ˣ where
  carrier := {u : (ZMod n)ˣ | (u : ZMod n) ∈ jacobiEqPrimeSet n p}
  mul_mem' {u v} hu hv := by
    change ((u * v : (ZMod n)ˣ) : ZMod n) ∈ jacobiEqPrimeSet n p
    rw [Units.val_mul]
    exact mul_mem_jacobiEqPrimeSet hdvd hu hv
  one_mem' := by
    change ((1 : (ZMod n)ˣ) : ZMod n) ∈ jacobiEqPrimeSet n p
    rw [Units.val_one]
    exact one_mem_jacobiEqPrimeSet hdvd
  inv_mem' {u} hu := by
    change ((u⁻¹ : (ZMod n)ˣ) : ZMod n) ∈ jacobiEqPrimeSet n p
    rw [← ZMod.inv_coe_unit]
    exact inv_mem_jacobiEqPrimeSet hdvd hu

theorem jacobiEqPrimeSubgroup_def {n p : ℕ} [NeZero n] (hdvd : p ∣ n) :
    (jacobiEqPrimeSubgroup hdvd : Set (ZMod n)ˣ) =
      {u : (ZMod n)ˣ | (u : ZMod n) ∈ jacobiEqPrimeSet n p} := by rfl

@[simp, grind =] theorem mem_jacobiEqPrimeSubgroup_iff {n p : ℕ} [NeZero n] (hdvd : p ∣ n)
    {u : (ZMod n)ˣ} :
    u ∈ jacobiEqPrimeSubgroup hdvd ↔ (u : ZMod n) ∈ jacobiEqPrimeSet n p := by rfl

theorem jacobiEqPrimeSubgroup_eq_comap {n p : ℕ} [NeZero n] (hp0 : p ≠ 0) (hdvd : p ∣ n)
    {hm : n / p ∣ n} :
    jacobiEqPrimeSubgroup hdvd = (jacobiOneSubgroup (n / p)).comap (ZMod.unitsMap hm) := by
  ext u
  rw [mem_jacobiEqPrimeSubgroup_iff, Subgroup.mem_comap, mem_jacobiOneSubgroup_iff,
    mem_jacobiEqPrimeSet_iff_mem_unitSet_and_castHom_div hp0 hdvd (hm := hm),
    and_iff_right (mem_unitSet_iff.mpr u.isUnit)]
  rfl

/-- For odd $n$ and prime divisor $p \mid n$ with $n / p$ not a square, $L(n; p)$ has index $2$ as
a subgroup of $U(n)$. -/
theorem index_jacobiEqPrimeSubgroup_of_not_isSquare {n p : ℕ} [NeZero n] (hn : Odd n)
    (hp : p.Prime) (hdvd : p ∣ n) (hsq : ¬ IsSquare (n / p)) :
    (jacobiEqPrimeSubgroup hdvd).index = 2 := by
  have hm : n / p ∣ n := Nat.div_dvd_of_dvd hdvd
  rw [jacobiEqPrimeSubgroup_eq_comap hp.ne_zero hdvd (hm := hm),
    (jacobiOneSubgroup (n / p)).index_comap_of_surjective (ZMod.unitsMap_surjective hm)]
  exact index_jacobiOneSubgroup_of_not_isSquare (hn.of_dvd_nat hm) hsq

/-- For odd $n$ and prime divisors $p', p \mid n$ such that $n / p$ is coprime to $p$, every
element of $S(n / p)$ is the image of an element of $L(n; p')$ under $f_{n \mid (n / p)}$. -/
theorem jacobiOneSet_subset_image_jacobiEqPrimeSet {n p' p : ℕ} (hn : Odd n) (hp' : p'.Prime)
    (hp'_dvd : p' ∣ n) (hp : p.Prime) (hp_dvd : p ∣ n) (hcop : (n / p).Coprime p)
    {hm : n / p ∣ n} :
    jacobiOneSet (n / p) ⊆ ZMod.castHom hm (ZMod (n / p)) '' jacobiEqPrimeSet n p' := by
  have : NeZero n := ⟨hn.pos.ne'⟩
  have hn_eq : n = (n / p) * p := (Nat.div_mul_cancel hp_dvd).symm
  have hnp0 : n / p ≠ 0 := fun h0 ↦ hn.pos.ne' (by rw [hn_eq, h0, zero_mul])
  intro b ⟨hb_unit, hb_jac⟩
  obtain ⟨u_b, rfl⟩ := mem_unitSet_iff.mp hb_unit
  by_cases hpp' : p' = p
  · subst hpp'
    obtain ⟨u, hfst, hsnd⟩ := exists_unit_castHom_eq_of_coprime_mul hn_eq hcop
      (hm₁ := hm) (hm₂ := hp'_dvd) u_b 1
    refine ⟨(u : ZMod n),
      (mem_jacobiEqPrimeSet_iff_castHom hp'_dvd).mpr ⟨mem_unitSet_iff.mpr u.isUnit, ?_⟩, hfst⟩
    rw [jacobiSym_mul_mod hn_eq hnp0 hp'.ne_zero (hm₁ := hm) (hm₂ := hp'_dvd) (u : ZMod n),
      hfst, hsnd, hb_jac, one_mul]
  · have hp'p_cop : p'.Coprime p :=
      hp'.coprime_iff_not_dvd.mpr fun h ↦ hpp' ((Nat.prime_dvd_prime_iff_eq hp' hp).mp h)
    have hp'_div : p' ∣ n / p := hp'p_cop.dvd_of_dvd_mul_right (hn_eq ▸ hp'_dvd)
    let c₀ : ZMod p' := ZMod.castHom hp'_div (ZMod p') (u_b : ZMod (n / p))
    have hc₀_unit : c₀ ∈ unitSet p' := mem_unitSet_iff.mpr (u_b.isUnit.map _)
    have hp_odd : Odd p := hn.of_dvd_nat hp_dvd
    obtain ⟨u_p, hu_p⟩ := exists_unit_jacobiSym_eq_of_not_isSquare hp_odd hp.not_isSquare
      (jacobiSym_eq_one_or_neg_one_of_mem_unitSet hc₀_unit)
    obtain ⟨u, hfst, hsnd⟩ := exists_unit_castHom_eq_of_coprime_mul hn_eq hcop
      (hm₁ := hm) (hm₂ := hp_dvd) u_b u_p
    refine ⟨(u : ZMod n),
      (mem_jacobiEqPrimeSet_iff_castHom hp'_dvd).mpr ⟨mem_unitSet_iff.mpr u.isUnit, ?_⟩, hfst⟩
    have hcast_p' : ZMod.castHom hp'_dvd (ZMod p') (u : ZMod n) = c₀ := by
      rw [← ZMod.castHom_comp hp'_div hm, RingHom.comp_apply, hfst]
    rw [jacobiSym_mul_mod hn_eq hnp0 hp.ne_zero (hm₁ := hm) (hm₂ := hp_dvd) (u : ZMod n),
      hfst, hsnd, hb_jac, one_mul, hu_p, hcast_p']

/-- For odd $n$ and prime divisor $p' \mid n$ coprime to $n / p'$, every unit in $U(p')$ is the
image of an element of $L(n; p')$ under $f_{n \mid p'}$. -/
theorem unitSet_subset_image_jacobiEqPrimeSet {n p' : ℕ} (hn : Odd n) (hp' : p'.Prime)
    (hp'_dvd : p' ∣ n) (hcop : p'.Coprime (n / p')) :
    unitSet p' ⊆ ZMod.castHom hp'_dvd (ZMod p') '' jacobiEqPrimeSet n p' := by
  have : NeZero n := ⟨hn.pos.ne'⟩
  have hn_eq : n = p' * (n / p') := (Nat.mul_div_cancel' hp'_dvd).symm
  have hm : n / p' ∣ n := Nat.div_dvd_of_dvd hp'_dvd
  have hnp0 : n / p' ≠ 0 := fun h0 ↦ hn.pos.ne' (by rw [hn_eq, h0, mul_zero])
  intro c hc
  obtain ⟨u_c, rfl⟩ := mem_unitSet_iff.mp hc
  obtain ⟨u, hfst, hsnd⟩ := exists_unit_castHom_eq_of_coprime_mul hn_eq hcop
    (hm₁ := hp'_dvd) (hm₂ := hm) u_c 1
  refine ⟨(u : ZMod n),
    (mem_jacobiEqPrimeSet_iff_castHom hp'_dvd).mpr ⟨mem_unitSet_iff.mpr u.isUnit, ?_⟩, hfst⟩
  rw [jacobiSym_mul_mod hn_eq hp'.ne_zero hnp0 (hm₁ := hp'_dvd) (hm₂ := hm) (u : ZMod n),
    hfst, hsnd, Units.val_one, jacobiSym_one, mul_one]

/-- Exact componentwise characterization of $L(n; p')$ for an odd squarefree modulus $n$ and prime
divisor $p' \mid n$: $a \in L(n; p')$ if and only if $f_{n \mid (n / p')}(a) \in S(n / p')$ and
$f_{n \mid p'}(a) \in U(p')$. -/
theorem mem_jacobiEqPrimeSet_iff_castHom_and_castHom {n p' : ℕ} (hn : Odd n) (hsq : Squarefree n)
    (hp' : p'.Prime) (hp'_dvd : p' ∣ n) {hm : n / p' ∣ n} {a : ZMod n} :
    a ∈ jacobiEqPrimeSet n p' ↔
      ZMod.castHom hm (ZMod (n / p')) a ∈ jacobiOneSet (n / p') ∧
        ZMod.castHom hp'_dvd (ZMod p') a ∈ unitSet p' := by
  have : NeZero n := ⟨hn.pos.ne'⟩
  have hcop : (n / p').Coprime p' := coprime_div_of_squarefree hsq hp'_dvd
  have hn_eq : n = (n / p') * p' := (Nat.div_mul_cancel hp'_dvd).symm
  rw [mem_jacobiEqPrimeSet_iff_mem_unitSet_and_castHom_div hp'.ne_zero hp'_dvd (hm := hm),
    mem_unitSet_iff, isUnit_iff_castHom_and_castHom_of_coprime_mul hn_eq hcop
      (hm₁ := hm) (hm₂ := hp'_dvd),
    ← mem_unitSet_iff, ← mem_unitSet_iff]
  exact ⟨fun ⟨⟨_, hu₂⟩, hjac⟩ ↦ ⟨hjac, hu₂⟩, fun ⟨hjac, hu₂⟩ ↦ ⟨⟨hjac.1, hu₂⟩, hjac⟩⟩

/-- Unit-group Chinese Remainder inclusion on $(\mathbb{Z}/(n' p')\mathbb{Z})^\times$: for odd
$n' p'$ with prime $p'$ coprime to $n'$, $S(n') \times U(p')$ is contained in the image of
$L(n' p'; p')$ under `ZMod.chineseRemainderUnits`. -/
theorem prod_jacobiOneSet_subset_image_chineseRemainderUnits {n' p' : ℕ} (hn : Odd (n' * p'))
    (hp' : p'.Prime) (hcop : n'.Coprime p') :
    (Units.val ⁻¹' jacobiOneSet n') ×ˢ (Set.univ : Set (ZMod p')ˣ) ⊆
      chineseRemainderUnits hcop '' (Units.val ⁻¹' jacobiEqPrimeSet (n' * p') p') := by
  have : NeZero (n' * p') := ⟨hn.pos.ne'⟩
  have hp'_dvd : p' ∣ n' * p' := dvd_mul_left p' n'
  have hm : n' ∣ n' * p' := dvd_mul_right n' p'
  have hn'0 : n' ≠ 0 := fun h0 ↦ hn.pos.ne' (by rw [h0, zero_mul])
  rintro ⟨u₁, u₂⟩ ⟨hu₁, -⟩
  let u : (ZMod (n' * p'))ˣ := (chineseRemainderUnits hcop).symm (u₁, u₂)
  have hu_eq : chineseRemainderUnits hcop u = (u₁, u₂) :=
    (chineseRemainderUnits hcop).apply_symm_apply (u₁, u₂)
  refine ⟨u, ?_, hu_eq⟩
  change (u : ZMod (n' * p')) ∈ jacobiEqPrimeSet (n' * p') p'
  rw [mem_jacobiEqPrimeSet_iff_castHom hp'_dvd]
  refine ⟨mem_unitSet_iff.mpr u.isUnit, ?_⟩
  have hfst : ZMod.castHom hm (ZMod n') (u : ZMod (n' * p')) = (u₁ : ZMod n') :=
    (fst_chineseRemainderUnits_val hcop (hm₁ := hm) u).symm.trans
      (congrArg (fun p ↦ (p.1 : ZMod n')) hu_eq)
  have hsnd : ZMod.castHom hp'_dvd (ZMod p') (u : ZMod (n' * p')) = (u₂ : ZMod p') :=
    (snd_chineseRemainderUnits_val hcop (hm₂ := hp'_dvd) u).symm.trans
      (congrArg (fun p ↦ (p.2 : ZMod p')) hu_eq)
  rw [jacobiSym_mul_mod rfl hn'0 hp'.ne_zero (hm₁ := hm) (hm₂ := hp'_dvd) (u : ZMod (n' * p')),
    hfst, hsnd, hu₁.2, one_mul]

/-- Quotient-modulus unit-group Chinese Remainder inclusion: for odd squarefree $n$ and prime
divisor $p' \mid n$, $S(n / p') \times U(p')$ is contained in the image of $L(n; p')$ under the
Chinese Remainder isomorphism $U(n) \simeq^* U(n / p') \times U(p')$. -/
theorem prod_jacobiOneSet_subset_image_jacobiEqPrimeSet_units {n p' : ℕ} (hn : Odd n)
    (hsq : Squarefree n) (hp' : p'.Prime) (hp'_dvd : p' ∣ n) {hcop : (n / p').Coprime p'} :
    (Units.val ⁻¹' jacobiOneSet (n / p')) ×ˢ (Set.univ : Set (ZMod p')ˣ) ⊆
      ((Units.mapEquiv (ZMod.ringEquivCongr (Nat.div_mul_cancel hp'_dvd).symm).toMulEquiv).trans
        (chineseRemainderUnits hcop)) '' (Units.val ⁻¹' jacobiEqPrimeSet n p') := by
  have hn_eq : n = (n / p') * p' := (Nat.div_mul_cancel hp'_dvd).symm
  let e : ZMod n ≃+* ZMod ((n / p') * p') := ZMod.ringEquivCongr hn_eq
  let ψ := (Units.mapEquiv e.toMulEquiv).trans (chineseRemainderUnits hcop)
  have hm : n / p' ∣ n := Nat.div_dvd_of_dvd hp'_dvd
  rintro ⟨u₁, u₂⟩ ⟨hu₁, -⟩
  let u : (ZMod n)ˣ := ψ.symm (u₁, u₂)
  refine ⟨u, ?_, ψ.apply_symm_apply (u₁, u₂)⟩
  change (u : ZMod n) ∈ jacobiEqPrimeSet n p'
  rw [mem_jacobiEqPrimeSet_iff_castHom_and_castHom hn hsq hp' hp'_dvd (hm := hm)]
  have he_fst : ZMod.castHom hm (ZMod (n / p')) (u : ZMod n) = (u₁ : ZMod (n / p')) := by
    have hcomp : (ZMod.castHom (dvd_mul_right (n / p') p') (ZMod (n / p'))).comp e.toRingHom =
        ZMod.castHom hm (ZMod (n / p')) := RingHom.ext_zmod _ _
    have h1 := (RingHom.congr_fun hcomp (u : ZMod n)).symm
    have h2 := fst_chineseRemainderUnits_val hcop (hm₁ := dvd_mul_right (n / p') p')
      (Units.mapEquiv e.toMulEquiv u)
    have hpsi : chineseRemainderUnits hcop (Units.mapEquiv e.toMulEquiv u) = (u₁, u₂) :=
      ψ.apply_symm_apply (u₁, u₂)
    exact h1.trans (h2.symm.trans (congrArg (fun x ↦ (x.1 : ZMod (n / p'))) hpsi))
  rw [he_fst]
  exact ⟨hu₁, mem_unitSet_iff.mpr (u.isUnit.map _)⟩

/-- Exact Chinese Remainder weighted zero-sum decoupling for $L(n; p')$ on an odd squarefree
modulus $n$ with prime divisor $p' \mid n$: $S$ is an $L(n; p')$-weighted zero-sum sequence in
$\mathbb{Z}/n\mathbb{Z}$ if and only if $f_{n \mid (n / p')}(S)$ is $S(n / p')$-weighted zero-sum
and $f_{n \mid p'}(S)$ is $U(p')$-weighted zero-sum. -/
theorem isWeightedZeroSumSeq_jacobiEqPrimeSet_iff {n p' : ℕ} (hn : Odd n) (hsq : Squarefree n)
    (hp' : p'.Prime) (hp'_dvd : p' ∣ n) {hm : n / p' ∣ n} {S : List (ZMod n)} :
    AddCommMonoid.IsWeightedZeroSumSeq (jacobiEqPrimeSet n p') S ↔
      AddCommMonoid.IsWeightedZeroSumSeq (jacobiOneSet (n / p'))
          (S.map (ZMod.castHom hm (ZMod (n / p')))) ∧
        AddCommMonoid.IsWeightedZeroSumSeq (unitSet p')
          (S.map (ZMod.castHom hp'_dvd (ZMod p'))) :=
  ZMod.isWeightedZeroSumSeq_iff_of_coprime_mul (Nat.div_mul_cancel hp'_dvd).symm
    (coprime_div_of_squarefree hsq hp'_dvd) fun _ ↦
      mem_jacobiEqPrimeSet_iff_castHom_and_castHom hn hsq hp' hp'_dvd

/-- When $n = p' p q$ is an odd product of three distinct primes $p', p, q$, every unit in
$U(n / p)$ is the image of an element of $L(n; p')$ under the natural projection
$f_{n \mid (n / p)} : \mathbb{Z}/n\mathbb{Z} \to \mathbb{Z}/(n / p)\mathbb{Z}$. -/
theorem unitSet_subset_image_jacobiEqPrimeSet_of_mul_three_primes {n p' p q : ℕ} (hn_odd : Odd n)
    (hn : n = p' * p * q) (hp' : p'.Prime) (hp : p.Prime) (hq : q.Prime) (hp'p : p' ≠ p)
    (hp'q : p' ≠ q) (hpq : p ≠ q) {hm : n / p ∣ n} :
    unitSet (n / p) ⊆ ZMod.castHom hm (ZMod (n / p)) '' jacobiEqPrimeSet n p' := by
  have : NeZero n := ⟨hn_odd.pos.ne'⟩
  have hn_div : n / p = p' * q := by
    rw [hn, mul_right_comm, Nat.mul_div_cancel _ hp.pos]
  have hp_dvd : p ∣ n := ⟨p' * q, by rw [hn]; ring⟩
  have hp'_dvd : p' ∣ n := ⟨p * q, by rw [hn, mul_assoc]⟩
  have hn_eq : n = (n / p) * p := (Nat.div_mul_cancel hp_dvd).symm
  have hp'p_cop : p'.Coprime p :=
    hp'.coprime_iff_not_dvd.mpr fun h ↦ hp'p ((Nat.prime_dvd_prime_iff_eq hp' hp).mp h)
  have hqp_cop : q.Coprime p :=
    hq.coprime_iff_not_dvd.mpr fun h ↦ hpq.symm ((Nat.prime_dvd_prime_iff_eq hq hp).mp h)
  have hp'q_cop : p'.Coprime q :=
    hp'.coprime_iff_not_dvd.mpr fun h ↦ hp'q ((Nat.prime_dvd_prime_iff_eq hp' hq).mp h)
  have hcop : (n / p).Coprime p := hn_div ▸ hp'p_cop.mul_left hqp_cop
  have hp'_ndiv : p' ∣ n / p := ⟨q, hn_div⟩
  have hq_ndiv : q ∣ n / p := ⟨p', by rw [hn_div, mul_comm]⟩
  have hnp0 : n / p ≠ 0 := hn_div ▸ mul_ne_zero hp'.ne_zero hq.ne_zero
  have hp_odd : Odd p := hn_odd.of_dvd_nat hp_dvd
  intro b hb
  obtain ⟨u_b, rfl⟩ := mem_unitSet_iff.mp hb
  let e_div : ZMod (n / p) ≃+* ZMod (p' * q) := ZMod.ringEquivCongr hn_div
  let u_pq : (ZMod p')ˣ × (ZMod q)ˣ :=
    chineseRemainderUnits hp'q_cop (Units.mapEquiv e_div.toMulEquiv u_b)
  have hfst_b : ZMod.castHom hp'_ndiv (ZMod p') (u_b : ZMod (n / p)) = (u_pq.1 : ZMod p') := by
    have hcomp : (ZMod.castHom (dvd_mul_right p' q) (ZMod p')).comp e_div.toRingHom =
        ZMod.castHom hp'_ndiv (ZMod p') := RingHom.ext_zmod _ _
    have h1 := (RingHom.congr_fun hcomp (u_b : ZMod (n / p))).symm
    exact h1.trans
      (fst_chineseRemainderUnits_val hp'q_cop (hm₁ := dvd_mul_right p' q)
        (Units.mapEquiv e_div.toMulEquiv u_b)).symm
  have hsnd_b : ZMod.castHom hq_ndiv (ZMod q) (u_b : ZMod (n / p)) = (u_pq.2 : ZMod q) := by
    have hcomp : (ZMod.castHom (dvd_mul_left q p') (ZMod q)).comp e_div.toRingHom =
        ZMod.castHom hq_ndiv (ZMod q) := RingHom.ext_zmod _ _
    have h2 := (RingHom.congr_fun hcomp (u_b : ZMod (n / p))).symm
    exact h2.trans
      (snd_chineseRemainderUnits_val hp'q_cop (hm₂ := dvd_mul_left q p')
        (Units.mapEquiv e_div.toMulEquiv u_b)).symm
  have hu_q_mem : (u_pq.2 : ZMod q) ∈ unitSet q := mem_unitSet_iff.mpr u_pq.2.isUnit
  obtain ⟨u_p, hu_p⟩ := exists_unit_jacobiSym_eq_of_not_isSquare hp_odd hp.not_isSquare
    (jacobiSym_eq_one_or_neg_one_of_mem_unitSet hu_q_mem)
  obtain ⟨u, hfst_u, hsnd_u⟩ := exists_unit_castHom_eq_of_coprime_mul hn_eq hcop
    (hm₁ := hm) (hm₂ := hp_dvd) u_b u_p
  refine ⟨(u : ZMod n),
    (mem_jacobiEqPrimeSet_iff_castHom hp'_dvd).mpr ⟨mem_unitSet_iff.mpr u.isUnit, ?_⟩, hfst_u⟩
  have hcast_p' : ZMod.castHom hp'_dvd (ZMod p') (u : ZMod n) = (u_pq.1 : ZMod p') := by
    rw [← ZMod.castHom_comp hp'_ndiv hm, RingHom.comp_apply, hfst_u, hfst_b]
  have hjac_b : jacobiSym (u_b : ZMod (n / p)) =
      jacobiSym (u_pq.1 : ZMod p') * jacobiSym (u_pq.2 : ZMod q) := by
    rw [jacobiSym_mul_mod hn_div hp'.ne_zero hq.ne_zero (hm₁ := hp'_ndiv) (hm₂ := hq_ndiv)
      (u_b : ZMod (n / p)), hfst_b, hsnd_b]
  rw [jacobiSym_mul_mod hn_eq hnp0 hp.ne_zero (hm₁ := hm) (hm₂ := hp_dvd) (u : ZMod n),
    hfst_u, hsnd_u, hjac_b, hu_p, hcast_p', mul_assoc]
  rcases jacobiSym_eq_one_or_neg_one_of_mem_unitSet hu_q_mem with h | h <;> simp [h]

/-! ### 4. Composite non-vacuity benchmarks -/

/-- Non-degenerate composite benchmark on $\mathbb{Z}/15\mathbb{Z}$ ($15 = 3 \cdot 5$) and
$\mathbb{Z}/105\mathbb{Z}$ ($105 = 3 \cdot 5 \cdot 7$):
* $2 \in S(15) \setminus U(15)^2$ (since $(2 / 15) = (2 / 3)(2 / 5) = (-1)(-1) = 1$ yet $2$ is not
  a square modulo $3$), while $7 \in U(15) \setminus S(15)$, witnessing the strict chain
  $U(15)^2 \subsetneq S(15) \subsetneq U(15)$ with $[U(15) : S(15)] = 2$;
* $2 \in U(105) \setminus L(105; 3)$ while $1 \in L(105; 3)$, witnessing
  $L(105; 3) \subsetneq U(105)$. -/
theorem jacobiWeights_composite_witness :
    (2 : ZMod 15) ∈ jacobiOneSet 15 ∧
      (2 : ZMod 15) ∉ unitSquareSet 15 ∧
      (7 : ZMod 15) ∈ unitSet 15 ∧
      (7 : ZMod 15) ∉ jacobiOneSet 15 ∧
      (jacobiOneSubgroup 15).index = 2 ∧
      (1 : ZMod 105) ∈ jacobiEqPrimeSet 105 3 ∧
      (2 : ZMod 105) ∈ unitSet 105 ∧
      (2 : ZMod 105) ∉ jacobiEqPrimeSet 105 3 := by
  have h2_u15 : (2 : ZMod 15) ∈ unitSet 15 := by decide
  have h7_u15 : (7 : ZMod 15) ∈ unitSet 15 := by decide
  have hj2_3 : _root_.jacobiSym 2 3 = -1 := by
    rw [_root_.jacobiSym.at_two (by decide : Odd 3)]; decide
  have h2_j15 : jacobiSym (2 : ZMod 15) = 1 := by
    change jacobiSym ((2 : ℤ) : ZMod 15) = 1
    rw [jacobiSym_intCast, _root_.jacobiSym.at_two ⟨7, by norm_num⟩, ZMod.χ₈_nat_mod_eight]; decide
  have h7_j15 : jacobiSym (7 : ZMod 15) = -1 := by
    change jacobiSym ((7 : ℤ) : ZMod 15) = -1
    rw [jacobiSym_intCast, show (15 : ℕ) = 3 * 5 by norm_num,
      _root_.jacobiSym.mul_right' 7 (by decide) (by decide),
      _root_.jacobiSym.mod_left 7 3, _root_.jacobiSym.mod_left 7 5,
      show (7 : ℤ) % (3 : ℕ) = 1 by norm_num, show (7 : ℤ) % (5 : ℕ) = 2 by norm_num,
      _root_.jacobiSym.one_left, _root_.jacobiSym.at_two (by decide : Odd 5)]; decide
  have h2_notsq15 : (2 : ZMod 15) ∉ unitSquareSet 15 := fun hsq ↦ by
    have hsq3 : (ZMod.castHom (by decide : 3 ∣ 15) (ZMod 3) (2 : ZMod 15)) ∈ unitSquareSet 3 := by
      rw [← image_castHom_unitSquareSet (by decide : 3 ∣ 15)]; exact ⟨2, hsq, rfl⟩
    rw [← jacobiOneSet_prime_eq_unitSquareSet Nat.prime_three, mem_jacobiOneSet_iff,
      show ZMod.castHom (by decide : 3 ∣ 15) (ZMod 3) (2 : ZMod 15) = ((2 : ℤ) : ZMod 3) by decide,
      jacobiSym_intCast] at hsq3
    omega
  have hind15 : (jacobiOneSubgroup 15).index = 2 :=
    index_jacobiOneSubgroup_of_not_isSquare ⟨7, by norm_num⟩ fun ⟨k, hk⟩ ↦ by
      have hk4 : k < 4 := by nlinarith
      interval_cases k <;> omega
  have h2_notL105 : (2 : ZMod 105) ∉ jacobiEqPrimeSet 105 3 := by
    have : NeZero 105 := ⟨by decide⟩
    rw [mem_jacobiEqPrimeSet_iff_castHom (by decide : 3 ∣ 105)]
    rintro ⟨-, heq⟩
    have hj105 : jacobiSym (2 : ZMod 105) = 1 := by
      change jacobiSym ((2 : ℤ) : ZMod 105) = 1
      rw [jacobiSym_intCast, _root_.jacobiSym.at_two ⟨52, by norm_num⟩, ZMod.χ₈_nat_mod_eight]
      decide
    rw [hj105, show ZMod.castHom (by decide : 3 ∣ 105) (ZMod 3) (2 : ZMod 105) =
      ((2 : ℤ) : ZMod 3) by decide, jacobiSym_intCast, hj2_3] at heq
    omega
  exact ⟨⟨h2_u15, h2_j15⟩, h2_notsq15, h7_u15, fun h ↦ by have := h.2; omega, hind15,
    one_mem_jacobiEqPrimeSet (by decide : 3 ∣ 105), by decide, h2_notL105⟩

end Papers.arxiv_2201_00127
