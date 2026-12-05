module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anwesh Ray, "Diophantine equations of the
   form $Y^n=f(X)$ over function fields", arXiv:2207.03080v1, https://arxiv.org/abs/2207.03080.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.FunctionField.ConstantZpExtension
public import PaperLib.NumberTheory.FunctionField.ConstantClassNumber
public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2207_03080.FunctionField
public import TauCeti.FieldTheory.FunctionField.Basic
public import TauCeti.FieldTheory.FunctionField.HolomorphyRing.Basic
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.ClassNumber

import PaperLib.NumberTheory.FunctionField.ZetaSeries
import Mathlib.Algebra.CharP.Algebra
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Basic
import TauCeti.FieldTheory.FunctionField.ConstantField
import TauCeti.FieldTheory.FunctionField.HolomorphyRing.Extension
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.FunctionField.RiemannRoch.RatFunc

/-!
# Constancy of Solutions in Constant $\mathbb{Z}_p$-Extensions

Formalization of the constant $\mathbb{Z}_p$-tower results of Anwesh Ray, *Diophantine equations
of the form $Y^n=f(X)$ over function fields* (`arXiv:2207.03080v1`): primary torsion bounds in
constant $\mathbb{Z}_p$-towers, constancy of $\mathcal{O}_\infty^{(p)}$-solutions to
$Y^{q^k} = f(X)$ and $Y^p = f(X)$, non-base-field algebraic constant witnesses, and
counterexamples for the omitted $p = q$ condition, the invalid field-level deduction
$\mathcal{O}_\infty^{(p)} \implies F_\infty^{(p)}$, and the non-$\ell$-power finiteness remark.

## Main declarations

- `Papers.«arxiv-2207.03080».constantLayerPrimaryTorsionCard`,
  `Papers.«arxiv-2207.03080».classGroupTorsionCount_eq_of_qPrimaryTorsionCard_le`: the $q$-primary
  torsion count $h_n(p, q)$ of $\mathrm{Cl}^0(F_n^{(p)})$ and its torsion-stabilization bridge.
- `Papers.«arxiv-2207.03080».theorem_3_1_part1`,
  `Papers.«arxiv-2207.03080».theorem_3_1_part1_bddAbove`,
  `Papers.«arxiv-2207.03080».theorem_3_1_part2`,
  `Papers.«arxiv-2207.03080».theorem_3_1_part2_not_dvd`: uniform boundedness of $h_n(p, q)$ for
  $p \neq q$ and triviality $h_n(p, p) = 1$ when $p \nmid h_F$.
- `Papers.«arxiv-2207.03080».theorem_3_2_part1`,
  `Papers.«arxiv-2207.03080».theorem_3_2_part1_pow`,
  `Papers.«arxiv-2207.03080».theorem_3_2_part2`,
  `Papers.«arxiv-2207.03080».theorem_3_2_part2_pow`: constancy of solutions in
  $\mathcal{O}_\infty^{(p)}$ for $Y^{q^k} = f(X)$ ($p \neq q$, $k \ge K_0$) and for $Y^p = f(X)$
  ($p \nmid h_F$).
- `Papers.«arxiv-2207.03080».theorem_3_2_part2_counterexample`,
  `Papers.«arxiv-2207.03080».theorem_3_2_field_deduction_counterexample`,
  `Papers.«arxiv-2207.03080».theorem_3_2_non_base_constant_witness`,
  `Papers.«arxiv-2207.03080».intro_finiteness_counterexample`: counterexamples when $p \neq q$ in
  the $p \nmid h_F$ assertion and for the field-level deduction in `main.tex:357`, non-base-field
  constant witness in $\kappa_1^{(2)} \setminus \kappa$, and infinite family of non-$\ell$-power
  exponents $2 \cdot 3^r$ over $\mathbb{F}_3(T)$.

## Source correspondence

- Leitzel--Rosen theorem (Theorem 3.1(1)–(2)):
  `constantLayerPrimaryTorsionCard`, `theorem_3_1_part1`, `theorem_3_1_part1_bddAbove`,
  `theorem_3_1_part2`, `theorem_3_1_part2_not_dvd`.
- Constant $\mathbb{Z}_p$-tower main theorem (Theorem 3.2(1)–(2)): `theorem_3_2_part1`,
  `theorem_3_2_part1_pow`, `theorem_3_2_part2`, `theorem_3_2_part2_pow`,
  `theorem_3_2_part2_counterexample`, `theorem_3_2_field_deduction_counterexample`,
  `theorem_3_2_non_base_constant_witness`.
- Introduction finiteness remark (consequence claimed after Theorem 3.2):
  `intro_finiteness_counterexample`.

## Formalization notes

- In Theorem 3.2(2) (and the matching Introduction statement), the
  condition $p = q$ is omitted from the statement while used in the proof; when $p \neq q$,
  $Y^p = X^2(X - 1)^2$ over $\mathbb{F}_5(T)$ with $p = 2, q = 3$ admits the non-constant
  solution $(T, T(T - 1)) \in \mathcal{O}_\infty^{(2)}$ (`theorem_3_2_part2_counterexample`).
- The proof of Theorem 3.2(1) (`main.tex:357`) writes *"when $p = q$"* (for $p \neq q$) and
  infers *"no non-constant solutions in $\mathcal{O}_\infty^{(p)}$. Hence, there are no
  non-constant solutions in $F_\infty$ as well."* This $\mathcal{O}_\infty^{(p)} \implies
  F_\infty^{(p)}$ deduction fails over $\mathbb{F}_5(T)$ with $p = 3$, $q = 2$, and
  $f(X) = X(X - 1)$, where $h_n(3, 2) = 1 < 2^1$ forces $\mathcal{O}_\infty^{(3)}$-constancy yet
  $(1/(1 - T^2), T/(1 - T^2)) \in (F_\infty^{(3)})^2$ is a non-constant solution
  (`theorem_3_2_field_deduction_counterexample`).
- In the Introduction remark asserting that for any prime $p$ only finitely many $n$ not a power
  of $\ell$ admit solutions to $Y^n = f(X)$ in $F_\infty^{(p)}$, over $\mathbb{F}_3(T)$ with
  $p = 5$ and $f(X) = X^2(X - 1)^2$, every $n = 2 \cdot 3^r$ ($r \ge 0$) is not a power of $3$
  and admits non-constant solutions in $\mathcal{O}_\infty^{(5)}$
  (`intro_finiteness_counterexample`).
-/

public section

namespace Papers.arxiv_2207_03080

open TauCeti

section LayerTorsion

/-- The `q`-primary torsion cardinality `h_n(p, q)` of the degree-zero divisor class group of the
`n`-th layer `F_n^{(p)}` in the constant `Z_p`-extension of `F / k`. -/
noncomputable def constantLayerPrimaryTorsionCard {k F : Type*} [Field k] [Finite k] [Field F]
    [Algebra k F] (hF : IsFunctionField k F) {p : ℕ} (hp : p ≠ 0) (n q : ℕ) : ℕ :=
  _root_.FunctionField.qPrimaryTorsionCard
    ↥(Divisor.degreeClass
      (_root_.FunctionField.isFunctionField_constantZpExtensionLayer hF hp n)).ker q

/-- Definitional characterization of `constantLayerPrimaryTorsionCard`. -/
theorem constantLayerPrimaryTorsionCard_def {k F : Type*} [Field k] [Finite k] [Field F]
    [Algebra k F] (hF : IsFunctionField k F) {p : ℕ} (hp : p ≠ 0) (n q : ℕ) :
    constantLayerPrimaryTorsionCard hF hp n q =
      _root_.FunctionField.qPrimaryTorsionCard
        ↥(Divisor.degreeClass
          (_root_.FunctionField.isFunctionField_constantZpExtensionLayer hF hp n)).ker q := by rfl

/-- For prime `q`, `constantLayerPrimaryTorsionCard hF hp n q` equals `q` raised to the `q`-adic
valuation of the class number of the `n`-th layer. -/
theorem constantLayerPrimaryTorsionCard_eq_pow_factorization {k F : Type*} [Field k] [Finite k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) {p : ℕ} (hp : p ≠ 0) (n : ℕ)
    {q : ℕ} (hq : q.Prime) :
    constantLayerPrimaryTorsionCard hF hp n q =
      q ^ (Divisor.classNumber
        (_root_.FunctionField.isFunctionField_constantZpExtensionLayer hF
          hp n)).factorization q := by
  have _ := _root_.FunctionField.finite_constantExtensionFiniteLayer (k := k) (F := F) hp n
  have _ := Divisor.finite_ker_degreeClass
    (_root_.FunctionField.isFunctionField_constantZpExtensionLayer hF hp n)
  rw [constantLayerPrimaryTorsionCard_def,
    _root_.FunctionField.qPrimaryTorsionCard_eq_pow_factorization _ hq, Divisor.classNumber_def]

/-- For prime `q`, `constantLayerPrimaryTorsionCard hF hp n q = 1` if and only if `q` does not
divide the class number of the `n`-th layer. -/
theorem constantLayerPrimaryTorsionCard_eq_one_iff_not_dvd {k F : Type*} [Field k] [Finite k]
    [Field F] [Algebra k F] (hF : IsFunctionField k F) {p : ℕ} (hp : p ≠ 0) (n : ℕ)
    {q : ℕ} (hq : q.Prime) :
    constantLayerPrimaryTorsionCard hF hp n q = 1 ↔
      ¬ q ∣ Divisor.classNumber
        (_root_.FunctionField.isFunctionField_constantZpExtensionLayer hF hp n) := by
  have _ := _root_.FunctionField.finite_constantExtensionFiniteLayer (k := k) (F := F) hp n
  have _ := Divisor.finite_ker_degreeClass
    (_root_.FunctionField.isFunctionField_constantZpExtensionLayer hF hp n)
  rw [constantLayerPrimaryTorsionCard_def,
    _root_.FunctionField.qPrimaryTorsionCard_eq_one_iff _ hq, ← Divisor.classNumber_def]

/-- If the `q`-primary torsion subgroup of `Cl^0(F')` has cardinality at most `M < q ^ kExp` for
a prime `q`, then `0 < kExp` and the `q ^ kExp`-torsion stabilizes at `kExp`. -/
theorem classGroupTorsionCount_eq_of_qPrimaryTorsionCard_le {k' F' : Type*} [Field k'] [Finite k']
    [Field F'] [Algebra k' F'] (hF' : IsFunctionField k' F') {q : ℕ} (hq : q.Prime)
    {M kExp : ℕ}
    (hM : _root_.FunctionField.qPrimaryTorsionCard ↥(Divisor.degreeClass hF').ker q ≤ M)
    (hlt : M < q ^ kExp) :
    0 < kExp ∧
      classGroupTorsionCount hF' (q ^ kExp) = classGroupTorsionCount hF' (q ^ (kExp - 1)) := by
  have _ := Divisor.finite_ker_degreeClass hF'
  let G := ↥(Divisor.degreeClass hF').ker
  let e := (Nat.card G).factorization q
  have hqe_lt : q ^ e < q ^ kExp := by
    calc q ^ e
        = _root_.FunctionField.qPrimaryTorsionCard G q :=
          (_root_.FunctionField.qPrimaryTorsionCard_eq_pow_factorization G hq).symm
      _ ≤ M := hM
      _ < q ^ kExp := hlt
  have he_lt : e < kExp := (Nat.pow_lt_pow_iff_right hq.one_lt).mp hqe_lt
  have hkpos : 0 < kExp := lt_of_le_of_lt (Nat.zero_le e) he_lt
  refine ⟨hkpos, ?_⟩
  let P : AddSubgroup G :=
    { carrier := {x : G | ∃ m : ℕ, (q ^ m) • x = 0}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := fun {a b} ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ ↦ ⟨max m₁ m₂, by
        have h1 : (q ^ max m₁ m₂) • a = 0 := by
          obtain ⟨t₁, ht₁⟩ := Nat.pow_dvd_pow q (le_max_left m₁ m₂)
          rw [ht₁, mul_nsmul, hm₁, smul_zero]
        have h2 : (q ^ max m₁ m₂) • b = 0 := by
          obtain ⟨t₂, ht₂⟩ := Nat.pow_dvd_pow q (le_max_right m₁ m₂)
          rw [ht₂, mul_nsmul, hm₂, smul_zero]
        rw [nsmul_add, h1, h2, zero_add]⟩
      neg_mem' := fun {a} ⟨m, hm⟩ ↦ ⟨m, by
        have h0 : (q ^ m) • (-a) + (q ^ m) • a = 0 := by
          rw [← nsmul_add, neg_add_cancel, smul_zero]
        rwa [hm, add_zero] at h0⟩ }
  have hP_card : Nat.card P = q ^ e := by
    change Nat.card {x : G | ∃ m : ℕ, (q ^ m) • x = 0} = q ^ e
    rw [← _root_.FunctionField.qPrimaryTorsionCard_def,
      _root_.FunctionField.qPrimaryTorsionCard_eq_pow_factorization G hq]
  have hkill : ∀ c : G, (q ^ kExp) • c = 0 → (q ^ (kExp - 1)) • c = 0 := by
    intro c hc
    have hcP : c ∈ P := ⟨kExp, hc⟩
    have hord : addOrderOf (⟨c, hcP⟩ : P) ∣ Nat.card P := addOrderOf_dvd_natCard _
    have hnsmul : Nat.card P • (⟨c, hcP⟩ : P) = 0 :=
      addOrderOf_dvd_iff_nsmul_eq_zero.mp hord
    have hqe_c : (q ^ e) • c = 0 := by
      have := congrArg Subtype.val hnsmul
      simpa [hP_card] using this
    obtain ⟨r, hr⟩ := Nat.pow_dvd_pow q (show e ≤ kExp - 1 by omega)
    rw [hr, mul_nsmul, hqe_c, smul_zero]
  have hset : {c : G | (q ^ kExp) • c = 0} = {c : G | (q ^ (kExp - 1)) • c = 0} := by
    ext c
    refine ⟨hkill c, fun hc ↦ ?_⟩
    change (q ^ kExp) • c = 0
    rw [← Nat.sub_add_cancel hkpos, pow_succ, mul_nsmul, hc, smul_zero]
  rw [classGroupTorsionCount_def, classGroupTorsionCount_def, hset]

/-- For distinct primes `p ≠ q` and an algebraic function field `F / k` with finite exact constant
field `k`, the `q`-primary torsion cardinality `h_n(p, q)` of `Cl^0(F_n^{(p)})` is uniformly
bounded over `n : ℕ`. -/
theorem theorem_3_1_part1 {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    ∃ B : ℕ, ∀ n : ℕ, constantLayerPrimaryTorsionCard hF hp.ne_zero n q ≤ B := by
  obtain ⟨B, hB⟩ :=
    _root_.FunctionField.exists_bound_qPrimaryTorsionCard_constantCompositum_pow hF hex hp hq hpq
  refine ⟨q ^ B, fun n ↦ ?_⟩
  have _ := _root_.FunctionField.finiteDimensional_constantExtensionFiniteLayer
    (k := k) (F := F) hp.ne_zero n
  have _ := _root_.FunctionField.finiteDimensional_constantZpExtensionLayer
    (k := k) (F := F) hp.ne_zero n
  have hcomp :=
    _root_.FunctionField.constantCompositum_constantExtensionFiniteLayer_eq_top k F p n
  have hfin :=
    _root_.FunctionField.finrank_constantExtensionFiniteLayer (k := k) (F := F) hp.ne_zero n
  exact (hB n ↥(_root_.FunctionField.constantExtensionFiniteLayer k F p n)
    ↥(_root_.FunctionField.constantZpExtensionLayer k F p n) hcomp hfin).2

/-- Boundedness of the sequence `n ↦ h_n(p, q)` as a `BddAbove` statement when `p ≠ q`. -/
theorem theorem_3_1_part1_bddAbove {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    BddAbove (Set.range fun n ↦ constantLayerPrimaryTorsionCard hF hp.ne_zero n q) := by
  obtain ⟨B, hB⟩ := theorem_3_1_part1 hF hex hp hq hpq
  exact ⟨B, Set.forall_mem_range.mpr hB⟩

/-- If `p` is a prime not dividing the class number `h_F`, then `h_n(p, p) = 1` for every
`n : ℕ`. -/
theorem theorem_3_1_part2 {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {p : ℕ} (hp : p.Prime) (hndvd : ¬ p ∣ Divisor.classNumber hF) :
    ∀ n : ℕ, constantLayerPrimaryTorsionCard hF hp.ne_zero n p = 1 := by
  intro n
  have _ := _root_.FunctionField.finiteDimensional_constantExtensionFiniteLayer
    (k := k) (F := F) hp.ne_zero n
  have _ := _root_.FunctionField.finiteDimensional_constantZpExtensionLayer
    (k := k) (F := F) hp.ne_zero n
  have hcomp :=
    _root_.FunctionField.constantCompositum_constantExtensionFiniteLayer_eq_top k F p n
  have hfin :=
    _root_.FunctionField.finrank_constantExtensionFiniteLayer (k := k) (F := F) hp.ne_zero n
  exact (_root_.FunctionField.qPrimaryTorsionCard_constantCompositum_eq_one_of_not_dvd
    hF hex hcomp hp hfin hndvd).2

/-- If `p` is a prime not dividing `h_F`, then `p` does not divide the class number of any finite
layer `F_n^{(p)}`. -/
theorem theorem_3_1_part2_not_dvd {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {p : ℕ} (hp : p.Prime) (hndvd : ¬ p ∣ Divisor.classNumber hF) :
    ∀ n : ℕ, ¬ p ∣ Divisor.classNumber
      (_root_.FunctionField.isFunctionField_constantZpExtensionLayer hF hp.ne_zero n) := by
  intro n
  exact (constantLayerPrimaryTorsionCard_eq_one_iff_not_dvd hF hp.ne_zero n hp).mp
    (theorem_3_1_part2 hF hex hp hndvd n)

end LayerTorsion

section ConstantTowerConstancy

private lemma mem_layer_holomorphyRing_of_mem_constantZpExtensionIntegers
    {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) {p : ℕ} (hp : p ≠ 0) {Pinf : Place k F} (hPinf : Pinf.degree = 1)
    {x : _root_.FunctionField.constantZpExtension k F p}
    (hx_int : x ∈ _root_.FunctionField.constantZpExtensionIntegers k F p Pinf) {n : ℕ}
    (hxn : (x : AlgebraicClosure F) ∈ _root_.FunctionField.constantZpExtensionLayer k F p n) :
    (⟨(x : AlgebraicClosure F), hxn⟩ :
      _root_.FunctionField.constantZpExtensionLayer k F p n) ∈
      holomorphyRing
        ({_root_.FunctionField.placeAboveConstantZpExtensionLayer hF hp hPinf n}ᶜ :
          Set (Place (_root_.FunctionField.constantExtensionFiniteLayer k F p n)
            (_root_.FunctionField.constantZpExtensionLayer k F p n))) := by
  let R := ↥(holomorphyRing ({Pinf}ᶜ : Set (Place k F)))
  let y : _root_.FunctionField.constantZpExtensionLayer k F p n := ⟨(x : AlgebraicClosure F), hxn⟩
  let ι : _root_.FunctionField.constantZpExtensionLayer k F p n →ₐ[R]
      _root_.FunctionField.constantZpExtension k F p :=
    { (IntermediateField.inclusion
        (_root_.FunctionField.constantZpExtensionLayer_le_constantZpExtension
          k F p n)).toRingHom with
      commutes' := fun _ ↦ Subtype.ext rfl }
  have hinj : Function.Injective ι := fun _ _ h ↦
    IntermediateField.inclusion_injective
      (_root_.FunctionField.constantZpExtensionLayer_le_constantZpExtension k F p n) h
  have hx' : IsIntegral R (ι y) := by
    have hxy : ι y = x := Subtype.ext rfl
    rwa [hxy, ← _root_.FunctionField.mem_constantZpExtensionIntegers_iff]
  have hy_int : IsIntegral R y := (isIntegral_algHom_iff ι hinj).mp hx'
  have _ := _root_.FunctionField.finiteDimensional_constantExtensionFiniteLayer
    (k := k) (F := F) hp n
  have _ := _root_.FunctionField.finiteDimensional_constantZpExtensionLayer
    (k := k) (F := F) hp n
  have hFn := _root_.FunctionField.isFunctionField_constantZpExtensionLayer hF hp n
  have hy_hol := (mem_holomorphyRing_setOf_restrict_mem_iff_isIntegral hF hFn
    (S := ({Pinf}ᶜ : Set (Place k F))) (z := y)).mpr hy_int
  have hset :
      {Q : Place (_root_.FunctionField.constantExtensionFiniteLayer k F p n)
          (_root_.FunctionField.constantZpExtensionLayer k F p n) |
        Q.restrict k F ∈ ({Pinf}ᶜ : Set (Place k F))} =
        ({_root_.FunctionField.placeAboveConstantZpExtensionLayer hF hp hPinf n}ᶜ :
          Set (Place (_root_.FunctionField.constantExtensionFiniteLayer k F p n)
            (_root_.FunctionField.constantZpExtensionLayer k F p n))) := by
    ext Q
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_singleton_iff]
    constructor
    · intro hne heq
      apply hne
      rw [heq, _root_.FunctionField.placeAboveConstantZpExtensionLayer_restrict]
    · intro hne heq
      exact hne (_root_.FunctionField.eq_placeAboveConstantZpExtensionLayer_of_restrict_eq
        hF hp hPinf heq)
  rwa [← hset]

private lemma isAlgebraic_of_mem_constantZpExtensionLayer_range
    {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    {p : ℕ} (hp : p ≠ 0) (n : ℕ)
    {x : _root_.FunctionField.constantZpExtension k F p}
    (hxn : (x : AlgebraicClosure F) ∈ _root_.FunctionField.constantZpExtensionLayer k F p n)
    (hrng : (⟨(x : AlgebraicClosure F), hxn⟩ :
      _root_.FunctionField.constantZpExtensionLayer k F p n) ∈
      Set.range (algebraMap (_root_.FunctionField.constantExtensionFiniteLayer k F p n)
        (_root_.FunctionField.constantZpExtensionLayer k F p n))) :
    IsAlgebraic k (x : AlgebraicClosure F) := by
  obtain ⟨c, hc⟩ := hrng
  have hxc : (x : AlgebraicClosure F) = (c : AlgebraicClosure F) := by
    have := congrArg Subtype.val hc
    simpa only
      [_root_.FunctionField.coe_algebraMap_constantExtensionFiniteLayer_constantZpExtensionLayer]
      using this.symm
  have _ := _root_.FunctionField.finiteDimensional_constantExtensionFiniteLayer
    (k := k) (F := F) hp n
  have hc_alg : IsAlgebraic k c := Algebra.IsAlgebraic.isAlgebraic c
  rw [hxc]
  exact hc_alg.algHom
    (IsScalarTower.toAlgHom k (_root_.FunctionField.constantExtensionFiniteLayer k F p n)
      (AlgebraicClosure F))

private lemma isAlgebraic_of_isAlgebraic_pow {k E : Type*} [Field k] [Field E] [Algebra k E]
    {x : E} {r : ℕ} (hr : 0 < r) (hx : IsAlgebraic k (x ^ r)) : IsAlgebraic k x := by
  obtain ⟨p, hp0, hp⟩ := hx
  refine ⟨p.comp (Polynomial.X ^ r), fun h ↦ ?_, ?_⟩
  · rcases Polynomial.comp_eq_zero_iff.mp h with rfl | ⟨-, hC⟩
    · exact hp0 rfl
    · have hdeg := congrArg Polynomial.natDegree hC
      simp only [Polynomial.natDegree_X_pow, Polynomial.natDegree_C] at hdeg
      omega
  · rw [Polynomial.aeval_comp]
    simpa using hp

private lemma layer_aeval_eq_of_constantZp_eq {k F : Type*} [Field k] [Finite k] [Field F]
    [Algebra k F] (hF : IsFunctionField k F) {p : ℕ} (hp : p ≠ 0) {Pinf : Place k F}
    (hPinf : Pinf.degree = 1) {n m t : ℕ}
    {X₀ Y₀ : _root_.FunctionField.constantZpExtension k F p}
    (hXn : (X₀ : AlgebraicClosure F) ∈ _root_.FunctionField.constantZpExtensionLayer k F p n)
    (hYn : (Y₀ : AlgebraicClosure F) ∈ _root_.FunctionField.constantZpExtensionLayer k F p n)
    (hXhol : (⟨(X₀ : AlgebraicClosure F), hXn⟩ :
      _root_.FunctionField.constantZpExtensionLayer k F p n) ∈
      holomorphyRing
        ({_root_.FunctionField.placeAboveConstantZpExtensionLayer hF hp hPinf n}ᶜ :
          Set (Place (_root_.FunctionField.constantExtensionFiniteLayer k F p n)
            (_root_.FunctionField.constantZpExtensionLayer k F p n))))
    (hYhol : (⟨(Y₀ : AlgebraicClosure F), hYn⟩ :
      _root_.FunctionField.constantZpExtensionLayer k F p n) ∈
      holomorphyRing
        ({_root_.FunctionField.placeAboveConstantZpExtensionLayer hF hp hPinf n}ᶜ :
          Set (Place (_root_.FunctionField.constantExtensionFiniteLayer k F p n)
            (_root_.FunctionField.constantZpExtensionLayer k F p n))))
    {a₀ : k} {a : Fin t → k} {nExp : Fin t → ℕ}
    (heq : Y₀ ^ m = Polynomial.aeval X₀
      (Polynomial.C a₀ * ∏ i : Fin t, (Polynomial.X - Polynomial.C (a i)) ^ nExp i)) :
    (⟨⟨(Y₀ : AlgebraicClosure F), hYn⟩, hYhol⟩ :
      holomorphyRing
        ({_root_.FunctionField.placeAboveConstantZpExtensionLayer hF hp hPinf n}ᶜ :
          Set (Place (_root_.FunctionField.constantExtensionFiniteLayer k F p n)
            (_root_.FunctionField.constantZpExtensionLayer k F p n)))) ^ m =
      Polynomial.aeval
        (⟨⟨(X₀ : AlgebraicClosure F), hXn⟩, hXhol⟩ :
          holomorphyRing
            ({_root_.FunctionField.placeAboveConstantZpExtensionLayer hF hp hPinf n}ᶜ :
              Set (Place (_root_.FunctionField.constantExtensionFiniteLayer k F p n)
                (_root_.FunctionField.constantZpExtensionLayer k F p n))))
        (Polynomial.C
            (algebraMap k (_root_.FunctionField.constantExtensionFiniteLayer k F p n) a₀) *
          ∏ i : Fin t, (Polynomial.X - Polynomial.C
            (algebraMap k
              (_root_.FunctionField.constantExtensionFiniteLayer k F p n) (a i))) ^
            nExp i) := by
  let kn := _root_.FunctionField.constantExtensionFiniteLayer k F p n
  let Fn := _root_.FunctionField.constantZpExtensionLayer k F p n
  let Pn := _root_.FunctionField.placeAboveConstantZpExtensionLayer hF hp hPinf n
  let Xn : holomorphyRing ({Pn}ᶜ : Set (Place kn Fn)) :=
    ⟨⟨(X₀ : AlgebraicClosure F), hXn⟩, hXhol⟩
  let Yn : holomorphyRing ({Pn}ᶜ : Set (Place kn Fn)) :=
    ⟨⟨(Y₀ : AlgebraicClosure F), hYn⟩, hYhol⟩
  let P : Polynomial k :=
    Polynomial.C a₀ * ∏ i : Fin t, (Polynomial.X - Polynomial.C (a i)) ^ nExp i
  have hPmap :
      Polynomial.C (algebraMap k kn a₀) *
        ∏ i : Fin t, (Polynomial.X - Polynomial.C (algebraMap k kn (a i))) ^ nExp i =
      P.map (algebraMap k kn) := by
    simp only [P, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod, Polynomial.map_pow,
      Polynomial.map_sub, Polynomial.map_X]
  have heq_ac : (Y₀ : AlgebraicClosure F) ^ m =
      Polynomial.aeval (X₀ : AlgebraicClosure F) P := by
    have hc := congrArg
      (fun z : _root_.FunctionField.constantZpExtension k F p ↦ (z : AlgebraicClosure F)) heq
    rw [IntermediateField.coe_pow, ← IntermediateField.aeval_coe] at hc
    exact hc
  have hrhs_ac : (((Polynomial.aeval Xn (P.map (algebraMap k kn)) :
      holomorphyRing ({Pn}ᶜ : Set (Place kn Fn))) : Fn) : AlgebraicClosure F) =
      Polynomial.aeval (X₀ : AlgebraicClosure F) P := by
    have hcoe : ((Polynomial.aeval Xn (P.map (algebraMap k kn)) :
        holomorphyRing ({Pn}ᶜ : Set (Place kn Fn))) : Fn) =
        Polynomial.aeval (Xn : Fn) (P.map (algebraMap k kn)) :=
      (Polynomial.aeval_algHom_apply (holomorphyRing ({Pn}ᶜ : Set (Place kn Fn))).val
        Xn (P.map (algebraMap k kn))).symm
    rw [hcoe, Polynomial.aeval_map_algebraMap, ← IntermediateField.aeval_coe]
  rw [hPmap]
  apply Subtype.ext
  apply Subtype.ext
  change (((Yn ^ m : holomorphyRing ({Pn}ᶜ : Set (Place kn Fn))) : Fn) : AlgebraicClosure F) =
    (((Polynomial.aeval Xn (P.map (algebraMap k kn)) :
      holomorphyRing ({Pn}ᶜ : Set (Place kn Fn))) : Fn) : AlgebraicClosure F)
  rw [Subalgebra.coe_pow, IntermediateField.coe_pow, hrhs_ac, ← heq_ac]

/-- For distinct primes `p ≠ q` (`q ≠ ℓ`), there exists `K₀ > 0` such that for all `kExp ≥ K₀`,
every solution `(X₀, Y₀)` in `𝒪_∞^{(p)}` to `Y₀ ^ (q ^ kExp) = f(X₀)` is algebraic over `k`. -/
theorem theorem_3_2_part1 {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {ℓ : ℕ} [Fact ℓ.Prime] [CharP k ℓ]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hqℓ : q ≠ ℓ)
    {Pinf : Place k F} (hPinf : Pinf.degree = 1)
    {t : ℕ} {a₀ : k} (ha₀ : a₀ ≠ 0) {a : Fin t → k} (ha : Function.Injective a)
    {nExp : Fin t → ℕ} (hndiv : ∃ i₀ j₀ : Fin t, i₀ ≠ j₀ ∧ ¬ q ∣ nExp i₀ ∧ ¬ q ∣ nExp j₀) :
    ∃ K₀ : ℕ, 0 < K₀ ∧ ∀ kExp : ℕ, K₀ ≤ kExp →
      ∀ X₀ Y₀ : _root_.FunctionField.constantZpExtension k F p,
        X₀ ∈ _root_.FunctionField.constantZpExtensionIntegers k F p Pinf →
        Y₀ ∈ _root_.FunctionField.constantZpExtensionIntegers k F p Pinf →
        Y₀ ^ (q ^ kExp) = Polynomial.aeval X₀
          (Polynomial.C a₀ * ∏ i : Fin t, (Polynomial.X - Polynomial.C (a i)) ^ nExp i) →
        IsAlgebraic k (X₀ : AlgebraicClosure F) ∧ IsAlgebraic k (Y₀ : AlgebraicClosure F) := by
  obtain ⟨B, hB⟩ := theorem_3_1_part1 hF hex hp hq hpq
  refine ⟨B + 1, Nat.succ_pos B, fun kExp hk X₀ Y₀ hX₀_int hY₀_int heq ↦ ?_⟩
  obtain ⟨n, hXn, hYn⟩ := _root_.FunctionField.mem_constantZpExtension_pair_iff.mp ⟨X₀.2, Y₀.2⟩
  have hXhol := mem_layer_holomorphyRing_of_mem_constantZpExtensionIntegers hF hp.ne_zero hPinf
    hX₀_int hXn
  have hYhol := mem_layer_holomorphyRing_of_mem_constantZpExtensionIntegers hF hp.ne_zero hPinf
    hY₀_int hYn
  have hFn := _root_.FunctionField.isFunctionField_constantZpExtensionLayer hF hp.ne_zero n
  have hexn := _root_.FunctionField.isIntegrallyClosedIn_constantZpExtensionLayer hex hp.ne_zero n
  have _ := _root_.FunctionField.finite_constantExtensionFiniteLayer
    (k := k) (F := F) hp.ne_zero n
  have _ : CharP (_root_.FunctionField.constantExtensionFiniteLayer k F p n) ℓ :=
    charP_of_injective_ringHom (RingHom.injective (algebraMap k _)) ℓ
  have hBlt : B < q ^ kExp := by
    have hB1 : B < 2 ^ (B + 1) := lt_of_lt_of_le
      (Nat.lt_pow_self (by decide) : B < 2 ^ B) (Nat.pow_le_pow_right (by decide) (Nat.le_succ B))
    have h2q : 2 ^ (B + 1) ≤ q ^ (B + 1) := Nat.pow_le_pow_left hq.two_le (B + 1)
    exact lt_of_lt_of_le (lt_of_lt_of_le hB1 h2q) (Nat.pow_le_pow_right hq.pos hk)
  obtain ⟨hkpos, hstab⟩ := classGroupTorsionCount_eq_of_qPrimaryTorsionCard_le hFn hq
    (by simpa [constantLayerPrimaryTorsionCard_def] using hB n) hBlt
  have hPinf_n :
      (_root_.FunctionField.placeAboveConstantZpExtensionLayer hF hp.ne_zero hPinf n).degree =
        1 := _root_.FunctionField.placeAboveConstantZpExtensionLayer_degree hF hp.ne_zero hPinf n
  have ha₀' :
      algebraMap k (_root_.FunctionField.constantExtensionFiniteLayer k F p n) a₀ ≠ 0 := by
    simpa using ha₀
  have ha' : Function.Injective
      (fun i ↦ algebraMap k (_root_.FunctionField.constantExtensionFiniteLayer k F p n) (a i)) :=
    (RingHom.injective (algebraMap k _)).comp ha
  have hconst := theorem_2_3 hFn hexn hq hqℓ hkpos hstab hPinf_n ha₀' ha' hndiv
    (layer_aeval_eq_of_constantZp_eq hF hp.ne_zero hPinf hXn hYn hXhol hYhol heq)
  exact ⟨isAlgebraic_of_mem_constantZpExtensionLayer_range hp.ne_zero n hXn hconst.1,
    isAlgebraic_of_mem_constantZpExtensionLayer_range hp.ne_zero n hYn hconst.2⟩

/-- Power corollary in the constant `Z_p`-tower for `p ≠ q`: there exists `K₀ > 0` such that
for any `m > 0` divisible by `q ^ K₀`, every solution `(X₀, Y₀)` in `𝒪_∞^{(p)}` to
`Y₀ ^ m = f(X₀)` is algebraic over `k`. -/
theorem theorem_3_2_part1_pow {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {ℓ : ℕ} [Fact ℓ.Prime] [CharP k ℓ]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hqℓ : q ≠ ℓ)
    {Pinf : Place k F} (hPinf : Pinf.degree = 1)
    {t : ℕ} {a₀ : k} (ha₀ : a₀ ≠ 0) {a : Fin t → k} (ha : Function.Injective a)
    {nExp : Fin t → ℕ} (hndiv : ∃ i₀ j₀ : Fin t, i₀ ≠ j₀ ∧ ¬ q ∣ nExp i₀ ∧ ¬ q ∣ nExp j₀) :
    ∃ K₀ : ℕ, 0 < K₀ ∧ ∀ m : ℕ, 0 < m → q ^ K₀ ∣ m →
      ∀ X₀ Y₀ : _root_.FunctionField.constantZpExtension k F p,
        X₀ ∈ _root_.FunctionField.constantZpExtensionIntegers k F p Pinf →
        Y₀ ∈ _root_.FunctionField.constantZpExtensionIntegers k F p Pinf →
        Y₀ ^ m = Polynomial.aeval X₀
          (Polynomial.C a₀ * ∏ i : Fin t, (Polynomial.X - Polynomial.C (a i)) ^ nExp i) →
        IsAlgebraic k (X₀ : AlgebraicClosure F) ∧ IsAlgebraic k (Y₀ : AlgebraicClosure F) := by
  obtain ⟨K₀, hK₀pos, hmain⟩ := theorem_3_2_part1 hF hex hp hq hpq hqℓ hPinf ha₀ ha hndiv
  refine ⟨K₀, hK₀pos, fun m hm ⟨r, hr⟩ X₀ Y₀ hX₀_int hY₀_int heq ↦ ?_⟩
  subst hr
  have hrpos : 0 < r := Nat.pos_of_mul_pos_left hm
  rw [mul_comm, pow_mul] at heq
  have hYpow_int : Y₀ ^ r ∈ _root_.FunctionField.constantZpExtensionIntegers k F p Pinf :=
    Subalgebra.pow_mem _ hY₀_int r
  have ⟨hXalg, hYralg⟩ := hmain K₀ le_rfl X₀ (Y₀ ^ r) hX₀_int hYpow_int heq
  refine ⟨hXalg, isAlgebraic_of_isAlgebraic_pow hrpos ?_⟩
  simpa only [IntermediateField.coe_pow] using hYralg

/-- Repaired `p = q` constancy result: if `p ≠ ℓ` is a prime not dividing `h_F` and failing to
divide at least two exponents `nExp i₀, nExp j₀`, then every solution `(X₀, Y₀)` in `𝒪_∞^{(p)}`
to `Y₀ ^ p = f(X₀)` is algebraic over `k`. -/
theorem theorem_3_2_part2 {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {ℓ : ℕ} [Fact ℓ.Prime] [CharP k ℓ]
    {p : ℕ} (hp : p.Prime) (hpℓ : p ≠ ℓ) (hph : ¬ p ∣ Divisor.classNumber hF)
    {Pinf : Place k F} (hPinf : Pinf.degree = 1)
    {t : ℕ} {a₀ : k} (ha₀ : a₀ ≠ 0) {a : Fin t → k} (ha : Function.Injective a)
    {nExp : Fin t → ℕ} (hndiv : ∃ i₀ j₀ : Fin t, i₀ ≠ j₀ ∧ ¬ p ∣ nExp i₀ ∧ ¬ p ∣ nExp j₀)
    {X₀ Y₀ : _root_.FunctionField.constantZpExtension k F p}
    (hX₀ : X₀ ∈ _root_.FunctionField.constantZpExtensionIntegers k F p Pinf)
    (hY₀ : Y₀ ∈ _root_.FunctionField.constantZpExtensionIntegers k F p Pinf)
    (heq : Y₀ ^ p = Polynomial.aeval X₀
      (Polynomial.C a₀ * ∏ i : Fin t, (Polynomial.X - Polynomial.C (a i)) ^ nExp i)) :
    IsAlgebraic k (X₀ : AlgebraicClosure F) ∧ IsAlgebraic k (Y₀ : AlgebraicClosure F) := by
  obtain ⟨n, hXn, hYn⟩ := _root_.FunctionField.mem_constantZpExtension_pair_iff.mp ⟨X₀.2, Y₀.2⟩
  have hXhol := mem_layer_holomorphyRing_of_mem_constantZpExtensionIntegers hF hp.ne_zero hPinf
    hX₀ hXn
  have hYhol := mem_layer_holomorphyRing_of_mem_constantZpExtensionIntegers hF hp.ne_zero hPinf
    hY₀ hYn
  have hFn := _root_.FunctionField.isFunctionField_constantZpExtensionLayer hF hp.ne_zero n
  have hexn := _root_.FunctionField.isIntegrallyClosedIn_constantZpExtensionLayer hex hp.ne_zero n
  have _ := _root_.FunctionField.finite_constantExtensionFiniteLayer
    (k := k) (F := F) hp.ne_zero n
  have _ : CharP (_root_.FunctionField.constantExtensionFiniteLayer k F p n) ℓ :=
    charP_of_injective_ringHom (RingHom.injective (algebraMap k _)) ℓ
  have hph_n := theorem_3_1_part2_not_dvd hF hex hp hph n
  have hPinf_n :
      (_root_.FunctionField.placeAboveConstantZpExtensionLayer hF hp.ne_zero hPinf n).degree =
        1 := _root_.FunctionField.placeAboveConstantZpExtensionLayer_degree hF hp.ne_zero hPinf n
  have ha₀' :
      algebraMap k (_root_.FunctionField.constantExtensionFiniteLayer k F p n) a₀ ≠ 0 := by
    simpa using ha₀
  have ha' : Function.Injective
      (fun i ↦ algebraMap k (_root_.FunctionField.constantExtensionFiniteLayer k F p n) (a i)) :=
    (RingHom.injective (algebraMap k _)).comp ha
  have hconst := remark_2_5_part1 hFn hexn hp hpℓ hph_n hPinf_n ha₀' ha' hndiv
    (layer_aeval_eq_of_constantZp_eq hF hp.ne_zero hPinf hXn hYn hXhol hYhol heq)
  exact ⟨isAlgebraic_of_mem_constantZpExtensionLayer_range hp.ne_zero n hXn hconst.1,
    isAlgebraic_of_mem_constantZpExtensionLayer_range hp.ne_zero n hYn hconst.2⟩

/-- Power corollary when `p ∤ h_F` (`p ≠ ℓ`): for any `m > 0` divisible by `p`, every solution
`(X₀, Y₀)` in `𝒪_∞^{(p)}` to `Y₀ ^ m = f(X₀)` is algebraic over `k`. -/
theorem theorem_3_2_part2_pow {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {ℓ : ℕ} [Fact ℓ.Prime] [CharP k ℓ]
    {p m : ℕ} (hm : 0 < m) (hp : p.Prime) (hpℓ : p ≠ ℓ) (hpm : p ∣ m)
    (hph : ¬ p ∣ Divisor.classNumber hF) {Pinf : Place k F} (hPinf : Pinf.degree = 1)
    {t : ℕ} {a₀ : k} (ha₀ : a₀ ≠ 0) {a : Fin t → k} (ha : Function.Injective a)
    {nExp : Fin t → ℕ} (hndiv : ∃ i₀ j₀ : Fin t, i₀ ≠ j₀ ∧ ¬ p ∣ nExp i₀ ∧ ¬ p ∣ nExp j₀)
    {X₀ Y₀ : _root_.FunctionField.constantZpExtension k F p}
    (hX₀ : X₀ ∈ _root_.FunctionField.constantZpExtensionIntegers k F p Pinf)
    (hY₀ : Y₀ ∈ _root_.FunctionField.constantZpExtensionIntegers k F p Pinf)
    (heq : Y₀ ^ m = Polynomial.aeval X₀
      (Polynomial.C a₀ * ∏ i : Fin t, (Polynomial.X - Polynomial.C (a i)) ^ nExp i)) :
    IsAlgebraic k (X₀ : AlgebraicClosure F) ∧ IsAlgebraic k (Y₀ : AlgebraicClosure F) := by
  obtain ⟨r, rfl⟩ := hpm
  have hrpos : 0 < r := Nat.pos_of_mul_pos_left hm
  rw [mul_comm, pow_mul] at heq
  have hYpow_int : Y₀ ^ r ∈ _root_.FunctionField.constantZpExtensionIntegers k F p Pinf :=
    Subalgebra.pow_mem _ hY₀ r
  have ⟨hXalg, hYralg⟩ := theorem_3_2_part2 hF hex hp hpℓ hph hPinf ha₀ ha hndiv hX₀ hYpow_int heq
  refine ⟨hXalg, isAlgebraic_of_isAlgebraic_pow hrpos ?_⟩
  simpa only [IntermediateField.coe_pow] using hYralg

end ConstantTowerConstancy

section CounterexamplesAndWitnesses

private lemma lift_holomorphyRing_mem_integers {k F : Type*} [Field k] [Finite k] [Field F]
    [Algebra k F] (p : ℕ) (Pinf : Place k F)
    (x : holomorphyRing ({Pinf}ᶜ : Set (Place k F))) :
    algebraMap F (_root_.FunctionField.constantZpExtension k F p) (x : F) ∈
      _root_.FunctionField.constantZpExtensionIntegers k F p Pinf := by
  rw [_root_.FunctionField.mem_constantZpExtensionIntegers_iff]
  change IsIntegral ↥(holomorphyRing ({Pinf}ᶜ : Set (Place k F)))
    (algebraMap ↥(holomorphyRing ({Pinf}ᶜ : Set (Place k F)))
      (_root_.FunctionField.constantZpExtension k F p) x)
  exact isIntegral_algebraMap

private lemma not_isAlgebraic_of_ratFunc_not_mem_range {k : Type*} [Field k] [Finite k] (p : ℕ)
    {z : RatFunc k} (hz : z ∉ Set.range (algebraMap k (RatFunc k))) :
    ¬ IsAlgebraic k ((algebraMap (RatFunc k)
      (_root_.FunctionField.constantZpExtension k (RatFunc k) p) z :
        _root_.FunctionField.constantZpExtension k (RatFunc k) p) :
      AlgebraicClosure (RatFunc k)) := by
  intro halg
  have h1 : IsAlgebraic k (algebraMap (RatFunc k) (AlgebraicClosure (RatFunc k)) z) := by
    rwa [IsScalarTower.algebraMap_apply (RatFunc k)
      (_root_.FunctionField.constantZpExtension k (RatFunc k) p) (AlgebraicClosure (RatFunc k)),
      IntermediateField.algebraMap_apply]
  have hz_alg : IsAlgebraic k z :=
    (isAlgebraic_algebraMap_iff (RingHom.injective (algebraMap (RatFunc k)
      (AlgebraicClosure (RatFunc k))))).mp h1
  exact hz (isIntegrallyClosedIn_ratFunc.algebraMap_eq_of_integral hz_alg.isIntegral)

private lemma aeval_lift_holomorphyRing {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (p : ℕ) (Pinf : Place k F) (x : holomorphyRing ({Pinf}ᶜ : Set (Place k F)))
    (f : Polynomial k) :
    Polynomial.aeval (algebraMap F (_root_.FunctionField.constantZpExtension k F p) (x : F)) f =
      algebraMap F (_root_.FunctionField.constantZpExtension k F p)
        ((Polynomial.aeval x f : holomorphyRing ({Pinf}ᶜ : Set (Place k F))) : F) := by
  let φ : holomorphyRing ({Pinf}ᶜ : Set (Place k F)) →ₐ[k]
      _root_.FunctionField.constantZpExtension k F p :=
    (IsScalarTower.toAlgHom k F (_root_.FunctionField.constantZpExtension k F p)).comp
      (holomorphyRing ({Pinf}ᶜ : Set (Place k F))).val
  simpa [φ] using Polynomial.aeval_algHom_apply φ x f

/-- Counterexample showing that the `p = q` hypothesis cannot be omitted from the `p ∤ h_F`
criterion in the constant `Z_p`-tower: over `ZMod 5`, `RatFunc (ZMod 5)`, with `p = 2, q = 3`,
and `f(X) = X^2 (X - 1)^2`, all stated hypotheses without `p = q` hold, yet `(T, T(T - 1))`
gives a non-constant solution to `Y ^ 2 = f(X)` in `𝒪_∞^{(2)}`. -/
theorem theorem_3_2_part2_counterexample :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let hF := IsFunctionField.ratFunc (ZMod 5)
    let Pinf := Place.infty (ZMod 5)
    let a : Fin 2 → ZMod 5 := ![0, 1]
    let nExp : Fin 2 → ℕ := ![2, 2]
    let f : Polynomial (ZMod 5) :=
      Polynomial.C 1 * ∏ i : Fin 2, (Polynomial.X - Polynomial.C (a i)) ^ nExp i
    Nat.Prime 2 ∧ Nat.Prime 3 ∧ Nat.Prime 5 ∧ (3 : ℕ) ≠ 5 ∧
      ¬ 2 ∣ Divisor.classNumber hF ∧ Pinf.degree = 1 ∧ (1 : ZMod 5) ≠ 0 ∧
      Function.Injective a ∧
      (∃ i₀ j₀ : Fin 2, i₀ ≠ j₀ ∧ ¬ 3 ∣ nExp i₀ ∧ ¬ 3 ∣ nExp j₀) ∧
      (∃ X₀ Y₀ : _root_.FunctionField.constantZpExtension (ZMod 5) (RatFunc (ZMod 5)) 2,
        X₀ ∈ _root_.FunctionField.constantZpExtensionIntegers (ZMod 5) (RatFunc (ZMod 5)) 2 Pinf ∧
        Y₀ ∈ _root_.FunctionField.constantZpExtensionIntegers (ZMod 5) (RatFunc (ZMod 5)) 2 Pinf ∧
        Y₀ ^ 2 = Polynomial.aeval X₀ f ∧
        ¬ IsAlgebraic (ZMod 5) (X₀ : AlgebraicClosure (RatFunc (ZMod 5))) ∧
        ¬ IsAlgebraic (ZMod 5) (Y₀ : AlgebraicClosure (RatFunc (ZMod 5)))) := by
  intro h5 hF Pinf a nExp f
  have ha_inj : Function.Injective a := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [a]
  have hndvd2 : ¬ 2 ∣ Divisor.classNumber hF := by
    rw [Divisor.classNumber_ratFunc]; decide
  have hXmem : (RatFunc.X : RatFunc (ZMod 5)) ∈
      holomorphyRing ({Pinf}ᶜ : Set (Place (ZMod 5) (RatFunc (ZMod 5)))) := by
    rw [mem_holomorphyRing_iff]
    intro Q hQ; by_contra hnot
    exact hQ (Place.X_notMem_integers_iff_eq_infty.mp hnot)
  let T : holomorphyRing ({Pinf}ᶜ : Set (Place (ZMod 5) (RatFunc (ZMod 5)))) :=
    ⟨RatFunc.X, hXmem⟩
  let Yb : holomorphyRing ({Pinf}ᶜ : Set (Place (ZMod 5) (RatFunc (ZMod 5)))) := T * (T - 1)
  let X₀ := algebraMap (RatFunc (ZMod 5))
    (_root_.FunctionField.constantZpExtension (ZMod 5) (RatFunc (ZMod 5)) 2)
    (T : RatFunc (ZMod 5))
  let Y₀ := algebraMap (RatFunc (ZMod 5))
    (_root_.FunctionField.constantZpExtension (ZMod 5) (RatFunc (ZMod 5)) 2)
    (Yb : RatFunc (ZMod 5))
  have hT_nc : (T : RatFunc (ZMod 5)) ∉ Set.range (algebraMap (ZMod 5) (RatFunc (ZMod 5))) := by
    rintro ⟨c, hc⟩
    have h1 := congrArg Pinf.ord hc
    have hXord : Pinf.ord (RatFunc.X : RatFunc (ZMod 5)) = -1 := by simp [Pinf]
    change Pinf.ord (algebraMap (ZMod 5) (RatFunc (ZMod 5)) c) = Pinf.ord RatFunc.X at h1
    rw [Pinf.ord_algebraMap, hXord] at h1
    exact absurd h1 (by decide)
  have hYb_nc : (Yb : RatFunc (ZMod 5)) ∉ Set.range (algebraMap (ZMod 5) (RatFunc (ZMod 5))) := by
    rintro ⟨c, hc⟩
    have h1 := congrArg Pinf.ord hc
    have hYord : Pinf.ord (Yb : RatFunc (ZMod 5)) = -2 := by
      simpa [Yb, T, Pinf] using Place.ord_infty_algebraMap_mul_X_zpow_mul_X_sub_one_zpow
        (k := ZMod 5) one_ne_zero 1 1
    rw [Pinf.ord_algebraMap, hYord] at h1
    exact absurd h1 (by decide)
  refine ⟨by decide, by decide, by decide, by decide, hndvd2, Place.degree_infty (ZMod 5),
    one_ne_zero, ha_inj, ⟨0, 1, by decide, by decide, by decide⟩, X₀, Y₀,
    lift_holomorphyRing_mem_integers 2 Pinf T,
    lift_holomorphyRing_mem_integers 2 Pinf Yb, ?_,
    not_isAlgebraic_of_ratFunc_not_mem_range 2 hT_nc,
    not_isAlgebraic_of_ratFunc_not_mem_range 2 hYb_nc⟩
  rw [aeval_lift_holomorphyRing]
  have heq_base : Yb ^ 2 = Polynomial.aeval T f := by
    simp only [Yb, f, Fin.prod_univ_two, a, nExp]
    simp [mul_pow]
  rw [← heq_base, ← map_pow]
  rfl

/-- Witness showing that constant solutions in `𝒪_∞^{(p)}` need not lie in the base field `k`:
over `k = ZMod 3`, `F = RatFunc (ZMod 3)`, `p = 2`, `q = 5`, `f(X) = X(X - 1)`, a root of
`X ^ 2 - X - 1` yields a solution `(X₀, 1)` in `𝒪_∞^{(2)}` to `Y ^ 5 = f(X)` lying in
`κ_1^{(2)} \setminus κ`. -/
theorem theorem_3_2_non_base_constant_witness :
    let Pinf := Place.infty (ZMod 3)
    let a : Fin 2 → ZMod 3 := ![0, 1]
    let nExp : Fin 2 → ℕ := ![1, 1]
    let f : Polynomial (ZMod 3) :=
      Polynomial.C 1 * ∏ i : Fin 2, (Polynomial.X - Polynomial.C (a i)) ^ nExp i
    ∃ X₀ Y₀ : _root_.FunctionField.constantZpExtension (ZMod 3) (RatFunc (ZMod 3)) 2,
      X₀ ∈ _root_.FunctionField.constantZpExtensionIntegers (ZMod 3) (RatFunc (ZMod 3)) 2 Pinf ∧
      Y₀ ∈ _root_.FunctionField.constantZpExtensionIntegers (ZMod 3) (RatFunc (ZMod 3)) 2 Pinf ∧
      Y₀ ^ 5 = Polynomial.aeval X₀ f ∧
      IsAlgebraic (ZMod 3) (X₀ : AlgebraicClosure (RatFunc (ZMod 3))) ∧
      (X₀ : AlgebraicClosure (RatFunc (ZMod 3))) ∈
        _root_.FunctionField.constantExtensionFiniteLayer (ZMod 3) (RatFunc (ZMod 3)) 2 1 ∧
      (X₀ : AlgebraicClosure (RatFunc (ZMod 3))) ∉
        Set.range (algebraMap (ZMod 3) (AlgebraicClosure (RatFunc (ZMod 3)))) := by
  intro Pinf a nExp f
  let P : Polynomial (AlgebraicClosure (RatFunc (ZMod 3))) :=
    Polynomial.X ^ 2 - Polynomial.X - 1
  have hdeg : P.degree ≠ 0 := by
    have hP : P = Polynomial.X ^ 2 + Polynomial.C (-1) * Polynomial.X + Polynomial.C (-1) := by
      simp [P]; ring
    have hnat : P.natDegree = 2 := by
      rw [hP]
      compute_degree!
    intro h0
    have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr h0.le
    omega
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root P hdeg
  have hα_sq : α ^ 2 = α + 1 := by
    have h0 : α ^ 2 - α - 1 = 0 := by simpa [P] using hα
    linear_combination h0
  have hα_pow9 : α ^ (Nat.card (ZMod 3) ^ (2 ^ 1)) = α := by
    have hcard : Nat.card (ZMod 3) ^ (2 ^ 1) = 9 := by
      rw [Nat.card_zmod]; norm_num
    rw [hcard]
    have h3 : α ^ 3 = 1 - α := by
      have h3c : (3 : AlgebraicClosure (RatFunc (ZMod 3))) = 0 := by
        rw [← map_ofNat (algebraMap (ZMod 3) (AlgebraicClosure (RatFunc (ZMod 3)))) 3,
          show (3 : ZMod 3) = 0 from by decide, map_zero]
      calc α ^ 3 = α * α ^ 2 := by ring
        _ = α * (α + 1) := by rw [hα_sq]
        _ = α ^ 2 + α := by ring
        _ = (α + 1) + α := by rw [hα_sq]
        _ = 1 + (2 : AlgebraicClosure (RatFunc (ZMod 3))) * α := by ring
        _ = 1 - α := by linear_combination h3c * α
    have h4 : α ^ 4 = -1 := by
      calc α ^ 4 = α * α ^ 3 := by ring
        _ = α * (1 - α) := by rw [h3]
        _ = α - α ^ 2 := by ring
        _ = α - (α + 1) := by rw [hα_sq]
        _ = -1 := by ring
    calc α ^ 9 = α * (α ^ 4) ^ 2 := by ring
      _ = α * (-1) ^ 2 := by rw [h4]
      _ = α := by ring
  have hα_fl :
      α ∈ _root_.FunctionField.constantExtensionFiniteLayer (ZMod 3) (RatFunc (ZMod 3)) 2 1 :=
    (_root_.FunctionField.mem_constantExtensionFiniteLayer_iff).mpr hα_pow9
  have hα_zp : α ∈ _root_.FunctionField.constantZpExtension (ZMod 3) (RatFunc (ZMod 3)) 2 :=
    _root_.FunctionField.mem_constantZpExtension_iff.mpr ⟨1,
      (_root_.FunctionField.constantZpExtensionLayer_def (ZMod 3) (RatFunc (ZMod 3)) 2 1).symm ▸
        IntermediateField.subset_adjoin _ _ hα_fl⟩
  let X₀ : _root_.FunctionField.constantZpExtension (ZMod 3) (RatFunc (ZMod 3)) 2 := ⟨α, hα_zp⟩
  have hX₀_alg : IsAlgebraic (ZMod 3) (X₀ : AlgebraicClosure (RatFunc (ZMod 3))) := by
    have _ := _root_.FunctionField.finiteDimensional_constantExtensionFiniteLayer
      (k := ZMod 3) (F := RatFunc (ZMod 3)) (p := 2) (by decide) 1
    exact (Algebra.IsAlgebraic.isAlgebraic (⟨α, hα_fl⟩ :
      _root_.FunctionField.constantExtensionFiniteLayer (ZMod 3) (RatFunc (ZMod 3)) 2 1)).algHom
        (IsScalarTower.toAlgHom (ZMod 3)
          (_root_.FunctionField.constantExtensionFiniteLayer (ZMod 3) (RatFunc (ZMod 3)) 2 1)
          (AlgebraicClosure (RatFunc (ZMod 3))))
  have hX₀_int : X₀ ∈
      _root_.FunctionField.constantZpExtensionIntegers (ZMod 3) (RatFunc (ZMod 3)) 2 Pinf := by
    rw [_root_.FunctionField.mem_constantZpExtensionIntegers_iff]
    refine IsIntegral.tower_top (R := ZMod 3) ?_
    let φ := IsScalarTower.toAlgHom (ZMod 3)
      (_root_.FunctionField.constantZpExtension (ZMod 3) (RatFunc (ZMod 3)) 2)
      (AlgebraicClosure (RatFunc (ZMod 3)))
    have hinj : Function.Injective φ := RingHom.injective φ.toRingHom
    have hX₀_alg' : IsAlgebraic (ZMod 3) (φ X₀) := by
      change IsAlgebraic (ZMod 3)
        (algebraMap _ (AlgebraicClosure (RatFunc (ZMod 3))) X₀)
      rwa [IntermediateField.algebraMap_apply]
    exact ((isAlgebraic_algHom_iff φ hinj).mp hX₀_alg').isIntegral
  have hα_nrange : α ∉ Set.range (algebraMap (ZMod 3) (AlgebraicClosure (RatFunc (ZMod 3)))) := by
    rintro ⟨c, hc⟩
    have hc_eq :
        algebraMap (ZMod 3) (AlgebraicClosure (RatFunc (ZMod 3))) (c ^ 2 - c - 1) = 0 := by
      simp only [map_sub, map_pow, map_one, hc]
      linear_combination hα_sq
    have hc0 : c ^ 2 - c - 1 = 0 :=
      (RingHom.injective (algebraMap (ZMod 3) (AlgebraicClosure (RatFunc (ZMod 3)))))
        (hc_eq.trans (map_zero _).symm)
    fin_cases c <;> revert hc0 <;> decide
  refine ⟨X₀, 1, hX₀_int, Subalgebra.one_mem _, ?_, hX₀_alg, hα_fl, hα_nrange⟩
  rw [one_pow]
  apply Subtype.ext
  have heval : ((Polynomial.aeval X₀ f : _root_.FunctionField.constantZpExtension (ZMod 3)
      (RatFunc (ZMod 3)) 2) : AlgebraicClosure (RatFunc (ZMod 3))) = α * (α - 1) := by
    rw [← IntermediateField.aeval_coe]
    simp [f, Fin.prod_univ_two, a, nExp, X₀]
  rw [IntermediateField.coe_one, heval]
  linear_combination -hα_sq

/-- Counterexample refuting the introduction's non-`ℓ`-power finiteness remark in constant
`Z_p`-towers: over `k = ZMod 3`, `F = RatFunc (ZMod 3)`, `p = 5`, `f(X) = X^2(X - 1)^2` satisfies
the hypotheses for every prime `q ∉ {2, 3}`, yet for every `r : ℕ`, `n = 2 * 3 ^ r` is not a power
of `3` and admits non-constant solutions `(X₀, Y₀)` in `𝒪_∞^{(5)}`. -/
theorem intro_finiteness_counterexample :
    let hF := IsFunctionField.ratFunc (ZMod 3)
    let Pinf := Place.infty (ZMod 3)
    let a : Fin 2 → ZMod 3 := ![0, 1]
    let nExp : Fin 2 → ℕ := ![2, 2]
    let f : Polynomial (ZMod 3) :=
      Polynomial.C 1 * ∏ i : Fin 2, (Polynomial.X - Polynomial.C (a i)) ^ nExp i
    Nat.Prime 5 ∧ (5 : ℕ) ≠ 3 ∧ ¬ 5 ∣ Divisor.classNumber hF ∧ Pinf.degree = 1 ∧
      (1 : ZMod 3) ≠ 0 ∧ Function.Injective a ∧
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 3 → q ≠ 3 ∧ ¬ q ∣ Divisor.classNumber hF ∧
        ∃ i₀ j₀ : Fin 2, i₀ ≠ j₀ ∧ ¬ q ∣ nExp i₀ ∧ ¬ q ∣ nExp j₀) ∧
      (∀ r : ℕ, (¬ ∃ m : ℕ, 2 * 3 ^ r = 3 ^ m) ∧
        ∃ X₀ Y₀ : _root_.FunctionField.constantZpExtension (ZMod 3) (RatFunc (ZMod 3)) 5,
          X₀ ∈ _root_.FunctionField.constantZpExtensionIntegers
            (ZMod 3) (RatFunc (ZMod 3)) 5 Pinf ∧
          Y₀ ∈ _root_.FunctionField.constantZpExtensionIntegers
            (ZMod 3) (RatFunc (ZMod 3)) 5 Pinf ∧
          Y₀ ^ (2 * 3 ^ r) = Polynomial.aeval X₀ f ∧
          ¬ IsAlgebraic (ZMod 3) (X₀ : AlgebraicClosure (RatFunc (ZMod 3))) ∧
          ¬ IsAlgebraic (ZMod 3) (Y₀ : AlgebraicClosure (RatFunc (ZMod 3)))) := by
  intro hF Pinf a nExp f
  obtain ⟨ha_inj, ha0, hdeg, hqcond, h23, _⟩ := remark_2_5_part3_counterexample
  have hndvd5 : ¬ 5 ∣ Divisor.classNumber hF := by
    rw [Divisor.classNumber_ratFunc]; decide
  refine ⟨by decide, by decide, hndvd5, hdeg, ha0, ha_inj,
    fun q hq hq2 hq3 ↦ ⟨hq3, hqcond q hq hq2 hq3⟩, fun r ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨m, hm⟩
    have hdvd2 : 2 ∣ 3 ^ m := hm ▸ dvd_mul_right 2 (3 ^ r)
    exact absurd (Nat.Prime.dvd_of_dvd_pow Nat.prime_two hdvd2) (by decide)
  · obtain ⟨Xb, Yb, heq_b, hX_nc, hY_nc⟩ := h23 r
    let X₀ := algebraMap (RatFunc (ZMod 3))
      (_root_.FunctionField.constantZpExtension (ZMod 3) (RatFunc (ZMod 3)) 5)
      (Xb : RatFunc (ZMod 3))
    let Y₀ := algebraMap (RatFunc (ZMod 3))
      (_root_.FunctionField.constantZpExtension (ZMod 3) (RatFunc (ZMod 3)) 5)
      (Yb : RatFunc (ZMod 3))
    refine ⟨X₀, Y₀, lift_holomorphyRing_mem_integers 5 Pinf Xb,
      lift_holomorphyRing_mem_integers 5 Pinf Yb, ?_,
      not_isAlgebraic_of_ratFunc_not_mem_range 5 hX_nc,
      not_isAlgebraic_of_ratFunc_not_mem_range 5 hY_nc⟩
    rw [aeval_lift_holomorphyRing, ← heq_b, ← map_pow]
    rfl

/-- Counterexample refuting the field-level deduction in the proof of Theorem 3.2
(`main.tex:357`, `𝒪_∞^{(p)} → F_∞^{(p)}`) and the `F_∞^{(p)}` wording at `main.tex:236`:
over `k = ZMod 5`, `F = RatFunc (ZMod 5)`, `p = 3`, `q = 2`, and `f(X) = X(X - 1)`,
`h_n(3, 2) = 1 < 2^1` holds for every layer `n` and every solution in `𝒪_∞^{(3)}` to
`Y^2 = f(X)` is algebraic over `ZMod 5`, yet `(1 / (1 - T^2), T / (1 - T^2))` yields a
non-constant solution in `(F_∞^{(3)})^2`. -/
theorem theorem_3_2_field_deduction_counterexample :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let hF := IsFunctionField.ratFunc (ZMod 5)
    let Pinf := Place.infty (ZMod 5)
    let a : Fin 2 → ZMod 5 := fun i ↦ (i : ZMod 5)
    let nExp : Fin 2 → ℕ := fun _ ↦ 1
    let f : Polynomial (ZMod 5) :=
      Polynomial.C 1 * ∏ i : Fin 2, (Polynomial.X - Polynomial.C (a i)) ^ nExp i
    Nat.Prime 3 ∧ Nat.Prime 2 ∧ (3 : ℕ) ≠ 2 ∧ (2 : ℕ) ≠ 5 ∧ Pinf.degree = 1 ∧
      (1 : ZMod 5) ≠ 0 ∧ Function.Injective a ∧
      (∃ i₀ j₀ : Fin 2, i₀ ≠ j₀ ∧ ¬ 2 ∣ nExp i₀ ∧ ¬ 2 ∣ nExp j₀) ∧
      (∀ n : ℕ, constantLayerPrimaryTorsionCard hF (by decide : 3 ≠ 0) n 2 = 1) ∧
      (∀ X₀ Y₀ : _root_.FunctionField.constantZpExtension (ZMod 5) (RatFunc (ZMod 5)) 3,
        X₀ ∈ _root_.FunctionField.constantZpExtensionIntegers (ZMod 5) (RatFunc (ZMod 5)) 3 Pinf →
        Y₀ ∈ _root_.FunctionField.constantZpExtensionIntegers (ZMod 5) (RatFunc (ZMod 5)) 3 Pinf →
        Y₀ ^ 2 = Polynomial.aeval X₀ f →
        IsAlgebraic (ZMod 5) (X₀ : AlgebraicClosure (RatFunc (ZMod 5))) ∧
        IsAlgebraic (ZMod 5) (Y₀ : AlgebraicClosure (RatFunc (ZMod 5)))) ∧
      (∃ X₀ Y₀ : _root_.FunctionField.constantZpExtension (ZMod 5) (RatFunc (ZMod 5)) 3,
        Y₀ ^ 2 = Polynomial.aeval X₀ f ∧
        ¬ IsAlgebraic (ZMod 5) (X₀ : AlgebraicClosure (RatFunc (ZMod 5))) ∧
        ¬ IsAlgebraic (ZMod 5) (Y₀ : AlgebraicClosure (RatFunc (ZMod 5)))) := by
  intro _ hF Pinf a nExp f
  obtain ⟨_, _, _, _, hPinf, _, ha_inj, hndiv, _, Xb, Yb, heq_b, hXb_nc, hYb_nc⟩ :=
    remark_2_5_part3_field_counterexample
  have hcard : ∀ n : ℕ, constantLayerPrimaryTorsionCard hF (by decide : 3 ≠ 0) n 2 = 1 := by
    intro n
    have _ := _root_.FunctionField.finiteDimensional_constantExtensionFiniteLayer
      (k := ZMod 5) (F := RatFunc (ZMod 5)) (p := 3) (by decide) n
    have _ := _root_.FunctionField.finiteDimensional_constantZpExtensionLayer
      (k := ZMod 5) (F := RatFunc (ZMod 5)) (p := 3) (by decide) n
    have hcomp := _root_.FunctionField.constantCompositum_constantExtensionFiniteLayer_eq_top
      (ZMod 5) (RatFunc (ZMod 5)) 3 n
    have hcl := _root_.FunctionField.classNumber_constantCompositum_eq_prod hF
      isIntegrallyClosedIn_ratFunc hcomp (R := 0) (by simp [zetaPolynomial_ratFunc])
    have hcl1 : Divisor.classNumber
        (_root_.FunctionField.isFunctionField_constantZpExtensionLayer hF (by decide : 3 ≠ 0) n) =
        1 := by
      have hC : ((Divisor.classNumber (hF.of_constantCompositum_eq_top hcomp) : ℕ) : ℂ) =
          ((1 : ℕ) : ℂ) := by
        simpa using hcl
      exact Nat.cast_injective hC
    exact (constantLayerPrimaryTorsionCard_eq_one_iff_not_dvd hF (by decide : 3 ≠ 0) n
      Nat.prime_two).mpr (by rw [hcl1]; decide)
  have hconst_int :
      ∀ X₀ Y₀ : _root_.FunctionField.constantZpExtension (ZMod 5) (RatFunc (ZMod 5)) 3,
        X₀ ∈ _root_.FunctionField.constantZpExtensionIntegers (ZMod 5) (RatFunc (ZMod 5)) 3 Pinf →
        Y₀ ∈ _root_.FunctionField.constantZpExtensionIntegers (ZMod 5) (RatFunc (ZMod 5)) 3 Pinf →
        Y₀ ^ 2 = Polynomial.aeval X₀ f →
        IsAlgebraic (ZMod 5) (X₀ : AlgebraicClosure (RatFunc (ZMod 5))) ∧
        IsAlgebraic (ZMod 5) (Y₀ : AlgebraicClosure (RatFunc (ZMod 5))) := by
    intro X₀ Y₀ hX₀_int hY₀_int heq
    obtain ⟨n, hXn, hYn⟩ := _root_.FunctionField.mem_constantZpExtension_pair_iff.mp ⟨X₀.2, Y₀.2⟩
    have hXhol := mem_layer_holomorphyRing_of_mem_constantZpExtensionIntegers hF
      (by decide : 3 ≠ 0) hPinf hX₀_int hXn
    have hYhol := mem_layer_holomorphyRing_of_mem_constantZpExtensionIntegers hF
      (by decide : 3 ≠ 0) hPinf hY₀_int hYn
    have hFn := _root_.FunctionField.isFunctionField_constantZpExtensionLayer hF
      (by decide : 3 ≠ 0) n
    have hexn := _root_.FunctionField.isIntegrallyClosedIn_constantZpExtensionLayer
      (isIntegrallyClosedIn_ratFunc (k := ZMod 5)) (by decide : 3 ≠ 0) n
    have _ := _root_.FunctionField.finite_constantExtensionFiniteLayer
      (k := ZMod 5) (F := RatFunc (ZMod 5)) (p := 3) (by decide) n
    have _ : CharP (_root_.FunctionField.constantExtensionFiniteLayer (ZMod 5)
        (RatFunc (ZMod 5)) 3 n) 5 :=
      charP_of_injective_ringHom (RingHom.injective (algebraMap (ZMod 5) _)) 5
    obtain ⟨hkpos, hstab⟩ := classGroupTorsionCount_eq_of_qPrimaryTorsionCard_le hFn Nat.prime_two
      (M := 1) (kExp := 1)
      (by simpa [constantLayerPrimaryTorsionCard_def] using (hcard n).le) (by decide)
    have hPinf_n :
        (_root_.FunctionField.placeAboveConstantZpExtensionLayer hF (by decide : 3 ≠ 0) hPinf
          n).degree = 1 :=
      _root_.FunctionField.placeAboveConstantZpExtensionLayer_degree hF (by decide : 3 ≠ 0) hPinf n
    have ha₀' : algebraMap (ZMod 5) (_root_.FunctionField.constantExtensionFiniteLayer (ZMod 5)
        (RatFunc (ZMod 5)) 3 n) 1 ≠ 0 := by simp
    have ha' : Function.Injective (fun i ↦ algebraMap (ZMod 5)
        (_root_.FunctionField.constantExtensionFiniteLayer (ZMod 5) (RatFunc (ZMod 5)) 3 n)
        (a i)) := (RingHom.injective (algebraMap (ZMod 5) _)).comp ha_inj
    have heq_layer := layer_aeval_eq_of_constantZp_eq hF (by decide : 3 ≠ 0) hPinf hXn hYn
      hXhol hYhol heq
    have hconst := theorem_2_3 hFn hexn Nat.prime_two (by decide) hkpos hstab hPinf_n ha₀' ha' hndiv
      (by rw [pow_one]; exact heq_layer)
    exact ⟨isAlgebraic_of_mem_constantZpExtensionLayer_range (by decide : 3 ≠ 0) n hXn hconst.1,
      isAlgebraic_of_mem_constantZpExtensionLayer_range (by decide : 3 ≠ 0) n hYn hconst.2⟩
  let φ := algebraMap (RatFunc (ZMod 5))
    (_root_.FunctionField.constantZpExtension (ZMod 5) (RatFunc (ZMod 5)) 3)
  refine ⟨by decide, Nat.prime_two, by decide, by decide, Place.degree_infty (ZMod 5), one_ne_zero,
    ha_inj, hndiv, hcard, hconst_int, φ Xb, φ Yb, ?_,
    not_isAlgebraic_of_ratFunc_not_mem_range 3 hXb_nc,
    not_isAlgebraic_of_ratFunc_not_mem_range 3 hYb_nc⟩
  have hAlgHom :
      Polynomial.aeval (φ Xb) f = φ (Polynomial.aeval Xb f) := by
    let ψ : RatFunc (ZMod 5) →ₐ[ZMod 5]
        _root_.FunctionField.constantZpExtension (ZMod 5) (RatFunc (ZMod 5)) 3 :=
      IsScalarTower.toAlgHom (ZMod 5) (RatFunc (ZMod 5)) _
    simpa [ψ, φ] using (Polynomial.aeval_algHom_apply ψ Xb f)
  rw [hAlgHom, ← heq_b, ← map_pow]

end CounterexamplesAndWitnesses

end Papers.arxiv_2207_03080
