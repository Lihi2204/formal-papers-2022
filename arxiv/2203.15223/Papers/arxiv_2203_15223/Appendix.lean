module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kyle Hammer, Kevin McGown, and Skip Moses, "Euclidean rings of $S$-integers in complex quadratic
fields", arXiv:2203.15223 (v1), https://arxiv.org/abs/2203.15223. Original paper copyright (c) 2022
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.ProductFormula
public import Papers.arxiv_2203_15223.Defs
public import TauCeti.NumberTheory.NumberField.Units.SUnit.FundamentalSystem
public import TauCeti.RingTheory.DedekindDomain.SInteger.ClassGroup

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.NumberField.Quadratic.PrimeDecomposition
import TauCeti.NumberTheory.NumberField.Quadratic.RamifiedPrimesClassGroup
import TauCeti.NumberTheory.NumberField.Quadratic.Splitting

/-!
# Algebraic Number Theory Bridges for $S$-Integers in Complex Quadratic Fields

Algebraic number theory comparisons for rings of $S$-integers in complex quadratic fields
$K = \mathbb{Q}(\sqrt{-d})$, identifying the elementary coordinate-and-denominator model
`sIntSubring` and prime-stripping norm `sNorm` with the Dedekind
ring of $S$-integers `Set.integer`, the place-product $S$-norm, Dirichlet's $S$-unit rank formula,
and ideal class groups, following Hammer, McGown, and Moses (`arXiv:2203.15223v1`).

## Main declarations

- `finitePlacesAbove`, `finitePlacesAboveFinset`: finite places
  of $K = \mathbb{Q}(\sqrt{-d})$ lying above primes in `S`.
- `dedekindSInteger_toSubring_eq_sIntSubring`,
  `dedekindSIntegerEquivSIntSubring`: equality and ring isomorphism between the
  Dedekind $S$-integer subalgebra and `sIntSubring`.
- `placeSNorm`, `placeSNorm_empty`,
  `placeSNorm_eq_sNorm`: place-product $S$-norm $\prod_{v \in S_K} |\xi|_v$ and
  its agreement with the field norm (for $S = \emptyset$) and `sNorm`.
- `unitsRank_eq_zero`,
  `finrank_sUnitsModTorsion_eq_card_finitePlacesAbove`,
  `card_finitePlacesAbove_singleton_odd`,
  `card_finitePlacesAbove_singleton_two`,
  `finrank_sUnitsModTorsion_singleton_eq_one_iff`: Dirichlet $S$-unit rank in
  complex quadratic fields and characterization of rank-one $S$-unit groups for $S = \{p\}$.
- `subsingleton_sClassGroup_of_isSNormEuclidean`,
  `closure_classGroupMk_finitePlacesAbove_eq_top_of_isSNormEuclidean`,
  `one_div_sqrt_three_lt_two_div_pi`: triviality of the $S$-class group, prime
  generation of $\mathrm{Cl}(K)$, and comparison $1 / \sqrt{3} < 2 / \pi$ with the complex
  quadratic Minkowski constant.
- `classNumber_eq_one_of_isSNormEuclidean_singleton_inert_odd`,
  `classNumber_eq_one_of_isSNormEuclidean_singleton_inert_two`,
  `classNumber_eq_one_or_two_of_isSNormEuclidean_singleton_ramified`,
  `isCyclic_classGroup_of_isSNormEuclidean_singleton`: class-group consequences of
  $S$-norm-Euclideanity for a single rational prime $S = \{p\}$.

## Source correspondence

- `S_Euclidean_paper_arxiv.tex` (`arXiv:2203.15223v1`):
  - : `finitePlacesAbove`,
    `finitePlacesAboveFinset`,
    `dedekindSInteger_toSubring_eq_sIntSubring`,
    `dedekindSIntegerEquivSIntSubring`, `placeSNorm`,
    `placeSNorm_empty`, `placeSNorm_eq_sNorm`,
    `unitsRank_eq_zero`,
    `finrank_sUnitsModTorsion_eq_card_finitePlacesAbove`,
    `card_finitePlacesAbove_singleton_odd`,
    `card_finitePlacesAbove_singleton_two`,
    `finrank_sUnitsModTorsion_singleton_eq_one_iff`,
    `subsingleton_sClassGroup_of_isSNormEuclidean`,
    `closure_classGroupMk_finitePlacesAbove_eq_top_of_isSNormEuclidean`,
    `one_div_sqrt_three_lt_two_div_pi`,
    `classNumber_eq_one_of_isSNormEuclidean_singleton_inert_odd`,
    `classNumber_eq_one_of_isSNormEuclidean_singleton_inert_two`,
    `classNumber_eq_one_or_two_of_isSNormEuclidean_singleton_ramified`,
    `isCyclic_classGroup_of_isSNormEuclidean_singleton` (also ).

## Formalization Notes

None.
-/

@[expose] public section

open scoped NumberField nonZeroDivisors

namespace Papers.arxiv_2203_15223

open QuadraticAlgebra
open scoped Papers.arxiv_2203_15223

/-! ### Finite places of $\mathbb{Q}(\sqrt{-d})$ lying above $S$ -/

/-- Set of height-one prime ideals of $\mathcal{O}_K$ ($K = \mathbb{Q}(\sqrt{-d})$) lying above the
rational primes in `S`. -/
def finitePlacesAbove (d : ℕ) [NeZero d] (S : Finset ℕ) :
    Set (IsDedekindDomain.HeightOneSpectrum (𝓞 (QuadraticAlgebra ℚ (-(d : ℚ)) 0))) :=
  {v | ∃ p ∈ S, p.Prime ∧ (p : 𝓞 (QuadraticAlgebra ℚ (-(d : ℚ)) 0)) ∈ v.asIdeal}

/-- Definitional formula for `finitePlacesAbove`. -/
lemma finitePlacesAbove_def (d : ℕ) [NeZero d] (S : Finset ℕ) :
    finitePlacesAbove d S =
      {v | ∃ p ∈ S, p.Prime ∧ (p : 𝓞 (QuadraticAlgebra ℚ (-(d : ℚ)) 0)) ∈ v.asIdeal} := rfl

@[simp, grind =] theorem mem_finitePlacesAbove_iff {d : ℕ} [NeZero d] {S : Finset ℕ}
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 (QuadraticAlgebra ℚ (-(d : ℚ)) 0))} :
    v ∈ finitePlacesAbove d S ↔
      ∃ p ∈ S, p.Prime ∧ (p : 𝓞 (QuadraticAlgebra ℚ (-(d : ℚ)) 0)) ∈ v.asIdeal := Iff.rfl

@[simp] theorem finitePlacesAbove_empty (d : ℕ) [NeZero d] :
    finitePlacesAbove d ∅ = ∅ := by ext v; simp

/-- Only finitely many height-one primes of $\mathcal{O}_K$ lie above a finite set `S`. -/
theorem finite_finitePlacesAbove (d : ℕ) [NeZero d] (S : Finset ℕ) :
    (finitePlacesAbove d S).Finite := by
  classical
  let K := QuadraticAlgebra ℚ (-(d : ℚ)) 0
  refine (Set.Finite.biUnion
    (t := fun p : ℕ ↦
      {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) | v.asIdeal ∣ Ideal.span {(p : 𝓞 K)}})
    (Finset.finite_toSet (S.filter Nat.Prime)) fun p hp ↦ ?_).subset ?_
  · have hp0 : (p : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.mem_filter.mp hp).2.ne_zero
    exact Ideal.finite_factors (Ideal.span_singleton_eq_bot.not.mpr hp0)
  · rintro v ⟨p, hpS, hp, hmem⟩
    refine Set.mem_biUnion (Finset.mem_filter.mpr ⟨hpS, hp⟩) ?_
    rw [Set.mem_ofPred_eq, Ideal.dvd_span_singleton]
    exact hmem

/-- `Finite` instance on the subtype of places in `finitePlacesAbove`. -/
instance instFiniteFinitePlacesAbove (d : ℕ) [NeZero d] (S : Finset ℕ) :
    Finite (finitePlacesAbove d S) := (finite_finitePlacesAbove d S).to_subtype

/-- `Finset` of height-one prime ideals of $\mathcal{O}_K$ lying above primes in `S`. -/
noncomputable def finitePlacesAboveFinset (d : ℕ) [NeZero d] (S : Finset ℕ) :
    Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 (QuadraticAlgebra ℚ (-(d : ℚ)) 0))) :=
  (finite_finitePlacesAbove d S).toFinset

/-- Definitional formula for `finitePlacesAboveFinset`. -/
lemma finitePlacesAboveFinset_def (d : ℕ) [NeZero d] (S : Finset ℕ) :
    finitePlacesAboveFinset d S = (finite_finitePlacesAbove d S).toFinset := rfl

@[simp, grind =] theorem mem_finitePlacesAboveFinset_iff {d : ℕ} [NeZero d] {S : Finset ℕ}
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 (QuadraticAlgebra ℚ (-(d : ℚ)) 0))} :
    v ∈ finitePlacesAboveFinset d S ↔
      ∃ p ∈ S, p.Prime ∧ (p : 𝓞 (QuadraticAlgebra ℚ (-(d : ℚ)) 0)) ∈ v.asIdeal := by
  rw [finitePlacesAboveFinset_def, Set.Finite.mem_toFinset, mem_finitePlacesAbove_iff]

@[simp] theorem finitePlacesAboveFinset_empty (d : ℕ) [NeZero d] :
    finitePlacesAboveFinset d ∅ = ∅ := by ext v; simp

/-! ### Valuation and membership lemmas for rational naturals -/

private lemma natCast_notMem_asIdeal_of_mem_finitePlacesAbove {d : ℕ} [NeZero d] {S : Finset ℕ}
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 (QuadraticAlgebra ℚ (-(d : ℚ)) 0))}
    (hv : v ∈ finitePlacesAbove d S) {z : ℕ} (hz : ∀ p ∈ S, p.Prime → ¬ p ∣ z) :
    (z : 𝓞 (QuadraticAlgebra ℚ (-(d : ℚ)) 0)) ∉ v.asIdeal := by
  obtain ⟨p, hpS, hp, hpv⟩ := hv
  have hcop : IsCoprime (p : ℤ) (z : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr (hp.coprime_iff_not_dvd.mpr (hz p hpS hp))
  obtain ⟨a, b, hab⟩ := hcop.map (Int.castRingHom (𝓞 (QuadraticAlgebra ℚ (-(d : ℚ)) 0)))
  intro hzv
  apply v.isPrime.ne_top
  rw [Ideal.eq_top_iff_one, ← hab]
  simpa using v.asIdeal.add_mem (v.asIdeal.mul_mem_left a hpv) (v.asIdeal.mul_mem_left b hzv)

private lemma valuation_natCast_eq_one_of_notMem_finitePlacesAbove {d : ℕ} [NeZero d]
    {S : Finset ℕ}
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 (QuadraticAlgebra ℚ (-(d : ℚ)) 0))}
    (hv : v ∉ finitePlacesAbove d S) {c : ℕ} (hc : c ∈ sProdSubmonoid S) :
    v.valuation (QuadraticAlgebra ℚ (-(d : ℚ)) 0)
      (c : QuadraticAlgebra ℚ (-(d : ℚ)) 0) = 1 := by
  rw [sProdSubmonoid_def] at hc
  induction hc using Submonoid.closure_induction with
  | mem p hp =>
    have hpv : (p : 𝓞 (QuadraticAlgebra ℚ (-(d : ℚ)) 0)) ∉ v.asIdeal :=
      fun hmem ↦ hv ⟨p, hp.1, hp.2, hmem⟩
    have hcast : (p : QuadraticAlgebra ℚ (-(d : ℚ)) 0) =
        algebraMap (𝓞 (QuadraticAlgebra ℚ (-(d : ℚ)) 0)) _ (p : _) := by simp
    exact hcast ▸ v.valuation_eq_one_iff_notMem.mpr hpv
  | one => simp
  | mul x y _ _ ihx ihy => rw [Nat.cast_mul, map_mul, ihx, ihy, mul_one]

/-! ### Equivalence of Dedekind $S$-integers and `sIntSubring` -/

private lemma exists_pos_nat_mul_eq_int_coords (d : ℕ)
    (ξ : QuadraticAlgebra ℚ (-(d : ℚ)) 0) :
    ∃ (a b : ℤ) (m : ℕ), 0 < m ∧
      (m : QuadraticAlgebra ℚ (-(d : ℚ)) 0) * ξ = (a : _) + (b : _) * intGen d := by
  let x := coordX d ξ
  let y := coordY d ξ
  refine ⟨x.num * y.den, y.num * x.den, x.den * y.den, Nat.mul_pos x.den_pos y.den_pos, ?_⟩
  have hx0 : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
  have hy0 : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_nz
  have hx : ((x.den * y.den : ℕ) : ℚ) * coordX d ξ = ((x.num * y.den : ℤ) : ℚ) := by
    push_cast
    calc ((x.den : ℚ) * (y.den : ℚ)) * coordX d ξ
        = ((x.den : ℚ) * ((x.num : ℚ) / (x.den : ℚ))) * (y.den : ℚ) := by
          rw [Rat.num_div_den x]; ring
      _ = (x.num : ℚ) * (y.den : ℚ) := by rw [mul_div_cancel₀ _ hx0]
  have hy : ((x.den * y.den : ℕ) : ℚ) * coordY d ξ = ((y.num * x.den : ℤ) : ℚ) := by
    push_cast
    calc ((x.den : ℚ) * (y.den : ℚ)) * coordY d ξ
        = ((y.den : ℚ) * ((y.num : ℚ) / (y.den : ℚ))) * (x.den : ℚ) := by
          rw [Rat.num_div_den y]; ring
      _ = (y.num : ℚ) * (x.den : ℚ) := by rw [mul_div_cancel₀ _ hy0]
  conv_lhs => rw [eq_coordX_add_coordY_mul_intGen d ((x.den * y.den : ℕ) * ξ)]
  have hcast : ((x.den * y.den : ℕ) : QuadraticAlgebra ℚ (-(d : ℚ)) 0) =
      (((x.den * y.den : ℕ) : ℚ) : _) := by norm_cast
  rw [hcast, coordX_ratCast_mul, coordY_ratCast_mul, hx, hy]
  norm_cast

/-- For squarefree $d > 0$, the underlying subring of the Dedekind $S$-integer subalgebra
`(finitePlacesAbove d S).integer K` coincides with `sIntSubring d S`. -/
theorem dedekindSInteger_toSubring_eq_sIntSubring {d : ℕ} [NeZero d] (hsf : Squarefree d)
    (S : Finset ℕ) :
    ((finitePlacesAbove d S).integer (QuadraticAlgebra ℚ (-(d : ℚ)) 0)).toSubring =
      sIntSubring d S := by
  let K := QuadraticAlgebra ℚ (-(d : ℚ)) 0
  ext ξ
  change ξ ∈ (finitePlacesAbove d S).integer K ↔ ξ ∈ sIntSubring d S
  rw [Set.mem_integer_iff, mem_sIntSubring_iff]
  constructor
  · intro hξ
    obtain ⟨a₀, b₀, m, hm_pos, hmξ⟩ := exists_pos_nat_mul_eq_int_coords d ξ
    have hint_mξ : IsIntegral ℤ ((m : K) * ξ) :=
      (isIntegral_iff_exists_int_coords hsf _).mpr ⟨a₀, b₀, hmξ⟩
    let η : 𝓞 K := ⟨(m : K) * ξ, hint_mξ⟩
    have hη_coe : algebraMap (𝓞 K) K η = (m : K) * ξ := rfl
    obtain ⟨u, hu, hm_eq, hzS⟩ :=
      exists_eq_natStripPrimes_mul_mem_sProdSubmonoid (S := S) hm_pos.ne'
    set z := natStripPrimes S m
    have hu_int : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
        v.valuation K ((u : K) * ξ) ≤ 1 := by
      intro v
      by_cases hv : v ∈ finitePlacesAbove d S
      · have hzv : (z : 𝓞 K) ∉ v.asIdeal :=
          natCast_notMem_asIdeal_of_mem_finitePlacesAbove hv hzS
        have hzv_val : v.valuation K (z : K) = 1 := by
          have hcast : (z : K) = algebraMap (𝓞 K) K (z : 𝓞 K) := by simp
          rw [hcast]
          exact v.valuation_eq_one_iff_notMem.mpr hzv
        have hmul_eq : (z : K) * ((u : K) * ξ) = algebraMap (𝓞 K) K η := by
          rw [hη_coe, hm_eq, Nat.cast_mul, mul_assoc]
        calc v.valuation K ((u : K) * ξ)
            = v.valuation K (z : K) * v.valuation K ((u : K) * ξ) := by rw [hzv_val, one_mul]
          _ = v.valuation K ((z : K) * ((u : K) * ξ)) := (map_mul _ _ _).symm
          _ = v.valuation K (algebraMap (𝓞 K) K η) := by rw [hmul_eq]
          _ ≤ 1 := v.valuation_le_one η
      · have hu_le : v.valuation K (u : K) ≤ 1 := by
          have hcast : (u : K) = algebraMap (𝓞 K) K (u : 𝓞 K) := by simp
          rw [hcast]
          exact v.valuation_le_one _
        calc v.valuation K ((u : K) * ξ)
            = v.valuation K (u : K) * v.valuation K ξ := map_mul _ _ _
          _ ≤ 1 * 1 := mul_le_mul' hu_le (hξ v hv)
          _ = 1 := mul_one 1
    have hmem_empty : (u : K) * ξ ∈
        (∅ : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).integer K :=
      (Set.mem_integer_iff K _).mpr fun v _ ↦ hu_int v
    obtain ⟨α, hα⟩ := (Set.mem_integer_empty_iff K).mp hmem_empty
    have hint_uξ : IsIntegral ℤ ((u : K) * ξ) := hα ▸ α.isIntegral_coe
    obtain ⟨a, b, hab⟩ := (isIntegral_iff_exists_int_coords hsf _).mp hint_uξ
    have hu0 : (u : K) ≠ 0 := Nat.cast_ne_zero.mpr (ne_zero_of_mem_sProdSubmonoid hu)
    refine ⟨a, b, u, hu, ?_⟩
    rw [← hab, mul_div_cancel_left₀ _ hu0]
  · rintro ⟨a, b, c, hc, rfl⟩ v hv
    have hint : IsIntegral ℤ ((a : K) + (b : K) * intGen d) :=
      (isIntegral_iff_exists_int_coords hsf _).mpr ⟨a, b, rfl⟩
    let x : 𝓞 K := ⟨(a : K) + (b : K) * intGen d, hint⟩
    have hx_le : v.valuation K ((a : K) + (b : K) * intGen d) ≤ 1 := v.valuation_le_one x
    have hc_eq : v.valuation K (c : K) = 1 :=
      valuation_natCast_eq_one_of_notMem_finitePlacesAbove hv hc
    rw [map_div₀, hc_eq, div_one]
    exact hx_le

/-- Ring isomorphism between the Dedekind $S$-integer subalgebra `(finitePlacesAbove d S).integer K`
and the elementary subring `sIntSubring d S` for squarefree $d > 0$. -/
noncomputable def dedekindSIntegerEquivSIntSubring {d : ℕ} [NeZero d] (hsf : Squarefree d)
    (S : Finset ℕ) :
    (finitePlacesAbove d S).integer (QuadraticAlgebra ℚ (-(d : ℚ)) 0) ≃+* sIntSubring d S where
  toFun x := ⟨x.1, by rw [← dedekindSInteger_toSubring_eq_sIntSubring hsf S]; exact x.2⟩
  invFun y := ⟨y.1, by
    change y.1 ∈ ((finitePlacesAbove d S).integer (QuadraticAlgebra ℚ (-(d : ℚ)) 0)).toSubring
    rw [dedekindSInteger_toSubring_eq_sIntSubring hsf S]; exact y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

@[simp] theorem coe_dedekindSIntegerEquivSIntSubring {d : ℕ} [NeZero d] (hsf : Squarefree d)
    (S : Finset ℕ) (x : (finitePlacesAbove d S).integer (QuadraticAlgebra ℚ (-(d : ℚ)) 0)) :
    ((dedekindSIntegerEquivSIntSubring hsf S x : sIntSubring d S) :
      QuadraticAlgebra ℚ (-(d : ℚ)) 0) = (x : QuadraticAlgebra ℚ (-(d : ℚ)) 0) := rfl

@[simp] theorem coe_dedekindSIntegerEquivSIntSubring_symm {d : ℕ} [NeZero d] (hsf : Squarefree d)
    (S : Finset ℕ) (y : sIntSubring d S) :
    (((dedekindSIntegerEquivSIntSubring hsf S).symm y :
        (finitePlacesAbove d S).integer (QuadraticAlgebra ℚ (-(d : ℚ)) 0)) :
      QuadraticAlgebra ℚ (-(d : ℚ)) 0) = (y : QuadraticAlgebra ℚ (-(d : ℚ)) 0) := rfl

/-! ### Place-product $S$-norm and agreement with `sNorm` -/

/-- Place-product $S$-norm $\prod_{v \in S_K} |\xi|_v$ on $K = \mathbb{Q}(\sqrt{-d})$, combining
all archimedean places (with multiplicity) and the finite places above `S`. -/
noncomputable def placeSNorm (d : ℕ) [NeZero d] (S : Finset ℕ)
    (ξ : QuadraticAlgebra ℚ (-(d : ℚ)) 0) : ℝ :=
  (∏ w : NumberField.InfinitePlace (QuadraticAlgebra ℚ (-(d : ℚ)) 0), (w ξ : ℝ) ^ w.mult) *
    ∏ v ∈ finitePlacesAboveFinset d S,
      NumberField.HeightOneSpectrum.adicAbv (QuadraticAlgebra ℚ (-(d : ℚ)) 0) v ξ

/-- Definitional formula for `placeSNorm`. -/
lemma placeSNorm_def (d : ℕ) [NeZero d] (S : Finset ℕ)
    (ξ : QuadraticAlgebra ℚ (-(d : ℚ)) 0) :
    placeSNorm d S ξ =
      (∏ w : NumberField.InfinitePlace (QuadraticAlgebra ℚ (-(d : ℚ)) 0), (w ξ : ℝ) ^ w.mult) *
        ∏ v ∈ finitePlacesAboveFinset d S,
          NumberField.HeightOneSpectrum.adicAbv (QuadraticAlgebra ℚ (-(d : ℚ)) 0) v ξ := rfl

/-- When $S = \emptyset$, the place-product norm equals the field norm on
$\mathbb{Q}(\sqrt{-d})$. -/
theorem placeSNorm_empty (d : ℕ) [NeZero d] (ξ : QuadraticAlgebra ℚ (-(d : ℚ)) 0) :
    placeSNorm d ∅ ξ = (Algebra.norm ℚ ξ : ℝ) := by
  rw [placeSNorm_def, finitePlacesAboveFinset_empty, Finset.prod_empty, mul_one,
    NumberField.InfinitePlace.prod_eq_abs_norm,
    abs_of_nonneg (Rat.cast_nonneg.mpr (norm_nonneg d ξ))]

private lemma placeSNorm_zero (d : ℕ) [NeZero d] (S : Finset ℕ) :
    placeSNorm d S 0 = 0 := by
  have hempty : placeSNorm d ∅ 0 = 0 := by
    rw [placeSNorm_empty, ← sNorm_empty d, sNorm_zero, Rat.cast_zero]
  rw [placeSNorm_def, finitePlacesAboveFinset_empty, Finset.prod_empty, mul_one] at hempty
  rw [placeSNorm_def, hempty, zero_mul]

private lemma placeSNorm_mul (d : ℕ) [NeZero d] (S : Finset ℕ)
    (ξ η : QuadraticAlgebra ℚ (-(d : ℚ)) 0) :
    placeSNorm d S (ξ * η) = placeSNorm d S ξ * placeSNorm d S η := by
  simp only [placeSNorm_def, map_mul, mul_pow, Finset.prod_mul_distrib]; ring

private lemma intValuation_comap_ringEquiv {R : Type*} [CommRing R] [IsDedekindDomain R]
    (σ : R ≃+* R) (v : IsDedekindDomain.HeightOneSpectrum R) (x : R) :
    (v.comap σ.toRingHom σ.surjective).intValuation x = v.intValuation (σ x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hσx : σ x ≠ 0 := (map_ne_zero_iff σ σ.injective).mpr hx
  let w := v.comap σ.toRingHom σ.surjective
  have hcomap_eq_map : ∀ J : Ideal R, Ideal.comap σ.toRingHom J = Ideal.map σ.symm.toRingHom J := by
    intro J
    ext z
    rw [Ideal.mem_comap, Ideal.mem_map_iff_of_surjective σ.symm.toRingHom σ.symm.surjective]
    exact ⟨fun hz ↦ ⟨σ z, hz, σ.symm_apply_apply z⟩,
      by rintro ⟨y, hy, rfl⟩; simpa using hy⟩
  have hmem_pow : ∀ n : ℕ, x ∈ w.asIdeal ^ n ↔ σ x ∈ v.asIdeal ^ n := fun n ↦ by
    have hpow : w.asIdeal ^ n = Ideal.comap σ.toRingHom (v.asIdeal ^ n) := by
      change (Ideal.comap σ.toRingHom v.asIdeal) ^ n = Ideal.comap σ.toRingHom (v.asIdeal ^ n)
      rw [hcomap_eq_map, hcomap_eq_map, Ideal.map_pow]
    rw [hpow, Ideal.mem_comap]
    rfl
  set a := (Associates.mk w.asIdeal).count (Associates.mk (Ideal.span {x})).factors
  set b := (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {σ x})).factors
  have hwa : w.intValuation x = WithZero.exp (-(a : ℤ)) := w.intValuation_if_neg hx
  have hvb : v.intValuation (σ x) = WithZero.exp (-(b : ℤ)) := v.intValuation_if_neg hσx
  apply le_antisymm
  · rw [hvb, w.intValuation_le_pow_iff_mem x b, hmem_pow, ← v.intValuation_le_pow_iff_mem (σ x) b,
      hvb]
  · rw [hwa, v.intValuation_le_pow_iff_mem (σ x) a, ← hmem_pow, ← w.intValuation_le_pow_iff_mem x a,
      hwa]

private lemma adicAbv_comap_ringEquiv {K : Type*} [Field K] [NumberField K]
    (σ : 𝓞 K ≃+* 𝓞 K) (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (x : 𝓞 K) :
    NumberField.HeightOneSpectrum.adicAbv K (v.comap σ.toRingHom σ.surjective)
        (algebraMap (𝓞 K) K x) =
      NumberField.HeightOneSpectrum.adicAbv K v (algebraMap (𝓞 K) K (σ x)) := by
  let w := v.comap σ.toRingHom σ.surjective
  rw [← NumberField.FinitePlace.norm_embedding, ← NumberField.FinitePlace.norm_embedding,
    NumberField.FinitePlace.norm_embedding_int, NumberField.FinitePlace.norm_embedding_int]
  have hnorm : (Ideal.absNorm w.asIdeal : NNReal) = (Ideal.absNorm v.asIdeal : NNReal) := by
    exact_mod_cast Ideal.absNorm_comap_of_ringEquiv σ v.asIdeal
  have hval : w.intValuation x = v.intValuation (σ x) := intValuation_comap_ringEquiv σ v x
  congr 1
  have hfn : ∀ (b₁ b₂ : NNReal) (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0), b₁ = b₂ →
      WithZeroMulInt.toNNReal hb₁ (w.intValuation x) =
        WithZeroMulInt.toNNReal hb₂ (v.intValuation (σ x)) := by
    rintro b _ hb₁ hb₂ rfl
    rw [hval]
  exact hfn _ _ _ _ hnorm

private lemma prod_adicAbv_int_eq_inv {d : ℕ} [NeZero d] (S : Finset ℕ)
    {x : 𝓞 (QuadraticAlgebra ℚ (-(d : ℚ)) 0)} (hx : x ≠ 0) :
    (∏ v ∈ finitePlacesAboveFinset d S,
        NumberField.HeightOneSpectrum.adicAbv (QuadraticAlgebra ℚ (-(d : ℚ)) 0) v (x : _)) =
      (∏ p ∈ S with p.Prime,
        (p : ℝ) ^ (Algebra.norm ℤ x).natAbs.factorization p)⁻¹ := by
  let K := QuadraticAlgebra ℚ (-(d : ℚ)) 0
  let σ : 𝓞 K ≃+* 𝓞 K :=
    NumberField.RingOfIntegers.mapRingEquiv (starAlgEquiv : K ≃ₐ[ℚ] K).toRingEquiv
  let e : IsDedekindDomain.HeightOneSpectrum (𝓞 K) ≃ IsDedekindDomain.HeightOneSpectrum (𝓞 K) :=
    (IsDedekindDomain.HeightOneSpectrum.equivOfRingEquiv σ).symm
  have he_mem : ∀ v, e v ∈ finitePlacesAboveFinset d S ↔ v ∈ finitePlacesAboveFinset d S := by
    intro v
    rw [mem_finitePlacesAboveFinset_iff, mem_finitePlacesAboveFinset_iff]
    refine exists_congr fun p ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    change (p : 𝓞 K) ∈ Ideal.comap σ.toRingHom v.asIdeal ↔ (p : 𝓞 K) ∈ v.asIdeal
    rw [Ideal.mem_comap, map_natCast]
  set P : ℝ := ∏ v ∈ finitePlacesAboveFinset d S,
    NumberField.HeightOneSpectrum.adicAbv K v (x : K)
  have hP_nonneg : 0 ≤ P :=
    Finset.prod_nonneg fun v _ ↦ (NumberField.HeightOneSpectrum.adicAbv K v).nonneg _
  have hP_conj : P = ∏ v ∈ finitePlacesAboveFinset d S,
      NumberField.HeightOneSpectrum.adicAbv K v (σ x : K) := by
    calc P = ∏ v ∈ finitePlacesAboveFinset d S,
          NumberField.HeightOneSpectrum.adicAbv K (e v) (x : K) := by
            refine (Finset.prod_bij (fun v _ ↦ e v) (fun v hv ↦ (he_mem v).mpr hv)
              (fun _ _ _ _ h ↦ e.injective h)
              (fun w hw ↦ ⟨e.symm w, ?_, e.apply_symm_apply w⟩) fun _ _ ↦ rfl).symm
            rw [← he_mem, e.apply_symm_apply]
            exact hw
      _ = ∏ v ∈ finitePlacesAboveFinset d S,
          NumberField.HeightOneSpectrum.adicAbv K v (σ x : K) := by
            refine Finset.prod_congr rfl fun v _ ↦ ?_
            exact adicAbv_comap_ringEquiv σ v x
  have hxK : (x : K) ≠ 0 := NumberField.RingOfIntegers.coe_ne_zero_iff.mpr hx
  have hnorm_pos : 0 < Algebra.norm ℚ (x : K) := norm_pos_iff.mpr hxK
  set n : ℕ := (Algebra.norm ℤ x).natAbs
  have hn_castZ : (n : ℤ) = Algebra.norm ℤ x := by
    have h0 : 0 ≤ Algebra.norm ℤ x := by
      have hq : (Algebra.norm ℤ x : ℚ) = Algebra.norm ℚ (x : K) := Algebra.coe_norm_int x
      exact_mod_cast hq ▸ hnorm_pos.le
    exact Int.natAbs_of_nonneg h0
  have hn_castQ : (n : ℚ) = Algebra.norm ℚ (x : K) := by
    rw [← Algebra.coe_norm_int x, ← hn_castZ]; norm_cast
  have hn_ne : n ≠ 0 := by
    intro h0
    rw [h0, Nat.cast_zero] at hn_castQ
    exact hnorm_pos.ne hn_castQ
  have hx_mul_σx : (x : K) * (σ x : K) = (n : K) := by
    have hσ_coe : (σ x : K) = star (x : K) := rfl
    have hstar : (x : K) * star (x : K) = (Algebra.norm ℚ (x : K) : K) := by
      ext <;> simp [K, norm_def]; ring
    rw [hσ_coe, hstar, ← hn_castQ]
    simp [K]
  set u : ℕ := ∏ p ∈ S with p.Prime, p ^ n.factorization p
  have hu_mem : u ∈ sProdSubmonoid S := prod_pow_factorization_mem_sProdSubmonoid S n
  have hn_eq : natStripPrimes S n * u = n := mul_prod_pow_factorization_eq hn_ne
  set z : ℕ := natStripPrimes S n
  have hz_abv : ∀ v ∈ finitePlacesAboveFinset d S,
      NumberField.HeightOneSpectrum.adicAbv K v (z : K) = 1 := by
    intro v hv
    have hv' : v ∈ finitePlacesAbove d S := by
      rw [mem_finitePlacesAbove_iff]; exact mem_finitePlacesAboveFinset_iff.mp hv
    have hzv : (z : 𝓞 K) ∉ v.asIdeal :=
      natCast_notMem_asIdeal_of_mem_finitePlacesAbove hv'
        fun _ hpS hp ↦ not_dvd_natStripPrimes hn_ne hpS hp
    have hcast : (z : K) = algebraMap (𝓞 K) K (z : 𝓞 K) := by simp
    rw [hcast, ← NumberField.FinitePlace.norm_embedding]
    exact (NumberField.FinitePlace.norm_eq_one_iff_notMem K v (z : 𝓞 K)).mpr hzv
  have hP_sq_u : P ^ 2 = ∏ v ∈ finitePlacesAboveFinset d S,
      NumberField.HeightOneSpectrum.adicAbv K v (u : K) := by
    calc P ^ 2 = P * P := sq P
      _ = (∏ v ∈ finitePlacesAboveFinset d S, NumberField.HeightOneSpectrum.adicAbv K v (x : K)) *
            ∏ v ∈ finitePlacesAboveFinset d S,
              NumberField.HeightOneSpectrum.adicAbv K v (σ x : K) := by
            nth_rw 2 [hP_conj]
      _ = ∏ v ∈ finitePlacesAboveFinset d S,
            NumberField.HeightOneSpectrum.adicAbv K v ((x : K) * (σ x : K)) := by
            rw [← Finset.prod_mul_distrib]
            exact Finset.prod_congr rfl fun v _ ↦ (map_mul _ _ _).symm
      _ = ∏ v ∈ finitePlacesAboveFinset d S,
            NumberField.HeightOneSpectrum.adicAbv K v ((z : K) * (u : K)) := by
            rw [hx_mul_σx, ← hn_eq, Nat.cast_mul]
      _ = ∏ v ∈ finitePlacesAboveFinset d S,
            NumberField.HeightOneSpectrum.adicAbv K v (u : K) := by
            refine Finset.prod_congr rfl fun v hv ↦ ?_
            rw [map_mul, hz_abv v hv, one_mul]
  have hu0 : u ≠ 0 := ne_zero_of_mem_sProdSubmonoid hu_mem
  have huK : (u : K) ≠ 0 := Nat.cast_ne_zero.mpr hu0
  have hfinprod_u : (∏ v ∈ finitePlacesAboveFinset d S,
      NumberField.HeightOneSpectrum.adicAbv K v (u : K)) =
        ∏ᶠ w : NumberField.FinitePlace K, w (u : K) := by
    rw [← finprod_comp_equiv NumberField.FinitePlace.equivHeightOneSpectrum.symm]
    simp_rw [NumberField.FinitePlace.equivHeightOneSpectrum_symm_apply,
      NumberField.FinitePlace.norm_embedding]
    refine (finprod_eq_prod_of_mulSupport_subset _ ?_).symm
    intro v hv
    rw [Function.mem_mulSupport] at hv
    by_contra hnot
    have hnot' : v ∉ finitePlacesAbove d S :=
      fun hm ↦ hnot ((mem_finitePlacesAboveFinset_iff).mpr hm)
    have hval1 : v.valuation K (u : K) = 1 :=
      valuation_natCast_eq_one_of_notMem_finitePlacesAbove hnot' hu_mem
    refine hv ?_
    rw [NumberField.HeightOneSpectrum.adicAbv_def, hval1, map_one, NNReal.coe_one]
  have hnorm_u : Algebra.norm ℚ (u : K) = (u : ℚ) ^ 2 := by
    rw [norm_eq_re_sq_add_im_sq]; simp [K]
  have hP_sq : P ^ 2 = ((u : ℝ)⁻¹) ^ 2 := by
    rw [hP_sq_u, hfinprod_u, NumberField.FinitePlace.prod_eq_inv_abs_norm huK, hnorm_u]
    push_cast
    rw [abs_of_nonneg (sq_nonneg (u : ℝ)), inv_pow]
  have hinv_nonneg : 0 ≤ (u : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg u)
  have hP_eq : P = (u : ℝ)⁻¹ := (sq_eq_sq₀ hP_nonneg hinv_nonneg).mp hP_sq
  rw [hP_eq]
  push_cast [u]
  rfl

/-- The place-product $S$-norm $\prod_{v \in S_K} |\xi|_v$ agrees identically with the elementary
prime-stripping $S$-norm `sNorm` for every $\xi \in \mathbb{Q}(\sqrt{-d})$. -/
theorem placeSNorm_eq_sNorm (d : ℕ) [NeZero d] (S : Finset ℕ)
    (ξ : QuadraticAlgebra ℚ (-(d : ℚ)) 0) :
    placeSNorm d S ξ = (sNorm d S ξ : ℝ) := by
  let K := QuadraticAlgebra ℚ (-(d : ℚ)) 0
  have hint_case : ∀ x : 𝓞 K, placeSNorm d S (x : K) = (sNorm d S (x : K) : ℝ) := by
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · rw [NumberField.RingOfIntegers.coe_eq_algebraMap, map_zero, placeSNorm_zero, sNorm_zero,
        Rat.cast_zero]
    have hxK : (x : K) ≠ 0 := NumberField.RingOfIntegers.coe_ne_zero_iff.mpr hx
    have hnorm_pos : 0 < Algebra.norm ℚ (x : K) := norm_pos_iff.mpr hxK
    set n : ℕ := (Algebra.norm ℤ x).natAbs
    have hn_castQ : (n : ℚ) = Algebra.norm ℚ (x : K) := by
      have h0 : 0 ≤ Algebra.norm ℤ x := by
        have hq : (Algebra.norm ℤ x : ℚ) = Algebra.norm ℚ (x : K) := Algebra.coe_norm_int x
        exact_mod_cast hq ▸ hnorm_pos.le
      rw [← Algebra.coe_norm_int x, ← Int.natAbs_of_nonneg h0]; norm_cast
    have hn_ne : n ≠ 0 := by
      intro h0; rw [h0, Nat.cast_zero] at hn_castQ; exact hnorm_pos.ne hn_castQ
    set u : ℕ := ∏ p ∈ S with p.Prime, p ^ n.factorization p
    have hu0 : (u : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr
        (ne_zero_of_mem_sProdSubmonoid (prod_pow_factorization_mem_sProdSubmonoid S n))
    have hn_eq : (natStripPrimes S n : ℝ) * (u : ℝ) = (n : ℝ) := by
      exact_mod_cast mul_prod_pow_factorization_eq (S := S) hn_ne
    have hinf : (∏ w : NumberField.InfinitePlace K, (w (x : K) : ℝ) ^ w.mult) = (n : ℝ) := by
      rw [NumberField.InfinitePlace.prod_eq_abs_norm, ← hn_castQ]
      push_cast
      exact abs_of_nonneg (Nat.cast_nonneg n)
    have hfin : (∏ v ∈ finitePlacesAboveFinset d S,
        NumberField.HeightOneSpectrum.adicAbv K v (x : K)) = (u : ℝ)⁻¹ := by
      rw [prod_adicAbv_int_eq_inv S hx]
      push_cast [u]
      rfl
    have hs : (sNorm d S (x : K) : ℝ) = (natStripPrimes S n : ℝ) := by
      rw [sNorm_def, ← hn_castQ, ratStripPrimes_natCast, Rat.cast_natCast]
    rw [placeSNorm_def, hinf, hfin, hs, ← hn_eq, mul_inv_cancel_right₀ hu0]
  obtain ⟨x, y, hy, hxy⟩ := IsFractionRing.div_surjective (A := 𝓞 K) ξ
  have hy_ne : y ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hy
  have hyK : (y : K) ≠ 0 := NumberField.RingOfIntegers.coe_ne_zero_iff.mpr hy_ne
  have hmul_ξ : (y : K) * ξ = (x : K) := by
    rw [← hxy]
    exact mul_div_cancel₀ _ hyK
  have hs_pos : 0 < (sNorm d S (y : K) : ℝ) := Rat.cast_pos.mpr (sNorm_pos_iff.mpr hyK)
  apply mul_left_cancel₀ hs_pos.ne'
  calc (sNorm d S (y : K) : ℝ) * placeSNorm d S ξ
      = placeSNorm d S (y : K) * placeSNorm d S ξ := by rw [hint_case y]
    _ = placeSNorm d S ((y : K) * ξ) := (placeSNorm_mul d S _ _).symm
    _ = placeSNorm d S (x : K) := by rw [hmul_ξ]
    _ = (sNorm d S (x : K) : ℝ) := hint_case x
    _ = (sNorm d S ((y : K) * ξ) : ℝ) := by rw [hmul_ξ]
    _ = (sNorm d S (y : K) : ℝ) * (sNorm d S ξ : ℝ) := by rw [sNorm_mul, Rat.cast_mul]

/-! ### Dirichlet $S$-unit rank and rank-one single-prime characterization -/

/-- The ordinary unit group $\mathcal{O}_K^\times$ of a complex quadratic field
$K = \mathbb{Q}(\sqrt{-d})$ ($d > 0$) has free rank `0`. -/
theorem unitsRank_eq_zero (d : ℕ) [NeZero d] :
    NumberField.Units.rank (QuadraticAlgebra ℚ (-(d : ℚ)) 0) = 0 := by
  have hd : (-(d : ℚ)) ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg d)
  have hcard : Fintype.card (NumberField.InfinitePlace (QuadraticAlgebra ℚ (-(d : ℚ)) 0)) = 1 :=
    Fintype.card_eq_one_iff.mpr
      ⟨NumberField.InfinitePlace.mk (complexEmbedding hd : _ →+* ℂ),
        fun w ↦ eq_mk_complexEmbedding hd w⟩
  rw [NumberField.Units.rank, hcard]

/-- In a complex quadratic field $K = \mathbb{Q}(\sqrt{-d})$, the `ℤ`-rank of the $S$-unit group
modulo torsion equals the number of finite places of $K$ lying above `S`. -/
theorem finrank_sUnitsModTorsion_eq_card_finitePlacesAbove (d : ℕ) [NeZero d] (S : Finset ℕ) :
    Module.finrank ℤ
        (Additive ((finitePlacesAbove d S).unit (QuadraticAlgebra ℚ (-(d : ℚ)) 0)) ⧸
          Submodule.torsion ℤ
            (Additive ((finitePlacesAbove d S).unit (QuadraticAlgebra ℚ (-(d : ℚ)) 0)))) =
      Nat.card (finitePlacesAbove d S) := by
  have h := Module.finrank_eq_nat_card_basis
    (TauCeti.NumberField.SUnit.basisModTorsion (K := QuadraticAlgebra ℚ (-(d : ℚ)) 0)
      (finitePlacesAbove d S))
  rw [Nat.card_fin, unitsRank_eq_zero, zero_add] at h
  exact h

private noncomputable def finitePlacesAboveSingletonEquivPrimesOver (d p : ℕ) [NeZero d]
    [Fact p.Prime] :
    finitePlacesAbove d {p} ≃
      (Ideal.span {(p : ℤ)} : Ideal ℤ).primesOver
        (𝓞 (QuadraticAlgebra ℚ (-(d : ℚ)) 0)) where
  toFun v := ⟨v.1.asIdeal, v.1.isPrime, ⟨by
    have hp : p.Prime := Fact.out
    have hp0 : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
    have hmax : (Ideal.span {(p : ℤ)} : Ideal ℤ).IsMaximal :=
      ((Ideal.span_singleton_prime hp0).mpr (Nat.prime_iff_prime_int.mp hp)).isMaximal
        (Ideal.span_singleton_eq_bot.not.mpr hp0)
    have hprime_under : (v.1.asIdeal.under ℤ).IsPrime := v.1.isPrime.comap _
    have hmem : (p : 𝓞 (QuadraticAlgebra ℚ (-(d : ℚ)) 0)) ∈ v.1.asIdeal := by
      obtain ⟨q, hq, _, hqv⟩ := v.2
      rw [Finset.mem_singleton.mp hq] at hqv
      exact hqv
    have hle : Ideal.span {(p : ℤ)} ≤ v.1.asIdeal.under ℤ := by
      rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_under]
      simpa using hmem
    exact hmax.eq_of_le hprime_under.ne_top hle⟩⟩
  invFun P := ⟨⟨P.1, P.2.1, by
    have hp : p.Prime := Fact.out
    have hne : (Ideal.span {(p : ℤ)} : Ideal ℤ) ≠ ⊥ :=
      Ideal.span_singleton_eq_bot.not.mpr (Int.natCast_ne_zero.mpr hp.ne_zero)
    exact Ideal.ne_bot_of_mem_primesOver hne P.2⟩, by
    rw [mem_finitePlacesAbove_iff]
    refine ⟨p, Finset.mem_singleton_self p, Fact.out, ?_⟩
    have hover : P.1.under ℤ = Ideal.span {(p : ℤ)} := P.2.2.over.symm
    have hmem : (p : ℤ) ∈ P.1.under ℤ := by
      rw [hover]; exact Ideal.mem_span_singleton_self _
    simpa [Ideal.mem_under] using hmem⟩
  left_inv v := by ext; rfl
  right_inv P := by ext; rfl

private lemma card_finitePlacesAbove_singleton_eq_ncard_primesOver (d p : ℕ) [NeZero d]
    [Fact p.Prime] :
    Nat.card (finitePlacesAbove d {p}) =
      ((Ideal.span {(p : ℤ)} : Ideal ℤ).primesOver
        (𝓞 (QuadraticAlgebra ℚ (-(d : ℚ)) 0))).ncard := by
  rw [Nat.card_congr (finitePlacesAboveSingletonEquivPrimesOver d p), Nat.card_coe_set_eq]

/-- For squarefree $d > 0$ and an odd prime `p`, the number of finite places of
$\mathbb{Q}(\sqrt{-d})$ above `{p}` is `2` if $(-d / p) = 1$ and `1` otherwise. -/
theorem card_finitePlacesAbove_singleton_odd {d p : ℕ} [NeZero d] [Fact p.Prime]
    (hsf : Squarefree d) (hp2 : p ≠ 2) :
    Nat.card (finitePlacesAbove d {p}) = if legendreSym p (-(d : ℤ)) = 1 then 2 else 1 := by
  let K := QuadraticAlgebra ℚ (-(d : ℚ)) 0
  have hns : Fact (¬ IsSquare (-(d : ℤ))) :=
    ⟨not_isSquare_of_neg (neg_lt_zero.mpr (Nat.cast_pos.mpr (NeZero.pos d)))⟩
  have hfin : Module.finrank ℚ K = 2 := finrank_eq_two _ _
  rw [card_finitePlacesAbove_singleton_eq_ncard_primesOver]
  by_cases hdvd : (p : ℤ) ∣ -(d : ℤ)
  · have hleg0 : legendreSym p (-(d : ℤ)) = 0 :=
      (legendreSym.eq_zero_iff p (-(d : ℤ))).mpr
        ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd)
    have hpd : p ∣ d := Int.natCast_dvd_natCast.mp (dvd_neg.mp hdvd)
    have hpD : (p : ℤ) ∣ NumberField.discr K := by
      rw [discr_eq_neg_absDiscr hsf, dvd_neg, Int.natCast_dvd_natCast, absDiscr_def]
      split_ifs
      · exact hpd
      · exact dvd_mul_of_dvd_right hpd 4
    have hram : p ∈ NumberField.ramifiedPrimes K :=
      (NumberField.mem_ramifiedPrimes_iff_dvd_discr Fact.out).mpr hpD
    rw [NumberField.ncard_primesOver_eq_one_of_mem_ramifiedPrimes hfin hram, hleg0]
    simp
  · have hiff : ((Ideal.span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 K)).ncard = 2 ↔
        legendreSym p (-(d : ℤ)) = 1 := by
      have h0 := NumberField.ncard_primesOver_quadratic_iff
        (minpoly_integralSqrt_omega (d := -(d : ℤ)))
        (adjoin_integralSqrt_omega (d := -(d : ℤ))) hp2 hdvd
      rw [finrank_eq_two] at h0
      exact h0
    rcases NumberField.ncard_primesOver_eq_one_or_eq_two hfin p with h1 | h2
    · have hnleg : legendreSym p (-(d : ℤ)) ≠ 1 := fun hl ↦ by
        have := hiff.mpr hl; omega
      rw [ite_eq_right hnleg]
      exact h1
    · rw [ite_eq_left (hiff.mp h2)]
      exact h2

/-- For squarefree $d > 0$, the number of finite places of $\mathbb{Q}(\sqrt{-d})$ above `{2}` is
`2` if $-d \equiv 1 \pmod{8}$ and `1` otherwise. -/
theorem card_finitePlacesAbove_singleton_two {d : ℕ} [NeZero d] (hsf : Squarefree d) :
    Nat.card (finitePlacesAbove d {2}) = if (-(d : ℤ)) % 8 = 1 then 2 else 1 := by
  let K := QuadraticAlgebra ℚ (-(d : ℚ)) 0
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hns : Fact (¬ IsSquare (-(d : ℤ))) :=
    ⟨not_isSquare_of_neg (neg_lt_zero.mpr (Nat.cast_pos.mpr (NeZero.pos d)))⟩
  have hfin : Module.finrank ℚ K = 2 := finrank_eq_two _ _
  rw [card_finitePlacesAbove_singleton_eq_ncard_primesOver]
  by_cases hd4 : (-(d : ℤ)) % 4 = 1
  · exact NumberField.ncard_primesOver_two_of_mod_four_eq_one
      (minpoly_integralSqrt_omega (d := -(d : ℤ)))
      (adjoin_integralSqrt_omega (d := -(d : ℤ))) hd4
  · have hd8 : (-(d : ℤ)) % 8 ≠ 1 := by omega
    have h2D : (2 : ℤ) ∣ NumberField.discr K := by
      rw [discr_eq_neg_absDiscr hsf, absDiscr_of_neg_mod_four_ne_one hd4, dvd_neg]
      exact ⟨2 * (d : ℤ), by push_cast; ring⟩
    have hram : 2 ∈ NumberField.ramifiedPrimes K :=
      (NumberField.mem_ramifiedPrimes_iff_dvd_discr Nat.prime_two).mpr h2D
    rw [NumberField.ncard_primesOver_eq_one_of_mem_ramifiedPrimes hfin hram, ite_eq_right hd8]

/-- For squarefree $d > 0$ and a prime `p`, the `{p}`-unit group of $\mathbb{Q}(\sqrt{-d})$ has
free rank `1` if and only if either `p` is odd with $(-d / p) \neq 1$, or $p = 2$ with
$-d \not\equiv 1 \pmod{8}$. -/
theorem finrank_sUnitsModTorsion_singleton_eq_one_iff {d p : ℕ} [NeZero d] [Fact p.Prime]
    (hsf : Squarefree d) :
    Module.finrank ℤ
        (Additive ((finitePlacesAbove d {p}).unit (QuadraticAlgebra ℚ (-(d : ℚ)) 0)) ⧸
          Submodule.torsion ℤ
            (Additive ((finitePlacesAbove d {p}).unit (QuadraticAlgebra ℚ (-(d : ℚ)) 0)))) = 1 ↔
      (p ≠ 2 ∧ legendreSym p (-(d : ℤ)) ≠ 1) ∨ (p = 2 ∧ (-(d : ℤ)) % 8 ≠ 1) := by
  rw [finrank_sUnitsModTorsion_eq_card_finitePlacesAbove]
  rcases eq_or_ne p 2 with rfl | hp2
  · rw [card_finitePlacesAbove_singleton_two hsf]
    split_ifs with h8 <;> simp [h8]
  · rw [card_finitePlacesAbove_singleton_odd hsf hp2]
    split_ifs with hleg <;> simp [hp2, hleg]

/-! ### $S$-class group triviality, prime generation of $\mathrm{Cl}(K)$, and single-prime cases -/

private lemma isPrincipalIdealRing_dedekindSInteger_of_isSNormEuclidean {d : ℕ} [NeZero d]
    (hsf : Squarefree d) {S : Finset ℕ} (hE : IsSNormEuclidean d S) :
    IsPrincipalIdealRing
      ((finitePlacesAbove d S).integer (QuadraticAlgebra ℚ (-(d : ℚ)) 0)) := by
  have _ : IsPrincipalIdealRing (sIntSubring d S) := hE.isPrincipalIdealRing
  exact IsPrincipalIdealRing.of_surjective
    (dedekindSIntegerEquivSIntSubring hsf S).symm.toRingHom
    (dedekindSIntegerEquivSIntSubring hsf S).symm.surjective

/-- If $\mathbb{Q}(\sqrt{-d})$ ($d > 0$ squarefree) is $S$-norm-Euclidean, then its Dedekind ring
of $S$-integers has trivial class group. -/
theorem subsingleton_sClassGroup_of_isSNormEuclidean {d : ℕ} [NeZero d] (hsf : Squarefree d)
    {S : Finset ℕ} (hE : IsSNormEuclidean d S) :
    Subsingleton
      (ClassGroup ((finitePlacesAbove d S).integer (QuadraticAlgebra ℚ (-(d : ℚ)) 0))) :=
  TauCeti.isPrincipalIdealRing_iff_subsingleton_classGroup.mp
    (isPrincipalIdealRing_dedekindSInteger_of_isSNormEuclidean hsf hE)

/-- If $\mathbb{Q}(\sqrt{-d})$ ($d > 0$ squarefree) is $S$-norm-Euclidean, then the ideal classes
of the finite places of $\mathbb{Q}(\sqrt{-d})$ lying above `S` generate the class group. -/
theorem closure_classGroupMk_finitePlacesAbove_eq_top_of_isSNormEuclidean {d : ℕ} [NeZero d]
    (hsf : Squarefree d) {S : Finset ℕ} (hE : IsSNormEuclidean d S) :
    Subgroup.closure
        (IsDedekindDomain.HeightOneSpectrum.classGroupMk '' finitePlacesAbove d S) = ⊤ :=
  (IsDedekindDomain.isPrincipalIdealRing_integer_iff
    (QuadraticAlgebra ℚ (-(d : ℚ)) 0) (finitePlacesAbove d S)).mp
    (isPrincipalIdealRing_dedekindSInteger_of_isSNormEuclidean hsf hE)

/-- Comparison between the covering constant $1 / \sqrt{3}$ and the complex quadratic Minkowski
constant $2 / \pi$. -/
theorem one_div_sqrt_three_lt_two_div_pi : (1 : ℝ) / Real.sqrt 3 < 2 / Real.pi := by
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rw [div_lt_div_iff₀ hsqrt3_pos Real.pi_pos, one_mul]
  have hsq : (3.15 : ℝ) ^ 2 < (2 * Real.sqrt 3) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have h315 : (3.15 : ℝ) < 2 * Real.sqrt 3 :=
    lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  exact Real.pi_lt_d2.trans h315

private lemma classGroupMk_eq_one_of_isMaximal_span_natCast {d p : ℕ} [NeZero d]
    (hmax : (Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (-(d : ℚ)) 0))}).IsMaximal)
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 (QuadraticAlgebra ℚ (-(d : ℚ)) 0))}
    (hv : v ∈ finitePlacesAbove d {p}) :
    v.classGroupMk = 1 := by
  obtain ⟨q, hq, _, hqv⟩ := hv
  rw [Finset.mem_singleton.mp hq] at hqv
  have hle : Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (-(d : ℚ)) 0))} ≤ v.asIdeal :=
    (Ideal.span_singleton_le_iff_mem v.asIdeal).mpr hqv
  have heq : Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (-(d : ℚ)) 0))} = v.asIdeal :=
    hmax.eq_of_le v.isPrime.ne_top hle
  rw [IsDedekindDomain.HeightOneSpectrum.classGroupMk_eq_mk0, ClassGroup.mk0_eq_one_iff]
  exact heq ▸ ⟨(p : _), rfl⟩

private lemma classNumber_eq_one_of_card_eq_one_of_not_dvd_absDiscr {d p : ℕ} [NeZero d]
    [Fact p.Prime] (hsf : Squarefree d) (hcard : Nat.card (finitePlacesAbove d {p}) = 1)
    (hndvd : ¬ p ∣ absDiscr d) (hE : IsSNormEuclidean d {p}) :
    NumberField.classNumber (QuadraticAlgebra ℚ (-(d : ℚ)) 0) = 1 := by
  classical
  let K := QuadraticAlgebra ℚ (-(d : ℚ)) 0
  have hp : p.Prime := Fact.out
  have hnD : ¬ (p : ℤ) ∣ NumberField.discr K := by
    rw [discr_eq_neg_absDiscr hsf, dvd_neg, Int.natCast_dvd_natCast]
    exact hndvd
  have hunr : Algebra.IsUnramifiedIn (𝓞 K) (Ideal.span {(p : ℤ)}) := by
    by_contra hram
    exact hnD ((NumberField.mem_ramifiedPrimes_iff_dvd_discr hp).mp
      (NumberField.mem_ramifiedPrimes_iff.mpr ⟨hp, hram⟩))
  have hncard : ((Ideal.span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 K)).ncard = 1 := by
    rwa [← card_finitePlacesAbove_singleton_eq_ncard_primesOver]
  obtain ⟨𝔭, hset⟩ := Set.ncard_eq_one.mp hncard
  have h𝔭_mem : 𝔭 ∈ (Ideal.span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 K) := by
    rw [hset]; exact Set.mem_singleton 𝔭
  have _ : 𝔭.IsPrime := h𝔭_mem.1
  have _ : 𝔭.LiesOver (Ideal.span {(p : ℤ)}) := h𝔭_mem.2
  have he1 : 𝔭.ramificationIdx ℤ = 1 :=
    Algebra.IsUnramifiedIn.ramificationIdx_eq_one (R := ℤ) hunr h𝔭_mem.2
  have hspan_eq : Ideal.span {(p : 𝓞 K)} = 𝔭 := by
    have hmap : (Ideal.span {(p : ℤ)} : Ideal ℤ).map (algebraMap ℤ (𝓞 K)) = 𝔭 := by
      rw [Ideal.map_algebraMap_eq_finsetProd_pow (by simp [hp.ne_zero]),
        Set.toFinset_congr hset, Set.toFinset_singleton, Finset.prod_singleton, he1, pow_one]
    simpa [Ideal.map_span] using hmap
  have htop := closure_classGroupMk_finitePlacesAbove_eq_top_of_isSNormEuclidean hsf hE
  have hle : Subgroup.closure
      (IsDedekindDomain.HeightOneSpectrum.classGroupMk '' finitePlacesAbove d {p}) ≤ ⊥ := by
    rw [Subgroup.closure_le]
    rintro _ ⟨v, hv, rfl⟩
    have hv_mem : v.asIdeal ∈ (Ideal.span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 K) :=
      (finitePlacesAboveSingletonEquivPrimesOver d p ⟨v, hv⟩).2
    rw [hset, Set.mem_singleton_iff] at hv_mem
    rw [SetLike.mem_coe, Subgroup.mem_bot, IsDedekindDomain.HeightOneSpectrum.classGroupMk_eq_mk0,
      ClassGroup.mk0_eq_one_iff]
    exact (hv_mem.trans hspan_eq.symm) ▸ ⟨(p : 𝓞 K), rfl⟩
  have hbot : (⊤ : Subgroup (ClassGroup (𝓞 K))) = ⊥ := (top_unique (htop ▸ hle)).symm
  have hsub : Subsingleton (ClassGroup (𝓞 K)) :=
    ⟨fun a b ↦ by
      have ha : a = 1 := Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_top a)
      have hb : b = 1 := Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_top b)
      rw [ha, hb]⟩
  exact NumberField.classNumber_eq_one_iff.mpr
    (TauCeti.isPrincipalIdealRing_iff_subsingleton_classGroup.mpr hsub)

/-- For squarefree $d > 0$ and an odd prime `p` that is inert in $\mathbb{Q}(\sqrt{-d})$
($(-d / p) = -1$), `{p}`-norm-Euclideanity forces $\mathbb{Q}(\sqrt{-d})$ to have class number
`1`. -/
theorem classNumber_eq_one_of_isSNormEuclidean_singleton_inert_odd {d p : ℕ} [NeZero d]
    [Fact p.Prime] (hsf : Squarefree d) (hp2 : p ≠ 2)
    (hleg : legendreSym p (-(d : ℤ)) = -1) (hE : IsSNormEuclidean d {p}) :
    NumberField.classNumber (QuadraticAlgebra ℚ (-(d : ℚ)) 0) = 1 := by
  have hp : p.Prime := Fact.out
  have hcard : Nat.card (finitePlacesAbove d {p}) = 1 := by
    rw [card_finitePlacesAbove_singleton_odd hsf hp2, hleg]; simp
  have hnpd : ¬ p ∣ d := fun hpd ↦ by
    have hdvdZ : (p : ℤ) ∣ -(d : ℤ) := dvd_neg.mpr (Int.natCast_dvd_natCast.mpr hpd)
    have h0 := (legendreSym.eq_zero_iff p (-(d : ℤ))).mpr
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvdZ)
    omega
  have hnp4 : ¬ p ∣ 4 := fun hp4 ↦
    hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      (hp.dvd_of_dvd_pow (by simpa using hp4 : p ∣ 2 ^ 2)))
  have hndvd : ¬ p ∣ absDiscr d := by
    rw [absDiscr_def]; split_ifs
    · exact hnpd
    · exact fun h ↦ (hp.dvd_mul.mp h).elim hnp4 hnpd
  exact classNumber_eq_one_of_card_eq_one_of_not_dvd_absDiscr hsf hcard hndvd hE

/-- For squarefree $d > 0$ with $-d \equiv 5 \pmod{8}$ (so that `2` is inert in
$\mathbb{Q}(\sqrt{-d})$), `{2}`-norm-Euclideanity forces $\mathbb{Q}(\sqrt{-d})$ to have class
number `1`. -/
theorem classNumber_eq_one_of_isSNormEuclidean_singleton_inert_two {d : ℕ} [NeZero d]
    (hsf : Squarefree d) (hd8 : (-(d : ℤ)) % 8 = 5) (hE : IsSNormEuclidean d {2}) :
    NumberField.classNumber (QuadraticAlgebra ℚ (-(d : ℚ)) 0) = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcard : Nat.card (finitePlacesAbove d {2}) = 1 := by
    rw [card_finitePlacesAbove_singleton_two hsf, hd8]; simp
  have hd4 : (-(d : ℤ)) % 4 = 1 := by omega
  have hndvd : ¬ 2 ∣ absDiscr d := by rw [absDiscr_of_neg_mod_four_eq_one hd4]; omega
  exact classNumber_eq_one_of_card_eq_one_of_not_dvd_absDiscr hsf hcard hndvd hE

/-- For squarefree $d > 0$ and a prime `p` dividing `absDiscr d` (so that `p` ramifies in
$\mathbb{Q}(\sqrt{-d})$), `{p}`-norm-Euclideanity forces the class number of
$\mathbb{Q}(\sqrt{-d})$ to be `1` or `2`. -/
theorem classNumber_eq_one_or_two_of_isSNormEuclidean_singleton_ramified {d p : ℕ} [NeZero d]
    [Fact p.Prime] (hsf : Squarefree d) (hp : p ∣ absDiscr d) (hE : IsSNormEuclidean d {p}) :
    NumberField.classNumber (QuadraticAlgebra ℚ (-(d : ℚ)) 0) = 1 ∨
      NumberField.classNumber (QuadraticAlgebra ℚ (-(d : ℚ)) 0) = 2 := by
  classical
  let K := QuadraticAlgebra ℚ (-(d : ℚ)) 0
  have hfin : Module.finrank ℚ K = 2 := finrank_eq_two _ _
  have hpD : (p : ℤ) ∣ NumberField.discr K := by
    rw [discr_eq_neg_absDiscr hsf, dvd_neg]
    exact Int.natCast_dvd_natCast.mpr hp
  have hram : p ∈ NumberField.ramifiedPrimes K :=
    (NumberField.mem_ramifiedPrimes_iff_dvd_discr Fact.out).mpr hpD
  obtain ⟨⟨𝔭, h𝔭, hlo⟩⟩ :=
    (inferInstance : Nonempty ((Ideal.span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 K)))
  have _ : 𝔭.IsPrime := h𝔭
  have _ : 𝔭.LiesOver (Ideal.span {(p : ℤ)}) := hlo
  have hset := NumberField.primesOver_eq_singleton_of_mem_ramifiedPrimes hfin hram 𝔭
  let v₀ : IsDedekindDomain.HeightOneSpectrum (𝓞 K) :=
    ((finitePlacesAboveSingletonEquivPrimesOver d p).symm ⟨𝔭, h𝔭, hlo⟩).1
  have hv₀_ideal : v₀.asIdeal = 𝔭 := rfl
  have hfin_eq : finitePlacesAbove d {p} = {v₀} := by
    ext v
    refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
    · have hmem : v.asIdeal ∈ (Ideal.span {(p : ℤ)} : Ideal ℤ).primesOver (𝓞 K) :=
        (finitePlacesAboveSingletonEquivPrimesOver d p ⟨v, hv⟩).2
      rw [hset, Set.mem_singleton_iff] at hmem
      exact Set.mem_singleton_iff.mpr
        (IsDedekindDomain.HeightOneSpectrum.ext (hmem.trans hv₀_ideal.symm))
    · rw [Set.mem_singleton_iff.mp hv]
      exact ((finitePlacesAboveSingletonEquivPrimesOver d p).symm ⟨𝔭, h𝔭, hlo⟩).2
  let g : ClassGroup (𝓞 K) := v₀.classGroupMk
  have hg_sq : g ^ 2 = 1 := by
    have hsq := NumberField.classGroupMk0_sq_eq_one_of_mem_ramifiedPrimes hfin hram 𝔭
    dsimp only [g]; rw [IsDedekindDomain.HeightOneSpectrum.classGroupMk_eq_mk0]; exact hsq
  have htop := closure_classGroupMk_finitePlacesAbove_eq_top_of_isSNormEuclidean hsf hE
  rw [hfin_eq, Set.image_singleton, ← Subgroup.zpowers_eq_closure] at htop
  have hmem_pair : ∀ c : ClassGroup (𝓞 K), c ∈ ({1, g} : Finset (ClassGroup (𝓞 K))) := fun c ↦ by
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (htop ▸ Subgroup.mem_top c)
    have hk : k = 2 * (k / 2) + k % 2 := by omega
    rw [hk, zpow_add, zpow_mul, zpow_ofNat, hg_sq, one_zpow, one_mul]
    rcases Int.emod_two_eq_zero_or_one k with h | h <;> simp [h, g]
  have hcard_le : NumberField.classNumber (QuadraticAlgebra ℚ (-(d : ℚ)) 0) ≤ 2 := by
    have huniv : (Finset.univ : Finset (ClassGroup (𝓞 K))).card ≤
        ({1, g} : Finset (ClassGroup (𝓞 K))).card :=
      Finset.card_le_card fun c _ ↦ hmem_pair c
    exact huniv.trans ((Finset.card_insert_le 1 {g}).trans (by simp))
  have hcard_pos : 0 < NumberField.classNumber (QuadraticAlgebra ℚ (-(d : ℚ)) 0) :=
    NumberField.classNumber_pos K
  omega

private lemma exists_zpowers_superset_of_span_or_mul {d p : ℕ} [NeZero d] [Fact p.Prime]
    (hor : (Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (-(d : ℚ)) 0))}).IsMaximal ∨
      ∃ I₁ I₂ : Ideal (𝓞 (QuadraticAlgebra ℚ (-(d : ℚ)) 0)),
        I₁.IsMaximal ∧ I₂.IsMaximal ∧
          I₁ * I₂ = Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (-(d : ℚ)) 0))}) :
    ∃ g : ClassGroup (𝓞 (QuadraticAlgebra ℚ (-(d : ℚ)) 0)),
      IsDedekindDomain.HeightOneSpectrum.classGroupMk '' finitePlacesAbove d {p} ⊆
        (Subgroup.zpowers g : Set (ClassGroup (𝓞 (QuadraticAlgebra ℚ (-(d : ℚ)) 0)))) := by
  let K := QuadraticAlgebra ℚ (-(d : ℚ)) 0
  have hp : p.Prime := Fact.out
  have hp0 : (p : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rcases hor with hmax | ⟨I₁, I₂, hmax₁, hmax₂, hmul⟩
  · refine ⟨1, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    rw [classGroupMk_eq_one_of_isMaximal_span_natCast hmax hv]
    exact SetLike.mem_coe.mpr (one_mem _)
  · have hne₁ : I₁ ≠ ⊥ := fun h ↦ by
      rw [h, Submodule.bot_mul, eq_comm, Ideal.span_singleton_eq_bot] at hmul
      exact hp0 hmul
    have hne₂ : I₂ ≠ ⊥ := fun h ↦ by
      rw [h, Submodule.mul_bot, eq_comm, Ideal.span_singleton_eq_bot] at hmul
      exact hp0 hmul
    let v₁ : IsDedekindDomain.HeightOneSpectrum (𝓞 K) := ⟨I₁, hmax₁.isPrime, hne₁⟩
    let v₂ : IsDedekindDomain.HeightOneSpectrum (𝓞 K) := ⟨I₂, hmax₂.isPrime, hne₂⟩
    have hprod1 : v₁.classGroupMk * v₂.classGroupMk = 1 := by
      rw [IsDedekindDomain.HeightOneSpectrum.classGroupMk_eq_mk0,
        IsDedekindDomain.HeightOneSpectrum.classGroupMk_eq_mk0, ← map_mul]
      have hmem_prod : (I₁ * I₂) ∈ (Ideal (𝓞 K))⁰ :=
        (Submonoid.mul_mem _ (mem_nonZeroDivisors_of_ne_zero hne₁)
          (mem_nonZeroDivisors_of_ne_zero hne₂))
      exact (ClassGroup.mk0_eq_one_iff hmem_prod).mpr (hmul ▸ ⟨(p : 𝓞 K), rfl⟩)
    have hv₂_inv : v₂.classGroupMk = (v₁.classGroupMk)⁻¹ := eq_inv_of_mul_eq_one_right hprod1
    refine ⟨v₁.classGroupMk, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨q, hq, _, hqv⟩ := hv
    rw [Finset.mem_singleton.mp hq] at hqv
    have hmul_le : I₁ * I₂ ≤ v.asIdeal :=
      hmul.symm ▸ (Ideal.span_singleton_le_iff_mem v.asIdeal).mpr hqv
    rcases v.isPrime.mul_le.mp hmul_le with hle₁ | hle₂
    · have hv_eq : v = v₁ :=
        IsDedekindDomain.HeightOneSpectrum.ext (hmax₁.eq_of_le v.isPrime.ne_top hle₁).symm
      rw [hv_eq]
      exact SetLike.mem_coe.mpr (Subgroup.mem_zpowers _)
    · have hv_eq : v = v₂ :=
        IsDedekindDomain.HeightOneSpectrum.ext (hmax₂.eq_of_le v.isPrime.ne_top hle₂).symm
      rw [hv_eq, hv₂_inv]
      exact SetLike.mem_coe.mpr (inv_mem (Subgroup.mem_zpowers _))

/-- For squarefree $d > 0$ and any prime `p`, if $\mathbb{Q}(\sqrt{-d})$ is `{p}`-norm-Euclidean,
then the ideal class group of $\mathbb{Q}(\sqrt{-d})$ is cyclic. -/
theorem isCyclic_classGroup_of_isSNormEuclidean_singleton {d p : ℕ} [NeZero d] [Fact p.Prime]
    (hsf : Squarefree d) (hE : IsSNormEuclidean d {p}) :
    IsCyclic (ClassGroup (𝓞 (QuadraticAlgebra ℚ (-(d : ℚ)) 0))) := by
  have hns : Fact (¬ IsSquare (-(d : ℤ))) :=
    ⟨not_isSquare_of_neg (neg_lt_zero.mpr (Nat.cast_pos.mpr (NeZero.pos d)))⟩
  have hsf' : Squarefree (-(d : ℤ)) := Int.squarefree_natAbs.mp (by simpa using hsf)
  have hor : (Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (-(d : ℚ)) 0))}).IsMaximal ∨
      ∃ I₁ I₂ : Ideal (𝓞 (QuadraticAlgebra ℚ (-(d : ℚ)) 0)),
        I₁.IsMaximal ∧ I₂.IsMaximal ∧
          I₁ * I₂ = Ideal.span {(p : 𝓞 (QuadraticAlgebra ℚ (-(d : ℚ)) 0))} := by
    by_cases hd4 : (-(d : ℤ)) % 4 = 1
    · by_cases hex : ∃ r : ℤ, (p : ℤ) ∣ r ^ 2 - r - (-(d : ℤ) - 1) / 4
      · obtain ⟨r, hr⟩ := hex
        have hr' : (p : ℤ) ∣ (1 - r) ^ 2 - (1 - r) - (-(d : ℤ) - 1) / 4 := by
          convert hr using 1; ring
        exact Or.inr ⟨_, _,
          isMaximal_span_natCast_halfGen_sub (d := -(d : ℤ)) hsf' hd4 hr,
          isMaximal_span_natCast_halfGen_sub (d := -(d : ℤ)) hsf' hd4 hr',
          span_natCast_halfGen_sub_mul_span_natCast_halfGen_sub (d := -(d : ℤ)) hsf' hd4 hr⟩
      · push Not at hex
        exact Or.inl
          ((isMaximal_span_natCast_iff_of_mod_four_eq_one (d := -(d : ℤ)) hsf' hd4).mpr hex)
    · by_cases hex : ∃ r : ℤ, (p : ℤ) ∣ r ^ 2 - -(d : ℤ)
      · obtain ⟨r, hr⟩ := hex
        let d' : ℤ := -(d : ℤ)
        have hr_neg : (p : ℤ) ∣ (-r) ^ 2 - d' := by simpa [d'] using hr
        let R := 𝓞 (QuadraticAlgebra ℚ (d' : ℚ) 0)
        let θ : R := NumberField.integralSqrt (omega_sq_eq_algebraMap_int (d := d'))
        have hneg : ((-r : ℤ) : R) = -(r : R) := Int.cast_neg r
        have hadd : θ + (r : R) = θ - ((-r : ℤ) : R) :=
          (sub_neg_eq_add θ (r : R)).symm.trans (congrArg (θ - ·) hneg.symm)
        have hmax₂ : (Ideal.span {(p : R), θ + (r : R)}).IsMaximal :=
          hadd.symm ▸ isMaximal_span_natCast_integralSqrt_sub (d := d') hsf' hd4 hr_neg
        exact Or.inr ⟨_, _,
          isMaximal_span_natCast_integralSqrt_sub (d := d') hsf' hd4 hr, hmax₂,
          span_natCast_integralSqrt_sub_mul_span_natCast_integralSqrt_add (d := d') hsf' hd4 hr⟩
      · push Not at hex
        exact Or.inl
          ((isMaximal_span_natCast_iff_of_mod_four_ne_one (d := -(d : ℤ)) hsf' hd4).mpr hex)
  obtain ⟨g, hg⟩ := exists_zpowers_superset_of_span_or_mul hor
  have htop := closure_classGroupMk_finitePlacesAbove_eq_top_of_isSNormEuclidean hsf hE
  have hzpow : Subgroup.zpowers g = ⊤ :=
    top_unique (htop ▸ (Subgroup.closure_le _).mpr hg)
  exact isCyclic_iff_exists_zpowers_eq_top.mpr ⟨g, hzpow⟩

end Papers.arxiv_2203_15223

end
