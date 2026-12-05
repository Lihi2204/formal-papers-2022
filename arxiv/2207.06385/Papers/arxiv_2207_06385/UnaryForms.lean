module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alar Leibak, Christian Porter, Cong Ling,
   "Unit Reducible Fields and Perfect Unary Forms", arXiv:2207.06385,
   https://arxiv.org/abs/2207.06385, DOI: https://doi.org/10.5802/jtnb.1267. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.NumberField.TotallyRealBounded
public import Mathlib.RingTheory.Norm.Defs
public import Mathlib.RingTheory.Trace.Defs

import Mathlib.Analysis.MeanInequalities
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Trace.Basic

/-!
# Trace Quadratic Forms, Reduction Domains, and Unit Reducibility

Let $K$ be a totally real algebraic number field of degree $n = [K : \mathbb{Q}]$ with ring of
integers $\mathcal{O}_K$ and unit group $\mathcal{O}_K^\times$. Every totally positive element
$a \in K_{>>0}$ defines the **trace quadratic form**
$q_a(x) := \mathrm{Tr}_{K/\mathbb{Q}}(a x^2) = \sum_{\sigma : K \hookrightarrow \mathbb{R}}
\sigma(a) \sigma(x)^2$.

## Main declarations

- `Papers.arxiv_2207_06385.unaryTrace`, `Papers.arxiv_2207_06385.unaryTrace_eq_sum_real`,
  `Papers.arxiv_2207_06385.unaryTrace_pos`, `Papers.arxiv_2207_06385.unaryTrace_nonneg`,
  `Papers.arxiv_2207_06385.finite_ringOfIntegers_unaryTrace_le`: trace quadratic form, real
  embedding expansion, strict positivity on nonzero elements, and finiteness of integral sublevel
  sets.
- `Papers.arxiv_2207_06385.unaryMin`, `Papers.arxiv_2207_06385.unaryMin_isLeast`,
  `Papers.arxiv_2207_06385.unaryMin_pos`, `Papers.arxiv_2207_06385.unaryMin_one`,
  `Papers.arxiv_2207_06385.minimalVectors`, `Papers.arxiv_2207_06385.minimalVectors_one`:
  nonzero arithmetic minimum $\mu(a)$ via `IsLeast`, minimal vectors $\mathcal{M}(a)$, and exact
  evaluations $\mu(1) = [K : \mathbb{Q}]$ and $\mathcal{M}(1) = \{\pm 1\}$.
- `Papers.arxiv_2207_06385.IsReducedUnary`, `Papers.arxiv_2207_06385.reductionDomain`,
  `Papers.arxiv_2207_06385.exists_unit_mul_sq_isReducedUnary`,
  `Papers.arxiv_2207_06385.isReducedUnary_one`: reduction domain $\mathcal{F}_K$, existence of
  reduced unit-square translates, and $1 \in \mathcal{F}_K$.
- `Papers.arxiv_2207_06385.IsUnitReducible`,
  `Papers.arxiv_2207_06385.isUnitReducible_iff_isLeast`,
  `Papers.arxiv_2207_06385.isUnitReducible_iff_isReducedUnary`,
  `Papers.arxiv_2207_06385.isUnitReducible_iff_of_algEquiv`,
  `Papers.arxiv_2207_06385.isUnitReducible_rat`: unit reducibility, characterizations, isomorphism
  invariance, and $\mathbb{Q}$ witness.

## Source correspondence

- `main.tex` (`arXiv:2207.06385`): Section 1 (pp. 1–2) and
  Section 3 (p. 9, base evaluation $\mu(1) = [K : \mathbb{Q}]$, $\mathcal{M}(1) = \{\pm 1\}$).

## Formalization Notes

None.
-/

public section

open NumberField InfinitePlace Module
open scoped NumberField

namespace Papers.arxiv_2207_06385

section UnaryTrace

/-- Canonical equivalence between `K →+* ℝ` and `K →ₐ[ℚ] ℂ` for a totally real number field. -/
private noncomputable def realEmbeddingEquivAlgHom (K : Type*) [Field K] [NumberField K]
    [IsTotallyReal K] : (K →+* ℝ) ≃ (K →ₐ[ℚ] ℂ) :=
  let e : (K →+* ℝ) ≃ (K →+* ℂ) :=
    { toFun := fun σ ↦ Complex.ofRealHom.comp σ
      invFun := fun φ ↦ (IsTotallyReal.complexEmbedding_isReal φ).embedding
      left_inv := fun _ ↦ by ext; rfl
      right_inv := fun φ ↦ by
        ext x; exact (IsTotallyReal.complexEmbedding_isReal φ).coe_embedding_apply x }
  e.trans (RingHom.equivRatAlgHom K ℂ)

variable {K : Type*} [Field K] [NumberField K]

/-- The trace quadratic form $q_a(x) = \mathrm{Tr}_{K/\mathbb{Q}}(a x^2)$ associated to
$a \in K$. -/
noncomputable def unaryTrace (a x : K) : ℚ := Algebra.trace ℚ K (a * x ^ 2)

/-- Definitional unfolding lemma for `unaryTrace`. -/
theorem unaryTrace_def (a x : K) : unaryTrace a x = Algebra.trace ℚ K (a * x ^ 2) := (rfl)

@[simp, grind =]
theorem unaryTrace_zero_left (x : K) : unaryTrace (0 : K) x = 0 := by simp [unaryTrace]

@[simp, grind =]
theorem unaryTrace_zero_right (a : K) : unaryTrace a (0 : K) = 0 := by simp [unaryTrace]

@[simp, grind =]
theorem unaryTrace_one_right (a : K) : unaryTrace a (1 : K) = Algebra.trace ℚ K a := by
  simp [unaryTrace]

/-- Evaluating the base unary form `x^2` at `1` yields the field degree `[K : ℚ]`. -/
theorem unaryTrace_one_one : unaryTrace (1 : K) (1 : K) = Module.finrank ℚ K := by
  rw [unaryTrace_one_right, ← map_one (algebraMap ℚ K), Algebra.trace_algebraMap, nsmul_eq_mul,
    mul_one]

@[simp, grind =]
theorem unaryTrace_neg_right (a x : K) : unaryTrace a (-x) = unaryTrace a x := by simp [unaryTrace]

@[simp, grind =]
theorem unaryTrace_neg_left (a x : K) : unaryTrace (-a) x = -unaryTrace a x := by
  simp [unaryTrace, neg_mul]

@[simp, grind =]
theorem unaryTrace_ratCast_mul_left (q : ℚ) (a x : K) :
    unaryTrace ((q : K) * a) x = q * unaryTrace a x := by
  rw [unaryTrace, mul_assoc, ← map_ratCast (algebraMap ℚ K) q, ← Algebra.smul_def,
    LinearMap.map_smul, smul_eq_mul, Rat.cast_id, unaryTrace]

@[simp, grind =]
theorem unaryTrace_add_left (a b x : K) :
    unaryTrace (a + b) x = unaryTrace a x + unaryTrace b x := by simp [unaryTrace, add_mul]

@[simp, grind =]
theorem unaryTrace_sub_left (a b x : K) :
    unaryTrace (a - b) x = unaryTrace a x - unaryTrace b x := by simp [unaryTrace, sub_mul]

@[simp, grind =]
theorem unaryTrace_mul_unit_sq (a : K) (u : (𝓞 K)ˣ) (x : K) :
    unaryTrace (a * ((u : 𝓞 K) : K) ^ 2) x = unaryTrace a (((u : 𝓞 K) : K) * x) := by
  rw [unaryTrace, unaryTrace, mul_pow, mul_assoc]

/-- The number of real embeddings `K →+* ℝ` equals `[K : ℚ]` for a totally real number field. -/
theorem card_ringHom_real [IsTotallyReal K] :
    Fintype.card (K →+* ℝ) = Module.finrank ℚ K := by
  rw [Fintype.card_congr (realEmbeddingEquivAlgHom K), AlgHom.card]

/-- The field norm `Algebra.norm ℚ y` equals the product of real embeddings for a totally real
number field. -/
theorem prod_ringHom_real_eq_norm [IsTotallyReal K] (y : K) :
    ((Algebra.norm ℚ y : ℚ) : ℝ) = ∏ σ : K →+* ℝ, σ y := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_ratCast, ← eq_ratCast (algebraMap ℚ ℂ) (Algebra.norm ℚ y),
    Algebra.norm_eq_prod_embeddings ℚ ℂ y, Complex.ofReal_prod]
  exact (Fintype.prod_equiv (realEmbeddingEquivAlgHom K)
    (fun σ ↦ ((σ y : ℝ) : ℂ)) (fun φ ↦ φ y) fun _ ↦ rfl).symm

/-- For a totally real number field `K`, `unaryTrace a x` equals the sum over all real
embeddings `σ : K →+* ℝ` of `σ a * (σ x) ^ 2`. -/
theorem unaryTrace_eq_sum_real [IsTotallyReal K] (a x : K) :
    ((unaryTrace a x : ℚ) : ℝ) = ∑ σ : K →+* ℝ, σ a * (σ x) ^ 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_ratCast, ← eq_ratCast (algebraMap ℚ ℂ) (unaryTrace a x), unaryTrace_def,
    trace_eq_sum_embeddings ℂ, Complex.ofReal_sum]
  refine (Fintype.sum_equiv (realEmbeddingEquivAlgHom K)
    (fun σ ↦ ((σ a * (σ x) ^ 2 : ℝ) : ℂ)) (fun φ ↦ φ (a * x ^ 2)) fun σ ↦ ?_).symm
  change ((σ a * (σ x) ^ 2 : ℝ) : ℂ) = (Complex.ofRealHom.comp σ) (a * x ^ 2)
  simp [map_mul, map_pow]

/-- If `a` is totally positive and `x ≠ 0` in a totally real number field `K`, then
`0 < unaryTrace a x`. -/
theorem unaryTrace_pos [IsTotallyReal K] {a x : K} (ha : IsTotallyPositive a) (hx : x ≠ 0) :
    0 < unaryTrace a x := by
  rw [← Rat.cast_pos (K := ℝ), unaryTrace_eq_sum_real]
  obtain ⟨σ₀⟩ := IsTotallyReal.nonempty_ringHom_real (K := K)
  exact Finset.sum_pos
    (fun σ _ ↦ mul_pos (ha.pos_of_ringHom_real σ) (sq_pos_iff.mpr ((map_ne_zero σ).mpr hx)))
    ⟨σ₀, Finset.mem_univ σ₀⟩

/-- If `a` is totally positive in a totally real number field `K`, then `0 ≤ unaryTrace a x` for
all `x : K`. -/
theorem unaryTrace_nonneg [IsTotallyReal K] {a : K} (ha : IsTotallyPositive a) (x : K) :
    0 ≤ unaryTrace a x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · exact (unaryTrace_pos ha hx).le

/-- In a totally real number field `K`, for any totally positive `a : K` and rational bound
`C : ℚ`, only finitely many algebraic integers `x : 𝓞 K` satisfy `unaryTrace a x ≤ C`. -/
theorem finite_ringOfIntegers_unaryTrace_le [IsTotallyReal K] {a : K} (ha : IsTotallyPositive a)
    (C : ℚ) : {x : 𝓞 K | unaryTrace a (x : K) ≤ C}.Finite := by
  obtain ⟨σ₀⟩ := IsTotallyReal.nonempty_ringHom_real (K := K)
  have hne : (Finset.univ : Finset (K →+* ℝ)).Nonempty := ⟨σ₀, Finset.mem_univ σ₀⟩
  let cMin : ℝ := Finset.univ.inf' hne (fun σ : K →+* ℝ ↦ σ a)
  have hcMin : 0 < cMin := (Finset.lt_inf'_iff hne).mpr fun σ _ ↦ ha.pos_of_ringHom_real σ
  refine (finite_ringOfIntegers_of_forall_realEmbedding_abs_le (K := K)
    (Real.sqrt (max (C : ℝ) 0 / cMin))).subset ?_
  intro x hx σ
  have hC : ((unaryTrace a (x : K) : ℚ) : ℝ) ≤ (C : ℝ) := Rat.cast_le.mpr hx
  rw [unaryTrace_eq_sum_real] at hC
  have hle_sum : σ a * (σ (x : K)) ^ 2 ≤ ∑ τ : K →+* ℝ, τ a * (τ (x : K)) ^ 2 :=
    Finset.single_le_sum (f := fun τ : K →+* ℝ ↦ τ a * (τ (x : K)) ^ 2)
      (fun τ _ ↦ mul_nonneg (ha.pos_of_ringHom_real τ).le (sq_nonneg _)) (Finset.mem_univ σ)
  have hsq : (σ (x : K)) ^ 2 ≤ max (C : ℝ) 0 / cMin := by
    rw [le_div_iff₀ hcMin]
    calc (σ (x : K)) ^ 2 * cMin ≤ σ a * (σ (x : K)) ^ 2 := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ σ)) (sq_nonneg _)
      _ ≤ (C : ℝ) := hle_sum.trans hC
      _ ≤ max (C : ℝ) 0 := le_max_left _ _
  simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hsq

omit [NumberField K] in
/-- A positive rational strict convex combination of totally positive elements is totally
positive. -/
theorem isTotallyPositive_convex_comb {a b : K} (ha : IsTotallyPositive a)
    (hb : IsTotallyPositive b) {lam : ℚ} (hlam₀ : 0 < lam) (hlam₁ : lam < 1) :
    IsTotallyPositive (((1 - lam : ℚ) : K) * a + (lam : K) * b) :=
  ((isTotallyPositive_ratCast (sub_pos.mpr hlam₁)).mul ha).add
    ((isTotallyPositive_ratCast hlam₀).mul hb)

end UnaryTrace

section UnaryMinAndMinimalVectors

variable {K : Type*} [Field K] [NumberField K]

/-- The nonzero arithmetic minimum $\mu(a) = \min_{x \in \mathcal{O}_K \setminus \{0\}}
\mathrm{Tr}_{K/\mathbb{Q}}(a x^2)$ of a unary form defined by $a \in K$, defaulting to `0` when
no least value exists. -/
noncomputable def unaryMin (a : K) : ℚ :=
  @dite ℚ (∃ q : ℚ, IsLeast {q : ℚ | ∃ x : 𝓞 K, x ≠ 0 ∧ unaryTrace a (x : K) = q} q)
    (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0)

/-- For any totally positive `a : K` in a totally real number field `K`, the set of nonzero
integral trace values admits a least element. -/
theorem exists_isLeast_unaryTrace [IsTotallyReal K] {a : K} (ha : IsTotallyPositive a) :
    ∃ q : ℚ, IsLeast {q : ℚ | ∃ x : 𝓞 K, x ≠ 0 ∧ unaryTrace a (x : K) = q} q := by
  classical
  have hfin : {x : 𝓞 K | x ≠ 0 ∧ unaryTrace a (x : K) ≤ unaryTrace a 1}.Finite :=
    (finite_ringOfIntegers_unaryTrace_le ha (unaryTrace a 1)).subset fun _ hx ↦ hx.2
  let F : Finset (𝓞 K) := hfin.toFinset
  have h1 : (1 : 𝓞 K) ∈ F := (Set.Finite.mem_toFinset hfin).mpr ⟨one_ne_zero, by simp⟩
  obtain ⟨x₀, hx₀F, hx₀min⟩ :=
    Finset.exists_min_image F (fun x : 𝓞 K ↦ unaryTrace a (x : K)) ⟨1, h1⟩
  refine ⟨unaryTrace a (x₀ : K), ⟨x₀, ((Set.Finite.mem_toFinset hfin).mp hx₀F).1, rfl⟩, ?_⟩
  rintro q ⟨y, hyne, rfl⟩
  by_cases hy : unaryTrace a (y : K) ≤ unaryTrace a 1
  · exact hx₀min y ((Set.Finite.mem_toFinset hfin).mpr ⟨hyne, hy⟩)
  · exact (by simpa using hx₀min 1 h1 : unaryTrace a (x₀ : K) ≤ unaryTrace a 1).trans
      (lt_of_not_ge hy).le

/-- `unaryMin a` is the least nonzero integral value of `unaryTrace a` whenever `a` is totally
positive in a totally real number field. -/
theorem unaryMin_isLeast [IsTotallyReal K] {a : K} (ha : IsTotallyPositive a) :
    IsLeast {q : ℚ | ∃ x : 𝓞 K, x ≠ 0 ∧ unaryTrace a (x : K) = q} (unaryMin a) := by
  have h := exists_isLeast_unaryTrace ha
  rw [unaryMin]
  split_ifs
  exact Classical.choose_spec h

/-- Extensionality of `unaryMin` under equality of nonzero integral trace value sets. -/
private theorem unaryMin_eq_of_set_eq {L : Type*} [Field L] [NumberField L] {a : K} {b : L}
    (hset :
      {q : ℚ | ∃ x : 𝓞 K, x ≠ 0 ∧ unaryTrace a (x : K) = q} =
        {q : ℚ | ∃ y : 𝓞 L, y ≠ 0 ∧ unaryTrace b (y : L) = q}) :
    unaryMin a = unaryMin b := by
  rw [unaryMin, unaryMin]
  exact congrArg (fun S : Set ℚ ↦ @dite ℚ (∃ q : ℚ, IsLeast S q) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h) (fun _ ↦ 0)) hset

/-- For a totally positive `a : K` in a totally real number field `K`, `0 < unaryMin a`. -/
theorem unaryMin_pos [IsTotallyReal K] {a : K} (ha : IsTotallyPositive a) : 0 < unaryMin a := by
  obtain ⟨x, hx, hxeq⟩ := (unaryMin_isLeast ha).1
  exact hxeq ▸ unaryTrace_pos ha (RingOfIntegers.coe_ne_zero_iff.mpr hx)

/-- For a totally positive `a : K` in a totally real number field `K` and any nonzero `x : 𝓞 K`,
`unaryMin a ≤ unaryTrace a (x : K)`. -/
theorem unaryMin_le [IsTotallyReal K] {a : K} (ha : IsTotallyPositive a) {x : 𝓞 K}
    (hx : x ≠ 0) : unaryMin a ≤ unaryTrace a (x : K) :=
  (unaryMin_isLeast ha).2 ⟨x, hx, rfl⟩

/-- For a totally positive `a : K` in a totally real number field `K`, `unaryMin a` is attained
by some nonzero `x : 𝓞 K`. -/
theorem exists_unaryMin_eq [IsTotallyReal K] {a : K} (ha : IsTotallyPositive a) :
    ∃ x : 𝓞 K, x ≠ 0 ∧ unaryTrace a (x : K) = unaryMin a := (unaryMin_isLeast ha).1

private theorem isLeast_ratCast_mul_iff {q : ℚ} (hq : 0 < q) (a : K) (r : ℚ) :
    IsLeast {s : ℚ | ∃ x : 𝓞 K, x ≠ 0 ∧ unaryTrace ((q : K) * a) (x : K) = s} (q * r) ↔
      IsLeast {s : ℚ | ∃ x : 𝓞 K, x ≠ 0 ∧ unaryTrace a (x : K) = s} r := by
  constructor
  · rintro ⟨⟨x, hx, hxq⟩, hlb⟩
    refine ⟨⟨x, hx, mul_left_cancel₀ hq.ne' (by simpa [unaryTrace_ratCast_mul_left] using hxq)⟩,
      ?_⟩
    rintro s ⟨y, hy, rfl⟩
    exact (mul_le_mul_iff_right₀ hq).mp (hlb ⟨y, hy, by rw [unaryTrace_ratCast_mul_left]⟩)
  · rintro ⟨⟨x, hx, hxr⟩, hlb⟩
    refine ⟨⟨x, hx, by rw [unaryTrace_ratCast_mul_left, hxr]⟩, ?_⟩
    rintro s ⟨y, hy, rfl⟩
    rw [unaryTrace_ratCast_mul_left]
    exact mul_le_mul_of_nonneg_left (hlb ⟨y, hy, rfl⟩) hq.le

@[simp]
theorem unaryMin_ratCast_mul {q : ℚ} (hq : 0 < q) (a : K) :
    unaryMin ((q : K) * a) = q * unaryMin a := by
  rw [unaryMin, unaryMin]
  split_ifs with hB hA hA
  · exact (Classical.choose_spec hB).unique
      ((isLeast_ratCast_mul_iff hq a _).mpr (Classical.choose_spec hA))
  · obtain ⟨s, hs⟩ := hB
    exact absurd ⟨q⁻¹ * s, (isLeast_ratCast_mul_iff hq a (q⁻¹ * s)).mp
      (by simpa [mul_inv_cancel_left₀ hq.ne'] using hs)⟩ hA
  · exact absurd ⟨q * Classical.choose hA,
      (isLeast_ratCast_mul_iff hq a _).mpr (Classical.choose_spec hA)⟩ hB
  · rw [mul_zero]

@[simp]
theorem unaryMin_mul_unit_sq (a : K) (u : (𝓞 K)ˣ) :
    unaryMin (a * ((u : 𝓞 K) : K) ^ 2) = unaryMin a := by
  refine unaryMin_eq_of_set_eq ?_
  ext q
  refine ⟨fun ⟨x, hx, hqx⟩ ↦ ⟨(u : 𝓞 K) * x, mul_ne_zero (Units.ne_zero u) hx,
      by simpa using hqx⟩,
    fun ⟨y, hy, hqy⟩ ↦ ⟨((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * y, mul_ne_zero (Units.ne_zero u⁻¹) hy,
      by simpa [unaryTrace_mul_unit_sq, ← mul_assoc, ← Units.val_mul] using hqy⟩⟩

private theorem am_gm_unary_one [IsTotallyReal K] {x : 𝓞 K} (hx : x ≠ 0) :
    (1 : ℝ) ≤ ∏ σ : K →+* ℝ, ((σ (x : K)) ^ 2) ^ ((1 : ℝ) / Module.finrank ℚ K) ∧
      ∏ σ : K →+* ℝ, ((σ (x : K)) ^ 2) ^ ((1 : ℝ) / Module.finrank ℚ K) ≤
        ((1 : ℝ) / Module.finrank ℚ K) * ((unaryTrace (1 : K) (x : K) : ℚ) : ℝ) := by
  have hnorm_sq : (1 : ℝ) ≤ ((Algebra.norm ℤ x : ℚ) : ℝ) ^ 2 := by
    have h1 : (1 : ℝ) ≤ |(Algebra.norm ℤ x : ℝ)| := by
      exact_mod_cast Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr hx)
    simpa [sq_abs] using (by nlinarith : (1 : ℝ) ^ 2 ≤ |(Algebra.norm ℤ x : ℝ)| ^ 2)
  have hprod_ge : (1 : ℝ) ≤ ∏ σ : K →+* ℝ, (σ (x : K)) ^ 2 := by
    rw [Algebra.coe_norm_int, prod_ringHom_real_eq_norm (x : K)] at hnorm_sq
    rwa [Finset.prod_pow]
  let n : ℕ := Module.finrank ℚ K
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr Module.finrank_pos
  have hw_sum : ∑ _σ : K →+* ℝ, (1 : ℝ) / n = 1 := by
    rw [Finset.sum_const, Finset.card_univ, card_ringHom_real, nsmul_eq_mul,
      mul_one_div_cancel hn_pos.ne']
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
    (fun _ ↦ (1 : ℝ) / n) (fun σ ↦ (σ (x : K)) ^ 2)
    (fun _ _ ↦ (one_div_pos.mpr hn_pos).le) hw_sum (fun _ _ ↦ sq_nonneg _)
  have hlhs := (Real.finsetProd_rpow Finset.univ (fun σ : K →+* ℝ ↦ (σ (x : K)) ^ 2)
    (fun _ _ ↦ sq_nonneg _) ((1 : ℝ) / n)).symm
  have hrhs : ∑ σ : K →+* ℝ, ((1 : ℝ) / n) * (σ (x : K)) ^ 2 =
      ((1 : ℝ) / n) * ((unaryTrace (1 : K) (x : K) : ℚ) : ℝ) := by
    rw [← Finset.mul_sum, unaryTrace_eq_sum_real]; simp
  refine ⟨?_, hamgm.trans_eq hrhs⟩
  rw [← hlhs]
  exact Real.one_le_rpow hprod_ge (one_div_nonneg.mpr hn_pos.le)

/-- Over any totally real number field `K`, the minimum of the base form `x^2` is
`Module.finrank ℚ K`. -/
theorem unaryMin_one [IsTotallyReal K] : unaryMin (1 : K) = Module.finrank ℚ K := by
  have hleast : IsLeast {q : ℚ | ∃ x : 𝓞 K, x ≠ 0 ∧ unaryTrace (1 : K) (x : K) = q}
      (Module.finrank ℚ K) := by
    refine ⟨⟨1, one_ne_zero, by simpa using unaryTrace_one_one (K := K)⟩, ?_⟩
    rintro q ⟨x, hx, rfl⟩
    have hn_pos : (0 : ℝ) < Module.finrank ℚ K := Nat.cast_pos.mpr Module.finrank_pos
    have h1 := (am_gm_unary_one hx).1.trans (am_gm_unary_one hx).2
    have hmul := mul_le_mul_of_nonneg_left h1 hn_pos.le
    rw [mul_one, ← mul_assoc, mul_one_div_cancel hn_pos.ne', one_mul] at hmul
    exact Rat.cast_le.mp hmul
  exact (unaryMin_isLeast (K := K) isTotallyPositive_one).unique hleast

/-- The set of minimal vectors $\mathcal{M}(a) = \{x \in \mathcal{O}_K \mid
\mathrm{Tr}_{K/\mathbb{Q}}(a x^2) = \mu(a)\}$ of a unary form defined by `a : K`. -/
def minimalVectors (a : K) : Set (𝓞 K) := {x : 𝓞 K | unaryTrace a (x : K) = unaryMin a}

/-- Definitional characterization of `minimalVectors`. -/
theorem minimalVectors_def (a : K) :
    minimalVectors a = {x : 𝓞 K | unaryTrace a (x : K) = unaryMin a} := (rfl)

@[simp, grind =]
theorem mem_minimalVectors_iff (a : K) (x : 𝓞 K) :
    x ∈ minimalVectors a ↔ unaryTrace a (x : K) = unaryMin a := (Iff.rfl)

/-- For a totally positive `a : K` in a totally real number field `K`, `minimalVectors a` is
nonempty. -/
theorem nonempty_minimalVectors [IsTotallyReal K] {a : K} (ha : IsTotallyPositive a) :
    (minimalVectors a).Nonempty := by
  obtain ⟨x, _, hxeq⟩ := exists_unaryMin_eq ha; exact ⟨x, hxeq⟩

/-- For a totally positive `a : K` in a totally real number field `K`, `minimalVectors a` is
finite. -/
theorem finite_minimalVectors [IsTotallyReal K] {a : K} (ha : IsTotallyPositive a) :
    (minimalVectors a).Finite :=
  (finite_ringOfIntegers_unaryTrace_le ha (unaryMin a)).subset fun _ hx ↦ hx.le

/-- `minimalVectors a` is symmetric under negation. -/
theorem neg_mem_minimalVectors {a : K} {x : 𝓞 K} (hx : x ∈ minimalVectors a) :
    -x ∈ minimalVectors a := by
  rw [mem_minimalVectors_iff] at hx ⊢; simpa using hx

/-- Every minimal vector of a totally positive unary form over a totally real number field is
nonzero. -/
theorem ne_zero_of_mem_minimalVectors [IsTotallyReal K] {a : K} (ha : IsTotallyPositive a)
    {x : 𝓞 K} (hx : x ∈ minimalVectors a) : x ≠ 0 := by
  rintro rfl
  rw [mem_minimalVectors_iff, RingOfIntegers.coe_eq_algebraMap, map_zero,
    unaryTrace_zero_right] at hx
  exact (unaryMin_pos ha).ne hx

/-- Positive rational scaling does not change the minimal vectors of a unary form. -/
@[simp]
theorem minimalVectors_ratCast_mul {q : ℚ} (hq : 0 < q) (a : K) :
    minimalVectors ((q : K) * a) = minimalVectors a := by
  ext x
  simp only [mem_minimalVectors_iff, unaryTrace_ratCast_mul_left, unaryMin_ratCast_mul hq]
  exact mul_right_inj' hq.ne'

/-- Membership characterization for minimal vectors after twisting by a unit square. -/
theorem mem_minimalVectors_mul_unit_sq_iff (a : K) (u : (𝓞 K)ˣ) (x : 𝓞 K) :
    x ∈ minimalVectors (a * ((u : 𝓞 K) : K) ^ 2) ↔ (u : 𝓞 K) * x ∈ minimalVectors a := by
  have hcoe : (((u : 𝓞 K) * x : 𝓞 K) : K) = ((u : 𝓞 K) : K) * (x : K) :=
    map_mul (algebraMap (𝓞 K) K) _ _
  rw [mem_minimalVectors_iff, mem_minimalVectors_iff, unaryTrace_mul_unit_sq,
    unaryMin_mul_unit_sq, hcoe]

/-- Twisting `a` by `u^2` transforms `minimalVectors a` by left multiplication by `u⁻¹`. -/
theorem minimalVectors_mul_unit_sq (a : K) (u : (𝓞 K)ˣ) :
    minimalVectors (a * ((u : 𝓞 K) : K) ^ 2) =
      (fun x : 𝓞 K ↦ ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * x) '' minimalVectors a := by
  ext x
  rw [mem_minimalVectors_mul_unit_sq_iff]
  refine ⟨fun hx ↦ ⟨(u : 𝓞 K) * x, hx, by simp [← mul_assoc]⟩, fun ⟨y, hy, h⟩ ↦ ?_⟩
  simpa [← h, ← mul_assoc, ← Units.val_mul] using hy

/-- Over any totally real number field `K`, the minimal vectors of `1` are precisely `{1, -1}`. -/
theorem minimalVectors_one [IsTotallyReal K] : minimalVectors (1 : K) = {1, -1} := by
  ext x
  rw [mem_minimalVectors_iff, unaryMin_one, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hx
    have hxne : x ≠ 0 := by
      rintro rfl
      rw [RingOfIntegers.coe_eq_algebraMap, map_zero, unaryTrace_zero_right] at hx
      exact (Nat.cast_pos (α := ℚ) |>.mpr Module.finrank_pos).ne hx
    have hn_pos : (0 : ℝ) < Module.finrank ℚ K := Nat.cast_pos.mpr Module.finrank_pos
    have hrhs_eq : ((1 : ℝ) / Module.finrank ℚ K) *
        ((unaryTrace (1 : K) (x : K) : ℚ) : ℝ) = 1 := by
      rw [hx, Rat.cast_natCast, one_div_mul_cancel hn_pos.ne']
    have hsum_eq : ∑ σ : K →+* ℝ, ((1 : ℝ) / Module.finrank ℚ K) * (σ (x : K)) ^ 2 = 1 := by
      have htr := unaryTrace_eq_sum_real (1 : K) (x : K)
      simp only [map_one, one_mul] at htr
      rw [← Finset.mul_sum, ← htr, hrhs_eq]
    have hw_sum : ∑ _σ : K →+* ℝ, (1 : ℝ) / Module.finrank ℚ K = 1 := by
      rw [Finset.sum_const, Finset.card_univ, card_ringHom_real, nsmul_eq_mul,
        mul_one_div_cancel hn_pos.ne']
    have h1le := (am_gm_unary_one hxne).1
    have hamgm := (am_gm_unary_one hxne).2.trans_eq (hrhs_eq.trans hsum_eq.symm)
    have heq_amgm : ∏ σ : K →+* ℝ, ((σ (x : K)) ^ 2) ^ ((1 : ℝ) / Module.finrank ℚ K) =
        ∑ σ : K →+* ℝ, ((1 : ℝ) / Module.finrank ℚ K) * (σ (x : K)) ^ 2 :=
      le_antisymm hamgm (hsum_eq.le.trans h1le)
    have heq_all := (Real.geom_mean_eq_arith_mean_weighted_iff_of_pos' Finset.univ
      (fun _ ↦ (1 : ℝ) / Module.finrank ℚ K) (fun σ ↦ (σ (x : K)) ^ 2)
      (fun _ _ ↦ one_div_pos.mpr hn_pos) hw_sum (fun _ _ ↦ sq_nonneg _)).mp heq_amgm
    obtain ⟨σ₀⟩ := IsTotallyReal.nonempty_ringHom_real (K := K)
    have hsq1 : (σ₀ (x : K)) ^ 2 = 1 :=
      (heq_all σ₀ (Finset.mem_univ σ₀)).trans (by simpa only [one_div] using hsum_eq)
    rcases sq_eq_one_iff.mp hsq1 with h1 | hm1
    · exact Or.inl (RingOfIntegers.ext (σ₀.injective (by simpa using h1)))
    · exact Or.inr (RingOfIntegers.ext (σ₀.injective (by simpa using hm1)))
  · rintro (rfl | rfl) <;> simpa using unaryTrace_one_one (K := K)

end UnaryMinAndMinimalVectors

section ReductionDomainAndUnitReducibility

section WithField

variable {K : Type*} [Field K] [NumberField K]

/-- A totally positive element `a : K` is **reduced** if `Tr(a) ≤ Tr(a u^2)` for all integer
units `u : (𝓞 K)ˣ`. -/
def IsReducedUnary (a : K) : Prop :=
  IsTotallyPositive a ∧
    ∀ u : (𝓞 K)ˣ, Algebra.trace ℚ K a ≤ Algebra.trace ℚ K (a * ((u : 𝓞 K) : K) ^ 2)

/-- Definitional characterization of `IsReducedUnary`. -/
theorem isReducedUnary_iff (a : K) :
    IsReducedUnary a ↔ IsTotallyPositive a ∧
      ∀ u : (𝓞 K)ˣ, Algebra.trace ℚ K a ≤ Algebra.trace ℚ K (a * ((u : 𝓞 K) : K) ^ 2) :=
  (Iff.rfl)

/-- Positive rational scaling preserves `IsReducedUnary`. -/
theorem IsReducedUnary.ratCast_mul {a : K} (ha : IsReducedUnary a) {q : ℚ} (hq : 0 < q) :
    IsReducedUnary ((q : K) * a) := by
  refine ⟨(isTotallyPositive_ratCast hq).mul ha.1, fun u ↦ ?_⟩
  have h1 : Algebra.trace ℚ K ((q : K) * a) = q * Algebra.trace ℚ K a := by
    simpa [unaryTrace] using unaryTrace_ratCast_mul_left q a 1
  have h2 : Algebra.trace ℚ K (((q : K) * a) * ((u : 𝓞 K) : K) ^ 2) =
      q * Algebra.trace ℚ K (a * ((u : 𝓞 K) : K) ^ 2) := by
    simpa [unaryTrace] using unaryTrace_ratCast_mul_left q a ((u : 𝓞 K) : K)
  rw [h1, h2]
  exact mul_le_mul_of_nonneg_left (ha.2 u) hq.le

end WithField

/-- The **reduction domain** $\mathcal{F}_K$ of unary forms in $K$: the set of reduced totally
positive elements of $K$. -/
def reductionDomain (K : Type*) [Field K] [NumberField K] : Set K := {a : K | IsReducedUnary a}

@[simp, grind =]
theorem mem_reductionDomain_iff {K : Type*} [Field K] [NumberField K] (a : K) :
    a ∈ reductionDomain K ↔ IsReducedUnary a := (Iff.rfl)

/-- Every totally positive element of a totally real number field is equivalent by a squared unit
to an element of the reduction domain `reductionDomain K`. -/
theorem exists_unit_mul_sq_isReducedUnary {K : Type*} [Field K] [NumberField K] [IsTotallyReal K]
    {a : K} (ha : IsTotallyPositive a) :
    ∃ u : (𝓞 K)ˣ, IsReducedUnary (a * ((u : 𝓞 K) : K) ^ 2) := by
  classical
  have hfin : {u : (𝓞 K)ˣ | unaryTrace a ((u : 𝓞 K) : K) ≤ unaryTrace a 1}.Finite :=
    (finite_ringOfIntegers_unaryTrace_le ha (unaryTrace a 1)).preimage Units.val_injective.injOn
  let F : Finset (𝓞 K)ˣ := hfin.toFinset
  have h1 : (1 : (𝓞 K)ˣ) ∈ F := (Set.Finite.mem_toFinset hfin).mpr (by simp)
  obtain ⟨u₀, _, hu₀min⟩ :=
    Finset.exists_min_image F (fun u : (𝓞 K)ˣ ↦ unaryTrace a ((u : 𝓞 K) : K)) ⟨1, h1⟩
  have hu₀_le : ∀ v : (𝓞 K)ˣ, unaryTrace a ((u₀ : 𝓞 K) : K) ≤ unaryTrace a ((v : 𝓞 K) : K) :=
    fun v ↦ by
      by_cases hv : unaryTrace a ((v : 𝓞 K) : K) ≤ unaryTrace a 1
      · exact hu₀min v ((Set.Finite.mem_toFinset hfin).mpr hv)
      · exact (by simpa using hu₀min 1 h1 : unaryTrace a ((u₀ : 𝓞 K) : K) ≤ unaryTrace a 1).trans
          (lt_of_not_ge hv).le
  refine ⟨u₀, ha.mul (isTotallyPositive_sq
    (RingOfIntegers.coe_ne_zero_iff.mpr (Units.ne_zero u₀))), fun w ↦ ?_⟩
  calc Algebra.trace ℚ K (a * ((u₀ : 𝓞 K) : K) ^ 2)
      = unaryTrace a ((u₀ : 𝓞 K) : K) := (unaryTrace_def a _).symm
    _ ≤ unaryTrace a (((u₀ * w : (𝓞 K)ˣ) : 𝓞 K) : K) := hu₀_le (u₀ * w)
    _ = Algebra.trace ℚ K ((a * ((u₀ : 𝓞 K) : K) ^ 2) * ((w : 𝓞 K) : K) ^ 2) := by
        rw [unaryTrace_def]; congr 1
        have hcoe : (((u₀ * w : (𝓞 K)ˣ) : 𝓞 K) : K) =
            ((u₀ : 𝓞 K) : K) * ((w : 𝓞 K) : K) := by
          rw [Units.val_mul, RingOfIntegers.coe_eq_algebraMap, map_mul,
            RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap]
        rw [hcoe, mul_pow, mul_assoc]

/-- In a totally real number field, `1` is reduced (`IsReducedUnary 1`). -/
theorem isReducedUnary_one {K : Type*} [Field K] [NumberField K] [IsTotallyReal K] :
    IsReducedUnary (1 : K) := by
  refine ⟨isTotallyPositive_one, fun u ↦ ?_⟩
  rw [← unaryTrace_one_right (1 : K), unaryTrace_one_one, ← unaryMin_one (K := K)]
  simpa [unaryTrace_def] using unaryMin_le isTotallyPositive_one (Units.ne_zero u)

/-- In a totally real number field, `1 ∈ reductionDomain K`. -/
theorem one_mem_reductionDomain {K : Type*} [Field K] [NumberField K] [IsTotallyReal K] :
    (1 : K) ∈ reductionDomain K := isReducedUnary_one

/-- A number field `K` is **unit reducible** if every totally positive `a : K` attains its
nonzero arithmetic minimum `unaryMin a` at some unit `u : (𝓞 K)ˣ`. -/
def IsUnitReducible (K : Type*) [Field K] [NumberField K] : Prop :=
  ∀ a : K, IsTotallyPositive a → ∃ u : (𝓞 K)ˣ,
    Algebra.trace ℚ K (a * ((u : 𝓞 K) : K) ^ 2) = unaryMin a

/-- Definitional characterization of `IsUnitReducible`. -/
theorem isUnitReducible_iff {K : Type*} [Field K] [NumberField K] :
    IsUnitReducible K ↔ ∀ a : K, IsTotallyPositive a → ∃ u : (𝓞 K)ˣ,
      Algebra.trace ℚ K (a * ((u : 𝓞 K) : K) ^ 2) = unaryMin a :=
  (Iff.rfl)

/-- Literal `IsLeast` characterization of unit reducibility:
$\mu(a) = \min_{u \in \mathcal{O}_K^\times} \mathrm{Tr}_{K/\mathbb{Q}}(a u^2)$. -/
theorem isUnitReducible_iff_isLeast {K : Type*} [Field K] [NumberField K] [IsTotallyReal K] :
    IsUnitReducible K ↔ ∀ a : K, IsTotallyPositive a →
      IsLeast {q : ℚ | ∃ u : (𝓞 K)ˣ, Algebra.trace ℚ K (a * ((u : 𝓞 K) : K) ^ 2) = q}
        (unaryMin a) := by
  refine ⟨fun h a ha ↦ ?_, fun h a ha ↦ (h a ha).1⟩
  obtain ⟨u, hu⟩ := h a ha
  exact ⟨⟨u, hu⟩, by rintro q ⟨v, rfl⟩; exact unaryMin_le ha (Units.ne_zero v)⟩

/-- A totally real number field `K` is unit reducible if and only if `unaryMin a = Tr(a)` for
every element `a ∈ reductionDomain K`. -/
theorem isUnitReducible_iff_isReducedUnary {K : Type*} [Field K] [NumberField K]
    [IsTotallyReal K] :
    IsUnitReducible K ↔ ∀ a ∈ reductionDomain K, unaryMin a = Algebra.trace ℚ K a := by
  refine ⟨fun h a ha ↦ ?_, fun h a ha ↦ ?_⟩
  · obtain ⟨u, hu⟩ := h a ha.1
    exact le_antisymm
      (by simpa [unaryTrace_one_right] using
        unaryMin_le (K := K) ha.1 (one_ne_zero : (1 : 𝓞 K) ≠ 0))
      (hu ▸ ha.2 u)
  · obtain ⟨u, hu⟩ := exists_unit_mul_sq_isReducedUnary ha
    exact ⟨u, by rw [← h _ hu, unaryMin_mul_unit_sq]⟩

/-- A `ℚ`-algebra equivalence preserves `unaryTrace`. -/
theorem unaryTrace_algEquiv {K L : Type*} [Field K] [NumberField K] [Field L]
    [NumberField L] (e : K ≃ₐ[ℚ] L) (a x : K) :
    unaryTrace (e a) (e x) = unaryTrace a x := by
  rw [unaryTrace_def, unaryTrace_def, ← map_pow, ← map_mul, Algebra.trace_eq_of_algEquiv]

/-- A `ℚ`-algebra equivalence preserves `unaryMin`. -/
theorem unaryMin_algEquiv {K L : Type*} [Field K] [NumberField K] [Field L]
    [NumberField L] (e : K ≃ₐ[ℚ] L) (a : K) :
    unaryMin (e a) = unaryMin a := by
  let oe : 𝓞 K ≃+* 𝓞 L := RingOfIntegers.mapRingEquiv e.toRingEquiv
  refine unaryMin_eq_of_set_eq ?_
  ext q
  refine ⟨fun ⟨y, hy, hqy⟩ ↦ ⟨oe.symm y, oe.symm.map_ne_zero_iff.mpr hy, by
      change unaryTrace a (e.symm (y : L)) = q
      rwa [← unaryTrace_algEquiv e, e.apply_symm_apply]⟩,
    fun ⟨x, hx, hqx⟩ ↦ ⟨oe x, oe.map_ne_zero_iff.mpr hx, by
      change unaryTrace (e a) (e (x : K)) = q; rwa [unaryTrace_algEquiv]⟩⟩

private theorem isUnitReducible_of_algEquiv {K L : Type*} [Field K] [NumberField K] [Field L]
    [NumberField L] (e : K ≃ₐ[ℚ] L) (hK : IsUnitReducible K) : IsUnitReducible L := by
  intro b hb
  obtain ⟨u, hu⟩ := hK (e.symm b) (hb.map e.symm.toRingHom)
  let ue : (𝓞 K)ˣ ≃* (𝓞 L)ˣ :=
    Units.mapEquiv (RingOfIntegers.mapRingEquiv e.toRingEquiv).toMulEquiv
  refine ⟨ue u, ?_⟩
  change Algebra.trace ℚ L (b * (e ((u : 𝓞 K) : K)) ^ 2) = unaryMin b
  rw [← e.apply_symm_apply b, ← unaryTrace_def (e (e.symm b)), unaryTrace_algEquiv,
    unaryTrace_def, hu, unaryMin_algEquiv, e.apply_symm_apply]

/-- Unit reducibility is invariant under `ℚ`-algebra isomorphism `K ≃ₐ[ℚ] L`. -/
theorem isUnitReducible_iff_of_algEquiv {K L : Type*} [Field K] [NumberField K] [Field L]
    [NumberField L] (e : K ≃ₐ[ℚ] L) : IsUnitReducible K ↔ IsUnitReducible L :=
  ⟨isUnitReducible_of_algEquiv e, isUnitReducible_of_algEquiv e.symm⟩

private theorem unaryTrace_rat (a x : ℚ) : unaryTrace a x = a * x ^ 2 := by
  have heq := unaryTrace_eq_sum_real a x
  obtain ⟨σ⟩ := IsTotallyReal.nonempty_ringHom_real (K := ℚ)
  have huniq : Finset.univ = ({σ} : Finset (ℚ →+* ℝ)) :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ σ, fun τ _ ↦ Subsingleton.elim τ σ⟩
  rw [huniq, Finset.sum_singleton] at heq
  exact Rat.cast_injective (α := ℝ) (by simpa using heq)

/-- The field `ℚ` is unit reducible. -/
theorem isUnitReducible_rat : IsUnitReducible ℚ := by
  intro a ha
  refine ⟨1, ?_⟩
  have h1 : Algebra.trace ℚ ℚ (a * (((1 : (𝓞 ℚ)ˣ) : 𝓞 ℚ) : ℚ) ^ 2) = a := by simp
  have ha0 : 0 ≤ a := by
    have hpos : (0 : ℝ) < (a : ℝ) := ha.pos_of_ringHom_real (Rat.castHom ℝ)
    exact_mod_cast hpos.le
  have hleast : IsLeast {q : ℚ | ∃ x : 𝓞 ℚ, x ≠ 0 ∧ unaryTrace a (x : ℚ) = q} a := by
    refine ⟨⟨1, one_ne_zero, by simp⟩, fun q ⟨x, hx, hq⟩ ↦ ?_⟩
    let k : ℤ := Rat.ringOfIntegersEquiv x
    have hk : k ≠ 0 := by simpa [k] using Rat.ringOfIntegersEquiv.map_ne_zero_iff.mpr hx
    have hkx : (x : ℚ) = (k : ℚ) := by
      rw [RingOfIntegers.coe_eq_algebraMap, ← Rat.ringOfIntegersEquiv_apply_coe x]
    have h1k : (1 : ℚ) ≤ (k : ℚ) ^ 2 := by
      exact_mod_cast (by simpa [sq_abs] using
        (by nlinarith [Int.one_le_abs hk] : (1 : ℤ) ≤ |k| ^ 2) : (1 : ℤ) ≤ k ^ 2)
    rw [← hq, unaryTrace_rat, hkx]
    exact le_mul_of_one_le_right ha0 h1k
  rw [h1]
  exact ((unaryMin_isLeast ha).unique hleast).symm

end ReductionDomainAndUnitReducibility

end Papers.arxiv_2207_06385
