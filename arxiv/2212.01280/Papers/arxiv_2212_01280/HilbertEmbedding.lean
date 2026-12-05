module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: David Bate and Ana Lucía García Pulido,
"Bi-Lipschitz embeddings of the space of unordered m-tuples with a partial transportation metric",
arXiv:2212.01280, https://arxiv.org/abs/2212.01280 (DOI: 10.1007/s00208-024-02831-x,
Mathematische Annalen, 2024). Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2212_01280.LowerBound
public import Papers.arxiv_2212_01280.AtMostTuples
public import TauCeti.Analysis.Normed.Lp.Basic

import PaperLib.MeasureTheory.OptimalTransport.DiscreteCoupling
import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Bi-Lipschitz Embedding of Partial-Transport Unordered Tuples into Hilbert Space

This module completes the formalization of Section 5 and the main theorems of David Bate and
Ana Lucía García Pulido, *Bi-Lipschitz embeddings of the space of unordered $m$-tuples with a
partial transportation metric* (`arXiv:2212.01280`):

1. **Canonical Hilbert space identification (`Papers.«arxiv-2212.01280».l2DirectSumToEll2`)**:
   a linear isometry from the $\ell_2$-direct sum `lp (fun _ : ι ↦ EuclideanSpace ℝ (Fin N)) 2`
   over any countable index type `ι` into the canonical separable real Hilbert space
   `lp (fun _ : ℕ ↦ ℝ) 2` ($\ell_2$).
2. **Coordinatewise Almgren embedding on $\mathcal{T}$ (`Papers.«arxiv-2212.01280».l2SumMap`,
   `Papers.«arxiv-2212.01280».exists_l2Sum_hilbert_embedding`,
   `Papers.«arxiv-2212.01280».exists_l2Sum_ell2_embedding`)**: applying Almgren's embedding
   $\xi : \mathcal{A}_m(\mathbb{R}^{n+1}) \to \mathbb{R}^N$ coordinatewise yields a well-defined
   $1$-Lipschitz embedding $\xi' : \mathcal{T} \to \ell_2$ with squared lower bound
   $\frac{1}{c m^{2n+2}} \sum_{Q} W_2(a_Q, b_Q)^2 \le \|\xi'(a) - \xi'(b)\|^2 \le
   \sum_Q W_2(a_Q, b_Q)^2$ for $c \ge 1$ depending only on $n$.
3. **Main bi-Lipschitz embedding theorem
   (`Papers.«arxiv-2212.01280».exists_biLipschitz_embedding_atMostTuple_ell2`,
   `Papers.«arxiv-2212.01280».main_intro_biLipschitz_embedding_ell2`)**: composing the isometric
   embedding $\mathcal{B}_m(\Omega) \hookrightarrow \mathcal{A}_{2m}(\Omega^*)$, the Whitney
   coordinate embedding $\phi^* : \mathcal{A}_{2m}(\Omega^*) \to \mathcal{T}$, and the
   coordinatewise Almgren embedding $\mathcal{T} \to \ell_2$ yields a bi-Lipschitz embedding
   $\zeta : (\mathcal{B}_m(\Omega), Wb_2) \to \ell_2$ with distortion at most $c m^{n + 5/2}$,
   where $c \ge 1$ depends only on $n$.
4. **Cube isometric copy and persistence-barcode witness**: verifies the isometric inclusion
   $\mathcal{A}_m(Q) \hookrightarrow \mathcal{A}_m(\Omega^*)$ and instantiates the main theorem on
   the persistence-barcode half-plane $U = \{(x, y) \in \mathbb{R}^2 : y > x\}$ with concrete
   distinct tuples of different cardinalities.
5. **General-$p$ equivalence and Hilbert-space embedding (`1 ≤ p ≤ ∞`)**: establishes the
   `Wb_p`-to-`W_p(\Omega^*)` isometry on `AtMostTuple m Ω`, proves norm-equivalence bi-Lipschitz
   bounds between `Wb_p` and `Wb_q` for all $1 \le p, q \le \infty$, and deduces the bi-Lipschitz
   embedding of $(\mathcal{B}_m(\Omega), Wb_p)$ into $\ell_2$.

## Main declarations

- `Papers.«arxiv-2212.01280».l2DirectSumToEll2`,
  `Papers.«arxiv-2212.01280».hilbertSpace_ell2_properties`.
- `Papers.«arxiv-2212.01280».exists_almgrenEmbedding_succ`,
  `Papers.«arxiv-2212.01280».l2SumMap`,
  `Papers.«arxiv-2212.01280».l2SumMap_apply`,
  `Papers.«arxiv-2212.01280».l2SumMap_zero`,
  `Papers.«arxiv-2212.01280».norm_l2SumMap_sub_sq_eq_tsum`,
  `Papers.«arxiv-2212.01280».exists_l2Sum_hilbert_embedding`,
  `Papers.«arxiv-2212.01280».exists_l2Sum_ell2_embedding`.
- `Papers.«arxiv-2212.01280».exists_biLipschitz_embedding_atMostTuple_ell2`,
  `Papers.«arxiv-2212.01280».main_intro_biLipschitz_embedding_ell2`.
- `Papers.«arxiv-2212.01280».isometry_unorderedTuple_cube_to_shortcut`,
  `Papers.«arxiv-2212.01280».persistenceHalfPlane`,
  `Papers.«arxiv-2212.01280».persistenceBarcode_embedding_witness`.
- `Papers.«arxiv-2212.01280».wbEDist_eq_wassersteinEDist_atMostTupleToShortcut`,
  `Papers.«arxiv-2212.01280».wbEDist_atMostTuple_ne_top`,
  `Papers.«arxiv-2212.01280».wbEDist_atMostTuple_mono_le`,
  `Papers.«arxiv-2212.01280».wbEDist_toReal_equiv_of_one_le`,
  `Papers.«arxiv-2212.01280».main_intro_biLipschitz_embedding_ell2_of_one_le`.

## Source correspondence

- `shortcut-almgren.tex`:
  - Lemma `\label{embedding}` (lines 917–950): `l2SumMap`, `exists_l2Sum_hilbert_embedding`,
    `exists_l2Sum_ell2_embedding`.
  - Theorem `\label{main}` (lines 952–965): `exists_biLipschitz_embedding_atMostTuple_ell2`.
  - Theorem `\label{main-intro}` (lines 148–152): `main_intro_biLipschitz_embedding_ell2`.
  - Section 1 $W_p$ ($Wb_p$) remark (line 189):
    `wbEDist_eq_wassersteinEDist_atMostTupleToShortcut`, `wbEDist_toReal_equiv_of_one_le`,
    `main_intro_biLipschitz_embedding_ell2_of_one_le`.
  - Remark `\label{distortion}` (line 971, cube isometric inclusion):
    `isometry_unorderedTuple_cube_to_shortcut`.
  - Persistence barcode half-plane application (lines 178–186):
    `persistenceHalfPlane`, `persistenceBarcode_embedding_witness`.

## Formalization Notes

None in this module; the $\mathcal{A}_{2m}(\Omega^*)$ codomain repair of Corollary
`\label{B-embed-A}` is documented in `Papers/arxiv-2212.01280/README.md` (`## Formalization Notes`)
and absorbed into the $n$-dependent constant $c \ge 1$ via $(2m)^{n+5/2} = 2^{n+5/2} m^{n+5/2}$.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_01280

open Metric Set EuclideanGeometry MeasureTheory
open scoped ENNReal NNReal

/-! ### 1. Canonical Isometric Embedding of Countable `ℓ₂`-Direct Sums into `ℓ₂` -/

section Ell2Embedding

private lemma lp_norm_sq_eq_tsum {α : Type*} {E : α → Type*}
    [∀ i, NormedAddCommGroup (E i)] (x : lp E 2) :
    ‖x‖ ^ 2 = ∑' i : α, ‖x i‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := (2 : ℝ≥0∞)) (by norm_num) x
  simpa [ENNReal.toReal_ofNat] using h

private lemma lp_summable_norm_sq {α : Type*} {E : α → Type*}
    [∀ i, NormedAddCommGroup (E i)] (x : lp E 2) :
    Summable fun i : α ↦ ‖x i‖ ^ 2 := by
  have h := (lp.memℓp x).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  simpa [ENNReal.toReal_ofNat] using h

private lemma memℓp_two_iff_summable_sq {α : Type*} {E : α → Type*}
    [∀ i, NormedAddCommGroup (E i)] (f : ∀ i : α, E i) :
    Memℓp f 2 ↔ Summable fun i : α ↦ ‖f i‖ ^ 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simp [ENNReal.toReal_ofNat]

private lemma summable_prod_coord_sq {ι : Type*} {N : ℕ}
    (x : lp (fun _ : ι ↦ EuclideanSpace ℝ (Fin N)) 2) :
    Summable fun p : ι × Fin N ↦ ‖x p.1 p.2‖ ^ 2 := by
  refine (summable_prod_of_nonneg (f := fun p : ι × Fin N ↦ ‖x p.1 p.2‖ ^ 2)
    (fun _ ↦ sq_nonneg _)).mpr ⟨fun _ ↦ (hasSum_fintype _).summable, ?_⟩
  have hx := lp_summable_norm_sq x
  refine hx.congr fun i ↦ ?_
  rw [tsum_fintype, EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Real.norm_eq_abs, sq_abs]

private lemma tsum_prod_coord_sq {ι : Type*} {N : ℕ}
    (x : lp (fun _ : ι ↦ EuclideanSpace ℝ (Fin N)) 2) :
    (∑' p : ι × Fin N, ‖x p.1 p.2‖ ^ 2) = ‖x‖ ^ 2 := by
  have hprod := summable_prod_coord_sq x
  rw [hprod.tsum_prod, lp_norm_sq_eq_tsum]
  refine tsum_congr fun i ↦ ?_
  rw [tsum_fintype, EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Real.norm_eq_abs, sq_abs]

/-- Canonical linear isometric embedding of the countable $\ell_2$-direct sum
`lp (fun _ : ι ↦ EuclideanSpace ℝ (Fin N)) 2` into the separable real Hilbert space
`lp (fun _ : ℕ ↦ ℝ) 2`. -/
def l2DirectSumToEll2 {ι : Type*} [Countable ι] (N : ℕ) :
    lp (fun _ : ι ↦ EuclideanSpace ℝ (Fin N)) 2 →ₗᵢ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 := by
  classical
  let e : ι × Fin N → ℕ := (Countable.exists_injective_nat (ι × Fin N)).choose
  have he : Function.Injective e := (Countable.exists_injective_nat (ι × Fin N)).choose_spec
  let toRaw : lp (fun _ : ι ↦ EuclideanSpace ℝ (Fin N)) 2 → (ℕ → ℝ) := fun x k ↦
    if hk : ∃ p : ι × Fin N, e p = k then x hk.choose.1 hk.choose.2 else 0
  have hraw_e : ∀ x p, toRaw x (e p) = x p.1 p.2 := fun x p ↦ by
    have hex : ∃ q : ι × Fin N, e q = e p := ⟨p, rfl⟩
    change (if hk : ∃ q : ι × Fin N, e q = e p then x hk.choose.1 hk.choose.2 else 0) = _
    rw [dite_eq_left hex]
    have hq : hex.choose = p := he hex.choose_spec
    rw [hq]
  have hraw_not : ∀ x k, k ∉ Set.range e → toRaw x k = 0 := fun x k hk ↦ by
    have hnot : ¬ ∃ p : ι × Fin N, e p = k := hk
    change (if hk : ∃ p : ι × Fin N, e p = k then x hk.choose.1 hk.choose.2 else 0) = 0
    rw [dite_eq_right hnot]
  have hraw_mem : ∀ x, Memℓp (toRaw x) 2 := fun x ↦ by
    rw [memℓp_two_iff_summable_sq]
    have hsum : Summable fun p : ι × Fin N ↦ ‖toRaw x (e p)‖ ^ 2 := by
      simpa only [hraw_e] using summable_prod_coord_sq x
    refine (Function.Injective.summable_iff he (fun k hk ↦ ?_)).mp hsum
    simp [hraw_not x k hk]
  have hraw_add : ∀ x y k, toRaw (x + y) k = toRaw x k + toRaw y k := fun x y k ↦ by
    by_cases hk : ∃ p : ι × Fin N, e p = k
    · rcases hk with ⟨p, rfl⟩
      rw [hraw_e (x + y) p, hraw_e x p, hraw_e y p]
      rfl
    · rw [hraw_not (x + y) k hk, hraw_not x k hk, hraw_not y k hk, add_zero]
  have hraw_smul : ∀ (r : ℝ) x k, toRaw (r • x) k = r * toRaw x k := fun r x k ↦ by
    by_cases hk : ∃ p : ι × Fin N, e p = k
    · rcases hk with ⟨p, rfl⟩
      rw [hraw_e (r • x) p, hraw_e x p]
      rfl
    · rw [hraw_not (r • x) k hk, hraw_not x k hk, mul_zero]
  refine
    { toLinearMap :=
        { toFun := fun x ↦ ⟨toRaw x, hraw_mem x⟩
          map_add' := fun x y ↦ lp.ext (funext (hraw_add x y))
          map_smul' := fun r x ↦ lp.ext (funext (hraw_smul r x)) }
      norm_map' := fun x ↦ ?_ }
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [lp_norm_sq_eq_tsum]
  change (∑' k : ℕ, ‖toRaw x k‖ ^ 2) = ‖x‖ ^ 2
  have htsum : (∑' p : ι × Fin N, ‖toRaw x (e p)‖ ^ 2) = ∑' k : ℕ, ‖toRaw x k‖ ^ 2 :=
    he.tsum_eq (f := fun k ↦ ‖toRaw x k‖ ^ 2) fun k hk ↦ by
      by_contra hnot
      exact Function.mem_support.mp hk (by rw [hraw_not x k hnot]; simp)
  rw [← htsum]
  simpa only [hraw_e] using tsum_prod_coord_sq x

/-- `lp (fun _ : ℕ ↦ ℝ) 2` is a separable, complete, infinite-dimensional real inner product space
(the canonical real Hilbert space $\ell_2$). -/
theorem hilbertSpace_ell2_properties :
    Nonempty (InnerProductSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 2)) ∧
      CompleteSpace (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      Infinite (lp (fun _ : ℕ ↦ ℝ) 2) := by
  refine ⟨⟨inferInstance⟩, inferInstance,
    lp.separableSpace (p := (2 : ℝ≥0∞)) ENNReal.ofNat_ne_top, ?_⟩
  refine Infinite.of_injective (fun n : ℕ ↦ lp.single (2 : ℝ≥0∞) n (1 : ℝ)) fun a b h ↦ ?_
  by_contra hne
  have hval := congrArg (fun f : lp (fun _ : ℕ ↦ ℝ) 2 ↦ f a) h
  simp [lp.single_apply, hne] at hval

end Ell2Embedding

/-! ### 2. Almgren Embedding on `ℝ^{n+1}` and Direct-Sum Map on `TupleL2Sum` -/

section Lemma51

/-- **Almgren embedding on $\mathbb{R}^{n+1}$ with distortion $c m^{n+1}$**: for every
$n \in \mathbb{N}$ there exists a constant $c \ge 1$ depending only on $n$ such that for every
$m \in \mathbb{N}$ there exist $N \in \mathbb{N}$ and
$\xi : \mathcal{A}_m(\mathbb{R}^{n+1}) \to \mathbb{R}^N$ with $\xi(0) = 0$ and
$\mathrm{dist}(p, q) / (c m^{n+1}) \le \|\xi(p) - \xi(q)\| \le \mathrm{dist}(p, q)$.
At $n = 0$ this is realized isometrically by `MeasureTheory.sortEmbed`; for $n \ge 1$ it follows
from `MeasureTheory.exists_almgrenEmbedding_quadratic` since $m^2 \le m^{n+1}$. -/
theorem exists_almgrenEmbedding_succ (n : ℕ) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ m : ℕ, ∃ (N : ℕ)
      (ξ : UnorderedTuple m (EuclideanSpace ℝ (Fin (n + 1))) → EuclideanSpace ℝ (Fin N)),
      ξ 0 = 0 ∧ ∀ p q,
        dist p q / (c * (m : ℝ) ^ (n + 1)) ≤ ‖ξ p - ξ q‖ ∧ ‖ξ p - ξ q‖ ≤ dist p q := by
  refine ⟨max 1 (4 * Real.sqrt 2 * ((n + 1 : ℕ) : ℝ)), le_max_left _ _, fun m ↦ ?_⟩
  by_cases hm : m = 0
  · subst hm
    refine ⟨0, fun _ ↦ 0, rfl, fun p q ↦ ?_⟩
    have hpq : p = q := by
      induction p using UnorderedTuple.ind with
      | h pt =>
        induction q using UnorderedTuple.ind with
        | h qt => exact congrArg UnorderedTuple.ofTuple (Subsingleton.elim pt qt)
    subst hpq
    simp
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
  have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  by_cases hn : n = 0
  · subst hn
    let proj : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0
    have hproj_isom : Isometry proj := Isometry.of_dist_eq fun x y ↦ by
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.sqrt_sq dist_nonneg]
    let ξ : UnorderedTuple m (EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin m) :=
      fun p ↦ sortEmbed (p.map proj)
    have hξ0 : ξ 0 = 0 := by
      dsimp only [ξ]
      have hmap0 : (0 : UnorderedTuple m (EuclideanSpace ℝ (Fin 1))).map proj = 0 :=
        UnorderedTuple.map_zero (f := proj) (by simp [proj])
      rw [hmap0, sortEmbed_zero]
    have hξ_isom : Isometry ξ := isometry_sortEmbed.comp (UnorderedTuple.isometry_map hproj_isom)
    refine ⟨m, ξ, hξ0, fun p q ↦ ?_⟩
    have hdist : ‖ξ p - ξ q‖ = dist p q := by
      rw [← dist_eq_norm, hξ_isom.dist_eq]
    rw [hdist]
    have hden : (1 : ℝ) ≤ max 1 (4 * Real.sqrt 2 * ((0 + 1 : ℕ) : ℝ)) * (m : ℝ) ^ (0 + 1) := by
      have hc1 : (1 : ℝ) ≤ max 1 (4 * Real.sqrt 2 * ((0 + 1 : ℕ) : ℝ)) := le_max_left _ _
      simpa using mul_le_mul hc1 hm_ge zero_le_one (zero_le_one.trans hc1)
    exact ⟨div_le_self dist_nonneg hden, le_rfl⟩
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    obtain ⟨N, ξ, hξ0, hξ_bounds⟩ :=
      exists_almgrenEmbedding_quadratic (n + 1) m (by omega) hm1
    refine ⟨N, ξ, hξ0, fun p q ↦ ?_⟩
    obtain ⟨hlo, hhi⟩ := hξ_bounds p q
    refine ⟨?_, hhi⟩
    have hc_le : 4 * Real.sqrt 2 * ((n + 1 : ℕ) : ℝ) ≤
        max 1 (4 * Real.sqrt 2 * ((n + 1 : ℕ) : ℝ)) := le_max_right _ _
    have hpow : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ (n + 1) := pow_le_pow_right₀ hm_ge (by omega)
    have hden_pos : 0 < 4 * Real.sqrt 2 * ((n + 1 : ℕ) : ℝ) * (m : ℝ) ^ 2 := by positivity
    have hden_le : 4 * Real.sqrt 2 * ((n + 1 : ℕ) : ℝ) * (m : ℝ) ^ 2 ≤
        max 1 (4 * Real.sqrt 2 * ((n + 1 : ℕ) : ℝ)) * (m : ℝ) ^ (n + 1) :=
      mul_le_mul hc_le hpow (sq_nonneg _) (zero_le_one.trans (le_max_left _ _))
    exact (div_le_div_of_nonneg_left dist_nonneg hden_pos hden_le).trans hlo

/-- Coordinatewise application $\xi' = \sum_{i \in \iota} \xi$ of a $1$-Lipschitz
basepoint-preserving map $\xi : \mathcal{A}_m(X) \to \mathbb{R}^N$ to the $\ell_2$-sum
`TupleL2Sum ι m X`. -/
def l2SumMap {ι : Type*} {m N : ℕ} {X : Type*} [MetricSpace X] [Zero X]
    (ξ : UnorderedTuple m X → EuclideanSpace ℝ (Fin N))
    (hξ0 : ξ 0 = 0) (hξ_lip : ∀ p q, ‖ξ p - ξ q‖ ≤ dist p q)
    (a : TupleL2Sum ι m X) : lp (fun _ : ι ↦ EuclideanSpace ℝ (Fin N)) 2 :=
  ⟨fun i ↦ ξ (a i), (memℓp_two_iff_summable_sq _).mpr <|
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun i ↦ by
      have h : ‖ξ (a i)‖ ≤ dist (a i) 0 := by
        simpa [hξ0] using hξ_lip (a i) 0
      exact pow_le_pow_left₀ (norm_nonneg _) h 2) a.summable_sq⟩

/-- Coordinate evaluation of `Papers.«arxiv-2212.01280».l2SumMap`. -/
@[simp]
theorem l2SumMap_apply {ι : Type*} {m N : ℕ} {X : Type*} [MetricSpace X] [Zero X]
    (ξ : UnorderedTuple m X → EuclideanSpace ℝ (Fin N))
    (hξ0 : ξ 0 = 0) (hξ_lip : ∀ p q, ‖ξ p - ξ q‖ ≤ dist p q)
    (a : TupleL2Sum ι m X) (i : ι) :
    l2SumMap ξ hξ0 hξ_lip a i = ξ (a i) := by
  rfl

/-- `Papers.«arxiv-2212.01280».l2SumMap` maps `0` to `0`. -/
@[simp]
theorem l2SumMap_zero {ι : Type*} {m N : ℕ} {X : Type*} [MetricSpace X] [Zero X]
    (ξ : UnorderedTuple m X → EuclideanSpace ℝ (Fin N))
    (hξ0 : ξ 0 = 0) (hξ_lip : ∀ p q, ‖ξ p - ξ q‖ ≤ dist p q) :
    l2SumMap ξ hξ0 hξ_lip (0 : TupleL2Sum ι m X) = 0 := by
  ext i
  simp [hξ0]

/-- Exact squared-norm identity for differences under `Papers.«arxiv-2212.01280».l2SumMap`. -/
theorem norm_l2SumMap_sub_sq_eq_tsum {ι : Type*} {m N : ℕ} {X : Type*} [MetricSpace X] [Zero X]
    (ξ : UnorderedTuple m X → EuclideanSpace ℝ (Fin N))
    (hξ0 : ξ 0 = 0) (hξ_lip : ∀ p q, ‖ξ p - ξ q‖ ≤ dist p q)
    (a b : TupleL2Sum ι m X) :
    ‖l2SumMap ξ hξ0 hξ_lip a - l2SumMap ξ hξ0 hξ_lip b‖ ^ 2 =
      ∑' i : ι, ‖ξ (a i) - ξ (b i)‖ ^ 2 := by
  rw [lp_norm_sq_eq_tsum]
  refine tsum_congr fun i ↦ ?_
  simp

/-- **Coordinatewise Almgren embedding (`\label{embedding}`, direct-sum form)**: for every
$n \in \mathbb{N}$ there exists $c \ge 1$ depending only on $n$ such that for every index type
$\iota$ and every $m \in \mathbb{N}$, there exist $N \in \mathbb{N}$ and
$\xi : \mathcal{A}_m(\mathbb{R}^{n+1}) \to \mathbb{R}^N$ ($\xi(0) = 0$, $1$-Lipschitz) for which
$\xi' = \sum_{i \in \iota} \xi : \mathcal{T} \to \sum_{i \in \iota} \mathbb{R}^N$ satisfies
$\frac{1}{c m^{2n+2}} \sum_{i} W_2(a_i, b_i)^2 \le \|\xi'(a) - \xi'(b)\|^2 \le
\sum_{i} W_2(a_i, b_i)^2$. -/
theorem exists_l2Sum_hilbert_embedding (n : ℕ) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ (ι : Type*) (m : ℕ), ∃ (N : ℕ)
      (ξ : UnorderedTuple m (EuclideanSpace ℝ (Fin (n + 1))) → EuclideanSpace ℝ (Fin N))
      (hξ0 : ξ 0 = 0) (hξ_lip : ∀ p q, ‖ξ p - ξ q‖ ≤ dist p q),
      ∀ a b : TupleL2Sum ι m (EuclideanSpace ℝ (Fin (n + 1))),
        (1 / (c * (m : ℝ) ^ (2 * n + 2))) * (∑' i : ι, dist (a i) (b i) ^ 2) ≤
            ‖l2SumMap ξ hξ0 hξ_lip a - l2SumMap ξ hξ0 hξ_lip b‖ ^ 2 ∧
          ‖l2SumMap ξ hξ0 hξ_lip a - l2SumMap ξ hξ0 hξ_lip b‖ ^ 2 ≤
            ∑' i : ι, dist (a i) (b i) ^ 2 := by
  obtain ⟨c₀, hc₀_ge, hA⟩ := exists_almgrenEmbedding_succ n
  refine ⟨c₀ ^ 2, one_le_pow₀ hc₀_ge, fun ι m ↦ ?_⟩
  obtain ⟨N, ξ, hξ0, hξ_bounds⟩ := hA m
  have hξ_lip : ∀ p q, ‖ξ p - ξ q‖ ≤ dist p q := fun p q ↦ (hξ_bounds p q).2
  refine ⟨N, ξ, hξ0, hξ_lip, fun a b ↦ ?_⟩
  rw [norm_l2SumMap_sub_sq_eq_tsum]
  have hsum_d : Summable fun i : ι ↦ dist (a i) (b i) ^ 2 := TupleL2Sum.summable_dist_sq a b
  have hsum_ξ : Summable fun i : ι ↦ ‖ξ (a i) - ξ (b i)‖ ^ 2 := by
    have h := lp_summable_norm_sq (l2SumMap ξ hξ0 hξ_lip a - l2SumMap ξ hξ0 hξ_lip b)
    simpa [lp.coeFn_sub, Pi.sub_apply] using h
  refine ⟨?_, ?_⟩
  · by_cases hm : m = 0
    · subst hm
      have hab : a = b := TupleL2Sum.ext fun i ↦ by
        induction a i using UnorderedTuple.ind with
        | h pa =>
          induction b i using UnorderedTuple.ind with
          | h pb => exact congrArg UnorderedTuple.ofTuple (Subsingleton.elim pa pb)
      subst hab
      simp
    · rw [← tsum_mul_left]
      refine (hsum_d.mul_left _).tsum_le_tsum (fun i ↦ ?_) hsum_ξ
      have hlo := (hξ_bounds (a i) (b i)).1
      have hden_pos : 0 < c₀ * (m : ℝ) ^ (n + 1) := by
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
        have hc₀_pos : 0 < c₀ := zero_lt_one.trans_le hc₀_ge
        positivity
      have hsq := pow_le_pow_left₀ (div_nonneg dist_nonneg hden_pos.le) hlo 2
      have hpow_eq : (c₀ * (m : ℝ) ^ (n + 1)) ^ 2 = c₀ ^ 2 * (m : ℝ) ^ (2 * n + 2) := by
        rw [mul_pow, ← pow_mul]
        congr 2
        omega
      rw [div_pow, hpow_eq, div_eq_mul_inv, mul_comm, ← one_div] at hsq
      exact hsq
  · exact hsum_ξ.tsum_le_tsum
      (fun i ↦ pow_le_pow_left₀ (norm_nonneg _) (hξ_lip (a i) (b i)) 2) hsum_d

/-- **Coordinatewise Almgren embedding (`\label{embedding}`, $\ell_2$ form)**: for every
$n \in \mathbb{N}$ there exists $c \ge 1$ depending only on $n$ such that for every countable index
type $\iota$ and every $m \in \mathbb{N}$, there exists an embedding
$\xi' : \mathcal{T} \to \ell_2$ (`lp (fun _ : ℕ ↦ ℝ) 2`) satisfying
$\frac{1}{c m^{2n+2}} \sum_{i} W_2(a_i, b_i)^2 \le \|\xi'(a) - \xi'(b)\|^2 \le
\sum_{i} W_2(a_i, b_i)^2$. -/
theorem exists_l2Sum_ell2_embedding (n : ℕ) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ (ι : Type*) [Countable ι] (m : ℕ),
      ∃ ξ' : TupleL2Sum ι m (EuclideanSpace ℝ (Fin (n + 1))) → lp (fun _ : ℕ ↦ ℝ) 2,
        ξ' 0 = 0 ∧
          (∀ a b,
            (1 / (c * (m : ℝ) ^ (2 * n + 2))) * (∑' i : ι, dist (a i) (b i) ^ 2) ≤
                ‖ξ' a - ξ' b‖ ^ 2 ∧
              ‖ξ' a - ξ' b‖ ^ 2 ≤ ∑' i : ι, dist (a i) (b i) ^ 2) := by
  obtain ⟨c, hc_ge, hE⟩ := exists_l2Sum_hilbert_embedding n
  refine ⟨c, hc_ge, fun ι _ m ↦ ?_⟩
  obtain ⟨N, ξ, hξ0, hξ_lip, hbounds⟩ := hE ι m
  let I := l2DirectSumToEll2 (ι := ι) N
  refine ⟨fun a ↦ I (l2SumMap ξ hξ0 hξ_lip a), by simp [I], fun a b ↦ ?_⟩
  have hnorm : ‖I (l2SumMap ξ hξ0 hξ_lip a) - I (l2SumMap ξ hξ0 hξ_lip b)‖ =
      ‖l2SumMap ξ hξ0 hξ_lip a - l2SumMap ξ hξ0 hξ_lip b‖ := by
    rw [← map_sub, I.norm_map]
  simpa only [hnorm] using hbounds a b

end Lemma51

/-! ### 3. Main Bi-Lipschitz Embedding into Hilbert Space -/

section MainTheorems

/-- **Main bi-Lipschitz embedding (`\label{main}`)**: for every dimension $n \in \mathbb{N}$ there
exists a constant $c \ge 1$ depending only on $n$ such that for every nonempty open proper subset
$\Omega \subsetneq \mathbb{R}^n$ and every $m \in \mathbb{N}$, there exists a bi-Lipschitz embedding
$\zeta : (\mathcal{B}_m(\Omega), Wb_2) \to \ell_2$ into the canonical separable real Hilbert space
`lp (fun _ : ℕ ↦ ℝ) 2` with distortion at most $c m^{n + 5/2}$, satisfying
$\frac{Wb_2(p, q)}{c m^{n + 5/2}} \le \|\zeta(p) - \zeta(q)\| \le c Wb_2(p, q)$ (and in fact
$\|\zeta(p) - \zeta(q)\| \le Wb_2(p, q)$) for all $p, q \in \mathcal{B}_m(\Omega)$. -/
theorem exists_biLipschitz_embedding_atMostTuple_ell2 (n : ℕ) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ (Ω : Set (EuclideanSpace ℝ (Fin n)))
      [Fact (IsOpen Ω)] [Fact Ωᶜ.Nonempty] (m : ℕ),
      Ω.Nonempty →
      ∃ ζ : AtMostTuple m Ω → lp (fun _ : ℕ ↦ ℝ) 2,
        Metric.IsBiLipschitzDistortion (c * (m : ℝ) ^ ((n : ℝ) + 5 / 2)) ζ ∧
          ∀ p q : AtMostTuple m Ω,
            dist p q / (c * (m : ℝ) ^ ((n : ℝ) + 5 / 2)) ≤ ‖ζ p - ζ q‖ ∧
              ‖ζ p - ζ q‖ ≤ dist p q ∧
              ‖ζ p - ζ q‖ ≤ c * dist p q := by
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨1, le_rfl, fun Ω _ hΩc m hΩne ↦ ?_⟩
    exfalso
    obtain ⟨x, hx⟩ := hΩne
    obtain ⟨y, hy⟩ := hΩc.out
    exact hy (Subsingleton.elim x y ▸ hx)
  · have : NeZero n := ⟨hn0⟩
    obtain ⟨c₄, hc₄_ge, hL51⟩ := exists_l2Sum_ell2_embedding n
    let c₃ : ℝ := coordEmbeddingConst n
    have hc₃_ge : 1 ≤ c₃ := coordEmbeddingConst_ge_one n
    have hc₃_pos : 0 < c₃ := zero_lt_one.trans_le hc₃_ge
    have hc₄_pos : 0 < c₄ := zero_lt_one.trans_le hc₄_ge
    let c : ℝ := c₃ * Real.sqrt c₄ * (2 : ℝ) ^ ((n : ℝ) + 5 / 2)
    have h2_ge : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) + 5 / 2) :=
      Real.one_le_rpow one_le_two (by positivity)
    have hsqrt_c₄_ge : 1 ≤ Real.sqrt c₄ := Real.sqrt_one ▸ Real.sqrt_le_sqrt hc₄_ge
    have hc_ge : 1 ≤ c := by
      dsimp only [c]
      have h1 : 1 ≤ c₃ * Real.sqrt c₄ := one_le_mul_of_one_le_of_one_le hc₃_ge hsqrt_c₄_ge
      exact one_le_mul_of_one_le_of_one_le h1 h2_ge
    refine ⟨c, hc_ge, fun Ω hΩ_open_fact hΩc_fact m hΩne ↦ ?_⟩
    have hΩ_open : IsOpen Ω := hΩ_open_fact.out
    have hΩ_proper : Ω ≠ Set.univ := Set.nonempty_compl.mp hΩc_fact.out
    let W : WhitneyDecomposition Ω := canonicalWhitneyDecomposition hΩne hΩ_open hΩ_proper
    have : Countable W.cubes := W.cubes_countable.to_subtype
    obtain ⟨ξ', -, hξ'_bounds⟩ := hL51 W.cubes (2 * m)
    let ζ : AtMostTuple m Ω → lp (fun _ : ℕ ↦ ℝ) 2 := fun p ↦
      (Real.sqrt c₃)⁻¹ • ξ' (coordEmbedding W (atMostTupleToShortcut m p))
    have hbounds : ∀ p q : AtMostTuple m Ω,
        dist p q / (c * (m : ℝ) ^ ((n : ℝ) + 5 / 2)) ≤ ‖ζ p - ζ q‖ ∧
          ‖ζ p - ζ q‖ ≤ dist p q ∧
          ‖ζ p - ζ q‖ ≤ c * dist p q := by
      intro p q
      let p' := atMostTupleToShortcut m p
      let q' := atMostTupleToShortcut m q
      have hdist_eq : dist p' q' = dist p q := dist_atMostTupleToShortcut p q
      let a := coordEmbedding W p'
      let b := coordEmbedding W q'
      have hnorm_scale : ‖ζ p - ζ q‖ = (Real.sqrt c₃)⁻¹ * ‖ξ' a - ξ' b‖ := by
        change ‖(Real.sqrt c₃)⁻¹ • ξ' a - (Real.sqrt c₃)⁻¹ • ξ' b‖ = _
        rw [← smul_sub, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg c₃))]
      obtain ⟨hξ_lo, hξ_hi⟩ := hξ'_bounds a b
      obtain ⟨hT_lo, hT_hi⟩ := coordEmbedding_dist_sq_bounds W p' q'
      rw [← TupleL2Sum.dist_sq_eq_tsum] at hξ_lo hξ_hi
      have hhi_one : ‖ζ p - ζ q‖ ≤ dist p q := by
        have hsq : ‖ζ p - ζ q‖ ^ 2 ≤ dist p q ^ 2 := by
          rw [hnorm_scale, mul_pow, inv_pow, Real.sq_sqrt hc₃_pos.le, ← hdist_eq]
          calc
            c₃⁻¹ * ‖ξ' a - ξ' b‖ ^ 2
                ≤ c₃⁻¹ * dist a b ^ 2 := mul_le_mul_of_nonneg_left hξ_hi (by positivity)
            _ ≤ c₃⁻¹ * (c₃ * dist p' q' ^ 2) := mul_le_mul_of_nonneg_left hT_hi (by positivity)
            _ = dist p' q' ^ 2 := by field_simp [hc₃_pos.ne']
        exact (sq_le_sq₀ (norm_nonneg _) dist_nonneg).mp hsq
      have hhi_c : ‖ζ p - ζ q‖ ≤ c * dist p q :=
        hhi_one.trans (le_mul_of_one_le_left dist_nonneg hc_ge)
      refine ⟨?_, hhi_one, hhi_c⟩
      by_cases hm0 : m = 0
      · subst hm0
        have hpq : p = q := by
          have hp0 : p.toMeasure = 0 := Measure.measure_univ_eq_zero.mp
            (nonpos_iff_eq_zero.mp (by simpa using p.toMeasure_univ_le))
          have hq0 : q.toMeasure = 0 := Measure.measure_univ_eq_zero.mp
            (nonpos_iff_eq_zero.mp (by simpa using q.toMeasure_univ_le))
          exact AtMostTuple.ext (hp0.trans hq0.symm)
        subst hpq
        simp
      · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
        have hc_pos : 0 < c := zero_lt_one.trans_le hc_ge
        have hdenom_pos : 0 < c * (m : ℝ) ^ ((n : ℝ) + 5 / 2) := by positivity
        refine (sq_le_sq₀ (div_nonneg dist_nonneg hdenom_pos.le) (norm_nonneg _)).mp ?_
        have hpow_m : ((m : ℝ) ^ ((n : ℝ) + 5 / 2)) ^ 2 = (m : ℝ) ^ (2 * n + 5) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hm_pos.le,
            show ((n : ℝ) + 5 / 2) * (2 : ℕ) = ((2 * n + 5 : ℕ) : ℝ) by push_cast; ring,
            Real.rpow_natCast]
        have hpow_2 : ((2 : ℝ) ^ ((n : ℝ) + 5 / 2)) ^ 2 = (2 : ℝ) ^ (2 * n + 5) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul zero_le_two,
            show ((n : ℝ) + 5 / 2) * (2 : ℕ) = ((2 * n + 5 : ℕ) : ℝ) by push_cast; ring,
            Real.rpow_natCast]
        have hdenom_sq : (c * (m : ℝ) ^ ((n : ℝ) + 5 / 2)) ^ 2 =
            c₃ * (c₄ * ((2 * m : ℕ) : ℝ) ^ (2 * n + 2)) *
              (c₃ * ((2 * m : ℕ) : ℝ) ^ 3) := by
          dsimp only [c]
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hc₄_pos.le, hpow_2, hpow_m]
          push_cast
          rw [mul_pow, mul_pow]
          have h2split : (2 : ℝ) ^ (2 * n + 5) = (2 : ℝ) ^ (2 * n + 2) * (2 : ℝ) ^ 3 := by
            rw [← pow_add]
          have hmsplit : (m : ℝ) ^ (2 * n + 5) = (m : ℝ) ^ (2 * n + 2) * (m : ℝ) ^ 3 := by
            rw [← pow_add]
          rw [h2split, hmsplit]
          ring
        have hstep : dist p' q' ^ 2 /
            (c₃ * (c₄ * ((2 * m : ℕ) : ℝ) ^ (2 * n + 2)) * (c₃ * ((2 * m : ℕ) : ℝ) ^ 3)) ≤
            c₃⁻¹ * ‖ξ' a - ξ' b‖ ^ 2 := by
          have hfac_pos : 0 < c₄ * ((2 * m : ℕ) : ℝ) ^ (2 * n + 2) := by positivity
          have hT_pos : 0 < c₃ * ((2 * m : ℕ) : ℝ) ^ 3 := by positivity
          calc
            dist p' q' ^ 2 /
                (c₃ * (c₄ * ((2 * m : ℕ) : ℝ) ^ (2 * n + 2)) * (c₃ * ((2 * m : ℕ) : ℝ) ^ 3))
                = c₃⁻¹ * ((1 / (c₄ * ((2 * m : ℕ) : ℝ) ^ (2 * n + 2))) *
                    (dist p' q' ^ 2 / (c₃ * ((2 * m : ℕ) : ℝ) ^ 3))) := by
                  field_simp [hc₃_pos.ne', hfac_pos.ne', hT_pos.ne']
            _ ≤ c₃⁻¹ * ((1 / (c₄ * ((2 * m : ℕ) : ℝ) ^ (2 * n + 2))) * dist a b ^ 2) := by
                  gcongr
            _ ≤ c₃⁻¹ * ‖ξ' a - ξ' b‖ ^ 2 := by
                  gcongr
        rw [div_pow, hdenom_sq, ← hdist_eq, hnorm_scale, mul_pow, inv_pow, Real.sq_sqrt hc₃_pos.le]
        exact hstep
    refine ⟨ζ, ?_, hbounds⟩
    by_cases hm0 : m = 0
    · subst hm0
      have : Subsingleton (AtMostTuple 0 Ω) := ⟨fun p q ↦ by
        have hp0 : p.toMeasure = 0 := Measure.measure_univ_eq_zero.mp
          (nonpos_iff_eq_zero.mp (by simpa using p.toMeasure_univ_le))
        have hq0 : q.toMeasure = 0 := Measure.measure_univ_eq_zero.mp
          (nonpos_iff_eq_zero.mp (by simpa using q.toMeasure_univ_le))
        exact AtMostTuple.ext (hp0.trans hq0.symm)⟩
      exact Metric.IsBiLipschitzDistortion.of_subsingleton _ _
    · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
      have hc_pos : 0 < c := zero_lt_one.trans_le hc_ge
      let D : ℝ := c * (m : ℝ) ^ ((n : ℝ) + 5 / 2)
      have hD_pos : 0 < D := by positivity
      refine Metric.IsBiLipschitzDistortion.of_dist_bounds (a := D⁻¹) (b := 1) (D := D)
        (inv_pos.mpr hD_pos) (by simp) fun p q ↦ ?_
      obtain ⟨hlo, hhi, -⟩ := hbounds p q
      rw [dist_eq_norm, inv_mul_eq_div, one_mul]
      exact ⟨hlo, hhi⟩

/-- **Main bi-Lipschitz embedding (`\label{main-intro}`, explicit domain hypotheses)**: for every
dimension $n \in \mathbb{N}$, there exists $c \ge 1$ depending only on $n$ such that for every
nonempty open proper subset $\Omega \subsetneq \mathbb{R}^n$ and every $m \in \mathbb{N}$, the
space $(\mathcal{B}_m(\Omega), Wb_2)$ of unordered tuples of at most $m$ points bi-Lipschitz embeds
into `lp (fun _ : ℕ ↦ ℝ) 2` with distortion at most $c m^{n + 5/2}$.
-/
theorem main_intro_biLipschitz_embedding_ell2 (n : ℕ) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))},
      Ω.Nonempty → IsOpen Ω → Ω ≠ Set.univ → ∀ (m : ℕ),
      ∃ ζ : AtMostTuple m Ω → lp (fun _ : ℕ ↦ ℝ) 2,
        ∀ p q : AtMostTuple m Ω,
          (wbEDist Ω 2 p.toMeasure q.toMeasure).toReal / (c * (m : ℝ) ^ ((n : ℝ) + 5 / 2)) ≤
              ‖ζ p - ζ q‖ ∧
            ‖ζ p - ζ q‖ ≤ (wbEDist Ω 2 p.toMeasure q.toMeasure).toReal := by
  obtain ⟨c, hc_ge, hmain⟩ := exists_biLipschitz_embedding_atMostTuple_ell2 n
  refine ⟨c, hc_ge, fun {Ω} hΩ_ne hΩ_open hΩ_proper m ↦ ?_⟩
  have : Fact (IsOpen Ω) := ⟨hΩ_open⟩
  have : Fact Ωᶜ.Nonempty := ⟨Set.nonempty_compl.mpr hΩ_proper⟩
  obtain ⟨ζ, -, hbounds⟩ := hmain Ω m hΩ_ne
  refine ⟨ζ, fun p q ↦ ?_⟩
  obtain ⟨hlo, hhi, -⟩ := hbounds p q
  exact ⟨by simpa [AtMostTuple.dist_def] using hlo, by simpa [AtMostTuple.dist_def] using hhi⟩

end MainTheorems

/-! ### 4. Cube Isometric Inclusion and Persistence-Barcode Witness -/

section RemarkAndWitness

/-- **Isometric cube inclusion (`\label{distortion}`)**: for any Whitney cube `Q ∈ W.cubes` of a
domain `Ω ⊆ ℝ^n` with Whitney decomposition `W`, the natural inclusion
`UnorderedTuple m Q.toSet → UnorderedTuple m (Metric.ShortcutSpace Ω)` is an isometry, since
`δ = ‖·‖` on `Q` by `whitney_shortcutDist_of_areNeighbors`. -/
theorem isometry_unorderedTuple_cube_to_shortcut {n m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (W : WhitneyDecomposition Ω)
    {Q : WhitneyCube n} (hQ : Q ∈ W.cubes) :
    Isometry (UnorderedTuple.map (m := m) fun x : Q.toSet ↦
      ShortcutSpace.ofMem (⟨x.1, W.subset_domain hQ x.2⟩ : Ω)) := by
  refine UnorderedTuple.isometry_map (Isometry.of_dist_eq fun x y ↦ ?_)
  exact whitney_shortcutDist_of_areNeighbors W hQ hQ (WhitneyCube.AreNeighbors.refl Q) x.2 y.2

/-- The persistence-barcode open half-plane $U = \{(x, y) \in \mathbb{R}^2 : y > x\}$. -/
def persistenceHalfPlane : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 < x 1}

/-- Definitional unfolding of `Papers.«arxiv-2212.01280».persistenceHalfPlane`. -/
theorem persistenceHalfPlane_def :
    persistenceHalfPlane = {x : EuclideanSpace ℝ (Fin 2) | x 0 < x 1} := by
  rfl

/-- Membership characterization for `Papers.«arxiv-2212.01280».persistenceHalfPlane`. -/
@[simp]
theorem mem_persistenceHalfPlane_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ persistenceHalfPlane ↔ x 0 < x 1 := by
  rfl

/-- `persistenceHalfPlane` is nonempty (contains `(0, 2)`). -/
theorem nonempty_persistenceHalfPlane : persistenceHalfPlane.Nonempty :=
  ⟨!₂[(0 : ℝ), 2], by simp [persistenceHalfPlane]⟩

/-- `persistenceHalfPlane` is open in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isOpen_persistenceHalfPlane : IsOpen persistenceHalfPlane :=
  isOpen_lt (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)

/-- `persistenceHalfPlane` is a proper subset of `EuclideanSpace ℝ (Fin 2)` (`0 ∉ U`). -/
theorem persistenceHalfPlane_ne_univ : persistenceHalfPlane ≠ Set.univ := by
  intro h
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ persistenceHalfPlane := by rw [h]; trivial
  simp [persistenceHalfPlane] at h0

/-- **Joint non-vacuity witness on the persistence-barcode half-plane**: instantiates
`exists_biLipschitz_embedding_atMostTuple_ell2` at $n = 2$, $m = 2$, $\Omega = U = \{(x, y) :
y > x\}$ on two explicit persistence diagrams of different cardinalities
$p = \delta_{(0, 2)}$ (1 point) and $q = \delta_{(0, 2)} + \delta_{(0, 4)}$ (2 points), verifying
$p \ne q$, $0 < Wb_2(p, q)$, and positive Hilbert-space separation $0 < \|\zeta(p) - \zeta(q)\|$. -/
theorem persistenceBarcode_embedding_witness :
    let _ : Fact (IsOpen persistenceHalfPlane) := ⟨isOpen_persistenceHalfPlane⟩
    let _ : Fact persistenceHalfPlaneᶜ.Nonempty :=
      ⟨Set.nonempty_compl.mpr persistenceHalfPlane_ne_univ⟩
    let x₁ : persistenceHalfPlane := ⟨!₂[(0 : ℝ), 2], by simp [persistenceHalfPlane]⟩
    let x₂ : persistenceHalfPlane := ⟨!₂[(0 : ℝ), 4], by simp [persistenceHalfPlane]⟩
    let p : AtMostTuple 2 persistenceHalfPlane := AtMostTuple.ofTuple (by decide) ![x₁]
    let q : AtMostTuple 2 persistenceHalfPlane := AtMostTuple.ofTuple (by decide) ![x₁, x₂]
    p ≠ q ∧ 0 < dist p q ∧
      ∃ c : ℝ, 1 ≤ c ∧ ∃ ζ : AtMostTuple 2 persistenceHalfPlane → lp (fun _ : ℕ ↦ ℝ) 2,
        Metric.IsBiLipschitzDistortion (c * (2 : ℝ) ^ ((2 : ℝ) + 5 / 2)) ζ ∧
          0 < ‖ζ p - ζ q‖ ∧
          dist p q / (c * (2 : ℝ) ^ ((2 : ℝ) + 5 / 2)) ≤ ‖ζ p - ζ q‖ ∧
          ‖ζ p - ζ q‖ ≤ dist p q := by
  intro hOpen hCompl x₁ x₂ p q
  have hne : p ≠ q := by
    intro h
    have hmass := congrArg (fun r : AtMostTuple 2 persistenceHalfPlane ↦ r.toMeasure Set.univ) h
    have hp1 : p.toMeasure Set.univ = 1 := by
      simp [p, AtMostTuple.toMeasure_ofTuple]
    have hq2 : q.toMeasure Set.univ = 2 := by
      simp [q, AtMostTuple.toMeasure_ofTuple]
    rw [hp1, hq2] at hmass
    exact absurd hmass (by norm_num)
  have hdist_pos : 0 < dist p q := dist_pos.mpr hne
  obtain ⟨c, hc_ge, hmain⟩ := exists_biLipschitz_embedding_atMostTuple_ell2 2
  obtain ⟨ζ, hdistort, hbounds⟩ := hmain persistenceHalfPlane 2 nonempty_persistenceHalfPlane
  obtain ⟨hlo, hhi, -⟩ := hbounds p q
  have hden_pos : 0 < c * (2 : ℝ) ^ ((2 : ℝ) + 5 / 2) := by
    have hc_pos : 0 < c := zero_lt_one.trans_le hc_ge
    positivity
  have hnorm_pos : 0 < ‖ζ p - ζ q‖ :=
    lt_of_lt_of_le (div_pos hdist_pos hden_pos) hlo
  exact ⟨hne, hdist_pos, c, hc_ge, ζ, hdistort, hnorm_pos, hlo, hhi⟩

end RemarkAndWitness

/-! ### 5. General `Wb_p` Equivalence and Hilbert-Space Embedding (`1 ≤ p ≤ ∞`) -/

section GeneralLpEmbedding

/-- **Isometric `Wb_p`-to-`W_p(\Omega^*)` embedding of `AtMostTuple m Ω`** for every exponent
`1 ≤ p ≤ ∞`: `wbEDist Ω p a.toMeasure b.toMeasure` equals
`TauCeti.wassersteinEDist p (atMostTupleToShortcut m a).toMeasure
  (atMostTupleToShortcut m b).toMeasure`. -/
theorem wbEDist_eq_wassersteinEDist_atMostTupleToShortcut {m : ℕ} {X : Type*}
    [MetricSpace X] [TopologicalSpace.SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    {Ω : Set X} (hΩ : IsOpen Ω) (hΩc : Ωᶜ.Nonempty) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (a b : AtMostTuple m Ω) :
    wbEDist Ω p a.toMeasure b.toMeasure =
      TauCeti.wassersteinEDist p
        (atMostTupleToShortcut m a).toMeasure (atMostTupleToShortcut m b).toMeasure := by
  by_cases hm : m = 0
  · subst hm
    have : Fact (IsOpen Ω) := ⟨hΩ⟩
    have : Fact Ωᶜ.Nonempty := ⟨hΩc⟩
    have ha0 : a.toMeasure = 0 := Measure.measure_univ_eq_zero.mp
      (nonpos_iff_eq_zero.mp (by simpa using a.toMeasure_univ_le))
    have hb0 : b.toMeasure = 0 := Measure.measure_univ_eq_zero.mp
      (nonpos_iff_eq_zero.mp (by simpa using b.toMeasure_univ_le))
    have hab : atMostTupleToShortcut 0 a = atMostTupleToShortcut 0 b :=
      @Subsingleton.elim (UnorderedTuple 0 (Metric.ShortcutSpace Ω)) _
        (atMostTupleToShortcut 0 a) (atMostTupleToShortcut 0 b)
    rw [ha0, hb0, hab, wbEDist_zero_zero, TauCeti.wassersteinEDist_self]
  · have hm0 : (m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hm
    have hm_top : (m : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top m
    have hle1 : ∀ r : AtMostTuple m Ω, ((m : ℝ≥0∞)⁻¹ • r.toMeasure) Set.univ ≤ 1 := fun r ↦ by
      rw [smul_apply, smul_eq_mul]
      exact (mul_le_mul_right r.toMeasure_univ_le _).trans_eq (ENNReal.inv_mul_cancel hm0 hm_top)
    have hscale : ∀ r : AtMostTuple m Ω,
        (atMostTupleToShortcut m r).toMeasure =
          (m : ℝ≥0∞) • iotaUnitBall ((m : ℝ≥0∞)⁻¹ • r.toMeasure) := fun r ↦ by
      rw [toMeasure_atMostTupleToShortcut, iotaUnitBall_def, smul_add,
        ← Measure.map_smul (m : ℝ≥0∞) (Metric.ShortcutSpace.measurable_ofMem Ω).aemeasurable,
        smul_smul, ENNReal.mul_inv_cancel hm0 hm_top, one_smul, smul_smul, smul_apply, smul_eq_mul,
        ENNReal.mul_sub (fun _ _ ↦ hm_top), ← mul_assoc, ENNReal.mul_inv_cancel hm0 hm_top,
        one_mul, mul_comm (m : ℝ≥0∞) 2]
    rw [hscale a, hscale b, TauCeti.wassersteinEDist_smul hm0 hm_top,
      ← wbEDist_eq_wassersteinEDist_iotaUnitBall hΩ hΩc hp (hle1 a) (hle1 b),
      ← wbEDist_smul hm0 hm_top, smul_smul, smul_smul, ENNReal.mul_inv_cancel hm0 hm_top,
      one_smul, one_smul]

private lemma ennreal_rpow_add_le_aux {r : ℝ} (hr : 1 ≤ r) (a b : ℝ≥0∞) :
    a ^ r + b ^ r ≤ (a + b) ^ r := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  rcases eq_or_ne a ⊤ with rfl | ha_top
  · simp [hr_pos]
  rcases eq_or_ne b ⊤ with rfl | hb_top
  · simp [hr_pos]
  rcases eq_or_ne a 0 with rfl | ha0
  · simp [ENNReal.zero_rpow_of_pos hr_pos]
  rcases eq_or_ne b 0 with rfl | hb0
  · simp [ENNReal.zero_rpow_of_pos hr_pos]
  lift a to ℝ≥0 using ha_top
  lift b to ℝ≥0 using hb_top
  have ha_pos : (0 : ℝ) < a := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (mod_cast ha0))
  have hb_pos : (0 : ℝ) < b := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (mod_cast hb0))
  have hsum_pos : (0 : ℝ) < (a : ℝ) + (b : ℝ) := by linarith
  have ha_le : (a : ℝ) / ((a : ℝ) + (b : ℝ)) ≤ 1 := by
    rw [div_le_one hsum_pos]; linarith
  have hb_le : (b : ℝ) / ((a : ℝ) + (b : ℝ)) ≤ 1 := by
    rw [div_le_one hsum_pos]; linarith
  have ha_pow : ((a : ℝ) / ((a : ℝ) + (b : ℝ))) ^ r ≤ (a : ℝ) / ((a : ℝ) + (b : ℝ)) :=
    Real.rpow_le_self_of_le_one (by positivity) ha_le hr
  have hb_pow : ((b : ℝ) / ((a : ℝ) + (b : ℝ))) ^ r ≤ (b : ℝ) / ((a : ℝ) + (b : ℝ)) :=
    Real.rpow_le_self_of_le_one (by positivity) hb_le hr
  have hreal : (a : ℝ) ^ r + (b : ℝ) ^ r ≤ ((a : ℝ) + (b : ℝ)) ^ r := by
    have hdiv : ((a : ℝ) ^ r + (b : ℝ) ^ r) / ((a : ℝ) + (b : ℝ)) ^ r ≤ 1 := by
      rw [add_div, ← Real.div_rpow ha_pos.le hsum_pos.le, ← Real.div_rpow hb_pos.le hsum_pos.le]
      calc
        ((a : ℝ) / ((a : ℝ) + (b : ℝ))) ^ r + ((b : ℝ) / ((a : ℝ) + (b : ℝ))) ^ r
            ≤ (a : ℝ) / ((a : ℝ) + (b : ℝ)) + (b : ℝ) / ((a : ℝ) + (b : ℝ)) :=
          add_le_add ha_pow hb_pow
        _ = 1 := by rw [← add_div, div_self hsum_pos.ne']
    exact (div_le_one (Real.rpow_pos_of_pos hsum_pos r)).mp hdiv
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_add (NNReal.coe_nonneg a) (NNReal.coe_nonneg b),
    ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg a) hr_pos.le,
    ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg b) hr_pos.le,
    ENNReal.ofReal_rpow_of_nonneg hsum_pos.le hr_pos.le,
    ← ENNReal.ofReal_add (Real.rpow_nonneg (NNReal.coe_nonneg a) r)
      (Real.rpow_nonneg (NNReal.coe_nonneg b) r)]
  exact ENNReal.ofReal_le_ofReal hreal

private lemma ennreal_sum_rpow_le_rpow_sum {ι : Type*} (s : Finset ι) {r : ℝ} (hr : 1 ≤ r)
    (f : ι → ℝ≥0∞) :
    ∑ i ∈ s, f i ^ r ≤ (∑ i ∈ s, f i) ^ r := by
  classical
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  induction s using Finset.induction_on with
  | empty => simp [ENNReal.zero_rpow_of_pos hr_pos]
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (add_le_add le_rfl ih).trans (ennreal_rpow_add_le_aux hr _ _)

private lemma diracSum_eq_nat_smul_finiteProbMeasure {N : ℕ} (hN : N ≠ 0) {Y : Type*}
    [MeasurableSpace Y] (u : Fin N → Y) :
    diracSum u = (N : ℝ≥0∞) • finiteProbMeasure u (fun _ ↦ (N : ℝ)⁻¹) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  rw [diracSum_def, finiteProbMeasure_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul, ENNReal.ofReal_inv_of_pos hN_pos, ENNReal.ofReal_natCast,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hN) (ENNReal.natCast_ne_top N), one_smul]

private lemma wassersteinEDist_diracSum_rpow {N : ℕ} (hN : N ≠ 0) {Y : Type*}
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [PseudoEMetricSpace Y]
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ∞) (u v : Fin N → Y) :
    TauCeti.wassersteinEDist p (diracSum u) (diracSum v) ^ p.toReal =
      ⨅ σ : Equiv.Perm (Fin N), ∑ i : Fin N, edist (u i) (v (σ i)) ^ p.toReal := by
  classical
  have hN0 : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hN_top : (N : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top N
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  have hr_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  let w : Fin N → ℝ := fun _ ↦ (N : ℝ)⁻¹
  have hw : IsWeightVec w := ⟨fun _ ↦ by positivity, by simp [w, mul_inv_cancel₀ hN_pos.ne']⟩
  have hfinite :
      TauCeti.wassersteinEDist p (finiteProbMeasure u w) (finiteProbMeasure v w) ^ p.toReal =
        ⨅ σ : Equiv.Perm (Fin N), (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, edist (u i) (v (σ i)) ^ p.toReal := by
    refine le_antisymm (le_iInf fun σ ↦ ?_) ?_
    · let W : Fin N → Fin N → ℝ := fun i j ↦ if σ i = j then (N : ℝ)⁻¹ else 0
      have hW : IsDiscreteCoupling w w W := by
        refine ⟨fun i j ↦ by dsimp [W]; split_ifs <;> positivity, fun i ↦ by simp [W, w],
          fun j ↦ ?_⟩
        simp only [W, w]
        rw [Finset.sum_eq_single (σ.symm j) (fun i _ hi ↦ by
          simp [show σ i ≠ j from fun h ↦ hi ((Equiv.symm_apply_eq σ).2 h.symm).symm])
          (fun h ↦ (h (Finset.mem_univ _)).elim)]
        simp
      have hle := wassersteinEDist_finiteProbMeasure_rpow_le_of_isDiscreteCoupling hp0 hp_top u v hW
      refine hle.trans_eq ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single (σ i) (fun j _ hj ↦ by simp [W, hj.symm])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
      simp [W, ENNReal.ofReal_inv_of_pos hN_pos]
    · obtain ⟨W, hW, hWeq⟩ := exists_isDiscreteCoupling_wassersteinEDist_rpow_eq
        hp0 hp_top u v hw hw
      rw [hWeq]
      let M : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦ (N : ℝ) * W i j
      have hM : M ∈ doublyStochastic ℝ (Fin N) := by
        rw [mem_doublyStochastic_iff_sum]
        exact ⟨fun i j ↦ mul_nonneg hN_pos.le (hW.nonneg i j),
          fun i ↦ by simp [M, ← Finset.mul_sum, hW.sum_snd i, w, mul_inv_cancel₀ hN_pos.ne'],
          fun j ↦ by simp [M, ← Finset.mul_sum, hW.sum_fst j, w, mul_inv_cancel₀ hN_pos.ne']⟩
      obtain ⟨c, hc_nonneg, hc_sum, hc_eq⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hM
      have hW_eq : ∀ i j, W i j = ∑ σ : Equiv.Perm (Fin N),
          c σ * (if σ i = j then (N : ℝ)⁻¹ else 0) := fun i j ↦ by
        have hij := congrArg (fun A : Matrix (Fin N) (Fin N) ℝ ↦ (N : ℝ)⁻¹ * A i j) hc_eq.symm
        simp only [M, Matrix.of_apply, inv_mul_cancel_left₀ hN_pos.ne',
          Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, PEquiv.toMatrix_apply,
          Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq, Finset.mul_sum] at hij
        rw [hij]; exact Finset.sum_congr rfl fun σ _ ↦ by split_ifs <;> ring
      have hterm : ∀ i j, ENNReal.ofReal (W i j) * edist (u i) (v j) ^ p.toReal =
          ∑ σ : Equiv.Perm (Fin N), ENNReal.ofReal (c σ) *
            ((N : ℝ≥0∞)⁻¹ * (if σ i = j then edist (u i) (v j) ^ p.toReal else 0)) := fun i j ↦ by
        rw [hW_eq i j, ENNReal.ofReal_sum_of_nonneg (fun σ _ ↦
          mul_nonneg (hc_nonneg σ) (by split_ifs <;> positivity)), Finset.sum_mul]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        split_ifs
        · rw [ENNReal.ofReal_mul (hc_nonneg σ), ENNReal.ofReal_inv_of_pos hN_pos,
            ENNReal.ofReal_natCast, mul_assoc]
        · simp
      have hdecomp :
          (∑ i : Fin N, ∑ j : Fin N, ENNReal.ofReal (W i j) * edist (u i) (v j) ^ p.toReal) =
            ∑ σ : Equiv.Perm (Fin N),
              ENNReal.ofReal (c σ) *
                ((N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, edist (u i) (v (σ i)) ^ p.toReal) := by
        simp_rw [hterm]
        trans ∑ i : Fin N, ∑ σ : Equiv.Perm (Fin N), ∑ j : Fin N,
            ENNReal.ofReal (c σ) *
              ((N : ℝ≥0∞)⁻¹ * (if σ i = j then edist (u i) (v j) ^ p.toReal else 0))
        · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_eq_single (σ i) (fun j _ hj ↦ by simp [hj.symm])
            (fun h ↦ (h (Finset.mem_univ _)).elim)]
          simp
      rw [hdecomp]
      calc
        ⨅ τ : Equiv.Perm (Fin N),
            (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, edist (u i) (v (τ i)) ^ p.toReal
            = (∑ σ : Equiv.Perm (Fin N), ENNReal.ofReal (c σ)) *
                ⨅ τ : Equiv.Perm (Fin N),
                  (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, edist (u i) (v (τ i)) ^ p.toReal := by
              rw [← ENNReal.ofReal_sum_of_nonneg (fun σ _ ↦ hc_nonneg σ), hc_sum,
                ENNReal.ofReal_one, one_mul]
        _ = ∑ σ : Equiv.Perm (Fin N), ENNReal.ofReal (c σ) *
              ⨅ τ : Equiv.Perm (Fin N),
                (N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, edist (u i) (v (τ i)) ^ p.toReal :=
            Finset.sum_mul _ _ _
        _ ≤ ∑ σ : Equiv.Perm (Fin N),
              ENNReal.ofReal (c σ) *
                ((N : ℝ≥0∞)⁻¹ * ∑ i : Fin N, edist (u i) (v (σ i)) ^ p.toReal) :=
            Finset.sum_le_sum fun σ _ ↦ mul_le_mul_right (iInf_le _ σ) _
  rw [diracSum_eq_nat_smul_finiteProbMeasure hN u, diracSum_eq_nat_smul_finiteProbMeasure hN v,
    TauCeti.wassersteinEDist_smul hN0 hN_top,
    ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le, ← ENNReal.rpow_mul,
    ENNReal.toReal_div, ENNReal.toReal_one, one_div_mul_cancel hr_pos.ne', ENNReal.rpow_one,
    hfinite, ENNReal.mul_iInf_of_ne hN0 hN_top]
  refine iInf_congr fun σ ↦ ?_
  rw [← mul_assoc, ENNReal.mul_inv_cancel hN0 hN_top, one_mul]

private noncomputable def permCoupling {N : ℕ} {Y : Type*} [MeasurableSpace Y]
    (u v : Fin N → Y) (σ : Equiv.Perm (Fin N)) : Measure (Y × Y) :=
  ∑ i : Fin N, Measure.dirac (u i, v (σ i))

private lemma isCoupling_permCoupling {N : ℕ} {Y : Type*} [MeasurableSpace Y]
    (u v : Fin N → Y) (σ : Equiv.Perm (Fin N)) :
    TauCeti.IsCoupling (permCoupling u v σ) (diracSum u) (diracSum v) := by
  have hfst : ∀ s : Finset (Fin N),
      (∑ i ∈ s, Measure.dirac (u i, v (σ i))).fst = ∑ i ∈ s, Measure.dirac (u i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, Measure.fst_add, ih, Measure.fst,
        Measure.map_dirac' measurable_fst]
  have hsnd : ∀ s : Finset (Fin N),
      (∑ i ∈ s, Measure.dirac (u i, v (σ i))).snd = ∑ i ∈ s, Measure.dirac (v (σ i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, Measure.snd_add, ih, Measure.snd,
        Measure.map_dirac' measurable_snd]
  refine ⟨?_, ?_⟩
  · simpa [permCoupling, diracSum_def] using hfst Finset.univ
  · simpa [permCoupling, diracSum_def, Function.comp_def] using
      (hsnd Finset.univ).trans (diracSum_comp_perm σ v)

private lemma lintegral_permCoupling {N : ℕ} {Y : Type*} [MeasurableSpace Y]
    (u v : Fin N → Y) (σ : Equiv.Perm (Fin N)) {f : Y × Y → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂permCoupling u v σ = ∑ i : Fin N, f (u i, v (σ i)) := by
  have hsum : ∀ s : Finset (Fin N),
      ∫⁻ z, f z ∂(∑ i ∈ s, Measure.dirac (u i, v (σ i))) = ∑ i ∈ s, f (u i, v (σ i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, lintegral_add_measure, ih,
        lintegral_dirac' _ hf]
  exact hsum Finset.univ

private lemma wassersteinEDist_diracSum_mono_le {N : ℕ} {Y : Type*}
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [PseudoEMetricSpace Y]
    (hd : Measurable fun z : Y × Y ↦ edist z.1 z.2)
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q) (u v : Fin N → Y) :
    TauCeti.wassersteinEDist q (diracSum u) (diracSum v) ≤
        TauCeti.wassersteinEDist p (diracSum u) (diracSum v) ∧
      TauCeti.wassersteinEDist p (diracSum u) (diracSum v) ≤
        (N : ℝ≥0∞) ^ (1 / p.toReal - 1 / q.toReal) *
          TauCeti.wassersteinEDist q (diracSum u) (diracSum v) := by
  classical
  by_cases hN : N = 0
  · subst hN
    simp [TauCeti.wassersteinEDist_self_of_measurable_edist hd]
  · have hN0 : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hN
    have hN_top : (N : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top N
    have hupper :
        TauCeti.wassersteinEDist p (diracSum u) (diracSum v) ≤
          (N : ℝ≥0∞) ^ (1 / p.toReal - 1 / q.toReal) *
            TauCeti.wassersteinEDist q (diracSum u) (diracSum v) := by
      have hexp_nn : 0 ≤ 1 / p.toReal - 1 / q.toReal := by
        by_cases hq_top : q = ∞
        · subst hq_top; simp
        · have hp_top : p ≠ ∞ := (hpq.trans_lt (lt_top_iff_ne_top.mpr hq_top)).ne
          have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp_top
          have hle : p.toReal ≤ q.toReal := ENNReal.toReal_mono hq_top hpq
          exact sub_nonneg.mpr (one_div_le_one_div_of_le hp_pos hle)
      let C : ℝ≥0∞ := (N : ℝ≥0∞) ^ (1 / p.toReal - 1 / q.toReal)
      have hC0 : C ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hN0) hN_top).ne'
      have hC_top : C ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hexp_nn hN_top
      have hinv : C⁻¹ * TauCeti.wassersteinEDist p (diracSum u) (diracSum v) ≤
          TauCeti.wassersteinEDist q (diracSum u) (diracSum v) := by
        refine TauCeti.le_wassersteinEDist fun π hπ ↦ ?_
        have hπ_univ : π Set.univ = (N : ℝ≥0∞) := by
          simpa [Measure.fst_apply MeasurableSet.univ, diracSum_univ] using
            congrArg (fun ν : Measure Y ↦ ν Set.univ) hπ.fst_eq
        have hhol :
            eLpNorm (fun z : Y × Y ↦ edist z.1 z.2) p π ≤
              eLpNorm (fun z : Y × Y ↦ edist z.1 z.2) q π * C := by
          simpa [C, hπ_univ] using
            eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos hpq (zero_lt_one.trans_le hp)
              (f := fun z : Y × Y ↦ edist z.1 z.2) (μ := π)
        have h1 : TauCeti.wassersteinEDist p (diracSum u) (diracSum v) ≤
            C * eLpNorm (fun z : Y × Y ↦ edist z.1 z.2) q π :=
          (TauCeti.wassersteinEDist_le hπ p).trans (hhol.trans_eq (mul_comm _ _))
        calc
          C⁻¹ * TauCeti.wassersteinEDist p (diracSum u) (diracSum v)
              ≤ C⁻¹ * (C * eLpNorm (fun z : Y × Y ↦ edist z.1 z.2) q π) :=
                mul_le_mul_right h1 _
          _ = eLpNorm (fun z : Y × Y ↦ edist z.1 z.2) q π := by
                rw [← mul_assoc, ENNReal.inv_mul_cancel hC0 hC_top, one_mul]
      calc
        TauCeti.wassersteinEDist p (diracSum u) (diracSum v)
            = C * (C⁻¹ * TauCeti.wassersteinEDist p (diracSum u) (diracSum v)) := by
              rw [← mul_assoc, ENNReal.mul_inv_cancel hC0 hC_top, one_mul]
        _ ≤ C * TauCeti.wassersteinEDist q (diracSum u) (diracSum v) :=
              mul_le_mul_right hinv _
    refine ⟨?_, hupper⟩
    by_cases hp_top : p = ∞
    · subst hp_top
      have hq : q = ∞ := le_antisymm le_top hpq
      subst hq
      exact le_rfl
    · have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
      have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
      obtain ⟨σ, -, hσ_eq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        fun σ : Equiv.Perm (Fin N) ↦ ∑ i : Fin N, edist (u i) (v (σ i)) ^ p.toReal
      have hinf_eq :
          Finset.univ.inf' Finset.univ_nonempty
              (fun σ : Equiv.Perm (Fin N) ↦ ∑ i : Fin N, edist (u i) (v (σ i)) ^ p.toReal) =
            ⨅ σ : Equiv.Perm (Fin N), ∑ i : Fin N, edist (u i) (v (σ i)) ^ p.toReal :=
        le_antisymm (le_iInf fun τ ↦ Finset.inf'_le _ (Finset.mem_univ τ))
          (Finset.le_inf' _ _ fun τ _ ↦ iInf_le _ τ)
      have hW_pow :
          TauCeti.wassersteinEDist p (diracSum u) (diracSum v) ^ p.toReal =
            ∑ i : Fin N, edist (u i) (v (σ i)) ^ p.toReal := by
        rw [wassersteinEDist_diracSum_rpow hN hp0 hp_top u v, ← hinf_eq, hσ_eq]
      have hW_eq :
          TauCeti.wassersteinEDist p (diracSum u) (diracSum v) =
            (∑ i : Fin N, edist (u i) (v (σ i)) ^ p.toReal) ^ (1 / p.toReal) := by
        rw [← hW_pow, ← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]
      have hπσ := isCoupling_permCoupling u v σ
      refine (TauCeti.wassersteinEDist_le hπσ q).trans ?_
      by_cases hq_top : q = ∞
      · subst hq_top
        rw [eLpNorm_exponent_top hd.aestronglyMeasurable]
        refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
        have hpt : ∀ i : Fin N,
            edist (u i) (v (σ i)) ≤ TauCeti.wassersteinEDist p (diracSum u) (diracSum v) := by
          intro i
          have hterm : edist (u i) (v (σ i)) ^ p.toReal ≤
              ∑ j : Fin N, edist (u j) (v (σ j)) ^ p.toReal :=
            Finset.single_le_sum
              (f := fun j : Fin N ↦ edist (u j) (v (σ j)) ^ p.toReal)
              (fun _ _ ↦ by positivity) (Finset.mem_univ i)
          have hpow := ENNReal.rpow_le_rpow hterm (one_div_nonneg.mpr hp_pos.le)
          rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one, ← hW_eq] at hpow
        let B : Set (Y × Y) := {z : Y × Y |
          TauCeti.wassersteinEDist p (diracSum u) (diracSum v) < edist z.1 z.2}
        have hB : MeasurableSet B := measurableSet_lt measurable_const hd
        have hnull : permCoupling u v σ B = 0 := by
          have hsum_apply : ∀ s : Finset (Fin N),
              (∑ i ∈ s, Measure.dirac (u i, v (σ i))) B =
                ∑ i ∈ s, (Measure.dirac (u i, v (σ i))) B := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp
            | @insert i t hi ih =>
              rw [Finset.sum_insert hi, Finset.sum_insert hi, add_apply, ih]
          rw [permCoupling, hsum_apply]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          rw [Measure.dirac_apply' _ hB, Set.indicator_of_notMem (not_lt.mpr (hpt i))]
        rw [ae_iff]
        refine measure_mono_null (fun z hz ↦ ?_) hnull
        simpa [B] using hz
      · have hq0 : q ≠ 0 := (zero_lt_one.trans_le (hp.trans hpq)).ne'
        have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
        have hqp : 1 ≤ q.toReal / p.toReal :=
          (one_le_div hp_pos).mpr (ENNReal.toReal_mono hq_top hpq)
        have heLp :
            eLpNorm (fun z : Y × Y ↦ edist z.1 z.2) q (permCoupling u v σ) =
              (∑ i : Fin N, edist (u i) (v (σ i)) ^ q.toReal) ^ (1 / q.toReal) := by
          have h1 :
              eLpNorm (fun z : Y × Y ↦ edist z.1 z.2) q (permCoupling u v σ) ^ q.toReal =
                ∑ i : Fin N, edist (u i) (v (σ i)) ^ q.toReal := by
            rw [TauCeti.eLpNorm_rpow_eq_lintegral hq0 hq_top hd.aemeasurable,
              lintegral_permCoupling u v σ (hd.pow_const q.toReal)]
          rw [← h1, ← ENNReal.rpow_mul, mul_one_div_cancel hq_pos.ne', ENNReal.rpow_one]
        rw [heLp, hW_eq]
        have hsum_le :
            ∑ i : Fin N, edist (u i) (v (σ i)) ^ q.toReal ≤
              (∑ i : Fin N, edist (u i) (v (σ i)) ^ p.toReal) ^ (q.toReal / p.toReal) := by
          calc
            ∑ i : Fin N, edist (u i) (v (σ i)) ^ q.toReal
                = ∑ i : Fin N, (edist (u i) (v (σ i)) ^ p.toReal) ^ (q.toReal / p.toReal) := by
                  refine Finset.sum_congr rfl fun i _ ↦ ?_
                  rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hp_pos.ne']
            _ ≤ (∑ i : Fin N, edist (u i) (v (σ i)) ^ p.toReal) ^ (q.toReal / p.toReal) :=
                  ennreal_sum_rpow_le_rpow_sum Finset.univ hqp _
        calc
          (∑ i : Fin N, edist (u i) (v (σ i)) ^ q.toReal) ^ (1 / q.toReal)
              ≤ ((∑ i : Fin N, edist (u i) (v (σ i)) ^ p.toReal) ^ (q.toReal / p.toReal)) ^
                  (1 / q.toReal) := ENNReal.rpow_le_rpow hsum_le (one_div_nonneg.mpr hq_pos.le)
          _ = (∑ i : Fin N, edist (u i) (v (σ i)) ^ p.toReal) ^ (1 / p.toReal) := by
                rw [← ENNReal.rpow_mul, show q.toReal / p.toReal * (1 / q.toReal) = 1 / p.toReal by
                  field_simp [hp_pos.ne', hq_pos.ne']]

/-- **Finiteness of `wbEDist` on `AtMostTuple m Ω` for every `1 ≤ p ≤ ∞`**. -/
theorem wbEDist_atMostTuple_ne_top {m : ℕ} {X : Type*} [MetricSpace X]
    [TopologicalSpace.SeparableSpace X] [MeasurableSpace X] [BorelSpace X] {Ω : Set X}
    (hΩ : IsOpen Ω) (hΩc : Ωᶜ.Nonempty) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (a b : AtMostTuple m Ω) :
    wbEDist Ω p a.toMeasure b.toMeasure ≠ ∞ := by
  have : Fact (IsOpen Ω) := ⟨hΩ⟩
  have : Fact Ωᶜ.Nonempty := ⟨hΩc⟩
  have hd_scut : Measurable fun z : Metric.ShortcutSpace Ω × Metric.ShortcutSpace Ω ↦
      edist z.1 z.2 := by
    have : SecondCountableTopology (Metric.ShortcutSpace Ω) :=
      UniformSpace.secondCountable_of_separable _
    exact measurable_edist
  rw [wbEDist_eq_wassersteinEDist_atMostTupleToShortcut hΩ hΩc hp]
  obtain ⟨u, hu⟩ := (atMostTupleToShortcut m a).exists_ofTuple_eq
  obtain ⟨v, hv⟩ := (atMostTupleToShortcut m b).exists_ofTuple_eq
  have h1 := (wassersteinEDist_diracSum_mono_le hd_scut (p := 1) (q := p) le_rfl hp u v).1
  have h2 :=
    (wassersteinEDist_diracSum_mono_le hd_scut (p := 1) (q := 2) le_rfl (by norm_num) u v).2
  have hfin2 : TauCeti.wassersteinEDist 2 (diracSum u) (diracSum v) ≠ ∞ := by
    rw [← UnorderedTuple.toMeasure_ofTuple u, ← UnorderedTuple.toMeasure_ofTuple v, hu, hv,
      ← UnorderedTuple.edist_eq_wassersteinEDist]
    exact _root_.edist_ne_top _ _
  have hc_top : ((2 * m : ℕ) : ℝ≥0∞) ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.natCast_ne_top (2 * m))
  rw [← hu, ← hv, UnorderedTuple.toMeasure_ofTuple, UnorderedTuple.toMeasure_ofTuple]
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hc_top hfin2) (h1.trans h2)

/-- **Monotonicity and `ℓ^p`/`ℓ^q` comparison of `wbEDist` on `AtMostTuple m Ω`** for
`1 ≤ p ≤ q ≤ ∞`. -/
theorem wbEDist_atMostTuple_mono_le {m : ℕ} {X : Type*} [MetricSpace X]
    [TopologicalSpace.SeparableSpace X] [MeasurableSpace X] [BorelSpace X] {Ω : Set X}
    (hΩ : IsOpen Ω) (hΩc : Ωᶜ.Nonempty) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q)
    (a b : AtMostTuple m Ω) :
    wbEDist Ω q a.toMeasure b.toMeasure ≤ wbEDist Ω p a.toMeasure b.toMeasure ∧
      wbEDist Ω p a.toMeasure b.toMeasure ≤
        ((2 * m : ℕ) : ℝ≥0∞) ^ (1 / p.toReal - 1 / q.toReal) *
          wbEDist Ω q a.toMeasure b.toMeasure := by
  have : Fact (IsOpen Ω) := ⟨hΩ⟩
  have : Fact Ωᶜ.Nonempty := ⟨hΩc⟩
  have hd_scut : Measurable fun z : Metric.ShortcutSpace Ω × Metric.ShortcutSpace Ω ↦
      edist z.1 z.2 := by
    have : SecondCountableTopology (Metric.ShortcutSpace Ω) :=
      UniformSpace.secondCountable_of_separable _
    exact measurable_edist
  rw [wbEDist_eq_wassersteinEDist_atMostTupleToShortcut hΩ hΩc (hp.trans hpq),
    wbEDist_eq_wassersteinEDist_atMostTupleToShortcut hΩ hΩc hp]
  obtain ⟨u, hu⟩ := (atMostTupleToShortcut m a).exists_ofTuple_eq
  obtain ⟨v, hv⟩ := (atMostTupleToShortcut m b).exists_ofTuple_eq
  rw [← hu, ← hv, UnorderedTuple.toMeasure_ofTuple, UnorderedTuple.toMeasure_ofTuple]
  exact wassersteinEDist_diracSum_mono_le hd_scut hp hpq u v

/-- **Bi-Lipschitz equivalence of all `Wb_p` metrics (`1 ≤ p, q ≤ ∞`) on `AtMostTuple m Ω`**,
with uniform distortion factor `Real.sqrt (2 * m)` (and exact exponent `1/2` when comparing with
`Wb_2`). -/
theorem wbEDist_toReal_equiv_of_one_le {m : ℕ} {X : Type*} [MetricSpace X]
    [TopologicalSpace.SeparableSpace X] [MeasurableSpace X] [BorelSpace X] {Ω : Set X}
    (hΩ : IsOpen Ω) (hΩc : Ωᶜ.Nonempty)
    {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (a b : AtMostTuple m Ω) :
    (wbEDist Ω p a.toMeasure b.toMeasure).toReal ≤
        Real.sqrt (2 * (m : ℝ)) * (wbEDist Ω 2 a.toMeasure b.toMeasure).toReal ∧
      (wbEDist Ω 2 a.toMeasure b.toMeasure).toReal ≤
        Real.sqrt (2 * (m : ℝ)) * (wbEDist Ω p a.toMeasure b.toMeasure).toReal ∧
      (wbEDist Ω p a.toMeasure b.toMeasure).toReal ≤
        (2 * (m : ℝ)) * (wbEDist Ω q a.toMeasure b.toMeasure).toReal := by
  by_cases hm0 : m = 0
  · subst hm0
    have ha0 : a.toMeasure = 0 := Measure.measure_univ_eq_zero.mp
      (nonpos_iff_eq_zero.mp (by simpa using a.toMeasure_univ_le))
    have hb0 : b.toMeasure = 0 := Measure.measure_univ_eq_zero.mp
      (nonpos_iff_eq_zero.mp (by simpa using b.toMeasure_univ_le))
    have hab : a = b := AtMostTuple.ext (ha0.trans hb0.symm)
    subst hab
    simp
  · have hm_ge : (1 : ℝ) ≤ (2 * m : ℝ) := by
      have : (1 : ℕ) ≤ 2 * m := by omega
      exact_mod_cast this
    have h2_equiv : ∀ {r : ℝ≥0∞} (hr : 1 ≤ r),
        (wbEDist Ω r a.toMeasure b.toMeasure).toReal ≤
            Real.sqrt (2 * (m : ℝ)) * (wbEDist Ω 2 a.toMeasure b.toMeasure).toReal ∧
          (wbEDist Ω 2 a.toMeasure b.toMeasure).toReal ≤
            Real.sqrt (2 * (m : ℝ)) * (wbEDist Ω r a.toMeasure b.toMeasure).toReal := by
      intro r hr
      have hfin_r : wbEDist Ω r a.toMeasure b.toMeasure ≠ ∞ :=
        wbEDist_atMostTuple_ne_top hΩ hΩc hr a b
      have hfin_2 : wbEDist Ω 2 a.toMeasure b.toMeasure ≠ ∞ :=
        wbEDist_atMostTuple_ne_top hΩ hΩc (by norm_num) a b
      rcases le_total r 2 with hr2 | h2r
      · obtain ⟨hle_r2, hle_2r⟩ := wbEDist_atMostTuple_mono_le hΩ hΩc hr hr2 a b
        have hto_2r : (wbEDist Ω 2 a.toMeasure b.toMeasure).toReal ≤
            (wbEDist Ω r a.toMeasure b.toMeasure).toReal :=
          ENNReal.toReal_mono hfin_r hle_r2
        have hlo : (wbEDist Ω 2 a.toMeasure b.toMeasure).toReal ≤
            Real.sqrt (2 * (m : ℝ)) * (wbEDist Ω r a.toMeasure b.toMeasure).toReal :=
          hto_2r.trans (le_mul_of_one_le_left ENNReal.toReal_nonneg
            (Real.sqrt_one ▸ Real.sqrt_le_sqrt hm_ge))
        have hr_top : r ≠ ∞ := (hr2.trans_lt (by norm_num : (2 : ℝ≥0∞) < ∞)).ne
        have hr_ge_one : (1 : ℝ) ≤ r.toReal := by simpa using ENNReal.toReal_mono hr_top hr
        have hr_le_two : r.toReal ≤ 2 := by simpa using ENNReal.toReal_mono ENNReal.ofNat_ne_top hr2
        have hexp_le : 1 / r.toReal - 1 / (2 : ℝ≥0∞).toReal ≤ 1 / 2 := by
          have : 1 / r.toReal ≤ 1 := div_le_one_of_le₀ hr_ge_one (by linarith)
          simp only [ENNReal.toReal_ofNat]
          linarith
        have hpow_le : ((2 * m : ℕ) : ℝ) ^ (1 / r.toReal - 1 / (2 : ℝ≥0∞).toReal) ≤
            Real.sqrt (2 * (m : ℝ)) := by
          rw [Real.sqrt_eq_rpow]
          push_cast
          exact Real.rpow_le_rpow_of_exponent_le hm_ge hexp_le
        have hto_r2 := ENNReal.toReal_mono
          (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by
            simp only [ENNReal.toReal_ofNat]
            have hinv : 1 / (2 : ℝ) ≤ 1 / r.toReal :=
              one_div_le_one_div_of_le (by linarith) hr_le_two
            linarith) (ENNReal.natCast_ne_top (2 * m))) hfin_2) hle_2r
        rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_natCast] at hto_r2
        exact ⟨hto_r2.trans (mul_le_mul_of_nonneg_right hpow_le ENNReal.toReal_nonneg), hlo⟩
      · obtain ⟨hle_2r, hle_r2⟩ := wbEDist_atMostTuple_mono_le hΩ hΩc (by norm_num) h2r a b
        have hto_r2 : (wbEDist Ω r a.toMeasure b.toMeasure).toReal ≤
            (wbEDist Ω 2 a.toMeasure b.toMeasure).toReal :=
          ENNReal.toReal_mono hfin_2 hle_2r
        have hhi : (wbEDist Ω r a.toMeasure b.toMeasure).toReal ≤
            Real.sqrt (2 * (m : ℝ)) * (wbEDist Ω 2 a.toMeasure b.toMeasure).toReal :=
          hto_r2.trans (le_mul_of_one_le_left ENNReal.toReal_nonneg
            (Real.sqrt_one ▸ Real.sqrt_le_sqrt hm_ge))
        have hexp_nn : 0 ≤ 1 / (2 : ℝ≥0∞).toReal - 1 / r.toReal := by
          by_cases hr_top : r = ∞
          · subst hr_top; simp
          · have hle : (2 : ℝ) ≤ r.toReal := by simpa using ENNReal.toReal_mono hr_top h2r
            have hinv : 1 / r.toReal ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hle
            simp only [ENNReal.toReal_ofNat]; linarith
        have hexp_le : 1 / (2 : ℝ≥0∞).toReal - 1 / r.toReal ≤ 1 / 2 := by
          have hnn : 0 ≤ 1 / r.toReal := by positivity
          simp only [ENNReal.toReal_ofNat]; linarith
        have hpow_le : ((2 * m : ℕ) : ℝ) ^ (1 / (2 : ℝ≥0∞).toReal - 1 / r.toReal) ≤
            Real.sqrt (2 * (m : ℝ)) := by
          rw [Real.sqrt_eq_rpow]
          push_cast
          exact Real.rpow_le_rpow_of_exponent_le hm_ge hexp_le
        have hto_2r := ENNReal.toReal_mono
          (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hexp_nn
            (ENNReal.natCast_ne_top (2 * m))) hfin_r) hle_r2
        rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_natCast] at hto_2r
        exact ⟨hhi, hto_2r.trans (mul_le_mul_of_nonneg_right hpow_le ENNReal.toReal_nonneg)⟩
    obtain ⟨hp_le, hp_ge⟩ := h2_equiv hp
    obtain ⟨_, hq_ge⟩ := h2_equiv hq
    refine ⟨hp_le, hp_ge, ?_⟩
    calc
      (wbEDist Ω p a.toMeasure b.toMeasure).toReal
          ≤ Real.sqrt (2 * (m : ℝ)) * (wbEDist Ω 2 a.toMeasure b.toMeasure).toReal := hp_le
      _ ≤ Real.sqrt (2 * (m : ℝ)) *
            (Real.sqrt (2 * (m : ℝ)) * (wbEDist Ω q a.toMeasure b.toMeasure).toReal) :=
            mul_le_mul_of_nonneg_left hq_ge (Real.sqrt_nonneg _)
      _ = (2 * (m : ℝ)) * (wbEDist Ω q a.toMeasure b.toMeasure).toReal := by
            rw [← mul_assoc, Real.mul_self_sqrt (by linarith)]

/-- **Main bi-Lipschitz embedding for all `Wb_p` (`1 ≤ p ≤ ∞`)**: for every dimension `n`,
there exists a constant `c ≥ 1` depending only on `n` such that for every nonempty open proper
`Ω ⊂ ℝ^n`, every `m : ℕ`, and every `1 ≤ p ≤ ∞`, there exists a `1`-Lipschitz embedding
`ζ : (AtMostTuple m Ω, Wb_p) → ℓ₂` into `lp (fun _ : ℕ ↦ ℝ) 2` with distortion at most
`c m ^ (n + 3)`. -/
theorem main_intro_biLipschitz_embedding_ell2_of_one_le (n : ℕ) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))},
      Ω.Nonempty → IsOpen Ω → Ω ≠ Set.univ → ∀ (m : ℕ) {p : ℝ≥0∞}, 1 ≤ p →
      ∃ ζ : AtMostTuple m Ω → lp (fun _ : ℕ ↦ ℝ) 2,
        ∀ a b : AtMostTuple m Ω,
          (wbEDist Ω p a.toMeasure b.toMeasure).toReal / (c * (m : ℝ) ^ ((n : ℝ) + 3)) ≤
              ‖ζ a - ζ b‖ ∧
            ‖ζ a - ζ b‖ ≤ (wbEDist Ω p a.toMeasure b.toMeasure).toReal := by
  obtain ⟨c₀, hc₀_ge, hmain₀⟩ := main_intro_biLipschitz_embedding_ell2 n
  let c : ℝ := Real.sqrt 2 * c₀
  have hsqrt2_ge : (1 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_one ▸ Real.sqrt_le_sqrt (by norm_num)
  have hc_ge : 1 ≤ c := one_le_mul_of_one_le_of_one_le hsqrt2_ge hc₀_ge
  refine ⟨c, hc_ge, fun {Ω} hΩ_ne hΩ_open hΩ_proper m {p} hp ↦ ?_⟩
  have hΩc : Ωᶜ.Nonempty := Set.nonempty_compl.mpr hΩ_proper
  obtain ⟨ζ₀, hbounds₀⟩ := hmain₀ hΩ_ne hΩ_open hΩ_proper m
  let ζ : AtMostTuple m Ω → lp (fun _ : ℕ ↦ ℝ) 2 := fun a ↦
    if m = 0 ∨ p ≤ 2 then ζ₀ a else (Real.sqrt (2 * (m : ℝ)))⁻¹ • ζ₀ a
  refine ⟨ζ, fun a b ↦ ?_⟩
  by_cases hm0 : m = 0
  · subst hm0
    have ha0 : a.toMeasure = 0 := Measure.measure_univ_eq_zero.mp
      (nonpos_iff_eq_zero.mp (by simpa using a.toMeasure_univ_le))
    have hb0 : b.toMeasure = 0 := Measure.measure_univ_eq_zero.mp
      (nonpos_iff_eq_zero.mp (by simpa using b.toMeasure_univ_le))
    have hab : a = b := AtMostTuple.ext (ha0.trans hb0.symm)
    subst hab
    simp
  · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
    have hsqrt_pos : 0 < Real.sqrt (2 * (m : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    obtain ⟨hlo₀, hhi₀⟩ := hbounds₀ a b
    obtain ⟨hp2, h2p, _⟩ :=
      wbEDist_toReal_equiv_of_one_le hΩ_open hΩc hp (by norm_num : (1 : ℝ≥0∞) ≤ 2) a b
    have hpow_eq : (m : ℝ) ^ ((n : ℝ) + 3) =
        (m : ℝ) ^ ((n : ℝ) + 5 / 2) * (m : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hm_pos]
      congr 1; ring
    have hsqrt_mul : Real.sqrt (2 * (m : ℝ)) = Real.sqrt 2 * (m : ℝ) ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_mul (by norm_num)]; simp_rw [Real.sqrt_eq_rpow]
    have hdenom_eq : c * (m : ℝ) ^ ((n : ℝ) + 3) =
        Real.sqrt (2 * (m : ℝ)) * (c₀ * (m : ℝ) ^ ((n : ℝ) + 5 / 2)) := by
      dsimp only [c]; rw [hpow_eq, hsqrt_mul]; ring
    by_cases hp2_case : p ≤ 2
    · have hζ_eq : ∀ x, ζ x = ζ₀ x := fun x ↦ by simp [ζ, hp2_case]
      rw [hζ_eq a, hζ_eq b]
      have h2_le_p : (wbEDist Ω 2 a.toMeasure b.toMeasure).toReal ≤
          (wbEDist Ω p a.toMeasure b.toMeasure).toReal :=
        ENNReal.toReal_mono (wbEDist_atMostTuple_ne_top hΩ_open hΩc hp a b)
          (wbEDist_atMostTuple_mono_le hΩ_open hΩc hp hp2_case a b).1
      refine ⟨?_, hhi₀.trans h2_le_p⟩
      rw [hdenom_eq, ← div_div]
      exact (div_le_div_of_nonneg_right ((div_le_iff₀' hsqrt_pos).mpr hp2)
        (by positivity)).trans hlo₀
    · have hζ_eq : ∀ x, ζ x = (Real.sqrt (2 * (m : ℝ)))⁻¹ • ζ₀ x := fun x ↦ by
        simp [ζ, hm0, hp2_case]
      have hnorm_eq : ‖ζ a - ζ b‖ = (Real.sqrt (2 * (m : ℝ)))⁻¹ * ‖ζ₀ a - ζ₀ b‖ := by
        rw [hζ_eq a, hζ_eq b, ← smul_sub, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr hsqrt_pos.le)]
      have hp_le_2 : (wbEDist Ω p a.toMeasure b.toMeasure).toReal ≤
          (wbEDist Ω 2 a.toMeasure b.toMeasure).toReal :=
        ENNReal.toReal_mono (wbEDist_atMostTuple_ne_top hΩ_open hΩc (by norm_num) a b)
          (wbEDist_atMostTuple_mono_le hΩ_open hΩc (by norm_num) (le_of_not_ge hp2_case) a b).1
      rw [hnorm_eq]
      refine ⟨?_, ?_⟩
      · have hstep1 :
            (wbEDist Ω p a.toMeasure b.toMeasure).toReal / (c * (m : ℝ) ^ ((n : ℝ) + 3)) ≤
              (wbEDist Ω 2 a.toMeasure b.toMeasure).toReal /
                (Real.sqrt (2 * (m : ℝ)) * (c₀ * (m : ℝ) ^ ((n : ℝ) + 5 / 2))) := by
          rw [hdenom_eq]
          exact div_le_div_of_nonneg_right hp_le_2 (by positivity)
        refine hstep1.trans ?_
        rw [div_mul_eq_div_div_swap, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left hlo₀ (inv_nonneg.mpr hsqrt_pos.le)
      · calc
          (Real.sqrt (2 * (m : ℝ)))⁻¹ * ‖ζ₀ a - ζ₀ b‖
              ≤ (Real.sqrt (2 * (m : ℝ)))⁻¹ * (wbEDist Ω 2 a.toMeasure b.toMeasure).toReal :=
                mul_le_mul_of_nonneg_left hhi₀ (inv_nonneg.mpr hsqrt_pos.le)
          _ ≤ (wbEDist Ω p a.toMeasure b.toMeasure).toReal := by
                rw [inv_mul_le_iff₀ hsqrt_pos]
                exact h2p

end GeneralLpEmbedding

end Papers.arxiv_2212_01280
