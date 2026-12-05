module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rachna Aggarwal, Krishnendu Gongopadhyay,
   Mukund Madhav Mishra, "Fixed points and normal automorphisms of the unit ball of bounded
   operators on $\mathbb{C}^n$", arXiv:2210.16759 (v1), https://arxiv.org/abs/2210.16759, DOI:
   https://doi.org/10.1007/s43037-023-00255-4. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_16759.SpectralFormula
public import Papers.arxiv_2210_16759.WeakCompactFixedPoint
import TauCeti.Analysis.InnerProductSpace.NormalOperator

/-!
# Generic Fixed-Point Families and Existence for Non-Unitary Normal Isometries

Defines generic fixed-point families (`\label{d2}`, `main.tex` lines 138–151) and proves the
forward existence theorem (`\label{g}`, `main.tex` lines 791–807) for `arXiv:2210.16759v1`: every
non-unitary normal pseudo-unitary operator on $H \oplus_2 \mathbb{C}^n$ has
$0 < k = \dim(\mathrm{ran}\,C) \le n$ and admits a separated $2^k$-element generic fixed-point
family lying on the boundary sphere `operatorUnitSphere`.

## Main declarations
* `Papers.arxiv_2210_16759.genericFixedPointMap`,
  `Papers.arxiv_2210_16759.IsGenericFixedPointFamily`,
  `Papers.arxiv_2210_16759.HasDistinctGenericEigenvalues`,
  `Papers.arxiv_2210_16759.IsGenericFixedPoint`
* `Papers.arxiv_2210_16759.ncard_range_genericFixedPointMap`,
  `Papers.arxiv_2210_16759.norm_genericFixedPointMap_eq_one_of_orthonormal`
* `Papers.arxiv_2210_16759.IsPseudoUnitary.exists_genericFixedPointFamily_of_isNonUnitaryNormal`

## Source correspondence
* `\label{d2}` (`main.tex` lines 138–151): `genericFixedPointMap`,
  `IsGenericFixedPointFamily`, `IsGenericFixedPoint`, `genericFixedPointMap_injective`,
  `ncard_range_genericFixedPointMap`.
* `\label{g}` (`main.tex` lines 791–807):
  `IsPseudoUnitary.exists_genericFixedPointFamily_of_isNonUnitaryNormal`,
  `norm_genericFixedPointMap_eq_one_of_orthonormal`.

## Formalization notes
The separated-eigenvalue assumption `HasDistinctGenericEigenvalues` and the global non-uniqueness
across eigenbases are examined in `FixedPoints.lean` and `FixedPointsErrata.lean`.
-/

public section

open ContinuousLinearMap Filter Function Metric Set Submodule
open scoped InnerProductSpace InnerProduct

namespace Papers.arxiv_2210_16759

noncomputable section

local notation "L[" X ", " Y "]" => X →L[ℂ] Y
local notation "Lp₂[" H ", " K "]" => WithLp 2 (H × K)
local notation "End₂[" H ", " K "]" => WithLp 2 (H × K) →L[ℂ] WithLp 2 (H × K)

/-! ### 1. Generic fixed-point families (`\label{d2}`) -/

section GenericDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Linear operator $F_\theta \in B(\mathbb{C}^n, H)$ associated to an orthonormal basis `z`,
vectors `y : Fin q → H`, and a sign tuple `θ : Fin q → Bool` (`\label{d2}`). -/
def genericFixedPointMap {n q : ℕ}
    (z : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n))) (y : Fin q → H)
    (θ : Fin q → Bool) : L[EuclideanSpace ℂ (Fin n), H] :=
  (z.toBasis.constr ℂ fun r : Fin n ↦
    if h : r.1 < q then
      (if θ ⟨r.1, h⟩ then (1 : ℂ) else -1) • y ⟨r.1, h⟩
    else 0).toContinuousLinearMap

lemma genericFixedPointMap_def {n q : ℕ}
    (z : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n))) (y : Fin q → H)
    (θ : Fin q → Bool) :
    genericFixedPointMap z y θ =
      (z.toBasis.constr ℂ fun r : Fin n ↦
        if h : r.1 < q then
          (if θ ⟨r.1, h⟩ then (1 : ℂ) else -1) • y ⟨r.1, h⟩
        else 0).toContinuousLinearMap := by rfl

@[simp, grind =]
theorem genericFixedPointMap_apply_castLE {n q : ℕ} (hq : q ≤ n)
    (z : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n))) (y : Fin q → H)
    (θ : Fin q → Bool) (m : Fin q) :
    genericFixedPointMap z y θ (z (Fin.castLE hq m)) =
      (if θ m then (1 : ℂ) else -1) • y m := by
  classical
  rw [genericFixedPointMap_def]
  change (z.toBasis.constr ℂ _) (z.toBasis (Fin.castLE hq m)) = _
  rw [z.toBasis.constr_basis ℂ _ (Fin.castLE hq m)]
  simp only [Fin.val_castLE, m.isLt, ↓reduceDIte, Fin.eta]

@[simp, grind =]
theorem genericFixedPointMap_apply_ge {n q : ℕ}
    (z : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n))) (y : Fin q → H)
    (θ : Fin q → Bool) {s : Fin n} (hs : q ≤ s.1) :
    genericFixedPointMap z y θ (z s) = 0 := by
  classical
  rw [genericFixedPointMap_def]
  change (z.toBasis.constr ℂ _) (z.toBasis s) = _
  rw [z.toBasis.constr_basis ℂ _ s]
  simp [not_lt.mpr hs]

private lemma signVal_injective : Function.Injective fun b : Bool ↦ if b then (1 : ℂ) else -1 := by
  intro a b h
  cases a <;> cases b <;> simp only at h ⊢
  · norm_num at h
  · norm_num at h

/-- Injectivity of `θ ↦ genericFixedPointMap z y θ` when `q ≤ n` and all `y m` are nonzero. -/
theorem genericFixedPointMap_injective {n q : ℕ} (hq : q ≤ n)
    (z : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n))) {y : Fin q → H}
    (hy : ∀ m : Fin q, y m ≠ 0) :
    Function.Injective (genericFixedPointMap z y) := by
  intro θ₁ θ₂ heq
  ext m
  have hval := congrArg (fun F : L[EuclideanSpace ℂ (Fin n), H] ↦ F (z (Fin.castLE hq m))) heq
  rw [genericFixedPointMap_apply_castLE hq, genericFixedPointMap_apply_castLE hq] at hval
  have h2 : ((if θ₁ m then (1 : ℂ) else -1) - (if θ₂ m then (1 : ℂ) else -1)) • y m = 0 := by
    rw [sub_smul, hval, sub_self]
  exact signVal_injective (sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right (hy m)))

/-- Cardinality of a generic fixed-point family is $2^q$ (`\label{d2}`, `main.tex` line 151). -/
theorem ncard_range_genericFixedPointMap {n q : ℕ} (hq : q ≤ n)
    (z : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n))) {y : Fin q → H}
    (hy : ∀ m : Fin q, y m ≠ 0) :
    (Set.range (genericFixedPointMap z y)).ncard = 2 ^ q := by
  rw [Set.ncard_range_of_injective (genericFixedPointMap_injective hq z hy),
    Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- Predicate expressing that `{genericFixedPointMap z y θ | θ : Fin q → Bool}` forms a
family of **fixed points of generic type** of $T$ (`\label{d2}`, `main.tex` lines 138–151). -/
def IsGenericFixedPointFamily {n q : ℕ}
    (T : End₂[H, EuclideanSpace ℂ (Fin n)])
    (z : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n))) (y : Fin q → H) : Prop :=
  q ≤ n ∧ (∀ m : Fin q, y m ≠ 0) ∧
  ∀ (θ : Fin q → Bool) (r : Fin n), ∃ μ : ℂ,
    T (WithLp.toLp 2 (genericFixedPointMap z y θ (z r), z r)) =
      μ • WithLp.toLp 2 (genericFixedPointMap z y θ (z r), z r)

lemma isGenericFixedPointFamily_def {n q : ℕ}
    (T : End₂[H, EuclideanSpace ℂ (Fin n)])
    (z : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n))) (y : Fin q → H) :
    IsGenericFixedPointFamily T z y =
      (q ≤ n ∧ (∀ m : Fin q, y m ≠ 0) ∧
      ∀ (θ : Fin q → Bool) (r : Fin n), ∃ μ : ℂ,
        T (WithLp.toLp 2 (genericFixedPointMap z y θ (z r), z r)) =
          μ • WithLp.toLp 2 (genericFixedPointMap z y θ (z r), z r)) := by rfl

@[simp, grind =]
lemma isGenericFixedPointFamily_iff {n q : ℕ}
    {T : End₂[H, EuclideanSpace ℂ (Fin n)]}
    {z : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n))} {y : Fin q → H} :
    IsGenericFixedPointFamily T z y ↔
      q ≤ n ∧ (∀ m : Fin q, y m ≠ 0) ∧
      ∀ (θ : Fin q → Bool) (r : Fin n), ∃ μ : ℂ,
        T (WithLp.toLp 2 (genericFixedPointMap z y θ (z r), z r)) =
          μ • WithLp.toLp 2 (genericFixedPointMap z y θ (z r), z r) := by rfl

/-- Eigenvalue separation predicate for a generic fixed-point family: for each active coordinate
`m`, `(y m, z_m)` and `(-y m, z_m)` have distinct eigenvalues (`main.tex` lines 834, 863). -/
def HasDistinctGenericEigenvalues {n q : ℕ} (hq : q ≤ n)
    (T : End₂[H, EuclideanSpace ℂ (Fin n)])
    (z : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n))) (y : Fin q → H) : Prop :=
  ∀ m : Fin q, ∀ lam1 lam2 : ℂ,
    T (WithLp.toLp 2 (y m, z (Fin.castLE hq m))) =
      lam1 • WithLp.toLp 2 (y m, z (Fin.castLE hq m)) →
    T (WithLp.toLp 2 (-y m, z (Fin.castLE hq m))) =
      lam2 • WithLp.toLp 2 (-y m, z (Fin.castLE hq m)) →
    lam1 ≠ lam2

lemma hasDistinctGenericEigenvalues_def {n q : ℕ} (hq : q ≤ n)
    (T : End₂[H, EuclideanSpace ℂ (Fin n)])
    (z : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n))) (y : Fin q → H) :
    HasDistinctGenericEigenvalues hq T z y =
      (∀ m : Fin q, ∀ lam1 lam2 : ℂ,
        T (WithLp.toLp 2 (y m, z (Fin.castLE hq m))) =
          lam1 • WithLp.toLp 2 (y m, z (Fin.castLE hq m)) →
        T (WithLp.toLp 2 (-y m, z (Fin.castLE hq m))) =
          lam2 • WithLp.toLp 2 (-y m, z (Fin.castLE hq m)) →
        lam1 ≠ lam2) := by rfl

@[simp, grind =]
lemma hasDistinctGenericEigenvalues_iff {n q : ℕ} (hq : q ≤ n)
    {T : End₂[H, EuclideanSpace ℂ (Fin n)]}
    {z : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n))} {y : Fin q → H} :
    HasDistinctGenericEigenvalues hq T z y ↔
      ∀ m : Fin q, ∀ lam1 lam2 : ℂ,
        T (WithLp.toLp 2 (y m, z (Fin.castLE hq m))) =
          lam1 • WithLp.toLp 2 (y m, z (Fin.castLE hq m)) →
        T (WithLp.toLp 2 (-y m, z (Fin.castLE hq m))) =
          lam2 • WithLp.toLp 2 (-y m, z (Fin.castLE hq m)) →
        lam1 ≠ lam2 := by rfl

/-- An operator $F \in B(\mathbb{C}^n, H)$ is a **fixed point of generic type** of $T$ if it
belongs to some generic fixed-point family of $T$ (`\label{d2}`). -/
def IsGenericFixedPoint {n : ℕ}
    (T : End₂[H, EuclideanSpace ℂ (Fin n)])
    (F : L[EuclideanSpace ℂ (Fin n), H]) : Prop :=
  ∃ (q : ℕ) (z : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)))
    (y : Fin q → H) (θ : Fin q → Bool),
    IsGenericFixedPointFamily T z y ∧ F = genericFixedPointMap z y θ

lemma isGenericFixedPoint_def {n : ℕ}
    (T : End₂[H, EuclideanSpace ℂ (Fin n)])
    (F : L[EuclideanSpace ℂ (Fin n), H]) :
    IsGenericFixedPoint T F =
      (∃ (q : ℕ) (z : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)))
        (y : Fin q → H) (θ : Fin q → Bool),
        IsGenericFixedPointFamily T z y ∧ F = genericFixedPointMap z y θ) := by rfl

@[simp, grind =]
lemma isGenericFixedPoint_iff {n : ℕ}
    {T : End₂[H, EuclideanSpace ℂ (Fin n)]} {F : L[EuclideanSpace ℂ (Fin n), H]} :
    IsGenericFixedPoint T F ↔
      ∃ (q : ℕ) (z : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)))
        (y : Fin q → H) (θ : Fin q → Bool),
        IsGenericFixedPointFamily T z y ∧ F = genericFixedPointMap z y θ := by rfl

/-- Every member of a generic fixed-point family is an eigenvector fixed point (`\label{d1}`). -/
theorem IsGenericFixedPointFamily.isEigenvectorFixedPoint {n q : ℕ}
    {T : End₂[H, EuclideanSpace ℂ (Fin n)]}
    {z : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n))} {y : Fin q → H}
    (hgen : IsGenericFixedPointFamily T z y) (θ : Fin q → Bool) :
    IsEigenvectorFixedPoint T (genericFixedPointMap z y θ) :=
  isEigenvectorFixedPoint_iff.mpr ⟨z.toBasis, fun r ↦ hgen.2.2 θ r⟩

/-- Every member of a generic fixed-point family of $T \in \mathcal{G}$ fixes `moebiusAction T`
(`main.tex` line 685). -/
theorem IsGenericFixedPointFamily.isFixedPt_moebiusAction {n q : ℕ}
    {T : End₂[H, EuclideanSpace ℂ (Fin n)]} (hT : IsPseudoUnitary T)
    {z : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n))} {y : Fin q → H}
    (hgen : IsGenericFixedPointFamily T z y) (θ : Fin q → Bool) :
    Function.IsFixedPt (moebiusAction T) (genericFixedPointMap z y θ) :=
  (hgen.isEigenvectorFixedPoint θ).isFixedPt_moebiusAction hT

/-- Any member of a generic family built from orthonormal vectors `y : Fin q → H` with `0 < q`
has operator norm `1`, i.e., belongs to `operatorUnitSphere` (`\label{g}`). -/
theorem norm_genericFixedPointMap_eq_one_of_orthonormal {n q : ℕ} (hq : q ≤ n)
    (hq_pos : 0 < q) (z : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)))
    {y : Fin q → H} (hy : Orthonormal ℂ y) (θ : Fin q → Bool) :
    ‖genericFixedPointMap z y θ‖ = 1 := by
  classical
  have hle : ‖genericFixedPointMap z y θ‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul]
    have hFx : genericFixedPointMap z y θ x =
        ∑ m : Fin q, (z.repr x (Fin.castLE hq m) *
          (if θ m then (1 : ℂ) else -1)) • y m := by
      conv_lhs => rw [← z.sum_repr x]
      rw [map_sum]
      have hterm : ∀ r : Fin n, genericFixedPointMap z y θ (z.repr x r • z r) =
          ∑ m : Fin q, if r = Fin.castLE hq m then
            (z.repr x (Fin.castLE hq m) * (if θ m then (1 : ℂ) else -1)) • y m else 0 := by
        intro r
        rw [map_smul]
        by_cases hr : r.1 < q
        · let m₀ : Fin q := ⟨r.1, hr⟩
          have hm₀ : r = Fin.castLE hq m₀ := Fin.ext rfl
          rw [Finset.sum_eq_single m₀]
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hm₀ h), hm₀,
              genericFixedPointMap_apply_castLE hq, smul_smul]
          · intro m _ hm
            exact ite_eq_right_iff.mpr fun h ↦
              absurd (Fin.castLE_injective hq (h.symm.trans hm₀)) hm
          · intro hm; exact absurd (Finset.mem_univ m₀) hm
        · have hqr : q ≤ r.1 := not_lt.mp hr
          rw [genericFixedPointMap_apply_ge z y θ hqr, smul_zero]
          refine (Finset.sum_eq_zero fun m _ ↦ ite_eq_right_iff.mpr fun h ↦ ?_).symm
          have hlt := m.isLt
          have hval := congrArg Fin.val h
          simp only [Fin.val_castLE] at hval
          omega
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.sum_ite_eq' Finset.univ (Fin.castLE hq m)]
      simp only [Finset.mem_univ, ↓reduceIte]
    have hnorm_sum : ∀ c : Fin q → ℂ, ‖∑ m : Fin q, c m • y m‖ ^ 2 = ∑ m : Fin q, ‖c m‖ ^ 2 :=
      fun c ↦ by
        have hre : ⟪∑ m : Fin q, c m • y m, ∑ m : Fin q, c m • y m⟫_ℂ =
            ((∑ m : Fin q, ‖c m‖ ^ 2 : ℝ) : ℂ) := by
          rw [sum_inner]
          push_cast
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [inner_sum, Finset.sum_eq_single m]
          · have hy1 : ⟪y m, y m⟫_ℂ = 1 := by
              rw [inner_self_eq_norm_sq_to_K, hy.norm_eq_one m]; simp
            rw [inner_smul_left, inner_smul_right, hy1, mul_one, RCLike.conj_mul]
            rfl
          · intro p _ hpm
            rw [inner_smul_left, inner_smul_right, hy.2 hpm.symm, mul_zero, mul_zero]
          · intro hm
            exact absurd (Finset.mem_univ m) hm
        have h1 := congrArg Complex.re hre
        rw [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq, RCLike.re_eq_complex_re,
          Complex.ofReal_re] at h1
        exact h1
    have hsq_le : ‖genericFixedPointMap z y θ x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [hFx, hnorm_sum]
      have hterm_le : ∀ m : Fin q,
          ‖z.repr x (Fin.castLE hq m) * (if θ m then (1 : ℂ) else -1)‖ ^ 2 =
            ‖z.repr x (Fin.castLE hq m)‖ ^ 2 := fun m ↦ by
        have hs : ‖if θ m then (1 : ℂ) else -1‖ = 1 := by cases θ m <;> simp
        rw [norm_mul, hs, mul_one]
      simp_rw [hterm_le]
      calc ∑ m : Fin q, ‖z.repr x (Fin.castLE hq m)‖ ^ 2
          = ∑ r ∈ Finset.univ.image (Fin.castLE hq), ‖z.repr x r‖ ^ 2 := by
              rw [Finset.sum_image (fun _ _ _ _ h ↦ Fin.castLE_injective hq h)]
        _ ≤ ∑ r : Fin n, ‖z.repr x r‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ sq_nonneg _)
        _ = ‖x‖ ^ 2 := by
            simp_rw [z.repr_apply_apply]
            exact z.sum_sq_norm_inner_right x
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq_le
  have hge : 1 ≤ ‖genericFixedPointMap z y θ‖ := by
    let m₀ : Fin q := ⟨0, hq_pos⟩
    have hz0 : ‖z (Fin.castLE hq m₀)‖ = 1 := z.norm_eq_one _
    have hF0 : ‖genericFixedPointMap z y θ (z (Fin.castLE hq m₀))‖ = 1 := by
      rw [genericFixedPointMap_apply_castLE hq]
      have hs : ‖if θ m₀ then (1 : ℂ) else -1‖ = 1 := by cases θ m₀ <;> simp
      rw [norm_smul, hs, one_mul, hy.norm_eq_one m₀]
    calc (1 : ℝ) = ‖genericFixedPointMap z y θ (z (Fin.castLE hq m₀))‖ := hF0.symm
      _ ≤ ‖genericFixedPointMap z y θ‖ * ‖z (Fin.castLE hq m₀)‖ :=
          (genericFixedPointMap z y θ).le_opNorm _
      _ = ‖genericFixedPointMap z y θ‖ := by rw [hz0, mul_one]
  exact le_antisymm hle hge

end GenericDefs

/-! ### 2. Existence of $2^k$ generic fixed points on $\partial\mathcal{B}$ (`\label{g}`) -/

section GenericExistence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma isStarNormal_of_unitary {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {U : L[E, E]} (hU : U ∈ unitary L[E, E]) :
    IsStarNormal U := by
  rw [ContinuousLinearMap.isStarNormal_iff_norm_eq_adjoint]
  intro x
  have h1 := congr(RCLike.re $(Unitary.inner_map_map (⟨U, hU⟩ : unitary L[E, E]) x x))
  have h2 := congr(RCLike.re
    $(Unitary.inner_map_map (⟨(U† : L[E, E]), Unitary.star_mem hU⟩ : unitary L[E, E]) x x))
  simp only [inner_self_eq_norm_sq] at h1 h2
  have hn1 : ‖U x‖ = ‖x‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h1
  have hn2 : ‖(U† : L[E, E]) x‖ = ‖x‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h2
  exact hn1.trans hn2.symm

private lemma isStarNormal_toLinearMap_fin {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E] {A : L[E, E]}
    (hA : IsStarNormal A) : IsStarNormal (A : E →ₗ[ℂ] E) := by
  have hcomm : (A† : L[E, E]) ∘L A = A ∘L (A† : L[E, E]) := hA.star_comm_self.eq
  have hstar_eq : (star (A : E →ₗ[ℂ] E)).toContinuousLinearMap = (A† : L[E, E]) :=
    LinearMap.toContinuousLinearMap_star (A : E →ₗ[ℂ] E)
  refine ⟨(Module.End.toContinuousLinearMap (𝕜 := ℂ) E).injective ?_⟩
  ext x
  have hL : ((star (A : E →ₗ[ℂ] E) * (A : E →ₗ[ℂ] E)).toContinuousLinearMap) x =
      ((A† : L[E, E]) ∘L A) x := by
    change (star (A : E →ₗ[ℂ] E)) (A x) = (A† : L[E, E]) (A x); rw [← hstar_eq]; rfl
  have hR : (((A : E →ₗ[ℂ] E) * star (A : E →ₗ[ℂ] E)).toContinuousLinearMap) x =
      (A ∘L (A† : L[E, E])) x := by
    change A ((star (A : E →ₗ[ℂ] E)) x) = A ((A† : L[E, E]) x); rw [← hstar_eq]; rfl
  change ((star (A : E →ₗ[ℂ] E) * (A : E →ₗ[ℂ] E)).toContinuousLinearMap) x =
    (((A : E →ₗ[ℂ] E) * star (A : E →ₗ[ℂ] E)).toContinuousLinearMap) x
  rw [hL, hR, hcomm]

private lemma exists_orthonormalEigenbasis_orthogonal_active {n : ℕ}
    {T : End₂[H, EuclideanSpace ℂ (Fin n)]} (hT : IsPseudoUnitary T) (hN : IsStarNormal T) :
    ∃ (b : OrthonormalBasis (Fin (Module.finrank ℂ (finDimActiveSpaceK T)ᗮ)) ℂ
        (finDimActiveSpaceK T)ᗮ)
      (ν : Fin (Module.finrank ℂ (finDimActiveSpaceK T)ᗮ) → ℂ),
      ∀ s, polarV T (b s : EuclideanSpace ℂ (Fin n)) = ν s • (b s : EuclideanSpace ℂ (Fin n)) := by
  let _ : CompleteSpace (finDimActiveSpaceK T)ᗮ := FiniteDimensional.completeSpace ℂ _
  let V_res : (finDimActiveSpaceK T)ᗮ →L[ℂ] (finDimActiveSpaceK T)ᗮ :=
    (polarV T).restrict (fun _ hx ↦ hT.polarV_mem_orthogonal_finDimActiveSpaceK hN hx)
  let _ : IsStarNormal (V_res : (finDimActiveSpaceK T)ᗮ →ₗ[ℂ] (finDimActiveSpaceK T)ᗮ) :=
    isStarNormal_toLinearMap_fin ((isStarNormal_of_unitary hT.polarV_mem_unitary).restrict
      (fun _ hx ↦ hT.polarV_mem_orthogonal_finDimActiveSpaceK hN hx)
      (fun _ hx ↦ hT.adjoint_polarV_mem_orthogonal_finDimActiveSpaceK hN hx))
  obtain ⟨b, ν, hb⟩ := LinearMap.exists_orthonormalBasis_apply_eq_smul_of_isStarNormal
    (V_res : (finDimActiveSpaceK T)ᗮ →ₗ[ℂ] (finDimActiveSpaceK T)ᗮ)
    (ι := Fin (Module.finrank ℂ (finDimActiveSpaceK T)ᗮ)) (Fintype.card_fin _)
  exact ⟨b, ν, fun s ↦ congrArg Subtype.val (hb s)⟩

/-- **Existence of $2^k$ generic fixed points on $\partial\mathcal{B}$** (`\label{g}`,
`main.tex` lines 791–807): every non-unitary normal $T \in \mathcal{G}$ has $0 < k =
\dim(\mathrm{ran}\,C) \le n$ and admits a `2 ^ k`-element separated generic fixed-point family
lying in `operatorUnitSphere`. -/
theorem IsPseudoUnitary.exists_genericFixedPointFamily_of_isNonUnitaryNormal {n : ℕ}
    {T : End₂[H, EuclideanSpace ℂ (Fin n)]} (hT : IsPseudoUnitary T) (hnu : IsNonUnitaryNormal T) :
    let k := Module.finrank ℂ (LinearMap.range (polarC T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] H))
    ∃ (hk : k ≤ n) (z : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n))) (y : Fin k → H),
      0 < k ∧ IsGenericFixedPointFamily T z y ∧
        HasDistinctGenericEigenvalues hk T z y ∧
        ∀ θ : Fin k → Bool,
          genericFixedPointMap z y θ ∈ operatorUnitSphere H (EuclideanSpace ℂ (Fin n)) := by
  classical
  obtain ⟨hN, hC_ne⟩ := hT.isNonUnitaryNormal_iff.mp hnu
  let K := EuclideanSpace ℂ (Fin n)
  let k : ℕ := Module.finrank ℂ (LinearMap.range (polarC T : K →ₗ[ℂ] H))
  have hk_eq : k = Module.finrank ℂ (finDimActiveSpaceK T) := hT.finrank_range_polarC
  have hk_pos : 0 < k := by
    rw [Module.finrank_pos_iff, Submodule.nontrivial_iff_ne_bot, ne_eq,
      LinearMap.range_eq_bot]
    intro h0
    apply hC_ne
    ext z
    exact DFunLike.congr_fun h0 z
  have hk_sum : k + Module.finrank ℂ (finDimActiveSpaceK T)ᗮ = n := by
    rw [hk_eq, Submodule.finrank_add_finrank_orthogonal (finDimActiveSpaceK T),
      finrank_euclideanSpace_fin]
  have hk_le : k ≤ n := by omega
  let ιK := Σ i : Fin (finDimIndexCount T), Fin (Module.finrank ℂ (finDimEigSpaceK T i))
  have hcard_ιK : Fintype.card ιK = k := by
    rw [Fintype.card_sigma]; simp_rw [Fintype.card_fin]
    exact (sum_finrank_finDimEigSpaceK T).trans hk_eq.symm
  let e_k : Fin k ≃ ιK := (Fintype.equivFinOfCardEq hcard_ιK).symm
  obtain ⟨b_rem, ν_rem, hb_rem⟩ := exists_orthonormalEigenbasis_orthogonal_active hT hN
  let m : ℕ := Module.finrank ℂ (finDimActiveSpaceK T)ᗮ
  let e_n : Fin k ⊕ Fin m ≃ Fin n := finSumFinEquiv.trans (finCongr hk_sum)
  let z_raw : Fin n → K := fun r ↦ match e_n.symm r with
    | Sum.inl p => (hT.eigenbasisFinDimEigSpaceK hN (e_k p).1 (e_k p).2 : K)
    | Sum.inr s => (b_rem s : K)
  have hz_orth : Orthonormal ℂ z_raw := by
    rw [orthonormal_iff_ite]
    intro r₁ r₂
    rcases hr₁ : e_n.symm r₁ with p₁ | s₁ <;> rcases hr₂ : e_n.symm r₂ with p₂ | s₂
    · simp only [z_raw, hr₁, hr₂]
      by_cases h12 : r₁ = r₂
      · subst h12
        have hp : p₁ = p₂ := Sum.inl.inj (hr₁.symm.trans hr₂)
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hp]
        exact (hT.eigenbasisFinDimEigSpaceK hN (e_k p₂).1).inner_eq_one (e_k p₂).2
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h12)]
        have hp_ne : p₁ ≠ p₂ := fun hp ↦ h12 (e_n.symm.injective (hr₁.trans (hp ▸ hr₂.symm)))
        have he_ne : e_k p₁ ≠ e_k p₂ := e_k.injective.ne hp_ne
        by_cases hi : (e_k p₁).1 = (e_k p₂).1
        · rcases hk₁ : e_k p₁ with ⟨i₁, j₁⟩
          rcases hk₂ : e_k p₂ with ⟨i₂, j₂⟩
          simp only [hk₁, hk₂] at hi he_ne ⊢
          subst hi
          have hj_ne : j₁ ≠ j₂ := fun hj ↦ he_ne (congrArg (Sigma.mk i₁) hj)
          exact (hT.eigenbasisFinDimEigSpaceK hN i₁).inner_eq_zero hj_ne
        · exact (orthogonal_finDimEigSpaceK T hi).inner_eq
            (hT.eigenbasisFinDimEigSpaceK hN (e_k p₁).1 (e_k p₁).2).2
            (hT.eigenbasisFinDimEigSpaceK hN (e_k p₂).1 (e_k p₂).2).2
    · simp only [z_raw, hr₁, hr₂]
      have hne : r₁ ≠ r₂ := fun h ↦ by
        have h0 := h ▸ hr₁
        rw [hr₂] at h0; cases h0
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
      have hact : (hT.eigenbasisFinDimEigSpaceK hN (e_k p₁).1 (e_k p₁).2 : K) ∈
          finDimActiveSpaceK T := by
        rw [finDimActiveSpaceK_def]
        exact le_iSup (finDimEigSpaceK T) (e_k p₁).1
          (hT.eigenbasisFinDimEigSpaceK hN (e_k p₁).1 (e_k p₁).2).2
      exact Submodule.inner_right_of_mem_orthogonal hact (b_rem s₂).2
    · simp only [z_raw, hr₁, hr₂]
      have hne : r₁ ≠ r₂ := fun h ↦ by
        have h0 := h ▸ hr₁
        rw [hr₂] at h0; cases h0
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
      have hact : (hT.eigenbasisFinDimEigSpaceK hN (e_k p₂).1 (e_k p₂).2 : K) ∈
          finDimActiveSpaceK T := by
        rw [finDimActiveSpaceK_def]
        exact le_iSup (finDimEigSpaceK T) (e_k p₂).1
          (hT.eigenbasisFinDimEigSpaceK hN (e_k p₂).1 (e_k p₂).2).2
      exact Submodule.inner_left_of_mem_orthogonal hact (b_rem s₁).2
    · simp only [z_raw, hr₁, hr₂]
      by_cases h12 : r₁ = r₂
      · subst h12
        have hs : s₁ = s₂ := Sum.inr.inj (hr₁.symm.trans hr₂)
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hs]
        exact b_rem.inner_eq_one s₂
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h12)]
        have hs_ne : s₁ ≠ s₂ := fun hs ↦ h12 (e_n.symm.injective (hr₁.trans (hs ▸ hr₂.symm)))
        exact b_rem.inner_eq_zero hs_ne
  have hcard_n : Fintype.card (Fin n) = Module.finrank ℂ K := by
    rw [Fintype.card_fin, finrank_euclideanSpace_fin]
  let _ : Nonempty (Fin n) := ⟨⟨0, hk_pos.trans_le hk_le⟩⟩
  let z_basis : Module.Basis (Fin n) ℂ K :=
    basisOfLinearIndependentOfCardEqFinrank hz_orth.linearIndependent hcard_n
  have hz_basis_orth : Orthonormal ℂ z_basis := by
    rwa [coe_basisOfLinearIndependentOfCardEqFinrank]
  let z : OrthonormalBasis (Fin n) ℂ K := z_basis.toOrthonormalBasis hz_basis_orth
  have hz_apply : ∀ r : Fin n, z r = z_raw r := fun r ↦ by
    rw [Module.Basis.coe_toOrthonormalBasis]
    exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hz_orth.linearIndependent hcard_n) r
  have hz_castLE : ∀ p : Fin k, z (Fin.castLE hk_le p) =
      (hT.eigenbasisFinDimEigSpaceK hN (e_k p).1 (e_k p).2 : K) := fun p ↦ by
    have hsym : e_n.symm (Fin.castLE hk_le p) = Sum.inl p := by
      apply e_n.injective
      rw [e_n.apply_symm_apply]
      ext
      simp [e_n, finSumFinEquiv]
    rw [hz_apply]; simp [z_raw, hsym]
  let y : Fin k → H := fun p ↦
    (((finDimDelta T (e_k p).1)⁻¹ : ℝ) : ℂ) •
      polarC T (hT.eigenbasisFinDimEigSpaceK hN (e_k p).1 (e_k p).2)
  have hy_orth : Orthonormal ℂ y := by
    rw [orthonormal_iff_ite]
    intro p₁ p₂
    have hδ₁ : 0 < finDimDelta T (e_k p₁).1 := pos_finDimDelta T (e_k p₁).1
    dsimp only [y]
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    by_cases hp : p₁ = p₂
    · subst hp
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hT.inner_polarC_apply_of_mem_finDimEigSpaceK
        (hT.eigenbasisFinDimEigSpaceK hN (e_k p₁).1 (e_k p₁).2).2]
      have h1 : ⟪(hT.eigenbasisFinDimEigSpaceK hN (e_k p₁).1 (e_k p₁).2 : K),
          (hT.eigenbasisFinDimEigSpaceK hN (e_k p₁).1 (e_k p₁).2 : K)⟫_ℂ = 1 :=
        (hT.eigenbasisFinDimEigSpaceK hN (e_k p₁).1).inner_eq_one (e_k p₁).2
      rw [h1, mul_one]
      have hδne : (finDimDelta T (e_k p₁).1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ₁.ne'
      push_cast; field_simp [hδne]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp)]
      have he_ne : e_k p₁ ≠ e_k p₂ := e_k.injective.ne hp
      by_cases hi : (e_k p₁).1 = (e_k p₂).1
      · rcases hk₁ : e_k p₁ with ⟨i₁, j₁⟩
        rcases hk₂ : e_k p₂ with ⟨i₂, j₂⟩
        simp only [hk₁, hk₂] at hi he_ne ⊢
        subst hi
        have hj_ne : j₁ ≠ j₂ := fun hj ↦ he_ne (congrArg (Sigma.mk i₁) hj)
        have h0 : ⟪((hT.eigenbasisFinDimEigSpaceK hN i₁ j₁ : finDimEigSpaceK T i₁) : K),
            ((hT.eigenbasisFinDimEigSpaceK hN i₁ j₂ : finDimEigSpaceK T i₁) : K)⟫_ℂ = 0 :=
          (hT.eigenbasisFinDimEigSpaceK hN i₁).inner_eq_zero hj_ne
        rw [hT.inner_polarC_apply_of_mem_finDimEigSpaceK
          (hT.eigenbasisFinDimEigSpaceK hN i₁ j₁).2, h0, mul_zero, mul_zero, mul_zero]
      · have hM_ortho := (hT.orthogonal_finDimRangeM hi).inner_eq
          (by
            rw [finDimRangeM_def]
            exact ⟨(hT.eigenbasisFinDimEigSpaceK hN (e_k p₁).1 (e_k p₁).2 : K),
              (hT.eigenbasisFinDimEigSpaceK hN (e_k p₁).1 (e_k p₁).2).2, rfl⟩)
          (by
            rw [finDimRangeM_def]
            exact ⟨(hT.eigenbasisFinDimEigSpaceK hN (e_k p₂).1 (e_k p₂).2 : K),
              (hT.eigenbasisFinDimEigSpaceK hN (e_k p₂).1 (e_k p₂).2).2, rfl⟩)
        change ⟪polarC T _, polarC T _⟫_ℂ = 0 at hM_ortho
        rw [hM_ortho, mul_zero, mul_zero]
  have hy_ne : ∀ p : Fin k, y p ≠ 0 := fun p h0 ↦ by
    have hn := hy_orth.norm_eq_one p
    rw [h0, norm_zero] at hn
    exact zero_ne_one hn
  have heig_plus : ∀ p : Fin k,
      T (WithLp.toLp 2 (y p, z (Fin.castLE hk_le p))) =
        (hT.eigenvalFinDimEigSpaceK hN (e_k p).1 (e_k p).2 *
          ((finDimEigVal T (e_k p).1 + finDimDelta T (e_k p).1 : ℝ) : ℂ)) •
        WithLp.toLp 2 (y p, z (Fin.castLE hk_le p)) := fun p ↦ by
    rw [hz_castLE p]
    have h := hT.apply_blockEigenvectorPlus hN (e_k p).1 (e_k p).2
    rwa [IsPseudoUnitary.blockEigenvectorPlus_def] at h
  have heig_minus : ∀ p : Fin k,
      T (WithLp.toLp 2 (-y p, z (Fin.castLE hk_le p))) =
        (hT.eigenvalFinDimEigSpaceK hN (e_k p).1 (e_k p).2 *
          ((finDimEigVal T (e_k p).1 - finDimDelta T (e_k p).1 : ℝ) : ℂ)) •
        WithLp.toLp 2 (-y p, z (Fin.castLE hk_le p)) := fun p ↦ by
    rw [hz_castLE p]
    have h := hT.apply_blockEigenvectorMinus hN (e_k p).1 (e_k p).2
    simpa only [IsPseudoUnitary.blockEigenvectorMinus_def, neg_smul] using h
  have hgen : IsGenericFixedPointFamily T z y := by
    refine ⟨hk_le, hy_ne, fun θ r ↦ ?_⟩
    by_cases hr : r.1 < k
    · let p : Fin k := ⟨r.1, hr⟩
      have hrcast : r = Fin.castLE hk_le p := Fin.ext rfl
      rw [hrcast, genericFixedPointMap_apply_castLE hk_le]
      cases hθp : θ p
      · simp only [Bool.false_eq_true, ↓reduceIte, neg_smul, one_smul]
        exact ⟨_, heig_minus p⟩
      · simp only [↓reduceIte, one_smul]
        exact ⟨_, heig_plus p⟩
    · have hk_r : k ≤ r.1 := not_lt.mp hr
      rw [genericFixedPointMap_apply_ge z y θ hk_r]
      have hsym : ∃ s : Fin m, e_n.symm r = Sum.inr s := by
        rcases hs : e_n.symm r with p | s
        · have hre : r = e_n (Sum.inl p) := by rw [← hs, e_n.apply_symm_apply]
          have hlt : r.1 < k := by rw [hre]; simp [e_n, finSumFinEquiv]
          exact absurd hlt hr
        · exact ⟨s, rfl⟩
      obtain ⟨s, hs⟩ := hsym
      have hzr : z r = (b_rem s : K) := by rw [hz_apply]; simp [z_raw, hs]
      rw [hzr]
      refine ⟨ν_rem s, (hT.isEigenvector_of_mem_orthogonal_range_ker_polarC hN
        (Submodule.zero_mem _) ?_ (ν_rem s)).mpr ⟨by simp, hb_rem s⟩⟩
      rw [← Submodule.orthogonal_orthogonal (LinearMap.ker (polarC T : K →ₗ[ℂ] H)),
        ← hT.finDimActiveSpaceK_eq_orthogonal_ker_polarC]
      exact (b_rem s).2
  have hdist : HasDistinctGenericEigenvalues hk_le T z y := by
    intro p lam1 lam2 h1 h2
    have hl1 : lam1 = hT.eigenvalFinDimEigSpaceK hN (e_k p).1 (e_k p).2 *
        ((finDimEigVal T (e_k p).1 + finDimDelta T (e_k p).1 : ℝ) : ℂ) := by
      have heq := (heig_plus p).symm.trans h1
      have hne : WithLp.toLp 2 (y p, z (Fin.castLE hk_le p)) ≠ 0 := fun h0 ↦
        hy_ne p (congrArg (fun v : Lp₂[H, K] ↦ v.ofLp.1) h0)
      exact smul_left_injective ℂ hne heq.symm
    have hl2 : lam2 = hT.eigenvalFinDimEigSpaceK hN (e_k p).1 (e_k p).2 *
        ((finDimEigVal T (e_k p).1 - finDimDelta T (e_k p).1 : ℝ) : ℂ) := by
      have heq := (heig_minus p).symm.trans h2
      have hne : WithLp.toLp 2 (-y p, z (Fin.castLE hk_le p)) ≠ 0 := fun h0 ↦
        neg_ne_zero.mpr (hy_ne p) (congrArg (fun v : Lp₂[H, K] ↦ v.ofLp.1) h0)
      exact smul_left_injective ℂ hne heq.symm
    rw [hl1, hl2]
    exact hT.block_eigenvalue_plus_ne_minus hN (e_k p).1 (e_k p).1 (e_k p).2 (e_k p).2
  refine ⟨hk_le, z, y, hk_pos, hgen, hdist, fun θ ↦ ?_⟩
  rw [mem_operatorUnitSphere_iff]
  exact norm_genericFixedPointMap_eq_one_of_orthonormal hk_le hk_pos z hy_orth θ

end GenericExistence

end

end Papers.arxiv_2210_16759
