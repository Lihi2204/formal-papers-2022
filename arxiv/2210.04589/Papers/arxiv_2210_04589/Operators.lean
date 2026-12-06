module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xueru Wu, Yao Ma, and Liangyun Chen, "Deformations of relative Rota-Baxter operators on Leibniz
Triple Systems", arXiv:2210.04589 (v1), https://arxiv.org/abs/2210.04589. Original paper copyright
(c) 2022 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Algebra.NonAssociative.Leibniz.TripleRepresentation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Relative Rota–Baxter Operators and Nijenhuis Operators on Leibniz Triple Systems

Formalization of Section 3 of *Deformations of relative Rota-Baxter operators on Leibniz Triple
Systems* (`arXiv:2210.04589v1`) on top of `LeibnizTriple.Algebra` and
`LeibnizTriple.Algebra.Rep`:

- Rota–Baxter (`IsRotaBaxter`), Nijenhuis (`IsNijenhuis`), and relative Rota–Baxter
  (`IsRelRotaBaxter`) operators, adjoint specialization (`isRelRotaBaxter_adjoint_iff`), and
  the characteristic-`2` identity property (`isRotaBaxter_id_of_char_two`).
- The 2-dimensional Leibniz triple system `{x, y, y} = {y, y, y} = x` (`twoDimLTS`, Example 3.2)
  and its Rota–Baxter classification for `char F ≠ 2`
  (`isRotaBaxter_twoDimLTS_iff_of_two_ne_zero`).
- Semidirect lift `liftSemidirect` (Proposition 3.5), graph characterization `graphSubmodule`
  (Proposition 3.6), and Nijenhuis lift `nijenhuisLift` (Proposition 3.7).
- Compatible relative Rota–Baxter operators (`AreCompatible`), polarized compatibility equations
  (`IsCompatibilityEq`, `IsCompatibilityPair`, Eq. (3.2)), Lemma 3.9 over fields with
  `|F| ≥ 3` (`areCompatible_iff_isCompatibilityPair_of_exists_ne_zero_one`), and Proposition 3.10
  (`isNijenhuis_comp_symm_of_isCompatibilityPair`, `isNijenhuis_comp_symm_of_areCompatible`,
  `isNijenhuis_comp_symm_left_of_areCompatible`).

## Main declarations

- `Papers.arxiv_2210_04589.IsRotaBaxter`, `Papers.arxiv_2210_04589.IsNijenhuis`,
  `Papers.arxiv_2210_04589.IsRelRotaBaxter`,
  `Papers.arxiv_2210_04589.isRelRotaBaxter_adjoint_iff`,
  `Papers.arxiv_2210_04589.isRotaBaxter_id_of_char_two`.
- `Papers.arxiv_2210_04589.twoDimLTS`, `Papers.arxiv_2210_04589.mat2Lin`,
  `Papers.arxiv_2210_04589.linearMap_prod_eq_mat2Lin`,
  `Papers.arxiv_2210_04589.isRotaBaxter_twoDimLTS_iff_of_two_ne_zero`.
- `Papers.arxiv_2210_04589.liftSemidirect`,
  `Papers.arxiv_2210_04589.isRotaBaxter_liftSemidirect_iff`,
  `Papers.arxiv_2210_04589.graphSubmodule`,
  `Papers.arxiv_2210_04589.isClosed_graphSubmodule_iff`,
  `Papers.arxiv_2210_04589.nijenhuisLift`,
  `Papers.arxiv_2210_04589.isNijenhuis_nijenhuisLift_iff`.
- `Papers.arxiv_2210_04589.AreCompatible`, `Papers.arxiv_2210_04589.IsCompatibilityEq`,
  `Papers.arxiv_2210_04589.IsCompatibilityPair`,
  `Papers.arxiv_2210_04589.areCompatible_of_isCompatibilityPair`,
  `Papers.arxiv_2210_04589.isCompatibilityPair_of_areCompatible_of_exists_unit`,
  `Papers.arxiv_2210_04589.areCompatible_iff_isCompatibilityPair_of_exists_ne_zero_one`,
  `Papers.arxiv_2210_04589.isNijenhuis_comp_symm_of_isCompatibilityPair`,
  `Papers.arxiv_2210_04589.isNijenhuis_comp_symm_of_areCompatible`,
  `Papers.arxiv_2210_04589.isNijenhuis_comp_symm_left_of_areCompatible`.

## Source correspondence

- `main.tex`, Section 3, Definition 3.1: `IsRotaBaxter`.
- Section 3, Example 3.2: `twoDimLTS`, `mat2Lin`, `linearMap_prod_eq_mat2Lin`,
  `isRotaBaxter_twoDimLTS_iff_of_two_ne_zero`.
- Section 3, Definition 3.3 (Eq. (3.1)) and Remark 3.4:
  `IsRelRotaBaxter`, `isRelRotaBaxter_adjoint_iff`.
- Section 3, Proposition 3.5: `liftSemidirect`, `isRotaBaxter_liftSemidirect_iff`.
- Section 3, Proposition 3.6: `graphSubmodule`, `isClosed_graphSubmodule_iff`.
- Section 3, Proposition 3.7: `IsNijenhuis`, `nijenhuisLift`, `isNijenhuis_nijenhuisLift_iff`.
- Section 3, Definition 3.8, Lemma 3.9 (Eq. (3.2)), and Proposition 3.10:
  `AreCompatible`, `IsCompatibilityEq`, `IsCompatibilityPair`,
  `areCompatible_iff_isCompatibilityPair_of_exists_ne_zero_one`,
  `isNijenhuis_comp_symm_of_areCompatible`, `isNijenhuis_comp_symm_left_of_areCompatible`.

## Formalization Notes

- Example 3.2 (`arXiv:2210.04589v1`): when `2 = 0`, `LinearMap.id` is Rota–Baxter
  (`isRotaBaxter_id_of_char_two`), so the two-family classification requires `2 ≠ 0`
  (`isRotaBaxter_twoDimLTS_iff_of_two_ne_zero`).
- Lemma 3.9 and Proposition 3.10 (`arXiv:2210.04589v1`): equivalence with Eq. (3.2)
  and the induced Nijenhuis property require a scalar `c ≠ 0, 1` (`|F| ≥ 3`). See
  `README.md#formalization-notes` for characteristic-`2` counterexamples.
-/

public section

universe u v w

namespace Papers.arxiv_2210_04589

open LeibnizTriple LeibnizTriple.Algebra

/-! ### Rota–Baxter, relative Rota–Baxter, and Nijenhuis operators -/

section Operators

variable {R : Type u} {L : Type v} {V : Type w} [CommRing R]
  [AddCommGroup L] [Module R L] [AddCommGroup V] [Module R V]

/-- A linear map `P : L →ₗ[R] L` is a Rota–Baxter operator (of weight `0`) on a Leibniz triple
system `𝒯` if `{P x, P y, P z} = P ({P x, P y, z} + {P x, y, P z} + {x, P y, P z})` for all
`x, y, z ∈ L`. -/
def IsRotaBaxter (𝒯 : LeibnizTriple.Algebra R L) (P : L →ₗ[R] L) : Prop :=
  ∀ x y z : L,
    𝒯.triple (P x) (P y) (P z) =
      P (𝒯.triple (P x) (P y) z + 𝒯.triple (P x) y (P z) + 𝒯.triple x (P y) (P z))

/-- Definitional unfolding of `IsRotaBaxter`. -/
theorem isRotaBaxter_def (𝒯 : LeibnizTriple.Algebra R L) (P : L →ₗ[R] L) :
    IsRotaBaxter 𝒯 P =
      ∀ x y z : L,
        𝒯.triple (P x) (P y) (P z) =
          P (𝒯.triple (P x) (P y) z + 𝒯.triple (P x) y (P z) + 𝒯.triple x (P y) (P z)) := by
  rfl

@[simp, grind =]
theorem isRotaBaxter_iff (𝒯 : LeibnizTriple.Algebra R L) (P : L →ₗ[R] L) :
    IsRotaBaxter 𝒯 P ↔
      ∀ x y z : L,
        𝒯.triple (P x) (P y) (P z) =
          P (𝒯.triple (P x) (P y) z + 𝒯.triple (P x) y (P z) + 𝒯.triple x (P y) (P z)) := by
  rfl

/-- The zero linear map is always a Rota–Baxter operator. -/
theorem isRotaBaxter_zero (𝒯 : LeibnizTriple.Algebra R L) : IsRotaBaxter 𝒯 0 := by
  intro x y z; simp

/-- Over a commutative ring with `2 = 0`, the identity map is a Rota–Baxter operator on every
Leibniz triple system, since `{x, y, z} + {x, y, z} + {x, y, z} = {x, y, z}`. -/
theorem isRotaBaxter_id_of_char_two (𝒯 : LeibnizTriple.Algebra R L) (h2 : (2 : R) = 0) :
    IsRotaBaxter 𝒯 LinearMap.id := by
  intro x y z
  simp only [LinearMap.id_apply]
  have htwo : ∀ a : L, a + a = 0 := fun a ↦ by
    calc
      a + a = (1 : R) • a + (1 : R) • a := by simp
      _ = ((1 : R) + 1) • a := (add_smul 1 1 a).symm
      _ = (2 : R) • a := by rw [one_add_one_eq_two]
      _ = 0 := by rw [h2, zero_smul]
  rw [htwo, zero_add]

/-- A linear map `N : L →ₗ[R] L` is a Nijenhuis operator on `𝒯` if for all `x, y, z ∈ L`,
`{N x, N y, N z} = N {N x, N y, z} + N {x, N y, N z} + N {N x, y, N z}
  - N² {N x, y, z} - N² {x, N y, z} - N² {x, y, N z} + N³ {x, y, z}`. -/
def IsNijenhuis (𝒯 : LeibnizTriple.Algebra R L) (N : L →ₗ[R] L) : Prop :=
  ∀ x y z : L,
    𝒯.triple (N x) (N y) (N z) =
      N (𝒯.triple (N x) (N y) z) + N (𝒯.triple x (N y) (N z)) + N (𝒯.triple (N x) y (N z)) -
        N (N (𝒯.triple (N x) y z)) - N (N (𝒯.triple x (N y) z)) - N (N (𝒯.triple x y (N z))) +
        N (N (N (𝒯.triple x y z)))

/-- Definitional unfolding of `IsNijenhuis`. -/
theorem isNijenhuis_def (𝒯 : LeibnizTriple.Algebra R L) (N : L →ₗ[R] L) :
    IsNijenhuis 𝒯 N =
      ∀ x y z : L,
        𝒯.triple (N x) (N y) (N z) =
          N (𝒯.triple (N x) (N y) z) + N (𝒯.triple x (N y) (N z)) + N (𝒯.triple (N x) y (N z)) -
            N (N (𝒯.triple (N x) y z)) - N (N (𝒯.triple x (N y) z)) -
            N (N (𝒯.triple x y (N z))) + N (N (N (𝒯.triple x y z))) := by
  rfl

@[simp, grind =]
theorem isNijenhuis_iff (𝒯 : LeibnizTriple.Algebra R L) (N : L →ₗ[R] L) :
    IsNijenhuis 𝒯 N ↔
      ∀ x y z : L,
        𝒯.triple (N x) (N y) (N z) =
          N (𝒯.triple (N x) (N y) z) + N (𝒯.triple x (N y) (N z)) + N (𝒯.triple (N x) y (N z)) -
            N (N (𝒯.triple (N x) y z)) - N (N (𝒯.triple x (N y) z)) -
            N (N (𝒯.triple x y (N z))) + N (N (N (𝒯.triple x y z))) := by
  rfl

/-- A square-zero linear operator is a Nijenhuis operator if and only if it is a Rota–Baxter
operator. -/
theorem isNijenhuis_iff_isRotaBaxter_of_comp_eq_zero (𝒯 : LeibnizTriple.Algebra R L)
    {N : L →ₗ[R] L} (hN : N.comp N = 0) :
    IsNijenhuis 𝒯 N ↔ IsRotaBaxter 𝒯 N := by
  have hNN : ∀ a : L, N (N a) = 0 := fun a ↦ DFunLike.congr_fun hN a
  simp only [isNijenhuis_iff, isRotaBaxter_iff, hNN, map_zero, sub_zero, add_zero, map_add]
  refine forall₃_congr fun x y z ↦ ?_
  constructor <;> intro h <;> rw [h] <;> abel

/-- A linear operator `T : V →ₗ[R] L` is a relative Rota–Baxter operator (also called an
`𝒪`-operator or Kupershmidt operator) on `𝒯` with respect to a representation `ρ : 𝒯.Rep V` if
`{T u, T v, T w} = T (l(T u, T v) w + m(T u, T w) v + r(T v, T w) u)` for all `u, v, w ∈ V`. -/
def IsRelRotaBaxter {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V) (T : V →ₗ[R] L) : Prop :=
  ∀ u v w : V,
    𝒯.triple (T u) (T v) (T w) =
      T (ρ.l (T u) (T v) w + ρ.m (T u) (T w) v + ρ.r (T v) (T w) u)

/-- Definitional unfolding of `IsRelRotaBaxter`. -/
theorem isRelRotaBaxter_def {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V) (T : V →ₗ[R] L) :
    IsRelRotaBaxter ρ T =
      ∀ u v w : V,
        𝒯.triple (T u) (T v) (T w) =
          T (ρ.l (T u) (T v) w + ρ.m (T u) (T w) v + ρ.r (T v) (T w) u) := by
  rfl

@[simp, grind =]
theorem isRelRotaBaxter_iff {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V) (T : V →ₗ[R] L) :
    IsRelRotaBaxter ρ T ↔
      ∀ u v w : V,
        𝒯.triple (T u) (T v) (T w) =
          T (ρ.l (T u) (T v) w + ρ.m (T u) (T w) v + ρ.r (T v) (T w) u) := by
  rfl

/-- A relative Rota–Baxter operator with respect to the adjoint representation is precisely a
Rota–Baxter operator on `𝒯`. -/
theorem isRelRotaBaxter_adjoint_iff (𝒯 : LeibnizTriple.Algebra R L) (T : L →ₗ[R] L) :
    IsRelRotaBaxter (Rep.adjoint 𝒯) T ↔ IsRotaBaxter 𝒯 T := by
  simp only [isRelRotaBaxter_iff, isRotaBaxter_iff, Rep.adjoint_l, Rep.adjoint_m, Rep.adjoint_r]

/-- The zero map is always a relative Rota–Baxter operator. -/
theorem isRelRotaBaxter_zero {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V) :
    IsRelRotaBaxter ρ 0 := by
  intro u v w; simp

/-- Scaling a relative Rota–Baxter operator by any scalar yields a relative Rota–Baxter
operator. -/
theorem IsRelRotaBaxter.smul {𝒯 : LeibnizTriple.Algebra R L} {ρ : 𝒯.Rep V} {T : V →ₗ[R] L}
    (hT : IsRelRotaBaxter ρ T) (c : R) : IsRelRotaBaxter ρ (c • T) := by
  intro u v w
  simp only [LinearMap.smul_apply, map_smul]
  rw [hT u v w]
  simp only [map_add, map_smul, smul_add]

/-! ### Semidirect lift, graph characterization, and Nijenhuis lift -/

/-- Lift `\widehat{T} : L × V →ₗ[R] L × V` defined by `\widehat{T}(x, u) = (T u, 0)`. -/
def liftSemidirect (T : V →ₗ[R] L) : (L × V) →ₗ[R] (L × V) where
  toFun p := (T p.2, 0)
  map_add' p q := by ext <;> simp
  map_smul' c p := by ext <;> simp

/-- Definitional unfolding of `liftSemidirect`. -/
theorem liftSemidirect_def (T : V →ₗ[R] L) :
    ⇑(liftSemidirect T) = fun p : L × V ↦ (T p.2, 0) := by
  rfl

@[simp]
theorem liftSemidirect_apply (T : V →ₗ[R] L) (p : L × V) :
    liftSemidirect T p = (T p.2, 0) := by
  rfl

/-- `\widehat{T} ∘ \widehat{T} = 0`. -/
@[simp]
theorem liftSemidirect_comp_self (T : V →ₗ[R] L) :
    (liftSemidirect T).comp (liftSemidirect T) = 0 := by
  apply LinearMap.ext
  intro p
  ext <;> simp

/-- A linear map `T : V →ₗ[R] L` is a relative Rota–Baxter operator on `𝒯` with respect to `ρ`
if and only if `\widehat{T}` is a Rota–Baxter operator on the semidirect product
`ρ.semidirect`. -/
theorem isRotaBaxter_liftSemidirect_iff {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V)
    (T : V →ₗ[R] L) :
    IsRotaBaxter ρ.semidirect (liftSemidirect T) ↔ IsRelRotaBaxter ρ T := by
  constructor
  · intro h u v w
    have h0 := congrArg Prod.fst (h (0, u) (0, v) (0, w))
    simpa only [Rep.semidirect_triple_fst, liftSemidirect_apply, Prod.snd_add,
      Rep.semidirect_triple_snd, map_zero, add_zero, zero_add] using h0
  · intro h p q s
    refine Prod.ext ?_ ?_
    · simp only [Rep.semidirect_triple_fst, liftSemidirect_apply, Rep.semidirect_triple_snd,
        Prod.snd_add, map_zero, zero_add, add_zero]
      exact h p.2 q.2 s.2
    · simp only [Rep.semidirect_triple_snd, liftSemidirect_apply, map_zero, add_zero,
        Prod.snd_add, zero_add]

/-- The graph `Gr(T) = {(T u, u) | u ∈ V}` as an `R`-submodule of `L × V`. -/
def graphSubmodule (T : V →ₗ[R] L) : Submodule R (L × V) :=
  LinearMap.range (T.prod LinearMap.id)

/-- Definitional unfolding of `graphSubmodule`. -/
theorem graphSubmodule_def (T : V →ₗ[R] L) :
    graphSubmodule T = LinearMap.range (T.prod LinearMap.id) := by
  rfl

@[simp]
theorem mem_graphSubmodule_iff (T : V →ₗ[R] L) (p : L × V) :
    p ∈ graphSubmodule T ↔ p.1 = T p.2 := by
  constructor
  · rintro ⟨u, hu⟩
    have h1 : T u = p.1 := congrArg Prod.fst hu
    have h2 : u = p.2 := congrArg Prod.snd hu
    rw [← h1, ← h2]
  · intro h
    refine ⟨p.2, ?_⟩
    ext <;> simp [h]

/-- A linear map `T : V →ₗ[R] L` is a relative Rota–Baxter operator if and only if its graph
`Gr(T) = {(T u, u) | u ∈ V}` is closed under the ternary bracket of `ρ.semidirect`. -/
theorem isClosed_graphSubmodule_iff {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V)
    (T : V →ₗ[R] L) :
    Subalgebra.IsClosed ρ.semidirect (graphSubmodule T) ↔ IsRelRotaBaxter ρ T := by
  rw [Subalgebra.isClosed_iff, isRelRotaBaxter_iff]
  constructor
  · intro h u v w
    have hu : (T u, u) ∈ graphSubmodule T := by simp
    have hv : (T v, v) ∈ graphSubmodule T := by simp
    have hw : (T w, w) ∈ graphSubmodule T := by simp
    have hmem := h hu hv hw
    rw [mem_graphSubmodule_iff] at hmem
    simpa only [Rep.semidirect_triple_fst, Rep.semidirect_triple_snd] using hmem
  · intro h p q s hp hq hs
    rw [mem_graphSubmodule_iff] at hp hq hs ⊢
    simp only [Rep.semidirect_triple_fst, Rep.semidirect_triple_snd, hp, hq, hs]
    exact h p.2 q.2 s.2

/-- The idempotent block-matrix operator `\widetilde{T} : L × V →ₗ[R] L × V` given by
`\widetilde{T}(x, u) = (x + T u, 0)`. -/
def nijenhuisLift (T : V →ₗ[R] L) : (L × V) →ₗ[R] (L × V) where
  toFun p := (p.1 + T p.2, 0)
  map_add' p q := by refine Prod.ext ?_ (by simp); simp; abel
  map_smul' c p := by ext <;> simp

/-- Definitional unfolding of `nijenhuisLift`. -/
theorem nijenhuisLift_def (T : V →ₗ[R] L) :
    ⇑(nijenhuisLift T) = fun p : L × V ↦ (p.1 + T p.2, 0) := by
  rfl

@[simp]
theorem nijenhuisLift_apply (T : V →ₗ[R] L) (p : L × V) :
    nijenhuisLift T p = (p.1 + T p.2, 0) := by
  rfl

/-- `\widetilde{T} ∘ \widetilde{T} = \widetilde{T}`. -/
@[simp]
theorem nijenhuisLift_comp_self (T : V →ₗ[R] L) :
    (nijenhuisLift T).comp (nijenhuisLift T) = nijenhuisLift T := by
  apply LinearMap.ext
  intro p
  ext <;> simp

/-- A linear map `T : V →ₗ[R] L` is a relative Rota–Baxter operator on `𝒯` with respect to `ρ`
if and only if `\widetilde{T}(x, u) = (x + T u, 0)` is a Nijenhuis operator on the semidirect
product `ρ.semidirect`. -/
theorem isNijenhuis_nijenhuisLift_iff {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V)
    (T : V →ₗ[R] L) :
    IsNijenhuis ρ.semidirect (nijenhuisLift T) ↔ IsRelRotaBaxter ρ T := by
  rw [isNijenhuis_iff, isRelRotaBaxter_iff]
  constructor
  · intro h u v w
    have h0 := congrArg Prod.fst (h (0, u) (0, v) (0, w))
    simp only [nijenhuisLift_apply, zero_add, Rep.semidirect_triple_fst,
      Rep.semidirect_triple_snd, Prod.fst_add, Prod.fst_sub, map_zero, LinearMap.zero_apply,
      add_zero, sub_zero] at h0
    rw [h0, map_add, map_add]
    abel
  · intro h p q s
    refine Prod.ext ?_ ?_
    · simp only [nijenhuisLift_apply, Rep.semidirect_triple_fst, Rep.semidirect_triple_snd,
        Prod.fst_add, Prod.fst_sub, map_add, LinearMap.add_apply, map_zero]
      have hT := h p.2 q.2 s.2
      rw [hT, map_add, map_add]
      abel
    · simp

/-! ### Compatibility of relative Rota–Baxter operators -/

/-- Two relative Rota–Baxter operators `T₁, T₂ : V →ₗ[R] L` are compatible if every `R`-linear
combination `a • T₁ + b • T₂` is again a relative Rota–Baxter operator. -/
def AreCompatible {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V) (T₁ T₂ : V →ₗ[R] L) : Prop :=
  ∀ a b : R, IsRelRotaBaxter ρ (a • T₁ + b • T₂)

/-- Definitional unfolding of `AreCompatible`. -/
theorem areCompatible_def {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V) (T₁ T₂ : V →ₗ[R] L) :
    AreCompatible ρ T₁ T₂ = ∀ a b : R, IsRelRotaBaxter ρ (a • T₁ + b • T₂) := by
  rfl

@[simp, grind =]
theorem areCompatible_iff {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V) (T₁ T₂ : V →ₗ[R] L) :
    AreCompatible ρ T₁ T₂ ↔ ∀ a b : R, IsRelRotaBaxter ρ (a • T₁ + b • T₂) := by
  rfl

/-- Symmetry of compatibility of relative Rota–Baxter operators. -/
theorem AreCompatible.symm {𝒯 : LeibnizTriple.Algebra R L} {ρ : 𝒯.Rep V}
    {T₁ T₂ : V →ₗ[R] L} (h : AreCompatible ρ T₁ T₂) : AreCompatible ρ T₂ T₁ := by
  intro a b
  rw [add_comm]
  exact h b a

/-- The polarized degree-`(2, 1)` compatibility identity for an ordered pair `(S, T)` of relative
Rota–Baxter operators. -/
def IsCompatibilityEq {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V) (S T : V →ₗ[R] L) : Prop :=
  ∀ u v w : V,
    𝒯.triple (S u) (S v) (T w) + 𝒯.triple (S u) (T v) (S w) + 𝒯.triple (T u) (S v) (S w) =
      S (ρ.l (S u) (T v) w + ρ.m (S u) (T w) v + ρ.r (S v) (T w) u) +
        S (ρ.l (T u) (S v) w + ρ.m (T u) (S w) v + ρ.r (T v) (S w) u) +
        T (ρ.l (S u) (S v) w + ρ.m (S u) (S w) v + ρ.r (S v) (S w) u)

/-- Definitional unfolding of `IsCompatibilityEq`. -/
theorem isCompatibilityEq_def {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V) (S T : V →ₗ[R] L) :
    IsCompatibilityEq ρ S T =
      ∀ u v w : V,
        𝒯.triple (S u) (S v) (T w) + 𝒯.triple (S u) (T v) (S w) + 𝒯.triple (T u) (S v) (S w) =
          S (ρ.l (S u) (T v) w + ρ.m (S u) (T w) v + ρ.r (S v) (T w) u) +
            S (ρ.l (T u) (S v) w + ρ.m (T u) (S w) v + ρ.r (T v) (S w) u) +
            T (ρ.l (S u) (S v) w + ρ.m (S u) (S w) v + ρ.r (S v) (S w) u) := by
  rfl

@[simp, grind =]
theorem isCompatibilityEq_iff {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V) (S T : V →ₗ[R] L) :
    IsCompatibilityEq ρ S T ↔
      ∀ u v w : V,
        𝒯.triple (S u) (S v) (T w) + 𝒯.triple (S u) (T v) (S w) + 𝒯.triple (T u) (S v) (S w) =
          S (ρ.l (S u) (T v) w + ρ.m (S u) (T w) v + ρ.r (S v) (T w) u) +
            S (ρ.l (T u) (S v) w + ρ.m (T u) (S w) v + ρ.r (T v) (S w) u) +
            T (ρ.l (S u) (S v) w + ρ.m (S u) (S w) v + ρ.r (S v) (S w) u) := by
  rfl

/-- Symmetric pair of polarized compatibility equations for `(T₁, T₂)` and `(T₂, T₁)`. -/
def IsCompatibilityPair {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V)
    (T₁ T₂ : V →ₗ[R] L) : Prop :=
  IsCompatibilityEq ρ T₁ T₂ ∧ IsCompatibilityEq ρ T₂ T₁

/-- Definitional unfolding of `IsCompatibilityPair`. -/
theorem isCompatibilityPair_def {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V)
    (T₁ T₂ : V →ₗ[R] L) :
    IsCompatibilityPair ρ T₁ T₂ = (IsCompatibilityEq ρ T₁ T₂ ∧ IsCompatibilityEq ρ T₂ T₁) := by
  rfl

@[simp, grind =]
theorem isCompatibilityPair_iff {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V)
    (T₁ T₂ : V →ₗ[R] L) :
    IsCompatibilityPair ρ T₁ T₂ ↔ IsCompatibilityEq ρ T₁ T₂ ∧ IsCompatibilityEq ρ T₂ T₁ := by
  rfl

private def rbDefect {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V)
    (T : V →ₗ[R] L) (u v w : V) : L :=
  𝒯.triple (T u) (T v) (T w) -
    T (ρ.l (T u) (T v) w + ρ.m (T u) (T w) v + ρ.r (T v) (T w) u)

private def compatDefect {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V)
    (S T : V →ₗ[R] L) (u v w : V) : L :=
  𝒯.triple (S u) (S v) (T w) + 𝒯.triple (S u) (T v) (S w) + 𝒯.triple (T u) (S v) (S w) -
    (S (ρ.l (S u) (T v) w + ρ.m (S u) (T w) v + ρ.r (S v) (T w) u) +
      S (ρ.l (T u) (S v) w + ρ.m (T u) (S w) v + ρ.r (T v) (S w) u) +
      T (ρ.l (S u) (S v) w + ρ.m (S u) (S w) v + ρ.r (S v) (S w) u))

private theorem rbDefect_linear_comb {𝒯 : LeibnizTriple.Algebra R L} (ρ : 𝒯.Rep V)
    (T₁ T₂ : V →ₗ[R] L) (a b : R) (u v w : V) :
    rbDefect ρ (a • T₁ + b • T₂) u v w =
      (a * a * a) • rbDefect ρ T₁ u v w + (a * a * b) • compatDefect ρ T₁ T₂ u v w +
        (a * b * b) • compatDefect ρ T₂ T₁ u v w + (b * b * b) • rbDefect ρ T₂ u v w := by
  simp only [rbDefect, compatDefect, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
    smul_sub, smul_add, smul_smul]
  have h1 : a * (b * a) = a * a * b := by ring
  have h2 : b * (a * a) = a * a * b := by ring
  have h3 : a * (a * b) = a * a * b := by ring
  have h4 : b * (a * b) = a * b * b := by ring
  have h5 : b * (b * a) = a * b * b := by ring
  have h6 : a * (b * b) = a * b * b := by ring
  have h7 : a * (a * a) = a * a * a := by ring
  have h8 : b * (b * b) = b * b * b := by ring
  have h9 : a * b * a = a * a * b := by ring
  have h10 : b * a * a = a * a * b := by ring
  have h11 : b * a * b = a * b * b := by ring
  have h12 : b * b * a = a * b * b := by ring
  simp only [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
  abel

/-- Over any commutative ring `R`, if `T₁, T₂` are relative Rota–Baxter operators satisfying both
polarized compatibility equations, then they are compatible. -/
theorem areCompatible_of_isCompatibilityPair {𝒯 : LeibnizTriple.Algebra R L} {ρ : 𝒯.Rep V}
    {T₁ T₂ : V →ₗ[R] L} (h₁ : IsRelRotaBaxter ρ T₁) (h₂ : IsRelRotaBaxter ρ T₂)
    (hc : IsCompatibilityPair ρ T₁ T₂) : AreCompatible ρ T₁ T₂ := by
  intro a b u v w
  have hd : rbDefect ρ (a • T₁ + b • T₂) u v w = 0 := by
    rw [rbDefect_linear_comb]
    have d1 : rbDefect ρ T₁ u v w = 0 := sub_eq_zero.mpr (h₁ u v w)
    have d2 : rbDefect ρ T₂ u v w = 0 := sub_eq_zero.mpr (h₂ u v w)
    have c12 : compatDefect ρ T₁ T₂ u v w = 0 := sub_eq_zero.mpr (hc.1 u v w)
    have c21 : compatDefect ρ T₂ T₁ u v w = 0 := sub_eq_zero.mpr (hc.2 u v w)
    rw [d1, d2, c12, c21]
    simp
  exact sub_eq_zero.mp hd

/-- Over any commutative ring `R` possessing a unit `c` such that `c - 1` is also a unit,
compatible relative Rota–Baxter operators satisfy both polarized compatibility equations. -/
theorem isCompatibilityPair_of_areCompatible_of_exists_unit {𝒯 : LeibnizTriple.Algebra R L}
    {ρ : 𝒯.Rep V} {T₁ T₂ : V →ₗ[R] L}
    (hc : ∃ c : R, IsUnit c ∧ IsUnit (c - 1))
    (h₁ : IsRelRotaBaxter ρ T₁) (h₂ : IsRelRotaBaxter ρ T₂)
    (hcomp : AreCompatible ρ T₁ T₂) : IsCompatibilityPair ρ T₁ T₂ := by
  rcases hc with ⟨c, ⟨uc, rfl⟩, ⟨uc1, huc1⟩⟩
  have hpair : ∀ u v w : V,
      compatDefect ρ T₁ T₂ u v w = 0 ∧ compatDefect ρ T₂ T₁ u v w = 0 := by
    intro u v w
    have d1 : rbDefect ρ T₁ u v w = 0 := sub_eq_zero.mpr (h₁ u v w)
    have d2 : rbDefect ρ T₂ u v w = 0 := sub_eq_zero.mpr (h₂ u v w)
    have h11 : compatDefect ρ T₁ T₂ u v w + compatDefect ρ T₂ T₁ u v w = 0 := by
      have h : rbDefect ρ ((1 : R) • T₁ + (1 : R) • T₂) u v w = 0 :=
        sub_eq_zero.mpr (hcomp 1 1 u v w)
      have heq := rbDefect_linear_comb ρ T₁ T₂ 1 1 u v w
      rw [h, d1, d2] at heq
      simpa using heq.symm
    have h1c : (uc : R) • compatDefect ρ T₁ T₂ u v w +
        ((uc : R) * (uc : R)) • compatDefect ρ T₂ T₁ u v w = 0 := by
      have h : rbDefect ρ ((1 : R) • T₁ + (uc : R) • T₂) u v w = 0 :=
        sub_eq_zero.mpr (hcomp 1 (uc : R) u v w)
      have heq := rbDefect_linear_comb ρ T₁ T₂ 1 (uc : R) u v w
      rw [h, d1, d2] at heq
      simpa [one_mul, mul_one] using heq.symm
    have h1c' : compatDefect ρ T₁ T₂ u v w + (uc : R) • compatDefect ρ T₂ T₁ u v w = 0 := by
      have hmul := congrArg (fun x ↦ ((uc⁻¹ : Rˣ) : R) • x) h1c
      simp only [smul_add, smul_smul, smul_zero] at hmul
      have hinv : ((uc⁻¹ : Rˣ) : R) * (uc : R) = 1 := Units.inv_mul uc
      have hassoc : ((uc⁻¹ : Rˣ) : R) * ((uc : R) * (uc : R)) = (uc : R) := by
        rw [← mul_assoc, hinv, one_mul]
      rwa [hinv, one_smul, hassoc] at hmul
    have hdiff : ((uc : R) - 1) • compatDefect ρ T₂ T₁ u v w = 0 := by
      rw [sub_smul, one_smul]
      calc
        (uc : R) • compatDefect ρ T₂ T₁ u v w - compatDefect ρ T₂ T₁ u v w
          = (compatDefect ρ T₁ T₂ u v w + (uc : R) • compatDefect ρ T₂ T₁ u v w) -
              (compatDefect ρ T₁ T₂ u v w + compatDefect ρ T₂ T₁ u v w) := by abel
        _ = 0 - 0 := by rw [h1c', h11]
        _ = 0 := sub_self 0
    have h21 : compatDefect ρ T₂ T₁ u v w = 0 := by
      have hmul := congrArg (fun x ↦ ((uc1⁻¹ : Rˣ) : R) • x) hdiff
      rw [smul_smul, smul_zero, ← huc1, Units.inv_mul, one_smul] at hmul
      exact hmul
    have h12 : compatDefect ρ T₁ T₂ u v w = 0 := by
      rw [h21, add_zero] at h11
      exact h11
    exact ⟨h12, h21⟩
  exact ⟨fun u v w ↦ sub_eq_zero.mp (hpair u v w).1,
    fun u v w ↦ sub_eq_zero.mp (hpair u v w).2⟩

/-- Over any commutative ring `R`, if `T₁, T₂` are relative Rota–Baxter operators satisfying both
polarized compatibility equations and `T₂` is an `R`-linear equivalence `V ≃ₗ[R] L`, then
`N = T₁ ∘ T₂⁻¹` is a Nijenhuis operator on `𝒯`. -/
theorem isNijenhuis_comp_symm_of_isCompatibilityPair {𝒯 : LeibnizTriple.Algebra R L}
    {ρ : 𝒯.Rep V} (T₁ : V →ₗ[R] L) (T₂ : V ≃ₗ[R] L)
    (h₁ : IsRelRotaBaxter ρ T₁) (h₂ : IsRelRotaBaxter ρ T₂.toLinearMap)
    (hc : IsCompatibilityPair ρ T₁ T₂.toLinearMap) :
    IsNijenhuis 𝒯 (T₁.comp T₂.symm.toLinearMap) := by
  set N : L →ₗ[R] L := T₁.comp T₂.symm.toLinearMap
  have hNT₂ : ∀ v : V, N (T₂ v) = T₁ v := fun v ↦ by
    change T₁ (T₂.symm (T₂ v)) = T₁ v; rw [T₂.symm_apply_apply]
  intro x y z
  set u := T₂.symm x
  set v := T₂.symm y
  set w := T₂.symm z
  have hx : T₂ u = x := T₂.apply_symm_apply x
  have hy : T₂ v = y := T₂.apply_symm_apply y
  have hz : T₂ w = z := T₂.apply_symm_apply z
  rw [← hx, ← hy, ← hz]
  have hN1 : 𝒯.triple (N (T₂ u)) (N (T₂ v)) (N (T₂ w)) =
      N (T₂ (ρ.l (T₁ u) (T₁ v) w + ρ.m (T₁ u) (T₁ w) v + ρ.r (T₁ v) (T₁ w) u)) := by
    rw [hNT₂ u, hNT₂ v, hNT₂ w, hNT₂, h₁ u v w]
  have hinner :
      𝒯.triple (N (T₂ u)) (N (T₂ v)) (T₂ w) + 𝒯.triple (T₂ u) (N (T₂ v)) (N (T₂ w)) +
        𝒯.triple (N (T₂ u)) (T₂ v) (N (T₂ w)) - N (𝒯.triple (N (T₂ u)) (T₂ v) (T₂ w)) -
        N (𝒯.triple (T₂ u) (N (T₂ v)) (T₂ w)) - N (𝒯.triple (T₂ u) (T₂ v) (N (T₂ w))) +
        N (N (𝒯.triple (T₂ u) (T₂ v) (T₂ w))) =
      T₂ (ρ.l (T₁ u) (T₁ v) w + ρ.m (T₁ u) (T₁ w) v + ρ.r (T₁ v) (T₁ w) u) := by
    rw [hNT₂ u, hNT₂ v, hNT₂ w]
    have hc12 := hc.1 u v w
    have hc21 := hc.2 u v w
    have hT2 := h₂ u v w
    simp only [LinearEquiv.coe_toLinearMap] at hc12 hc21 hT2
    have hsum1 :
        𝒯.triple (T₁ u) (T₁ v) (T₂ w) + 𝒯.triple (T₂ u) (T₁ v) (T₁ w) +
          𝒯.triple (T₁ u) (T₂ v) (T₁ w) =
        T₁ (ρ.l (T₁ u) (T₂ v) w + ρ.m (T₁ u) (T₂ w) v + ρ.r (T₁ v) (T₂ w) u) +
          T₁ (ρ.l (T₂ u) (T₁ v) w + ρ.m (T₂ u) (T₁ w) v + ρ.r (T₂ v) (T₁ w) u) +
          T₂ (ρ.l (T₁ u) (T₁ v) w + ρ.m (T₁ u) (T₁ w) v + ρ.r (T₁ v) (T₁ w) u) := by
      rw [← hc12]; abel
    have hsum2 :
        N (𝒯.triple (T₁ u) (T₂ v) (T₂ w)) + N (𝒯.triple (T₂ u) (T₁ v) (T₂ w)) +
          N (𝒯.triple (T₂ u) (T₂ v) (T₁ w)) =
        T₁ (ρ.l (T₂ u) (T₁ v) w + ρ.m (T₂ u) (T₁ w) v + ρ.r (T₂ v) (T₁ w) u) +
          T₁ (ρ.l (T₁ u) (T₂ v) w + ρ.m (T₁ u) (T₂ w) v + ρ.r (T₁ v) (T₂ w) u) +
          N (T₁ (ρ.l (T₂ u) (T₂ v) w + ρ.m (T₂ u) (T₂ w) v + ρ.r (T₂ v) (T₂ w) u)) := by
      have harg :
          𝒯.triple (T₁ u) (T₂ v) (T₂ w) + 𝒯.triple (T₂ u) (T₁ v) (T₂ w) +
            𝒯.triple (T₂ u) (T₂ v) (T₁ w) =
          T₂ (ρ.l (T₂ u) (T₁ v) w + ρ.m (T₂ u) (T₁ w) v + ρ.r (T₂ v) (T₁ w) u) +
            T₂ (ρ.l (T₁ u) (T₂ v) w + ρ.m (T₁ u) (T₂ w) v + ρ.r (T₁ v) (T₂ w) u) +
            T₁ (ρ.l (T₂ u) (T₂ v) w + ρ.m (T₂ u) (T₂ w) v + ρ.r (T₂ v) (T₂ w) u) := by
        rw [← hc21]; abel
      rw [← map_add, ← map_add, harg, map_add, map_add, hNT₂, hNT₂]
    have hsum3 :
        N (N (𝒯.triple (T₂ u) (T₂ v) (T₂ w))) =
          N (T₁ (ρ.l (T₂ u) (T₂ v) w + ρ.m (T₂ u) (T₂ w) v + ρ.r (T₂ v) (T₂ w) u)) := by
      rw [hT2, hNT₂]
    have hrearr :
        𝒯.triple (T₁ u) (T₁ v) (T₂ w) + 𝒯.triple (T₂ u) (T₁ v) (T₁ w) +
            𝒯.triple (T₁ u) (T₂ v) (T₁ w) - N (𝒯.triple (T₁ u) (T₂ v) (T₂ w)) -
            N (𝒯.triple (T₂ u) (T₁ v) (T₂ w)) - N (𝒯.triple (T₂ u) (T₂ v) (T₁ w)) +
            N (N (𝒯.triple (T₂ u) (T₂ v) (T₂ w))) =
          (𝒯.triple (T₁ u) (T₁ v) (T₂ w) + 𝒯.triple (T₂ u) (T₁ v) (T₁ w) +
            𝒯.triple (T₁ u) (T₂ v) (T₁ w)) -
            (N (𝒯.triple (T₁ u) (T₂ v) (T₂ w)) + N (𝒯.triple (T₂ u) (T₁ v) (T₂ w)) +
              N (𝒯.triple (T₂ u) (T₂ v) (T₁ w))) +
            N (N (𝒯.triple (T₂ u) (T₂ v) (T₂ w))) := by abel
    rw [hrearr, hsum1, hsum2, hsum3]
    abel
  rw [hN1, ← hinner]
  simp only [map_add, map_sub]

end Operators

section FieldOperators

variable {F : Type u} {L : Type v} {V : Type w} [Field F]
  [AddCommGroup L] [Module F L] [AddCommGroup V] [Module F V]

/-- Over any field `F` possessing a scalar `c ≠ 0, 1` (i.e. `|F| ≥ 3`), two relative Rota–Baxter
operators `T₁, T₂` are compatible if and only if they satisfy both polarized compatibility
equations. -/
theorem areCompatible_iff_isCompatibilityPair_of_exists_ne_zero_one
    {𝒯 : LeibnizTriple.Algebra F L} {ρ : 𝒯.Rep V}
    {T₁ T₂ : V →ₗ[F] L} (hc : ∃ c : F, c ≠ 0 ∧ c ≠ 1)
    (h₁ : IsRelRotaBaxter ρ T₁) (h₂ : IsRelRotaBaxter ρ T₂) :
    AreCompatible ρ T₁ T₂ ↔ IsCompatibilityPair ρ T₁ T₂ := by
  constructor
  · intro hcomp
    rcases hc with ⟨c, hc0, hc1⟩
    exact isCompatibilityPair_of_areCompatible_of_exists_unit
      ⟨c, isUnit_iff_ne_zero.mpr hc0, isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hc1)⟩
      h₁ h₂ hcomp
  · exact areCompatible_of_isCompatibilityPair h₁ h₂

/-- Over any field `F` with `|F| ≥ 3`, if `T₁` and `T₂` are compatible relative Rota–Baxter
operators and `T₂` is invertible (`V ≃ₗ[F] L`), then `N = T₁ ∘ T₂⁻¹` is a Nijenhuis operator on
`𝒯`. -/
theorem isNijenhuis_comp_symm_of_areCompatible
    {𝒯 : LeibnizTriple.Algebra F L} {ρ : 𝒯.Rep V}
    (T₁ : V →ₗ[F] L) (T₂ : V ≃ₗ[F] L)
    (hc : ∃ c : F, c ≠ 0 ∧ c ≠ 1)
    (h₁ : IsRelRotaBaxter ρ T₁) (h₂ : IsRelRotaBaxter ρ T₂.toLinearMap)
    (hcomp : AreCompatible ρ T₁ T₂.toLinearMap) :
    IsNijenhuis 𝒯 (T₁.comp T₂.symm.toLinearMap) :=
  isNijenhuis_comp_symm_of_isCompatibilityPair T₁ T₂ h₁ h₂
    ((areCompatible_iff_isCompatibilityPair_of_exists_ne_zero_one hc h₁ h₂).mp hcomp)

/-- Symmetric counterpart when `T₁` is invertible over a field `F` with `|F| ≥ 3`:
`N = T₂ ∘ T₁⁻¹` is a Nijenhuis operator on `𝒯`. -/
theorem isNijenhuis_comp_symm_left_of_areCompatible
    {𝒯 : LeibnizTriple.Algebra F L} {ρ : 𝒯.Rep V}
    (T₁ : V ≃ₗ[F] L) (T₂ : V →ₗ[F] L)
    (hc : ∃ c : F, c ≠ 0 ∧ c ≠ 1)
    (h₁ : IsRelRotaBaxter ρ T₁.toLinearMap) (h₂ : IsRelRotaBaxter ρ T₂)
    (hcomp : AreCompatible ρ T₁.toLinearMap T₂) :
    IsNijenhuis 𝒯 (T₂.comp T₁.symm.toLinearMap) :=
  isNijenhuis_comp_symm_of_areCompatible T₂ T₁ hc h₂ h₁ hcomp.symm

end FieldOperators

/-! ### 2-dimensional Leibniz triple system and Rota–Baxter classification -/

section TwoDimExample

variable (R : Type u) [CommRing R]

/-- The 2-dimensional Leibniz triple system on `R × R` with basis `x = (1, 0)`, `y = (0, 1)` and
nonzero products `{x, y, y} = {y, y, y} = x`, i.e.,
`{(u₁, u₂), (v₁, v₂), (w₁, w₂)} = ((u₁ + u₂) * v₂ * w₂, 0)`. -/
def twoDimLTS : LeibnizTriple.Algebra R (R × R) where
  triple :=
    { toFun := fun u ↦
        { toFun := fun v ↦
            { toFun := fun w ↦ ((u.1 + u.2) * v.2 * w.2, 0)
              map_add' := fun _ _ ↦ by ext <;> simp; ring
              map_smul' := fun _ _ ↦ by ext <;> simp; ring }
          map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by ext <;> simp; ring
          map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by ext <;> simp; ring }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by
        ext <;> simp; ring
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by
        ext <;> simp; ring }
  triple_right _ _ _ _ _ := by
    ext
    · simp only [LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add, Prod.fst_sub]; ring
    · simp
  triple_mid _ _ _ _ _ := by
    ext
    · simp only [LinearMap.coe_mk, AddHom.coe_mk, Prod.fst_add, Prod.fst_sub]; ring
    · simp

@[simp, grind =]
theorem twoDimLTS_triple (u v w : R × R) :
    (twoDimLTS R).triple u v w = ((u.1 + u.2) * v.2 * w.2, 0) := by
  rfl

/-- The `2 × 2` linear operator on `R × R` with matrix `[[a₁₁, a₁₂], [a₂₁, a₂₂]]`. -/
def mat2Lin (a₁₁ a₁₂ a₂₁ a₂₂ : R) : (R × R) →ₗ[R] (R × R) where
  toFun p := (a₁₁ * p.1 + a₁₂ * p.2, a₂₁ * p.1 + a₂₂ * p.2)
  map_add' p q := by ext <;> simp <;> ring
  map_smul' c p := by ext <;> simp <;> ring

/-- Definitional unfolding of `mat2Lin`. -/
theorem mat2Lin_def (a₁₁ a₁₂ a₂₁ a₂₂ : R) :
    ⇑(mat2Lin R a₁₁ a₁₂ a₂₁ a₂₂) =
      fun p : R × R ↦ (a₁₁ * p.1 + a₁₂ * p.2, a₂₁ * p.1 + a₂₂ * p.2) := by
  rfl

@[simp]
theorem mat2Lin_apply (a₁₁ a₁₂ a₂₁ a₂₂ : R) (p : R × R) :
    mat2Lin R a₁₁ a₁₂ a₂₁ a₂₂ p = (a₁₁ * p.1 + a₁₂ * p.2, a₂₁ * p.1 + a₂₂ * p.2) := by
  rfl

/-- Every `R`-linear endomorphism of `R × R` has the matrix form `mat2Lin R a₁₁ a₁₂ a₂₁ a₂₂`. -/
theorem linearMap_prod_eq_mat2Lin (P : (R × R) →ₗ[R] (R × R)) :
    P = mat2Lin R (P (1, 0)).1 (P (0, 1)).1 (P (1, 0)).2 (P (0, 1)).2 := by
  apply LinearMap.ext
  rintro ⟨u₁, u₂⟩
  have h : (u₁, u₂) = u₁ • ((1 : R), (0 : R)) + u₂ • ((0 : R), (1 : R)) := by
    ext <;> simp
  conv_lhs => rw [h, map_add, map_smul, map_smul]
  ext <;> simp [mul_comm]

/-- Classification of Rota–Baxter operators on `twoDimLTS F` over any field `F` with
`2 ≠ 0`: `mat2Lin F a₁₁ a₁₂ a₂₁ a₂₂` is Rota–Baxter if and only if either
`(a₂₁ = 0 ∧ a₂₂ = 0)` or `(a₁₁ = 0 ∧ a₂₁ = 0 ∧ a₂₂ = -a₁₂)`. -/
theorem isRotaBaxter_twoDimLTS_iff_of_two_ne_zero {F : Type u} [Field F] (h2 : (2 : F) ≠ 0)
    (a₁₁ a₁₂ a₂₁ a₂₂ : F) :
    IsRotaBaxter (twoDimLTS F) (mat2Lin F a₁₁ a₁₂ a₂₁ a₂₂) ↔
      (a₂₁ = 0 ∧ a₂₂ = 0) ∨ (a₁₁ = 0 ∧ a₂₁ = 0 ∧ a₂₂ = -a₁₂) := by
  constructor
  · intro hRB
    have heq_xxx := hRB (1, 0) (1, 0) (1, 0)
    have heq_xyy := hRB (1, 0) (0, 1) (0, 1)
    have heq_yyy := hRB (0, 1) (0, 1) (0, 1)
    simp only [twoDimLTS_triple, mat2Lin_apply, mul_one, mul_zero, add_zero,
      zero_add] at heq_xxx heq_xyy heq_yyy
    have h_xxx_2 : (0 : F) = a₂₁ * (a₂₁ * a₂₁) := by
      have h := congrArg Prod.snd heq_xxx
      simpa using h
    have ha21 : a₂₁ = 0 := by
      rcases mul_eq_zero.mp h_xxx_2.symm with h0 | h0
      · exact h0
      · exact mul_self_eq_zero.mp h0
    have h_xyy_1 : (a₁₁ + a₂₁) * a₂₂ * a₂₂ =
        a₁₁ * ((a₁₁ + a₂₁) * a₂₂ + (a₁₁ + a₂₁) * a₂₂ + a₂₂ * a₂₂) := by
      simpa using congrArg Prod.fst heq_xyy
    have h_yyy_1 : (a₁₂ + a₂₂) * a₂₂ * a₂₂ =
        a₁₁ * ((a₁₂ + a₂₂) * a₂₂ + (a₁₂ + a₂₂) * a₂₂ + a₂₂ * a₂₂) := by
      simpa using congrArg Prod.fst heq_yyy
    by_cases ha22 : a₂₂ = 0
    · exact Or.inl ⟨ha21, ha22⟩
    · right
      rw [ha21, add_zero] at h_xyy_1
      have hfac : a₂₂ * a₁₁ * (2 * a₁₁) = 0 := by
        have h : a₁₁ * a₂₂ * a₂₂ = a₁₁ * (a₁₁ * a₂₂ + a₁₁ * a₂₂ + a₂₂ * a₂₂) := h_xyy_1
        linear_combination -h
      have ha11 : a₁₁ = 0 := by
        rcases mul_eq_zero.mp hfac with h0 | h0
        · rcases mul_eq_zero.mp h0 with h0' | h0'
          · exact absurd h0' ha22
          · exact h0'
        · rcases mul_eq_zero.mp h0 with h0' | h0'
          · exact absurd h0' h2
          · exact h0'
      rw [ha11, zero_mul] at h_yyy_1
      have hsum2 : a₁₂ + a₂₂ = 0 := by
        have : (a₁₂ + a₂₂) * (a₂₂ * a₂₂) = 0 := by linear_combination h_yyy_1
        rcases mul_eq_zero.mp this with h0 | h0
        · exact h0
        · exact absurd (mul_self_eq_zero.mp h0) ha22
      refine ⟨ha11, ha21, ?_⟩
      linear_combination hsum2
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · intro u v w; ext <;> simp
    · intro u v w
      refine Prod.ext ?_ ?_
      · simp only [twoDimLTS_triple, mat2Lin_apply, zero_mul, zero_add]
        simp only [Prod.snd_add, add_zero, neg_mul]
        ring
      · simp

end TwoDimExample

attribute [nolint defsWithUnderscore]
  AreCompatible IsCompatibilityEq IsCompatibilityPair IsNijenhuis
  IsRelRotaBaxter IsRotaBaxter graphSubmodule liftSemidirect mat2Lin
  nijenhuisLift twoDimLTS

end Papers.arxiv_2210_04589
