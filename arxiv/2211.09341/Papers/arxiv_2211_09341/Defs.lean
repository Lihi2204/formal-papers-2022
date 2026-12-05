module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dor Minzer, Kai Zheng, "Approaching the
   Soundness Barrier: A Near Optimal Analysis of the Cube versus Cube Test", arXiv:2211.09341,
   https://arxiv.org/abs/2211.09341. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.Code.ReedMuller
public import Papers.arxiv_2211_09341.Grassmann
public import Papers.arxiv_2211_09341.InclusionGraphs
public import Papers.arxiv_2211_09341.RubinfeldSudan

import CslibFrontier.Foundations.Data.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions, Affine Polynomial Restrictions, and Schwartz–Zippel Bounds

Defines the main mathematical objects of `arXiv:2211.09341` on canonical `Mathlib` and
`CslibFrontier` carriers, together with affine-chart polynomial equivalences and Schwartz–Zippel
bounds on affine subspaces, planes through a point, and complements of affine lines:

1. `IsDegLeOnAffSubspace`: degree-`≤ d` polynomial functions on an affine subspace, proved
   equivalent (`isDegLeOnAffSubspace_iff_chart`) to membership in `Cslib.Code.reedMuller F k d`
   under any affine coordinate chart `affSubspaceChartEquiv W : (Fin k → F) ≃ W.carrier`.
2. `schwartz_zippel_affSubspace`, `schwartz_zippel_plane_through_point`, and
   `schwartz_zippel_off_line`: exact counting and fractional Schwartz–Zippel bounds.
3. `SubspaceTable`, `CubesTable`, `agreementTestProb` ($\alpha_{k r k}(T)$), `cubeTestPassProb`
   (distinct-cube plane-intersection test), `cubeTestPassProbIndep` ($\alpha_{323}(T)$), and
   `cubeAgreementFrac`.
4. Section 3.1 objects: `gamma`, `cubesThrough`, `cubesWithVal`, `muThrough`, `cubesThroughPair`,
   `cubesWithPairVal`, `muThroughPair`, `seqLineDisagreeProb`, `IsExcellent` (Definition
   `def: excellent`), `lineDisagreeProb` ($p_{x,\sigma}$), and `pluralityFun` ($f_{x,\sigma}$).

## Main definitions

- `Papers.arxiv_2211_09341.IsDegLeOnAffSubspace`
- `Papers.arxiv_2211_09341.SubspaceTable`, `Papers.arxiv_2211_09341.CubesTable`
- `Papers.arxiv_2211_09341.agreementTestProb`, `Papers.arxiv_2211_09341.cubeTestPassProb`,
  `Papers.arxiv_2211_09341.cubeTestPassProbIndep`, `Papers.arxiv_2211_09341.cubeAgreementFrac`
- `Papers.arxiv_2211_09341.IsExcellent`, `Papers.arxiv_2211_09341.pluralityFun`

## Main results

- `Papers.arxiv_2211_09341.isDegLeOnAffSubspace_iff_chart`
- `Papers.arxiv_2211_09341.schwartz_zippel_affSubspace`
- `Papers.arxiv_2211_09341.schwartz_zippel_plane_through_point`
- `Papers.arxiv_2211_09341.schwartz_zippel_off_line`
- `Papers.arxiv_2211_09341.cubeTestPassProbIndep_le_cubeTestPassProb_add`
-/

public section

namespace Papers.arxiv_2211_09341

open Finset Module MvPolynomial

/-! ### 1. Degree-`≤ d` Functions on Affine Subspaces and Affine Charts -/

section AffinePolynomials

variable {F : Type*} [Field F]

/-- A function `f : W → F` on an affine subspace `W` of `Fin n → F` has degree at most `d` if it
is the restriction of a multivariate polynomial `P : MvPolynomial (Fin n) F` of total degree
at most `d`. -/
def IsDegLeOnAffSubspace {n : ℕ} (W : AffineSubspace F (Fin n → F)) (d : ℕ) (f : W → F) : Prop :=
  ∃ P : MvPolynomial (Fin n) F, P.totalDegree ≤ d ∧ ∀ x : W, MvPolynomial.eval x.1 P = f x

/-- Characterization of `IsDegLeOnAffSubspace` via an ambient multivariate polynomial. -/
theorem isDegLeOnAffSubspace_iff {n : ℕ} (W : AffineSubspace F (Fin n → F)) (d : ℕ)
    (f : W → F) :
    IsDegLeOnAffSubspace W d f ↔
      ∃ P : MvPolynomial (Fin n) F, P.totalDegree ≤ d ∧ ∀ x : W, MvPolynomial.eval x.1 P = f x := by
  rfl

/-- Restriction of a Reed–Muller codeword to any affine subspace has degree at most `d`. -/
theorem IsDegLeOnAffSubspace.of_reedMuller {n d : ℕ} {g : (Fin n → F) → F}
    (hg : g ∈ Cslib.Code.reedMuller F n d) (W : AffineSubspace F (Fin n → F)) :
    IsDegLeOnAffSubspace W d (fun x : W ↦ g x.1) := by
  obtain ⟨P, hPdeg, hPeval⟩ := Cslib.Code.mem_reedMuller.mp hg
  exact ⟨P, hPdeg, fun x ↦ congrFun hPeval x.1⟩

/-- Restricting a degree-`≤ d` function from `W₂` to a sub-subspace `W₁ ≤ W₂` preserves degree. -/
theorem IsDegLeOnAffSubspace.mono_subspace {n d : ℕ} {W₁ W₂ : AffineSubspace F (Fin n → F)}
    (hle : W₁ ≤ W₂) {f : W₂ → F} (hf : IsDegLeOnAffSubspace W₂ d f) :
    IsDegLeOnAffSubspace W₁ d (fun x : W₁ ↦ f ⟨x.1, hle x.2⟩) := by
  obtain ⟨P, hPdeg, hPeval⟩ := hf
  exact ⟨P, hPdeg, fun x ↦ hPeval ⟨x.1, hle x.2⟩⟩

/-- The difference of two degree-`≤ d` functions on `W` has degree at most `d`. -/
theorem IsDegLeOnAffSubspace.sub {n d : ℕ} {W : AffineSubspace F (Fin n → F)}
    {f₁ f₂ : W → F} (hf₁ : IsDegLeOnAffSubspace W d f₁) (hf₂ : IsDegLeOnAffSubspace W d f₂) :
    IsDegLeOnAffSubspace W d (fun x ↦ f₁ x - f₂ x) := by
  obtain ⟨P₁, h1, he1⟩ := hf₁
  obtain ⟨P₂, h2, he2⟩ := hf₂
  exact ⟨P₁ - P₂, (MvPolynomial.totalDegree_sub P₁ P₂).trans (max_le h1 h2),
    fun x ↦ by simp [he1 x, he2 x]⟩

/-- Total degree of a finite sum of multivariate polynomials is bounded by the uniform bound on
its summands. -/
private lemma totalDegree_sum_le {ι σ : Type*} (s : Finset ι) (f : ι → MvPolynomial σ F) (d : ℕ)
    (h : ∀ i ∈ s, (f i).totalDegree ≤ d) : (∑ i ∈ s, f i).totalDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (h a (Finset.mem_insert_self _ _)) (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)))

/-- Total degree of a finite product of multivariate polynomials is at most the sum of their total
degrees. -/
private lemma totalDegree_prod_le {ι σ : Type*} (s : Finset ι) (f : ι → MvPolynomial σ F) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

/-- Evaluating `MvPolynomial.bind₁ L P` at `x` equals evaluating `P` at `j ↦ eval x (L j)`. -/
private lemma eval_bind₁_eq {σ τ : Type*} (x : τ → F) (L : σ → MvPolynomial τ F)
    (P : MvPolynomial σ F) :
    MvPolynomial.eval x (MvPolynomial.bind₁ L P) =
      MvPolynomial.eval (fun j ↦ MvPolynomial.eval x (L j)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, hp]

/-- Composing a polynomial of total degree `≤ d` with affine-linear polynomials (`totalDegree ≤ 1`)
produces a polynomial of total degree `≤ d`. -/
private lemma totalDegree_bind₁_le_of_le_one {σ τ : Type*}
    (L : σ → MvPolynomial τ F) (hL : ∀ j, (L j).totalDegree ≤ 1)
    (P : MvPolynomial σ F) :
    (MvPolynomial.bind₁ L P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine totalDegree_sum_le P.support _ P.totalDegree fun s hs ↦ ?_
  rw [MvPolynomial.bind₁_monomial]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  have hprod : (s.prod fun j e ↦ L j ^ e).totalDegree ≤ s.sum fun _ e ↦ e := by
    rw [Finsupp.prod, Finsupp.sum]
    refine (totalDegree_prod_le s.support _).trans ?_
    refine Finset.sum_le_sum fun j _ ↦ ?_
    exact (MvPolynomial.totalDegree_pow _ _).trans
      (by simpa using Nat.mul_le_mul_left (s j) (hL j))
  exact hprod.trans (MvPolynomial.le_totalDegree hs)

/-- Canonical affine chart `(Fin k → F) →ᵃ[F] (Fin n → F)` parametrizing a `k`-dimensional affine
subspace `W : AffSubspace F (Fin n → F) k`, built from `W.nonempty.choose` and a basis of
`W.carrier.direction`. -/
noncomputable def affSubspaceChart {n k : ℕ} (W : AffSubspace F (Fin n → F) k) :
    (Fin k → F) →ᵃ[F] (Fin n → F) :=
  let x₀ : Fin n → F := W.nonempty.choose
  let b : Module.Basis (Fin k) F W.carrier.direction :=
    Module.finBasisOfFinrankEq F W.carrier.direction W.direction_finrank_eq
  let lin : (Fin k → F) →ₗ[F] (Fin n → F) :=
    W.carrier.direction.subtype.comp b.equivFun.symm.toLinearMap
  { toFun := fun t ↦ x₀ + lin t
    linear := lin
    map_vadd' := fun p v ↦ by
      simp only [vadd_eq_add, map_add]
      abel }

/-- Bijection `(Fin k → F) ≃ W.carrier` induced by `affSubspaceChart W`. -/
noncomputable def affSubspaceChartEquiv {n k : ℕ} (W : AffSubspace F (Fin n → F) k) :
    (Fin k → F) ≃ W.carrier :=
  let x₀ : Fin n → F := W.nonempty.choose
  let hx₀ : x₀ ∈ W.carrier := W.nonempty.choose_spec
  let b : Module.Basis (Fin k) F W.carrier.direction :=
    Module.finBasisOfFinrankEq F W.carrier.direction W.direction_finrank_eq
  { toFun := fun t ↦ ⟨x₀ + (b.equivFun.symm t).1, by
      have h := AffineSubspace.vadd_mem_of_mem_direction (b.equivFun.symm t).2 hx₀
      simpa [vadd_eq_add, add_comm] using h⟩
    invFun := fun y ↦ b.equivFun ⟨y.1 - x₀, AffineSubspace.vsub_mem_direction y.2 hx₀⟩
    left_inv := fun t ↦ by
      dsimp only
      have hsub : x₀ + (b.equivFun.symm t).1 - x₀ = (b.equivFun.symm t).1 :=
        add_sub_cancel_left x₀ _
      have hsub' : (⟨x₀ + (b.equivFun.symm t).1 - x₀,
          AffineSubspace.vsub_mem_direction
            (by
              have h := AffineSubspace.vadd_mem_of_mem_direction (b.equivFun.symm t).2 hx₀
              simpa [vadd_eq_add, add_comm] using h) hx₀⟩ : W.carrier.direction) =
          b.equivFun.symm t := Subtype.ext hsub
      rw [hsub', LinearEquiv.apply_symm_apply]
    right_inv := fun y ↦ Subtype.ext <| by
      simp only [LinearEquiv.symm_apply_apply]
      exact add_sub_cancel x₀ y.1 }

/-- **Coordinate invariance of polynomial degree on an affine subspace**: a function
`f : W.carrier → F` has degree `≤ d` (in the ambient restriction sense `IsDegLeOnAffSubspace`) if
and only if its pullback along `affSubspaceChartEquiv W` lies in `Cslib.Code.reedMuller F k d`. -/
theorem isDegLeOnAffSubspace_iff_chart {n k d : ℕ} (W : AffSubspace F (Fin n → F) k)
    (f : W.carrier → F) :
    IsDegLeOnAffSubspace W.carrier d f ↔
      (fun t : Fin k → F ↦ f (affSubspaceChartEquiv W t)) ∈ Cslib.Code.reedMuller F k d := by
  classical
  let x₀ : Fin n → F := W.nonempty.choose
  let hx₀ : x₀ ∈ W.carrier := W.nonempty.choose_spec
  let b : Module.Basis (Fin k) F W.carrier.direction :=
    Module.finBasisOfFinrankEq F W.carrier.direction W.direction_finrank_eq
  let lin : (Fin k → F) →ₗ[F] (Fin n → F) :=
    W.carrier.direction.subtype.comp b.equivFun.symm.toLinearMap
  have hchart_val : ∀ t : Fin k → F, (affSubspaceChartEquiv W t).1 = x₀ + lin t :=
    fun _ ↦ rfl
  constructor
  · rintro ⟨P, hPdeg, hPeval⟩
    rw [Cslib.Code.mem_reedMuller]
    let L : Fin n → MvPolynomial (Fin k) F := fun j ↦
      MvPolynomial.C (x₀ j) + ∑ i : Fin k, MvPolynomial.C (lin (Pi.single i 1) j) * MvPolynomial.X i
    have hL_deg : ∀ j : Fin n, (L j).totalDegree ≤ 1 := fun j ↦ by
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
      refine totalDegree_sum_le Finset.univ _ 1 fun i _ ↦ ?_
      exact (MvPolynomial.totalDegree_mul _ _).trans
        (by rw [MvPolynomial.totalDegree_C, zero_add]; exact (MvPolynomial.totalDegree_X i).le)
    refine ⟨MvPolynomial.bind₁ L P, (totalDegree_bind₁_le_of_le_one L hL_deg P).trans hPdeg, ?_⟩
    funext t
    rw [eval_bind₁_eq]
    have heval_L : ∀ j : Fin n, MvPolynomial.eval t (L j) = (affSubspaceChartEquiv W t).1 j := by
      intro j
      rw [hchart_val t]
      simp only [L, map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
        Pi.add_apply]
      congr 1
      have ht_sum : t = ∑ i : Fin k, t i • Pi.single i (1 : F) := by
        ext r; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [ht_sum, map_sum]
      simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have hfun : (fun j ↦ MvPolynomial.eval t (L j)) = (affSubspaceChartEquiv W t).1 :=
      funext heval_L
    rw [hfun, hPeval]
  · intro hmem
    rw [Cslib.Code.mem_reedMuller] at hmem
    obtain ⟨Q, hQdeg, hQeval⟩ := hmem
    -- Construct a linear left inverse `ψ : (Fin n → F) →ₗ[F] (Fin k → F)` to `lin`
    obtain ⟨K, hK⟩ := Submodule.exists_isCompl W.carrier.direction
    let proj : (Fin n → F) →ₗ[F] W.carrier.direction :=
      W.carrier.direction.projectionOnto K hK
    let ψ : (Fin n → F) →ₗ[F] (Fin k → F) := b.equivFun.toLinearMap.comp proj
    have hψ_left : ∀ v : W.carrier.direction, ψ v.1 = b.equivFun v := fun v ↦ by
      simp only [ψ, LinearMap.comp_apply, proj]
      have h1 : W.carrier.direction.projectionOnto K hK v.1 = v :=
        Submodule.projectionOnto_apply_left hK v
      rw [h1]; rfl
    let M : Fin k → MvPolynomial (Fin n) F := fun i ↦
      ∑ j : Fin n, MvPolynomial.C (ψ (Pi.single j 1) i) *
        (MvPolynomial.X j - MvPolynomial.C (x₀ j))
    have hM_deg : ∀ i : Fin k, (M i).totalDegree ≤ 1 := fun i ↦ by
      refine totalDegree_sum_le Finset.univ _ 1 fun j _ ↦ ?_
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact (MvPolynomial.totalDegree_sub _ _).trans
        (max_le (MvPolynomial.totalDegree_X j).le (by simp))
    refine ⟨MvPolynomial.bind₁ M Q, (totalDegree_bind₁_le_of_le_one M hM_deg Q).trans hQdeg, ?_⟩
    intro y
    rw [eval_bind₁_eq]
    have heval_M : ∀ i : Fin k,
        MvPolynomial.eval y.1 (M i) = (affSubspaceChartEquiv W).symm y i := by
      intro i
      simp only [M, map_sum, map_mul, map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X]
      have hdiff : y.1 - x₀ = ∑ j : Fin n, (y.1 j - x₀ j) • Pi.single j (1 : F) := by
        ext r; simp [Finset.sum_apply, Pi.single_apply]
      have hψy : ψ (y.1 - x₀) i =
          ∑ j : Fin n, ψ (Pi.single j 1) i * (y.1 j - x₀ j) := by
        conv_lhs => rw [hdiff, map_sum]
        simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      rw [← hψy]
      have hmem_dir : y.1 - x₀ ∈ W.carrier.direction := AffineSubspace.vsub_mem_direction y.2 hx₀
      have := hψ_left ⟨y.1 - x₀, hmem_dir⟩
      exact congrFun this i
    have hfun : (fun i ↦ MvPolynomial.eval y.1 (M i)) = (affSubspaceChartEquiv W).symm y :=
      funext heval_M
    rw [hfun]
    have hq := congrFun hQeval ((affSubspaceChartEquiv W).symm y)
    simpa only [Equiv.apply_symm_apply] using hq

/-! ### 2. Schwartz–Zippel Bounds on Affine Subspaces, Planes, and Line Complements -/

/-- **Counting Schwartz–Zippel on an affine `k`-subspace**: two distinct degree-`≤ d` functions
`f₁ ≠ f₂` on `W : AffSubspace F (Fin n → F) k` satisfy `#agree * q ≤ d * q^k`. -/
theorem schwartz_zippel_affSubspace [Fintype F] [DecidableEq F] {n k d : ℕ}
    (W : AffSubspace F (Fin n → F) k) [Fintype W.carrier] {f₁ f₂ : W.carrier → F}
    (hf₁ : IsDegLeOnAffSubspace W.carrier d f₁) (hf₂ : IsDegLeOnAffSubspace W.carrier d f₂)
    (hne : f₁ ≠ f₂) :
    #(Finset.univ.filter fun x : W.carrier ↦ f₁ x = f₂ x) * Fintype.card F ≤
      d * Fintype.card F ^ k := by
  classical
  have hsub := (isDegLeOnAffSubspace_iff_chart W (fun x ↦ f₁ x - f₂ x)).mp (hf₁.sub hf₂)
  obtain ⟨Q, hQdeg, hQeval⟩ := Cslib.Code.mem_reedMuller.mp hsub
  have hQne : Q ≠ 0 := by
    intro h0
    apply hne
    funext x
    have ht := congrFun hQeval ((affSubspaceChartEquiv W).symm x)
    simp only [h0, map_zero, Equiv.apply_symm_apply] at ht
    exact sub_eq_zero.mp ht.symm
  have hsz := MvPolynomial.card_filter_eval_eq_zero_mul_card_le hQne hQdeg
  have hcard_eq : #(Finset.univ.filter fun x : W.carrier ↦ f₁ x = f₂ x) =
      #(Finset.univ.filter fun t : Fin k → F ↦ MvPolynomial.eval t Q = 0) := by
    refine Finset.card_bij (fun x _ ↦ (affSubspaceChartEquiv W).symm x)
      (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ (affSubspaceChartEquiv W).symm.injective h)
      (fun t ht ↦ ⟨affSubspaceChartEquiv W t, ?_, Equiv.symm_apply_apply _ t⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have ht := congrFun hQeval ((affSubspaceChartEquiv W).symm x)
      simp only [Equiv.apply_symm_apply] at ht
      rw [ht, hx, sub_self]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      have hev := congrFun hQeval t
      rw [ht] at hev
      exact sub_eq_zero.mp hev.symm
  rw [hcard_eq]
  exact hsz

/-- **Fractional Schwartz–Zippel on an affine `k`-subspace**: two distinct degree-`≤ d` functions
on `W : AffSubspace F (Fin n → F) k` agree on at most a `d / q` fraction of `W`. -/
theorem schwartz_zippel_affSubspace_frac [Fintype F] [DecidableEq F] {n k d : ℕ}
    (W : AffSubspace F (Fin n → F) k) [Fintype W.carrier] {f₁ f₂ : W.carrier → F}
    (hf₁ : IsDegLeOnAffSubspace W.carrier d f₁) (hf₂ : IsDegLeOnAffSubspace W.carrier d f₂)
    (hne : f₁ ≠ f₂) :
    (#(Finset.univ.filter fun x : W.carrier ↦ f₁ x = f₂ x) : ℝ) /
        (Fintype.card W.carrier : ℝ) ≤ (d : ℝ) / (Fintype.card F : ℝ) := by
  classical
  have hsz := schwartz_zippel_affSubspace W hf₁ hf₂ hne
  have hcardW : Fintype.card W.carrier = Fintype.card F ^ k := by
    simpa [Nat.card_eq_fintype_card] using natCard_affSubspace_points W
  have hqpos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos (α := F)
  have hWpos : (0 : ℝ) < (Fintype.card W.carrier : ℝ) := by
    rw [hcardW]; positivity
  rw [div_le_div_iff₀ hWpos hqpos, hcardW]
  have hszR : (#(Finset.univ.filter fun x : W.carrier ↦ f₁ x = f₂ x) : ℝ) *
      (Fintype.card F : ℝ) ≤ (d : ℝ) * (Fintype.card F : ℝ) ^ k := by
    have hsz' : #(Finset.univ.filter fun x : W.carrier ↦ f₁ x = f₂ x) * Fintype.card F ≤
        d * Fintype.card F ^ k := by convert hsz using 3
    exact_mod_cast hsz'
  simpa [Nat.cast_pow] using hszR

/-- **Schwartz–Zippel for planes through a point inside a cube** (used in Lemma `lm: pass dxsig`,
`main4.tex:671`): given a cube `C`, a point `x ∈ C`, and two distinct degree-`≤ d` functions
`f₁ ≠ f₂` on `C` with `d ≤ q`, at most a `d / q` fraction of the planes `P ⊆ C` containing `x`
satisfy `f₁|_P = f₂|_P`. -/
theorem schwartz_zippel_plane_through_point [Fintype F] {n d : ℕ}
    (hd : d ≤ Fintype.card F) (C : AffSubspace F (Fin n → F) 3) (x : Fin n → F)
    (hx : x ∈ C.carrier) {f₁ f₂ : C.carrier → F}
    (hf₁ : IsDegLeOnAffSubspace C.carrier d f₁) (hf₂ : IsDegLeOnAffSubspace C.carrier d f₂)
    (hne : f₁ ≠ f₂)
    [Fintype {P : AffSubspace F (Fin n → F) 2 // x ∈ P.carrier ∧ P.carrier ≤ C.carrier}]
    [DecidablePred fun P :
        {P : AffSubspace F (Fin n → F) 2 // x ∈ P.carrier ∧ P.carrier ≤ C.carrier} ↦
        ∀ (y : Fin n → F) (hy : y ∈ P.1.carrier), f₁ ⟨y, P.2.2 hy⟩ = f₂ ⟨y, P.2.2 hy⟩] :
    (#(Finset.univ.filter fun
        P : {P : AffSubspace F (Fin n → F) 2 // x ∈ P.carrier ∧ P.carrier ≤ C.carrier} ↦
          ∀ (y : Fin n → F) (hy : y ∈ P.1.carrier), f₁ ⟨y, P.2.2 hy⟩ = f₂ ⟨y, P.2.2 hy⟩) : ℝ) /
      (Fintype.card {P : AffSubspace F (Fin n → F) 2 // x ∈ P.carrier ∧ P.carrier ≤ C.carrier} :
        ℝ) ≤ (d : ℝ) / (Fintype.card F : ℝ) := by
  classical
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  set Planes := {P : AffSubspace F (Fin n → F) 2 // x ∈ P.carrier ∧ P.carrier ≤ C.carrier}
  set GoodP := Finset.univ.filter fun P : Planes ↦
    ∀ (y : Fin n → F) (hy : y ∈ P.1.carrier), f₁ ⟨y, P.2.2 hy⟩ = f₂ ⟨y, P.2.2 hy⟩
  -- Count `|Planes| = q^2 + q + 1` via `affThroughEquivLin x`
  have hcardP : Fintype.card Planes = qNum q 3 := by
    let e : Planes ≃ {L : LinSubspace F (Fin n → F) 2 // L.carrier ≤ C.carrier.direction} :=
      { toFun := fun P ↦ ⟨⟨P.1.carrier.direction, P.1.direction_finrank_eq⟩,
          AffineSubspace.direction_le P.2.2⟩
        invFun := fun L ↦
          ⟨⟨AffineSubspace.mk' x L.1.carrier, ⟨x, AffineSubspace.self_mem_mk' _ _⟩, by
              rw [AffineSubspace.direction_mk', L.1.finrank_eq]⟩,
            AffineSubspace.self_mem_mk' _ _,
            by
              intro y hy
              rw [AffineSubspace.mem_mk'] at hy
              have hadd := AffineSubspace.vadd_mem_of_mem_direction (L.2 hy) hx
              simpa using hadd⟩
        left_inv := fun P ↦ Subtype.ext <| AffSubspace.ext (AffineSubspace.mk'_eq P.2.1)
        right_inv := fun L ↦ Subtype.ext <| LinSubspace.ext (AffineSubspace.direction_mk' _ _) }
    rw [Fintype.card_congr e, Fintype.card_subtype]
    simpa [C.direction_finrank_eq] using
      card_linSubspace_below_pred (F := F) (V := Fin n → F) (k := 3) (by omega)
        ⟨C.carrier.direction, C.direction_finrank_eq⟩
  have hPposR : (0 : ℝ) < (Fintype.card Planes : ℝ) := by
    rw [hcardP]; exact_mod_cast qNum_pos (q := q) (m := 3) (by omega)
  have hqposR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  suffices h : (GoodP.card : ℝ) / (Fintype.card Planes : ℝ) ≤ (d : ℝ) / (q : ℝ) by
    dsimp only [GoodP, Planes] at h
    convert h
  by_cases hx_eq : f₁ ⟨x, hx⟩ = f₂ ⟨x, hx⟩
  · -- Double count pairs `(P, y)` with `P ∈ GoodP`, `y ∈ P \ {x}`, and `f₁ y = f₂ y`
    set Pts := {y : C.carrier // y.1 ≠ x}
    set AgreePts := Finset.univ.filter fun y : Pts ↦ f₁ y.1 = f₂ y.1
    have hP_deg : ∀ P : Planes, #(Finset.univ.filter fun y : Pts ↦ y.1.1 ∈ P.1.carrier) =
        q ^ 2 - 1 := fun P ↦ by
      have hcard_all : Fintype.card P.1.carrier = q ^ 2 := by
        simpa [Nat.card_eq_fintype_card] using natCard_affSubspace_points P.1
      let e : {y : Pts // y.1.1 ∈ P.1.carrier} ≃ {z : P.1.carrier // z.1 ≠ x} :=
        { toFun := fun y ↦ ⟨⟨y.1.1.1, y.2⟩, y.1.2⟩
          invFun := fun z ↦ ⟨⟨⟨z.1.1, P.2.2 z.1.2⟩, z.2⟩, z.1.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [show #(Finset.univ.filter fun y : Pts ↦ y.1.1 ∈ P.1.carrier) =
          Fintype.card {y : Pts // y.1.1 ∈ P.1.carrier} from (Fintype.card_subtype _).symm,
        Fintype.card_congr e]
      have hcompl := Fintype.card_subtype_compl (fun z : P.1.carrier ↦ z.1 = x)
      have hsing : Fintype.card {z : P.1.carrier // z.1 = x} = 1 :=
        Fintype.card_eq_one_iff.mpr ⟨⟨⟨x, P.2.1⟩, rfl⟩, fun ⟨⟨z, _⟩, hz⟩ ↦
          Subtype.ext (Subtype.ext hz)⟩
      rw [hcompl, hcard_all, hsing]
    have hy_deg : ∀ y : Pts, #(Finset.univ.filter fun P : Planes ↦ y.1.1 ∈ P.1.carrier) =
        q + 1 := fun y ↦ by
      -- Planes in `C` containing `x` and `y` biject with 2-subspaces of `C.dir` containing
      -- `span{y-x}`
      let L : LinSubspace F C.carrier.direction 1 :=
        ⟨Submodule.span F {(⟨y.1.1 - x, AffineSubspace.vsub_mem_direction y.1.2 hx⟩ :
          C.carrier.direction)},
          finrank_span_singleton (fun h0 ↦ y.2 (sub_eq_zero.mp (congrArg Subtype.val h0)))⟩
      let e : {P : Planes // y.1.1 ∈ P.1.carrier} ≃
          {W : LinSubspace F C.carrier.direction 2 // L.carrier ≤ W.carrier} :=
        { toFun := fun P ↦
            ⟨⟨P.1.1.carrier.direction.comap C.carrier.direction.subtype, by
                have hle := AffineSubspace.direction_le P.1.2.2
                rw [(Submodule.comapSubtypeEquivOfLe hle).finrank_eq,
                  P.1.1.direction_finrank_eq]⟩,
              Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
                (AffineSubspace.vsub_mem_direction P.2 P.1.2.1))⟩
          invFun := fun W ↦
            let Wdir : Submodule F (Fin n → F) := W.1.carrier.map C.carrier.direction.subtype
            have hWdim : Module.finrank F Wdir = 2 := by
              rw [← (Submodule.equivMapOfInjective C.carrier.direction.subtype
                C.carrier.direction.injective_subtype W.1.carrier).finrank_eq, W.1.finrank_eq]
            ⟨⟨⟨AffineSubspace.mk' x Wdir, ⟨x, AffineSubspace.self_mem_mk' _ _⟩, by
                rw [AffineSubspace.direction_mk', hWdim]⟩,
              AffineSubspace.self_mem_mk' _ _,
              by
                rw [← AffineSubspace.mk'_eq hx]
                intro z hz
                rw [AffineSubspace.mem_mk'] at hz ⊢
                exact Submodule.map_subtype_le _ _ hz⟩,
              by
                rw [AffineSubspace.mem_mk']
                exact ⟨⟨y.1.1 - x, AffineSubspace.vsub_mem_direction y.1.2 hx⟩,
                  W.2 (Submodule.subset_span (Set.mem_singleton _)), rfl⟩⟩
          left_inv := fun P ↦ Subtype.ext <| Subtype.ext <| AffSubspace.ext <| by
            dsimp only
            rw [← AffineSubspace.mk'_eq P.1.2.1]
            congr 1
            rw [AffineSubspace.direction_mk']
            exact Submodule.map_comap_eq_of_le (f := C.carrier.direction.subtype)
              (by simpa [Submodule.range_subtype] using AffineSubspace.direction_le P.1.2.2)
          right_inv := fun W ↦ Subtype.ext <| LinSubspace.ext <| by
            dsimp only
            rw [AffineSubspace.direction_mk']
            exact Submodule.comap_map_eq_of_injective C.carrier.direction.injective_subtype _ }
      rw [show #(Finset.univ.filter fun P : Planes ↦ y.1.1 ∈ P.1.carrier) =
          Fintype.card {P : Planes // y.1.1 ∈ P.1.carrier} from (Fintype.card_subtype _).symm,
        Fintype.card_congr e, Fintype.card_subtype]
      have hcnt := card_linSubspace_above_pred (F := F) (V := C.carrier.direction) (k := 2)
        (by omega) L
      rw [C.direction_finrank_eq, show 3 - (2 - 1) = 2 by rfl, qNum_two, add_comm] at hcnt
      exact hcnt
    have hdouble : GoodP.card * (q ^ 2 - 1) ≤ (q + 1) * AgreePts.card := by
      have hL : GoodP.card * (q ^ 2 - 1) =
          ∑ P ∈ GoodP, #(Finset.univ.filter fun y : Pts ↦ y.1.1 ∈ P.1.carrier) := by
        simp_rw [hP_deg, Finset.sum_const, smul_eq_mul]
      have hle1 : ∑ P ∈ GoodP, #(Finset.univ.filter fun y : Pts ↦ y.1.1 ∈ P.1.carrier) ≤
          ∑ P ∈ GoodP, #(AgreePts.filter fun y : Pts ↦ y.1.1 ∈ P.1.carrier) := by
        refine Finset.sum_le_sum fun P hP ↦ Finset.card_le_card fun y hy ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, GoodP, AgreePts] at hP hy ⊢
        exact ⟨hP y.1.1 hy, hy⟩
      have hle2 : ∑ P ∈ GoodP, #(AgreePts.filter fun y : Pts ↦ y.1.1 ∈ P.1.carrier) ≤
          ∑ P : Planes, #(AgreePts.filter fun y : Pts ↦ y.1.1 ∈ P.1.carrier) :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      have hR : ∑ P : Planes, #(AgreePts.filter fun y : Pts ↦ y.1.1 ∈ P.1.carrier) =
          (q + 1) * AgreePts.card := by
        simp_rw [Finset.card_filter]
        rw [Finset.sum_comm]
        have hinner : ∀ y ∈ AgreePts, (∑ P : Planes, if y.1.1 ∈ P.1.carrier then 1 else 0) =
            q + 1 := fun y _ ↦ by
          rw [← Finset.card_filter]; exact hy_deg y
        rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_comm]
      omega
    have hAgree_le : AgreePts.card + 1 ≤ d * q ^ 2 := by
      have hsz := schwartz_zippel_affSubspace C hf₁ hf₂ hne
      have hsz' : #(Finset.univ.filter fun y : C.carrier ↦ f₁ y = f₂ y) ≤ d * q ^ 2 := by
        have h1 : #(Finset.univ.filter fun y : C.carrier ↦ f₁ y = f₂ y) * q ≤ d * q ^ 3 := by
          convert hsz using 3
        have h2 : d * q ^ 3 = (d * q ^ 2) * q := by ring
        rw [h2] at h1
        exact Nat.le_of_mul_le_mul_right h1 (by omega)
      have hpart : #(Finset.univ.filter fun y : C.carrier ↦ f₁ y = f₂ y) = AgreePts.card + 1 := by
        have hxmem : (⟨x, hx⟩ : C.carrier) ∈
            Finset.univ.filter fun y : C.carrier ↦ f₁ y = f₂ y := by
          simp [hx_eq]
        rw [← Finset.card_erase_add_one hxmem]
        congr 1
        refine Finset.card_bij (fun y hy ↦ ⟨y, fun h ↦ by
            have := (Finset.mem_erase.mp hy).1
            exact this (Subtype.ext h)⟩)
          (fun y hy ↦ by
            simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, AgreePts]
              at hy ⊢
            exact hy.2)
          (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun y hy ↦ ⟨y.1, by
            simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, AgreePts]
              at hy ⊢
            exact ⟨fun h ↦ y.2 (congrArg Subtype.val h), hy⟩, rfl⟩)
      omega
    -- Combine: `GoodP.card * (q^2 - 1) ≤ (q + 1) * (d * q^2 - 1)` and `(q^2 - 1)*(q^2+q+1) =
    -- (q+1)*(q^3-1)`
    rw [div_le_div_iff₀ hPposR hqposR, hcardP, qNum_three]
    have hdoubleR : (GoodP.card : ℝ) * ((q : ℝ) ^ 2 - 1) ≤ ((q : ℝ) + 1) * (AgreePts.card : ℝ) := by
      have hq2 : 1 ≤ q ^ 2 := by nlinarith
      have hR : ((GoodP.card * (q ^ 2 - 1) : ℕ) : ℝ) ≤ (((q + 1) * AgreePts.card : ℕ) : ℝ) := by
        exact_mod_cast hdouble
      simpa [Nat.cast_mul, Nat.cast_sub hq2, Nat.cast_add] using hR
    have hAgreeR : (AgreePts.card : ℝ) + 1 ≤ (d : ℝ) * (q : ℝ) ^ 2 := by exact_mod_cast hAgree_le
    have hdR : (d : ℝ) ≤ (q : ℝ) := by exact_mod_cast hd
    have hq2pos : (0 : ℝ) < (q : ℝ) ^ 2 - 1 := by
      have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      nlinarith
    have hkey : ((GoodP.card : ℝ) * (q : ℝ)) * ((q : ℝ) ^ 2 - 1) ≤
        ((d : ℝ) * ((q : ℝ) ^ 2 + (q : ℝ) + 1)) * ((q : ℝ) ^ 2 - 1) := by
      nlinarith
    push_cast
    nlinarith
  · -- If `f₁ x ≠ f₂ x`, then `GoodP = ∅`!
    have hGood0 : GoodP = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro P hP
      simp only [GoodP, Finset.mem_filter, Finset.mem_univ, true_and] at hP
      exact hx_eq (hP x P.2.1)
    change (GoodP.card : ℝ) / (Fintype.card Planes : ℝ) ≤ (d : ℝ) / (q : ℝ)
    rw [hGood0, Finset.card_empty, Nat.cast_zero, zero_div]
    positivity

/-- **Schwartz–Zippel off an affine line** (used in Lemma `lm: equal g`, `main4.tex:881`):
if `g₁ ≠ g₂ ∈ Cslib.Code.reedMuller F n d` (`2 ≤ n`) and `ℓ` is an affine line, then the fraction
of points `z ∉ ℓ` where `g₁ z = g₂ z` is at most `2 * d / q`. -/
theorem schwartz_zippel_off_line [Fintype F] [DecidableEq F] {n d : ℕ} (hn : 2 ≤ n)
    {g₁ g₂ : (Fin n → F) → F} (hg₁ : g₁ ∈ Cslib.Code.reedMuller F n d)
    (hg₂ : g₂ ∈ Cslib.Code.reedMuller F n d) (hne : g₁ ≠ g₂)
    (ℓ : AffSubspace F (Fin n → F) 1) [Fintype {z : Fin n → F // z ∉ ℓ.carrier}] :
    (#(Finset.univ.filter fun z : {z : Fin n → F // z ∉ ℓ.carrier} ↦ g₁ z.1 = g₂ z.1) : ℝ) /
      (Fintype.card {z : Fin n → F // z ∉ ℓ.carrier} : ℝ) ≤
      2 * (d : ℝ) / (Fintype.card F : ℝ) := by
  classical
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hqposR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  -- Total agreement on `Fin n → F` is at most `d * q^(n - 1)`
  have hsz : #(Finset.univ.filter fun z : Fin n → F ↦ g₁ z = g₂ z) * q ≤ d * q ^ n := by
    have hsub : (fun z ↦ g₁ z - g₂ z) ∈ Cslib.Code.reedMuller F n d :=
      (Cslib.Code.reedMuller F n d).sub_mem hg₁ hg₂
    obtain ⟨P, hPdeg, hPeval⟩ := Cslib.Code.mem_reedMuller.mp hsub
    have hPne : P ≠ 0 := by
      intro h0; apply hne; funext z
      have hz := congrFun hPeval z
      simp only [h0, map_zero] at hz
      exact sub_eq_zero.mp hz.symm
    have h1 := MvPolynomial.card_filter_eval_eq_zero_mul_card_le hPne hPdeg
    convert h1 using 2
    congr 1; ext z
    have hz := congrFun hPeval z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hz, sub_eq_zero]
  have hle_all : #(Finset.univ.filter fun z : {z : Fin n → F // z ∉ ℓ.carrier} ↦ g₁ z.1 = g₂ z.1) ≤
      #(Finset.univ.filter fun z : Fin n → F ↦ g₁ z = g₂ z) := by
    refine Finset.card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h ↦ Subtype.ext h)
    intro z hz
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact hz
  have hcard_off : Fintype.card {z : Fin n → F // z ∉ ℓ.carrier} = q ^ n - q := by
    have hcompl := Fintype.card_subtype_compl (fun z : Fin n → F ↦ z ∈ ℓ.carrier)
    have htot : Fintype.card (Fin n → F) = q ^ n := by rw [Fintype.card_fun, Fintype.card_fin]
    have hline : Fintype.card {z : Fin n → F // z ∈ ℓ.carrier} = q := by
      simpa [Nat.card_eq_fintype_card, pow_one] using natCard_affSubspace_points ℓ
    omega
  have hq_le_qn : 2 * q ≤ q ^ n := by
    calc 2 * q ≤ q * q := Nat.mul_le_mul_right q hq
      _ = q ^ 2 := (sq q).symm
      _ ≤ q ^ n := Nat.pow_le_pow_right (by omega) hn
  have hoff_pos : (0 : ℝ) < (Fintype.card {z : Fin n → F // z ∉ ℓ.carrier} : ℝ) := by
    rw [hcard_off]; exact_mod_cast (by omega : 0 < q ^ n - q)
  rw [div_le_div_iff₀ hoff_pos hqposR, hcard_off]
  have h1 : (#(Finset.univ.filter fun z : {z : Fin n → F // z ∉ ℓ.carrier} ↦ g₁ z.1 = g₂ z.1) :
      ℝ) * (q : ℝ) ≤ (d : ℝ) * (q : ℝ) ^ n := by
    have hnat : #(Finset.univ.filter fun z : {z : Fin n → F // z ∉ ℓ.carrier} ↦ g₁ z.1 = g₂ z.1) *
        q ≤ d * q ^ n := (Nat.mul_le_mul_right q hle_all).trans hsz
    exact_mod_cast hnat
  have h2 : (q : ℝ) ^ n ≤ 2 * ((q ^ n - q : ℕ) : ℝ) := by
    have : q ^ n ≤ 2 * (q ^ n - q) := by omega
    exact_mod_cast this
  nlinarith

end AffinePolynomials

/-! ### 3. Subspace Tables, Agreement Tests, and Cube vs Cube Test -/

section SubspaceTables

/-- A table assigning a degree-`≤ d` polynomial function `fn W : W.carrier → F` to every
`k`-dimensional affine subspace `W : AffSubspace F (Fin n → F) k`. -/
structure SubspaceTable (F : Type*) [Field F] (n k d : ℕ) where
  /-- The local function assigned to each `k`-dimensional affine subspace `W`. -/
  fn : (W : AffSubspace F (Fin n → F) k) → (W.carrier → F)
  /-- Each local function is the restriction of a global polynomial of degree at most `d`. -/
  isDegLe : ∀ W, IsDegLeOnAffSubspace W.carrier d (fn W)

/-- A cube table assigns a degree-`≤ d` polynomial function to every affine 3-subspace (cube) in
`Fin n → F`. -/
abbrev CubesTable (F : Type*) [Field F] (n d : ℕ) := SubspaceTable F n 3 d

variable {F : Type*} [Field F]

/-- Two entries `T.fn W₁` and `T.fn W₂` agree on their intersection `W₁ ∩ W₂`. -/
def SubspaceTable.agreeOn {n k d : ℕ} (T : SubspaceTable F n k d)
    (W₁ W₂ : AffSubspace F (Fin n → F) k) : Prop :=
  ∀ (x : Fin n → F) (h₁ : x ∈ W₁.carrier) (h₂ : x ∈ W₂.carrier), T.fn W₁ ⟨x, h₁⟩ = T.fn W₂ ⟨x, h₂⟩

/-- Two entries `T.fn W₁` and `T.fn W₂` agree on a common sub-subspace `R`. -/
def SubspaceTable.agreeOnSub {n k d : ℕ} (T : SubspaceTable F n k d)
    (R : AffineSubspace F (Fin n → F)) (W₁ W₂ : AffSubspace F (Fin n → F) k)
    (h₁ : R ≤ W₁.carrier) (h₂ : R ≤ W₂.carrier) : Prop :=
  ∀ (x : Fin n → F) (hx : x ∈ R), T.fn W₁ ⟨x, h₁ hx⟩ = T.fn W₂ ⟨x, h₂ hx⟩

/-- **General `(k, r, k)` subspace agreement test pass probability** $\alpha_{k r k}(T)$
(`main4.tex:187-192`): sample a uniformly random `r`-dimensional affine subspace `R` and two
independent `k`-dimensional affine subspaces `W₁, W₂ ⊇ R`, and check `T(W₁)|_R = T(W₂)|_R`. -/
noncomputable def agreementTestProb [Fintype F] {n k d : ℕ}
    (T : SubspaceTable F n k d) (r : ℕ) : ℝ := by
  classical
  exact (∑ R : AffSubspace F (Fin n → F) r,
    (#(Finset.univ.filter fun p :
        {W : AffSubspace F (Fin n → F) k // R.carrier ≤ W.carrier} ×
        {W : AffSubspace F (Fin n → F) k // R.carrier ≤ W.carrier} ↦
          T.agreeOnSub R.carrier p.1.1 p.2.1 p.1.2 p.2.2) : ℝ) /
      ((Fintype.card {W : AffSubspace F (Fin n → F) k // R.carrier ≤ W.carrier} : ℝ) ^ 2)) /
    (Fintype.card (AffSubspace F (Fin n → F) r) : ℝ)

/-- **Cube versus Cube test pass probability** (`main4.tex:175-183, 591-594`):
probability over a uniformly random ordered edge `(C₁, C₂)` of
`affineGrassmannGraph F (Fin n → F) 3 2` (distinct affine cubes intersecting in a 2-dimensional
plane) that `T(C₁)` and `T(C₂)` agree on their intersection plane `C₁ ∩ C₂`. -/
noncomputable def cubeTestPassProb [Fintype F] {n d : ℕ} (T : CubesTable F n d) : ℝ := by
  classical
  exact (#(Finset.univ.filter fun p : AffSubspace F (Fin n → F) 3 × AffSubspace F (Fin n → F) 3 ↦
      (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1 p.2 ∧ T.agreeOn p.1 p.2) : ℝ) /
    (#(Finset.univ.filter fun p : AffSubspace F (Fin n → F) 3 × AffSubspace F (Fin n → F) 3 ↦
      (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1 p.2) : ℝ)

/-- Independent-pair plane test pass probability $\alpha_{323}(T)$ (choosing a random plane `P`
and two independent cubes `C₁, C₂ ⊇ P` with replacement). -/
noncomputable def cubeTestPassProbIndep [Fintype F] {n d : ℕ} (T : CubesTable F n d) : ℝ :=
  agreementTestProb T 2

/-- Fraction of all affine cubes `C` in `Fin n → F` on which `T.fn C` agrees identically with a
global function `g : (Fin n → F) → F`. -/
noncomputable def cubeAgreementFrac [Fintype F] {n d : ℕ} (T : CubesTable F n d)
    (g : (Fin n → F) → F) : ℝ := by
  classical
  exact (#(Finset.univ.filter fun C : AffSubspace F (Fin n → F) 3 ↦
      ∀ x : C.carrier, T.fn C x = g x.1) : ℝ) /
    (Fintype.card (AffSubspace F (Fin n → F) 3) : ℝ)

/-- Relating the independent-pair plane test $\alpha_{323}(T)$ to the distinct-cube edge test
`cubeTestPassProb T`: they differ by at most the collision probability `1 / [n - 2]_q`. -/
theorem cubeTestPassProbIndep_le_cubeTestPassProb_add [Fintype F] {n d : ℕ} (hn : 4 ≤ n)
    (T : CubesTable F n d) :
    cubeTestPassProbIndep T ≤
      cubeTestPassProb T + 1 / (qNum (Fintype.card F) (n - 2) : ℝ) := by
  classical
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  set degP := qNum q (n - 2)
  have hdegP_gt1 : 1 < degP := by
    have hpow := pow_pred_le_qNum (q := q) (m := n - 2) (by omega)
    rw [show n - 2 - 1 = n - 3 by omega] at hpow
    have : 2 ≤ q ^ (n - 3) := by
      calc 2 ≤ q ^ 1 := by simpa using hq
        _ ≤ q ^ (n - 3) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hcard_above : ∀ P : AffSubspace F (Fin n → F) 2,
      Fintype.card {C : AffSubspace F (Fin n → F) 3 // P.carrier ≤ C.carrier} = degP := fun P ↦ by
    rw [Fintype.card_congr (affAboveEquivQuot (by omega : 2 ≤ 3) P)]
    have hdim : Module.finrank F ((Fin n → F) ⧸ P.carrier.direction) = n - 2 := by
      have h1 := Submodule.finrank_quotient_add_finrank P.carrier.direction
      rw [P.direction_finrank_eq, Module.finrank_fin_fun] at h1; omega
    simpa [degP, hdim] using card_linSubspace_one (F := F) (V := (Fin n → F) ⧸ P.carrier.direction)
  -- For each plane `P`, distinct pairs `(C₁, C₂)` containing `P` correspond bijectively to
  -- edges of `affineGrassmannGraph` with intersection `P`!
  let Edges := Finset.univ.filter fun p : AffSubspace F (Fin n → F) 3 × AffSubspace F (Fin n →
    F) 3 ↦
    (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1 p.2
  let PassEdges := Finset.univ.filter fun p :
      AffSubspace F (Fin n → F) 3 × AffSubspace F (Fin n → F) 3 ↦
    (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1 p.2 ∧ T.agreeOn p.1 p.2
  -- Unique plane `C₁ ⊓ C₂` for each edge `(C₁, C₂)`
  have hedge_iff : ∀ (P : AffSubspace F (Fin n → F) 2)
      (C₁ C₂ : {C : AffSubspace F (Fin n → F) 3 // P.carrier ≤ C.carrier}),
      C₁ ≠ C₂ → (affineGrassmannGraph F (Fin n → F) 3 2).Adj C₁.1 C₂.1 ∧
        C₁.1.carrier ⊓ C₂.1.carrier = P.carrier := by
    intro P C₁ C₂ hne
    have hle : P.carrier ≤ C₁.1.carrier ⊓ C₂.1.carrier := le_inf C₁.2 C₂.2
    have hne_inf : ((C₁.1.carrier ⊓ C₂.1.carrier : AffineSubspace F (Fin n → F)) :
        Set (Fin n → F)).Nonempty := P.nonempty.mono hle
    have hdir_le : P.carrier.direction ≤ (C₁.1.carrier ⊓ C₂.1.carrier).direction :=
      AffineSubspace.direction_le hle
    have hdir_inf : (C₁.1.carrier ⊓ C₂.1.carrier).direction =
        C₁.1.carrier.direction ⊓ C₂.1.carrier.direction := direction_inf_of_nonempty hne_inf
    have hdim_le : Module.finrank F (C₁.1.carrier ⊓ C₂.1.carrier).direction ≤ 3 := by
      rw [hdir_inf]
      exact (Submodule.finrank_mono inf_le_left).trans_eq C₁.1.direction_finrank_eq
    have hdim_ge : 2 ≤ Module.finrank F (C₁.1.carrier ⊓ C₂.1.carrier).direction :=
      P.direction_finrank_eq.symm.trans_le (Submodule.finrank_mono hdir_le)
    have hdim_ne3 : Module.finrank F (C₁.1.carrier ⊓ C₂.1.carrier).direction ≠ 3 := fun h3 ↦ by
      rw [hdir_inf] at h3
      have h1 := Submodule.eq_of_le_of_finrank_eq
        (inf_le_left : C₁.1.carrier.direction ⊓ C₂.1.carrier.direction ≤ C₁.1.carrier.direction)
        (h3.trans C₁.1.direction_finrank_eq.symm)
      have h2 := Submodule.eq_of_le_of_finrank_eq
        (inf_le_right : C₁.1.carrier.direction ⊓ C₂.1.carrier.direction ≤ C₂.1.carrier.direction)
        (h3.trans C₂.1.direction_finrank_eq.symm)
      obtain ⟨x₀, hx₀⟩ := P.nonempty
      have heq : C₁.1.carrier = C₂.1.carrier := by
        rw [← AffineSubspace.mk'_eq (C₁.2 hx₀), ← AffineSubspace.mk'_eq (C₂.2 hx₀), ← h1, h2]
      exact hne (Subtype.ext (AffSubspace.ext heq))
    have hdim2 : Module.finrank F (C₁.1.carrier ⊓ C₂.1.carrier).direction = 2 := by omega
    have hdir_eq : P.carrier.direction = (C₁.1.carrier ⊓ C₂.1.carrier).direction :=
      Submodule.eq_of_le_of_finrank_eq hdir_le (P.direction_finrank_eq.trans hdim2.symm)
    obtain ⟨x₀, hx₀⟩ := P.nonempty
    have hinf_eq : C₁.1.carrier ⊓ C₂.1.carrier = P.carrier := by
      have h1 := AffineSubspace.mk'_eq hx₀
      have h2 := AffineSubspace.mk'_eq (hle hx₀)
      calc
        C₁.1.carrier ⊓ C₂.1.carrier =
            AffineSubspace.mk' x₀ (C₁.1.carrier ⊓ C₂.1.carrier).direction := h2.symm
        _ = AffineSubspace.mk' x₀ P.carrier.direction := by rw [← hdir_eq]
        _ = P.carrier := h1
    exact ⟨(affineGrassmannGraph_adj C₁.1 C₂.1).mpr ⟨fun h ↦ hne (Subtype.ext h), hne_inf, hdim2⟩,
      hinf_eq⟩
  -- Count total edges `Edges.card = |Planes| * degP * (degP - 1)`
  have hEdges_card : Edges.card =
      Fintype.card (AffSubspace F (Fin n → F) 2) * (degP * (degP - 1)) := by
    let e : (Σ P : AffSubspace F (Fin n → F) 2,
        {p : {C : AffSubspace F (Fin n → F) 3 // P.carrier ≤ C.carrier} ×
            {C : AffSubspace F (Fin n → F) 3 // P.carrier ≤ C.carrier} // p.1 ≠ p.2}) ≃
        {p : AffSubspace F (Fin n → F) 3 × AffSubspace F (Fin n → F) 3 //
          (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1 p.2} :=
      { toFun := fun ⟨P, ⟨⟨C₁, C₂⟩, hne⟩⟩ ↦ ⟨(C₁.1, C₂.1), (hedge_iff P C₁ C₂ hne).1⟩
        invFun := fun ⟨⟨C₁, C₂⟩, hadj⟩ ↦
          have hadj' := (affineGrassmannGraph_adj C₁ C₂).mp hadj
          let P : AffSubspace F (Fin n → F) 2 := ⟨C₁.carrier ⊓ C₂.carrier, hadj'.2.1, hadj'.2.2⟩
          ⟨P, ⟨⟨⟨C₁, inf_le_left⟩, ⟨C₂, inf_le_right⟩⟩,
            fun h ↦ hadj'.1 (congrArg Subtype.val h)⟩⟩
        left_inv := fun ⟨P, ⟨⟨C₁, C₂⟩, hne⟩⟩ ↦ by
          have hadj' := (affineGrassmannGraph_adj C₁.1 C₂.1).mp (hedge_iff P C₁ C₂ hne).1
          have hPeq : (⟨C₁.1.carrier ⊓ C₂.1.carrier, hadj'.2.1, hadj'.2.2⟩ :
              AffSubspace F (Fin n → F) 2) = P :=
            AffSubspace.ext (hedge_iff P C₁ C₂ hne).2
          refine Sigma.ext hPeq ?_
          have haux : ∀ (P' : AffSubspace F (Fin n → F) 2) (_ : P' = P)
              (h₁ : P'.carrier ≤ C₁.1.carrier) (h₂ : P'.carrier ≤ C₂.1.carrier)
              (hne' : (⟨C₁.1, h₁⟩ : {C : AffSubspace F (Fin n → F) 3 // P'.carrier ≤ C.carrier}) ≠
                ⟨C₂.1, h₂⟩),
              HEq (⟨(⟨C₁.1, h₁⟩, ⟨C₂.1, h₂⟩), hne'⟩ :
                {p : {C : AffSubspace F (Fin n → F) 3 // P'.carrier ≤ C.carrier} ×
                  {C : AffSubspace F (Fin n → F) 3 // P'.carrier ≤ C.carrier} // p.1 ≠ p.2})
                (⟨(C₁, C₂), hne⟩ :
                {p : {C : AffSubspace F (Fin n → F) 3 // P.carrier ≤ C.carrier} ×
                  {C : AffSubspace F (Fin n → F) 3 // P.carrier ≤ C.carrier} // p.1 ≠ p.2}) := by
            rintro P' rfl _ _ _; rfl
          exact haux _ hPeq _ _ _
        right_inv := fun ⟨⟨C₁, C₂⟩, _⟩ ↦ rfl }
    rw [show Edges.card = Fintype.card {p : AffSubspace F (Fin n → F) 3 ×
        AffSubspace F (Fin n → F) 3 // (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1 p.2} from
        (Fintype.card_subtype _).symm,
      ← Fintype.card_congr e, Fintype.card_sigma]
    have hfib : ∀ P : AffSubspace F (Fin n → F) 2,
        Fintype.card {p : {C : AffSubspace F (Fin n → F) 3 // P.carrier ≤ C.carrier} ×
          {C : AffSubspace F (Fin n → F) 3 // P.carrier ≤ C.carrier} // p.1 ≠ p.2} =
          degP * (degP - 1) := fun P ↦ by
      set α := {C : AffSubspace F (Fin n → F) 3 // P.carrier ≤ C.carrier}
      have hcompl := Fintype.card_subtype_compl (fun p : α × α ↦ p.1 = p.2)
      have hdiag : Fintype.card {p : α × α // p.1 = p.2} = degP := by
        let ed : {p : α × α // p.1 = p.2} ≃ α :=
          { toFun := fun p ↦ p.1.1
            invFun := fun a ↦ ⟨(a, a), rfl⟩
            left_inv := fun ⟨⟨a, b⟩, h⟩ ↦ by
              dsimp only
              exact Subtype.ext (Prod.ext rfl h)
            right_inv := fun _ ↦ rfl }
        rw [Fintype.card_congr ed, hcard_above P]
      have htot : Fintype.card (α × α) = degP * degP := by rw [Fintype.card_prod, hcard_above P]
      have hmul : degP * (degP - 1) = degP * degP - degP := by
        rw [Nat.mul_sub_left_distrib, mul_one]
      rw [hcompl, htot, hdiag, hmul]
    simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  -- Count passing distinct pairs per plane `P`: sums to `PassEdges.card`
  have hPass_sum : ∑ P : AffSubspace F (Fin n → F) 2,
      #(Finset.univ.filter fun p :
        {C : AffSubspace F (Fin n → F) 3 // P.carrier ≤ C.carrier} ×
        {C : AffSubspace F (Fin n → F) 3 // P.carrier ≤ C.carrier} ↦
          p.1 ≠ p.2 ∧ T.agreeOnSub P.carrier p.1.1 p.2.1 p.1.2 p.2.2) = PassEdges.card := by
    let e : (Σ P : AffSubspace F (Fin n → F) 2,
        {p : {C : AffSubspace F (Fin n → F) 3 // P.carrier ≤ C.carrier} ×
            {C : AffSubspace F (Fin n → F) 3 // P.carrier ≤ C.carrier} //
          p.1 ≠ p.2 ∧ T.agreeOnSub P.carrier p.1.1 p.2.1 p.1.2 p.2.2}) ≃
        {p : AffSubspace F (Fin n → F) 3 × AffSubspace F (Fin n → F) 3 //
          (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1 p.2 ∧ T.agreeOn p.1 p.2} :=
      { toFun := fun ⟨P, ⟨⟨C₁, C₂⟩, hne, hag⟩⟩ ↦
          ⟨(C₁.1, C₂.1), (hedge_iff P C₁ C₂ hne).1, fun x h₁ h₂ ↦ by
            have hxP : x ∈ P.carrier := by rw [← (hedge_iff P C₁ C₂ hne).2]; exact ⟨h₁, h₂⟩
            exact hag x hxP⟩
        invFun := fun ⟨⟨C₁, C₂⟩, hadj, hag⟩ ↦
          have hadj' := (affineGrassmannGraph_adj C₁ C₂).mp hadj
          let P : AffSubspace F (Fin n → F) 2 := ⟨C₁.carrier ⊓ C₂.carrier, hadj'.2.1, hadj'.2.2⟩
          ⟨P, ⟨⟨⟨C₁, inf_le_left⟩, ⟨C₂, inf_le_right⟩⟩,
            fun h ↦ hadj'.1 (congrArg Subtype.val h), fun x hx ↦ hag x hx.1 hx.2⟩⟩
        left_inv := fun ⟨P, ⟨⟨C₁, C₂⟩, hne, hag⟩⟩ ↦ by
          have hadj' := (affineGrassmannGraph_adj C₁.1 C₂.1).mp (hedge_iff P C₁ C₂ hne).1
          have hPeq : (⟨C₁.1.carrier ⊓ C₂.1.carrier, hadj'.2.1, hadj'.2.2⟩ :
              AffSubspace F (Fin n → F) 2) = P :=
            AffSubspace.ext (hedge_iff P C₁ C₂ hne).2
          refine Sigma.ext hPeq ?_
          have haux : ∀ (P' : AffSubspace F (Fin n → F) 2) (_ : P' = P)
              (h₁ : P'.carrier ≤ C₁.1.carrier) (h₂ : P'.carrier ≤ C₂.1.carrier)
              (hp' : (⟨C₁.1, h₁⟩ : {C : AffSubspace F (Fin n → F) 3 // P'.carrier ≤ C.carrier}) ≠
                ⟨C₂.1, h₂⟩ ∧ T.agreeOnSub P'.carrier C₁.1 C₂.1 h₁ h₂),
              HEq (⟨(⟨C₁.1, h₁⟩, ⟨C₂.1, h₂⟩), hp'⟩ :
                {p : {C : AffSubspace F (Fin n → F) 3 // P'.carrier ≤ C.carrier} ×
                  {C : AffSubspace F (Fin n → F) 3 // P'.carrier ≤ C.carrier} //
                  p.1 ≠ p.2 ∧ T.agreeOnSub P'.carrier p.1.1 p.2.1 p.1.2 p.2.2})
                (⟨(C₁, C₂), ⟨hne, hag⟩⟩ :
                {p : {C : AffSubspace F (Fin n → F) 3 // P.carrier ≤ C.carrier} ×
                  {C : AffSubspace F (Fin n → F) 3 // P.carrier ≤ C.carrier} //
                  p.1 ≠ p.2 ∧ T.agreeOnSub P.carrier p.1.1 p.2.1 p.1.2 p.2.2}) := by
            rintro P' rfl _ _ _; rfl
          exact haux _ hPeq _ _ _
        right_inv := fun ⟨⟨C₁, C₂⟩, _⟩ ↦ rfl }
    rw [show PassEdges.card = Fintype.card {p : AffSubspace F (Fin n → F) 3 ×
        AffSubspace F (Fin n → F) 3 //
        (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1 p.2 ∧ T.agreeOn p.1 p.2} from
        (Fintype.card_subtype _).symm,
      ← Fintype.card_congr e, Fintype.card_sigma]
    refine Finset.sum_congr rfl fun P _ ↦ (Fintype.card_subtype _).symm
  -- For each `P`, total passing pairs `≤ distinct passing pairs + degP`
  have hP_split : ∀ P : AffSubspace F (Fin n → F) 2,
      #(Finset.univ.filter fun p :
        {C : AffSubspace F (Fin n → F) 3 // P.carrier ≤ C.carrier} ×
        {C : AffSubspace F (Fin n → F) 3 // P.carrier ≤ C.carrier} ↦
          T.agreeOnSub P.carrier p.1.1 p.2.1 p.1.2 p.2.2) ≤
      #(Finset.univ.filter fun p :
        {C : AffSubspace F (Fin n → F) 3 // P.carrier ≤ C.carrier} ×
        {C : AffSubspace F (Fin n → F) 3 // P.carrier ≤ C.carrier} ↦
          p.1 ≠ p.2 ∧ T.agreeOnSub P.carrier p.1.1 p.2.1 p.1.2 p.2.2) + degP := fun P ↦ by
    set α := {C : AffSubspace F (Fin n → F) 3 // P.carrier ≤ C.carrier}
    have hsub : (Finset.univ.filter fun p : α × α ↦
        T.agreeOnSub P.carrier p.1.1 p.2.1 p.1.2 p.2.2) ⊆
        (Finset.univ.filter fun p : α × α ↦
          p.1 ≠ p.2 ∧ T.agreeOnSub P.carrier p.1.1 p.2.1 p.1.2 p.2.2) ∪
        (Finset.univ.filter fun p : α × α ↦ p.1 = p.2) := by
      intro p hp
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      by_cases heq : p.1 = p.2
      · exact Or.inr heq
      · exact Or.inl ⟨heq, hp⟩
    have hdiag : #(Finset.univ.filter fun p : α × α ↦ p.1 = p.2) = degP := by
      rw [show #(Finset.univ.filter fun p : α × α ↦ p.1 = p.2) =
          Fintype.card {p : α × α // p.1 = p.2} from (Fintype.card_subtype _).symm]
      let ed : {p : α × α // p.1 = p.2} ≃ α :=
        { toFun := fun p ↦ p.1.1
          invFun := fun a ↦ ⟨(a, a), rfl⟩
          left_inv := fun ⟨⟨a, b⟩, h⟩ ↦ by
            dsimp only
            exact Subtype.ext (Prod.ext rfl h)
          right_inv := fun _ ↦ rfl }
      rw [Fintype.card_congr ed, hcard_above P]
    calc
      #(Finset.univ.filter fun p : α × α ↦ T.agreeOnSub P.carrier p.1.1 p.2.1 p.1.2 p.2.2)
          ≤ ((Finset.univ.filter fun p : α × α ↦
              p.1 ≠ p.2 ∧ T.agreeOnSub P.carrier p.1.1 p.2.1 p.1.2 p.2.2) ∪
            (Finset.univ.filter fun p : α × α ↦ p.1 = p.2)).card := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
      _ = _ := by rw [hdiag]
  -- Assemble the algebraic bound
  set N2 := Fintype.card (AffSubspace F (Fin n → F) 2)
  have hN2pos : 0 < N2 := by
    dsimp only [N2]; rw [card_affSubspace]
    exact Nat.mul_pos (pow_pos (by omega) _)
      (card_linSubspace_pos (by rw [Module.finrank_fin_fun]; omega))
  have hN2posR : (0 : ℝ) < (N2 : ℝ) := by exact_mod_cast hN2pos
  have hdegP_posR : (0 : ℝ) < (degP : ℝ) := by exact_mod_cast (by omega : 0 < degP)
  have hdegPm1_posR : (0 : ℝ) < ((degP - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < degP - 1)
  have hindep_eq : cubeTestPassProbIndep T =
      (∑ P : AffSubspace F (Fin n → F) 2,
        (#(Finset.univ.filter fun p :
          {C : AffSubspace F (Fin n → F) 3 // P.carrier ≤ C.carrier} ×
          {C : AffSubspace F (Fin n → F) 3 // P.carrier ≤ C.carrier} ↦
            T.agreeOnSub P.carrier p.1.1 p.2.1 p.1.2 p.2.2) : ℝ)) /
        ((N2 : ℝ) * (degP : ℝ) ^ 2) := by
    unfold cubeTestPassProbIndep agreementTestProb
    simp_rw [hcard_above, ← Finset.sum_div, div_div, mul_comm ((degP : ℝ) ^ 2)]
    rfl
  have hedge_eq : cubeTestPassProb T =
      (PassEdges.card : ℝ) / ((N2 : ℝ) * (degP : ℝ) * ((degP - 1 : ℕ) : ℝ)) := by
    unfold cubeTestPassProb
    have hE : (Edges.card : ℝ) = (N2 : ℝ) * (degP : ℝ) * ((degP - 1 : ℕ) : ℝ) := by
      rw [hEdges_card]; push_cast; ring
    rw [← hE]
  rw [hindep_eq, hedge_eq]
  have hsum_le : (∑ P : AffSubspace F (Fin n → F) 2,
      (#(Finset.univ.filter fun p :
        {C : AffSubspace F (Fin n → F) 3 // P.carrier ≤ C.carrier} ×
        {C : AffSubspace F (Fin n → F) 3 // P.carrier ≤ C.carrier} ↦
          T.agreeOnSub P.carrier p.1.1 p.2.1 p.1.2 p.2.2) : ℝ)) ≤
      (PassEdges.card : ℝ) + (N2 : ℝ) * (degP : ℝ) := by
    calc
      _ ≤ ∑ P : AffSubspace F (Fin n → F) 2,
            ((#(Finset.univ.filter fun p :
              {C : AffSubspace F (Fin n → F) 3 // P.carrier ≤ C.carrier} ×
              {C : AffSubspace F (Fin n → F) 3 // P.carrier ≤ C.carrier} ↦
                p.1 ≠ p.2 ∧ T.agreeOnSub P.carrier p.1.1 p.2.1 p.1.2 p.2.2) : ℝ) + (degP : ℝ)) := by
            refine Finset.sum_le_sum fun P _ ↦ by exact_mod_cast hP_split P
      _ = (PassEdges.card : ℝ) + (N2 : ℝ) * (degP : ℝ) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            congr 1; exact_mod_cast hPass_sum
  have hterm1 : (PassEdges.card : ℝ) / ((N2 : ℝ) * (degP : ℝ) ^ 2) ≤
      (PassEdges.card : ℝ) / ((N2 : ℝ) * (degP : ℝ) * ((degP - 1 : ℕ) : ℝ)) := by
    refine div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) ?_
    have hlt : ((degP - 1 : ℕ) : ℝ) ≤ (degP : ℝ) := by exact_mod_cast Nat.sub_le degP 1
    rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hlt (by positivity)
  have hterm2 : ((N2 : ℝ) * (degP : ℝ)) / ((N2 : ℝ) * (degP : ℝ) ^ 2) = 1 / (degP : ℝ) := by
    field_simp
  calc
    _ ≤ ((PassEdges.card : ℝ) + (N2 : ℝ) * (degP : ℝ)) / ((N2 : ℝ) * (degP : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right hsum_le (by positivity)
    _ = (PassEdges.card : ℝ) / ((N2 : ℝ) * (degP : ℝ) ^ 2) +
          ((N2 : ℝ) * (degP : ℝ)) / ((N2 : ℝ) * (degP : ℝ) ^ 2) := add_div _ _ _
    _ ≤ (PassEdges.card : ℝ) / ((N2 : ℝ) * (degP : ℝ) * ((degP - 1 : ℕ) : ℝ)) +
          1 / (degP : ℝ) := by rw [hterm2]; linarith

end SubspaceTables

/-! ### 4. Section 3.1 Definitions (`def: excellent`, `f_{x,σ}`, `p_{x,σ}`) -/

section MainArgumentDefs

/-- The local agreement error parameter `γ = 1 / (1000 * d^3)` (`main4.tex:400`). -/
noncomputable def gamma (d : ℕ) : ℝ := 1 / (1000 * (d : ℝ) ^ 3)

/-- Type of affine 3-subspaces (cubes) containing a point `x : Fin n → F`, denoted
$\mathcal{C}_x$. -/
abbrev cubesThrough (F : Type*) [Field F] {n : ℕ} (x : Fin n → F) :=
  {C : AffSubspace F (Fin n → F) 3 // x ∈ C.carrier}

/-- Type of affine 3-subspaces (cubes) containing two points `x, y : Fin n → F`, denoted
$\mathcal{C}_{x,y}$. -/
abbrev cubesThroughPair (F : Type*) [Field F] {n : ℕ} (x y : Fin n → F) :=
  {C : AffSubspace F (Fin n → F) 3 // x ∈ C.carrier ∧ y ∈ C.carrier}

/-- Type of affine lines containing a point `x : Fin n → F`, denoted $\mathcal{L}_x$. -/
abbrev linesThrough (F : Type*) [Field F] {n : ℕ} (x : Fin n → F) :=
  {L : AffSubspace F (Fin n → F) 1 // x ∈ L.carrier}

variable {F : Type*} [Field F]

/-- The set $\mathcal{C}_{x,\sigma}$ of cubes containing `x` whose table entry evaluates to `σ`
at `x`. -/
noncomputable def cubesWithVal [Fintype F] {n d : ℕ} (T : CubesTable F n d)
    (x : Fin n → F) (σ : F) : Finset (cubesThrough F x) := by
  classical
  exact Finset.univ.filter fun C : cubesThrough F x ↦ T.fn C.1 ⟨x, C.2⟩ = σ

/-- Normalized measure $\mu_x(S) = |S| / |\mathcal{C}_x|$ on cubes containing `x`. -/
noncomputable def muThrough [Fintype F] {n : ℕ} (x : Fin n → F)
    (S : Finset (cubesThrough F x)) : ℝ := by
  classical
  exact (S.card : ℝ) / (Fintype.card (cubesThrough F x) : ℝ)

/-- Normalized measure $\mu_{x,y}(S) = |S| / |\mathcal{C}_{x,y}|$ on cubes containing `x` and
`y`. -/
noncomputable def muThroughPair [Fintype F] {n : ℕ} (x y : Fin n → F)
    (S : Finset (cubesThroughPair F x y)) : ℝ := by
  classical
  exact (S.card : ℝ) / (Fintype.card (cubesThroughPair F x y) : ℝ)

/-- Sequential line-disagreement probability in Definition `def: excellent` (`main4.tex:405-408`):
sample `C₁ ∈ C_{x,σ}` uniformly, a random line `ℓ ⊆ C₁` containing `x`, and `C₂ ∈ C_{x,σ}`
uniformly conditioned on containing `ℓ`, and measure `Pr[T(C₁)|_ℓ ≠ T(C₂)|_ℓ]` (defined as `0`
when `C_{x,σ} = ∅`). -/
noncomputable def seqLineDisagreeProb [Fintype F] {n d : ℕ} (T : CubesTable F n d)
    (x : Fin n → F) (σ : F) : ℝ := by
  classical
  let S := cubesWithVal T x σ
  exact if S.card = 0 then 0
  else
    (∑ C₁ ∈ S,
      (∑ L : linesThrough F x with L.1.carrier ≤ C₁.1.carrier,
        (#(S.filter fun C₂ ↦ L.1.carrier ≤ C₂.1.carrier ∧
            ∃ (y : Fin n → F) (h₁ : y ∈ C₁.1.carrier) (h₂ : y ∈ C₂.1.carrier),
              y ∈ L.1.carrier ∧ T.fn C₁.1 ⟨y, h₁⟩ ≠ T.fn C₂.1 ⟨y, h₂⟩) : ℝ) /
          (#(S.filter fun C₂ ↦ L.1.carrier ≤ C₂.1.carrier) : ℝ)) /
        (qNum (Fintype.card F) 3 : ℝ)) /
      (S.card : ℝ)

/-- Unconditional line-disagreement probability $p_{x,\sigma}$ (`main4.tex:413`, with typo
`T(C_1)|_ℓ ≠ T(C_1)|_ℓ` corrected to `T(C_1)|_ℓ ≠ T(C_2)|_ℓ`): sample `C₁ ∈ C_{x,σ}` uniformly,
a random line `ℓ ⊆ C₁` containing `x`, and a uniformly random cube `C₂ ∈ C_x` containing `ℓ`, and
measure `Pr[C₂ ∈ C_{x,σ} ∧ T(C₁)|_ℓ ≠ T(C₂)|_ℓ]` (defined as `0` when `C_{x,σ} = ∅`). -/
noncomputable def lineDisagreeProb [Fintype F] {n d : ℕ} (T : CubesTable F n d)
    (x : Fin n → F) (σ : F) : ℝ := by
  classical
  let S := cubesWithVal T x σ
  exact if S.card = 0 then 0
  else
    (∑ C₁ ∈ S,
      (∑ L : linesThrough F x with L.1.carrier ≤ C₁.1.carrier,
        (#(S.filter fun C₂ ↦ L.1.carrier ≤ C₂.1.carrier ∧
            ∃ (y : Fin n → F) (h₁ : y ∈ C₁.1.carrier) (h₂ : y ∈ C₂.1.carrier),
              y ∈ L.1.carrier ∧ T.fn C₁.1 ⟨y, h₁⟩ ≠ T.fn C₂.1 ⟨y, h₂⟩) : ℝ) /
          (Fintype.card {C : cubesThrough F x // L.1.carrier ≤ C.1.carrier} : ℝ)) /
        (qNum (Fintype.card F) 3 : ℝ)) /
      (S.card : ℝ)

/-- **Definition `def: excellent` (`main4.tex:401-410`)**: a pair `(x, σ)` is excellent (relative to
table `T` and pass probability `ε`) if `μ_x(C_{x,σ}) ≥ ε / 5` and
`seqLineDisagreeProb T x σ ≤ γ`. -/
def IsExcellent [Fintype F] {n d : ℕ} (T : CubesTable F n d) (ε : ℝ) (x : Fin n → F) (σ : F) :
    Prop :=
  ε / 5 ≤ muThrough x (cubesWithVal T x σ) ∧ seqLineDisagreeProb T x σ ≤ gamma d

/-- **Plurality function $f_{x,\sigma}$** (`main4.tex:428-430`): for each `y : Fin n → F`, the most
common value of `T(C)(y)` over cubes `C ∈ C_{x,σ}` containing `y` (or `0` if none exist). -/
noncomputable def pluralityFun [Fintype F] {n d : ℕ} (T : CubesTable F n d)
    (x : Fin n → F) (σ : F) (y : Fin n → F) : F := by
  classical
  let S := (cubesWithVal T x σ).filter fun C ↦ y ∈ C.1.carrier
  exact if _ : S.Nonempty then
    pluralityVal (fun C : ↥S ↦
      T.fn C.1.1 ⟨y, (Finset.mem_filter.mp C.2).2⟩)
  else 0

/-- Two functions on a cube `C` are `η`-close (`T(C) ≈_η f|_C`) if they disagree on at most an
`η`-fraction of the `q^3` points of `C`. -/
def cubeRelClose [Fintype F] {n : ℕ} (C : AffSubspace F (Fin n → F) 3)
    (f₁ f₂ : C.carrier → F) (η : ℝ) : Prop := by
  classical
  exact (#(Finset.univ.filter fun y : C.carrier ↦ f₁ y ≠ f₂ y) : ℝ) /
    (Fintype.card C.carrier : ℝ) ≤ η

/-! ### 5. Semantic API Lemmas -/

/-- Exact formula for `gamma d`. -/
theorem gamma_eq (d : ℕ) : gamma d = 1 / (1000 * (d : ℝ) ^ 3) := by rfl

/-- Positivity of `gamma d` for `1 ≤ d`. -/
theorem gamma_pos {d : ℕ} (hd : 1 ≤ d) : 0 < gamma d := by
  rw [gamma_eq]
  have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  positivity

/-- Membership characterization for `cubesWithVal T x σ`. -/
theorem mem_cubesWithVal [Fintype F] {n d : ℕ} (T : CubesTable F n d)
    (x : Fin n → F) (σ : F) (C : cubesThrough F x) :
    C ∈ cubesWithVal T x σ ↔ T.fn C.1 ⟨x, C.2⟩ = σ := by
  classical
  unfold cubesWithVal
  simp

/-- Formula for `muThrough x S`. -/
theorem muThrough_eq [Fintype F] {n : ℕ} (x : Fin n → F) [Fintype (cubesThrough F x)]
    (S : Finset (cubesThrough F x)) :
    muThrough x S = (S.card : ℝ) / (Fintype.card (cubesThrough F x) : ℝ) := by
  classical
  unfold muThrough
  convert rfl

/-- Formula for `muThroughPair x y S`. -/
theorem muThroughPair_eq [Fintype F] {n : ℕ} (x y : Fin n → F) [Fintype (cubesThroughPair F x y)]
    (S : Finset (cubesThroughPair F x y)) :
    muThroughPair x y S = (S.card : ℝ) / (Fintype.card (cubesThroughPair F x y) : ℝ) := by
  classical
  unfold muThroughPair
  convert rfl

/-- Equivalence characterization for `IsExcellent`. -/
theorem isExcellent_iff [Fintype F] {n d : ℕ} (T : CubesTable F n d) (ε : ℝ)
    (x : Fin n → F) (σ : F) :
    IsExcellent T ε x σ ↔
      ε / 5 ≤ muThrough x (cubesWithVal T x σ) ∧ seqLineDisagreeProb T x σ ≤ gamma d := by
  rfl

/-- Equivalence characterization for `cubeRelClose`. -/
theorem cubeRelClose_iff [Fintype F] [DecidableEq F] {n : ℕ} (C : AffSubspace F (Fin n → F) 3)
    [Fintype C.carrier] (f₁ f₂ : C.carrier → F) (η : ℝ) :
    cubeRelClose C f₁ f₂ η ↔
      (#(Finset.univ.filter fun y : C.carrier ↦ f₁ y ≠ f₂ y) : ℝ) /
        (Fintype.card C.carrier : ℝ) ≤ η := by
  classical
  unfold cubeRelClose
  convert Iff.rfl

/-- Equivalence characterization for `SubspaceTable.agreeOn`. -/
theorem agreeOn_iff {n k d : ℕ} (T : SubspaceTable F n k d)
    (W₁ W₂ : AffSubspace F (Fin n → F) k) :
    T.agreeOn W₁ W₂ ↔
      ∀ (x : Fin n → F) (h₁ : x ∈ W₁.carrier) (h₂ : x ∈ W₂.carrier),
        T.fn W₁ ⟨x, h₁⟩ = T.fn W₂ ⟨x, h₂⟩ := by
  rfl

/-- Equivalence characterization for `SubspaceTable.agreeOnSub`. -/
theorem agreeOnSub_iff {n k d : ℕ} (T : SubspaceTable F n k d)
    (R : AffineSubspace F (Fin n → F)) (W₁ W₂ : AffSubspace F (Fin n → F) k)
    (h₁ : R ≤ W₁.carrier) (h₂ : R ≤ W₂.carrier) :
    T.agreeOnSub R W₁ W₂ h₁ h₂ ↔
      ∀ (x : Fin n → F) (hx : x ∈ R), T.fn W₁ ⟨x, h₁ hx⟩ = T.fn W₂ ⟨x, h₂ hx⟩ := by
  rfl

/-- Formula for `seqLineDisagreeProb`. -/
theorem seqLineDisagreeProb_eq [Fintype F] {n d : ℕ} (T : CubesTable F n d)
    (x : Fin n → F) (σ : F) [Fintype (linesThrough F x)]
    [∀ (C : cubesThrough F x) (L : linesThrough F x), Decidable (L.1.carrier ≤ C.1.carrier)]
    [∀ (C₁ C₂ : cubesThrough F x) (L : linesThrough F x),
      Decidable (∃ (y : Fin n → F) (h₁ : y ∈ C₁.1.carrier) (h₂ : y ∈ C₂.1.carrier),
        y ∈ L.1.carrier ∧ T.fn C₁.1 ⟨y, h₁⟩ ≠ T.fn C₂.1 ⟨y, h₂⟩)] :
    let S := cubesWithVal T x σ
    seqLineDisagreeProb T x σ = if S.card = 0 then 0 else
      (∑ C₁ ∈ S,
        (∑ L : linesThrough F x with L.1.carrier ≤ C₁.1.carrier,
          (#(S.filter fun C₂ ↦ L.1.carrier ≤ C₂.1.carrier ∧
              ∃ (y : Fin n → F) (h₁ : y ∈ C₁.1.carrier) (h₂ : y ∈ C₂.1.carrier),
                y ∈ L.1.carrier ∧ T.fn C₁.1 ⟨y, h₁⟩ ≠ T.fn C₂.1 ⟨y, h₂⟩) : ℝ) /
            (#(S.filter fun C₂ ↦ L.1.carrier ≤ C₂.1.carrier) : ℝ)) /
          (qNum (Fintype.card F) 3 : ℝ)) /
        (S.card : ℝ) := by
  classical
  unfold seqLineDisagreeProb
  convert rfl

/-- Formula for `lineDisagreeProb`. -/
theorem lineDisagreeProb_eq [Fintype F] {n d : ℕ} (T : CubesTable F n d)
    (x : Fin n → F) (σ : F) [Fintype (linesThrough F x)]
    [∀ (C : cubesThrough F x) (L : linesThrough F x), Decidable (L.1.carrier ≤ C.1.carrier)]
    [∀ (C₁ C₂ : cubesThrough F x) (L : linesThrough F x),
      Decidable (∃ (y : Fin n → F) (h₁ : y ∈ C₁.1.carrier) (h₂ : y ∈ C₂.1.carrier),
        y ∈ L.1.carrier ∧ T.fn C₁.1 ⟨y, h₁⟩ ≠ T.fn C₂.1 ⟨y, h₂⟩)]
    [∀ L : linesThrough F x, Fintype {C : cubesThrough F x // L.1.carrier ≤ C.1.carrier}] :
    let S := cubesWithVal T x σ
    lineDisagreeProb T x σ = if S.card = 0 then 0 else
      (∑ C₁ ∈ S,
        (∑ L : linesThrough F x with L.1.carrier ≤ C₁.1.carrier,
          (#(S.filter fun C₂ ↦ L.1.carrier ≤ C₂.1.carrier ∧
              ∃ (y : Fin n → F) (h₁ : y ∈ C₁.1.carrier) (h₂ : y ∈ C₂.1.carrier),
                y ∈ L.1.carrier ∧ T.fn C₁.1 ⟨y, h₁⟩ ≠ T.fn C₂.1 ⟨y, h₂⟩) : ℝ) /
            (Fintype.card {C : cubesThrough F x // L.1.carrier ≤ C.1.carrier} : ℝ)) /
          (qNum (Fintype.card F) 3 : ℝ)) /
        (S.card : ℝ) := by
  classical
  unfold lineDisagreeProb
  convert rfl

/-- Formula for `pluralityFun`. -/
theorem pluralityFun_eq [Fintype F] {n d : ℕ} (T : CubesTable F n d)
    (x : Fin n → F) (σ : F) (y : Fin n → F)
    [inst : DecidablePred fun C : cubesThrough F x ↦ y ∈ C.1.carrier] :
    pluralityFun T x σ y =
      if _ : ((cubesWithVal T x σ).filter fun C ↦ y ∈ C.1.carrier).Nonempty then
        pluralityVal (fun C : ↥((cubesWithVal T x σ).filter fun C ↦ y ∈ C.1.carrier) ↦
          T.fn C.1.1 ⟨y, (Finset.mem_filter.mp C.2).2⟩)
      else 0 := by
  classical
  unfold pluralityFun
  have hinst : inst = fun C : cubesThrough F x ↦ Classical.propDecidable (y ∈ C.1.carrier) :=
    Subsingleton.elim _ _
  subst hinst
  rfl

/-- Formula for `cubeAgreementFrac`. -/
theorem cubeAgreementFrac_eq [Fintype F] {n d : ℕ} (T : CubesTable F n d)
    (g : (Fin n → F) → F)
    [DecidablePred fun C : AffSubspace F (Fin n → F) 3 ↦ ∀ x : C.carrier, T.fn C x = g x.1] :
    cubeAgreementFrac T g =
      (#(Finset.univ.filter fun C : AffSubspace F (Fin n → F) 3 ↦
          ∀ x : C.carrier, T.fn C x = g x.1) : ℝ) /
        (Fintype.card (AffSubspace F (Fin n → F) 3) : ℝ) := by
  classical
  unfold cubeAgreementFrac
  convert rfl

/-- Formula for `cubeTestPassProb`. -/
theorem cubeTestPassProb_eq [Fintype F] {n d : ℕ} (T : CubesTable F n d)
    [DecidableRel (affineGrassmannGraph F (Fin n → F) 3 2).Adj] [DecidableRel T.agreeOn] :
    cubeTestPassProb T =
      (#(Finset.univ.filter fun p : AffSubspace F (Fin n → F) 3 × AffSubspace F (Fin n → F) 3 ↦
          (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1 p.2 ∧ T.agreeOn p.1 p.2) : ℝ) /
        (#(Finset.univ.filter fun p : AffSubspace F (Fin n → F) 3 × AffSubspace F (Fin n → F) 3 ↦
          (affineGrassmannGraph F (Fin n → F) 3 2).Adj p.1 p.2) : ℝ) := by
  classical
  unfold cubeTestPassProb
  convert rfl

/-- Formula for `agreementTestProb`. -/
theorem agreementTestProb_eq [Fintype F] {n k d : ℕ} (T : SubspaceTable F n k d) (r : ℕ)
    [∀ R : AffSubspace F (Fin n → F) r,
      Fintype {W : AffSubspace F (Fin n → F) k // R.carrier ≤ W.carrier}]
    [∀ (R : AffSubspace F (Fin n → F) r)
      (p : {W : AffSubspace F (Fin n → F) k // R.carrier ≤ W.carrier} ×
        {W : AffSubspace F (Fin n → F) k // R.carrier ≤ W.carrier}),
      Decidable (T.agreeOnSub R.carrier p.1.1 p.2.1 p.1.2 p.2.2)] :
    agreementTestProb T r =
      (∑ R : AffSubspace F (Fin n → F) r,
        (#(Finset.univ.filter fun p :
            {W : AffSubspace F (Fin n → F) k // R.carrier ≤ W.carrier} ×
            {W : AffSubspace F (Fin n → F) k // R.carrier ≤ W.carrier} ↦
              T.agreeOnSub R.carrier p.1.1 p.2.1 p.1.2 p.2.2) : ℝ) /
          ((Fintype.card {W : AffSubspace F (Fin n → F) k // R.carrier ≤ W.carrier} : ℝ) ^ 2)) /
        (Fintype.card (AffSubspace F (Fin n → F) r) : ℝ) := by
  classical
  unfold agreementTestProb
  convert rfl

/-- `affSubspaceChartEquiv W t` agrees as a point in `Fin n → F` with `affSubspaceChart W t`. -/
theorem affSubspaceChartEquiv_val {n k : ℕ} (W : AffSubspace F (Fin n → F) k) (t : Fin k → F) :
    (affSubspaceChartEquiv W t).1 = affSubspaceChart W t := by
  rfl

/-- `affSubspaceChart W` is injective. -/
theorem affSubspaceChart_injective {n k : ℕ} (W : AffSubspace F (Fin n → F) k) :
    Function.Injective (affSubspaceChart W) := fun _ _ h ↦
  (affSubspaceChartEquiv W).injective (Subtype.ext h)

end MainArgumentDefs

end Papers.arxiv_2211_09341
