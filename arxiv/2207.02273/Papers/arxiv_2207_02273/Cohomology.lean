module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Apurba Das, "A cohomological study of
   modified Rota-Baxter algebras", arXiv:2207.02273, https://arxiv.org/abs/2207.02273. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_02273.Hochschild
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Module.PUnit
public import Mathlib.Algebra.Module.ULift

import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# Cohomology of Modified Rota–Baxter Algebras

This module formalizes the cohomology theory of modified Rota–Baxter algebras from Section 3 of
Apurba Das, *A cohomological study of modified Rota-Baxter algebras* (`arXiv:2207.02273v1`, lines
584–659), building on `Hochschild.lean`, under standard Lean axioms:

1. **Induced Hochschild cohomology and adjoint deformations** (Remark 3.1, lines 584–586):
   `InducedHochschildCohomology`, `AdjointInducedCohomology`, `adjointInduced_oneCocycle_iff`.
2. **Cochain map property of $\Psi^\bullet$ and source erratum counterexample** (Proposition 3.2,
   lines 590–599; see `README.md#formalization-notes`): `inducedHochschildDiff_psiMap` over
   any commutative ring $k$, together with `psiMapLit` and `psiMapLit_not_cochainMap_rat`.
3. **Modified Rota–Baxter cochain complex and cohomology** (lines 602–645): `MRBACochain`,
   `mRBADiff`, `mRBADiff_comp_self`, `mRBADiff_one_gauge_shift`, `mRBATwoCocycle_iff`,
   `mRBATwoCoboundary_iff`, `mRBACocycles`, `mRBACoboundaries`, `HmRBA`, `HmRBA.mk`.
4. **Short exact sequence of complexes and long exact sequence in cohomology** (Theorem 3.3, lines
   648–659): `mRBAComplex`, `mRBAShortComplex`, `mRBAShortComplex_shortExact`, explicit homology
   isomorphisms, and module-level exactness starting with injectivity of $H^0_{\mathrm{mRBA}} \to
   H^0_{\mathrm{Hoch}}(A, M)$.
-/

public section

namespace Papers.arxiv_2207_02273

open CategoryTheory

universe u v w

/-! ### Induced Hochschild cohomology and adjoint operator deformations -/

section InducedHochschildCohomology

variable {k : Type u} {A : Type v} {M₀ : Type w} [CommRing k] [NonUnitalRing A] [Module k A]
  [IsScalarTower k A A] [SMulCommClass k A A] [AddCommGroup M₀] [Module k M₀] {κ : k}

/-- Canonical quotient map $Z^n(A, M) \to_k H^n(A, M)$ onto Hochschild cohomology. -/
def HochschildCohomology.mk (B : RotaBaxter.Bimodule k A M₀) (n : ℕ) :
    hochschildCocycles B n →ₗ[k] HochschildCohomology B n := Submodule.mkQ _

lemma HochschildCohomology.mk_def (B : RotaBaxter.Bimodule k A M₀) (n : ℕ) :
    HochschildCohomology.mk B n = Submodule.mkQ _ := by rfl

lemma HochschildCohomology.mk_surjective (B : RotaBaxter.Bimodule k A M₀) (n : ℕ) :
    Function.Surjective (HochschildCohomology.mk B n) := Submodule.mkQ_surjective _

@[simp, grind =]
lemma HochschildCohomology.mk_eq_zero_iff (B : RotaBaxter.Bimodule k A M₀) (n : ℕ)
    (z : hochschildCocycles B n) :
    HochschildCohomology.mk B n z = 0 ↔
      (z : HochschildCochain k A M₀ n) ∈ hochschildCoboundaries B n :=
  Submodule.Quotient.mk_eq_zero _

@[simp, grind =]
lemma HochschildCohomology.mk_eq_mk_iff (B : RotaBaxter.Bimodule k A M₀) (n : ℕ)
    (z₁ z₂ : hochschildCocycles B n) :
    HochschildCohomology.mk B n z₁ = HochschildCohomology.mk B n z₂ ↔
      (z₁ - z₂ : HochschildCochain k A M₀ n) ∈ hochschildCoboundaries B n := by
  rw [← sub_eq_zero, ← map_sub, HochschildCohomology.mk_eq_zero_iff, AddSubgroupClass.coe_sub]

section WithBimodule

variable (R : ModifiedRotaBaxterOp κ A) (M : ModifiedRotaBaxterBimodule κ R.toLinearMap M₀)

/-- Space of $n$-cocycles $Z^n(A_R, \widetilde{M}) =
\ker(\widetilde{\delta}_{\mathrm{Hoch}}^n)$. -/
def inducedHochschildCocycles (n : ℕ) : Submodule k (HochschildCochain k A M₀ n) :=
  LinearMap.ker (inducedHochschildDiff R M n)

lemma inducedHochschildCocycles_def (n : ℕ) :
    inducedHochschildCocycles R M n = LinearMap.ker (inducedHochschildDiff R M n) := by rfl

@[simp, grind =]
lemma mem_inducedHochschildCocycles_iff {n : ℕ} {f : HochschildCochain k A M₀ n} :
    f ∈ inducedHochschildCocycles R M n ↔ inducedHochschildDiff R M n f = 0 := by rfl

/-- Space of $n$-coboundaries $B^n(A_R, \widetilde{M})$. -/
def inducedHochschildCoboundaries : (n : ℕ) → Submodule k (HochschildCochain k A M₀ n)
  | 0 => ⊥
  | n + 1 => LinearMap.range (inducedHochschildDiff R M n)

lemma inducedHochschildCoboundaries_zero : inducedHochschildCoboundaries R M 0 = ⊥ := by rfl

lemma inducedHochschildCoboundaries_succ (n : ℕ) :
    inducedHochschildCoboundaries R M (n + 1) =
      LinearMap.range (inducedHochschildDiff R M n) := by rfl

@[simp, grind =]
lemma mem_inducedHochschildCoboundaries_zero_iff {f : HochschildCochain k A M₀ 0} :
    f ∈ inducedHochschildCoboundaries R M 0 ↔ f = 0 := Submodule.mem_bot k

@[simp, grind =]
lemma mem_inducedHochschildCoboundaries_succ_iff {n : ℕ} {f : HochschildCochain k A M₀ (n + 1)} :
    f ∈ inducedHochschildCoboundaries R M (n + 1) ↔
      ∃ g : HochschildCochain k A M₀ n, inducedHochschildDiff R M n g = f := LinearMap.mem_range

/-- Every induced Hochschild $n$-coboundary is an induced Hochschild $n$-cocycle. -/
lemma inducedHochschildCoboundaries_le_cocycles (n : ℕ) :
    inducedHochschildCoboundaries R M n ≤ inducedHochschildCocycles R M n := by
  cases n with
  | zero => exact bot_le
  | succ m =>
    rintro _ ⟨g, rfl⟩; exact LinearMap.congr_fun (inducedHochschildDiff_comp_self R M m) g

/-- Cohomology module $H^n_{\mathrm{Hoch}}(A_R, \widetilde{M}) = Z^n / B^n$. -/
abbrev InducedHochschildCohomology (n : ℕ) : Type (max v w) :=
  inducedHochschildCocycles R M n ⧸
    (inducedHochschildCoboundaries R M n).comap (inducedHochschildCocycles R M n).subtype

/-- Canonical quotient map $Z^n(A_R, \widetilde{M}) \to_k
H^n_{\mathrm{Hoch}}(A_R, \widetilde{M})$. -/
def InducedHochschildCohomology.mk (n : ℕ) :
    inducedHochschildCocycles R M n →ₗ[k] InducedHochschildCohomology R M n := Submodule.mkQ _

lemma InducedHochschildCohomology.mk_def (n : ℕ) :
    InducedHochschildCohomology.mk R M n = Submodule.mkQ _ := by rfl

lemma InducedHochschildCohomology.mk_surjective (n : ℕ) :
    Function.Surjective (InducedHochschildCohomology.mk R M n) := Submodule.mkQ_surjective _

@[simp, grind =]
lemma InducedHochschildCohomology.mk_eq_zero_iff (n : ℕ) (z : inducedHochschildCocycles R M n) :
    InducedHochschildCohomology.mk R M n z = 0 ↔
      (z : HochschildCochain k A M₀ n) ∈ inducedHochschildCoboundaries R M n :=
  Submodule.Quotient.mk_eq_zero _

@[simp, grind =]
lemma InducedHochschildCohomology.mk_eq_mk_iff (n : ℕ) (z₁ z₂ : inducedHochschildCocycles R M n) :
    InducedHochschildCohomology.mk R M n z₁ = InducedHochschildCohomology.mk R M n z₂ ↔
      (z₁ - z₂ : HochschildCochain k A M₀ n) ∈ inducedHochschildCoboundaries R M n := by
  rw [← sub_eq_zero, ← map_sub, InducedHochschildCohomology.mk_eq_zero_iff,
    AddSubgroupClass.coe_sub]

end WithBimodule

/-- Adjoint induced Hochschild cohomology $H^n_{\mathrm{Hoch}}(A_R, \widetilde{A})$. -/
abbrev AdjointInducedCohomology (R : ModifiedRotaBaxterOp κ A) (n : ℕ) : Type v :=
  InducedHochschildCohomology R R.adjointBimodule n

private lemma adjointBimodule_lsmul_eq (R : ModifiedRotaBaxterOp κ A) (a b : A) :
    R.adjointBimodule.lsmul a b = a * b := rfl

private lemma adjointBimodule_rsmul_eq (R : ModifiedRotaBaxterOp κ A) (a b : A) :
    R.adjointBimodule.rsmul a b = a * b := rfl

private lemma adjointBimodule_op_eq (R : ModifiedRotaBaxterOp κ A) (a : A) :
    R.adjointBimodule.op a = R a := rfl

/-- A $k$-linear map $R_1 : A \to_k A$ defines a $1$-cocycle in $Z^1(A_R, \widetilde{A})$ iff it
satisfies the linearized modified Rota–Baxter operator identity keeping multiplication fixed. -/
theorem adjointInduced_oneCocycle_iff (R : ModifiedRotaBaxterOp κ A) (R₁ : A →ₗ[k] A) :
    (hochschildCochainOneEquiv k A A).symm R₁ ∈
        inducedHochschildCocycles R R.adjointBimodule 1 ↔
      ∀ a b : A, R a * R₁ b + R₁ a * R b = R (R₁ a * b + a * R₁ b) + R₁ (R a * b + a * R b) := by
  rw [mem_inducedHochschildCocycles_iff]
  have hlin : ∀ a b : A,
      R a * R₁ b - R (a * R₁ b) + (R₁ a * R b - R (R₁ a * b)) - R₁ (R a * b + a * R b) =
        R a * R₁ b + R₁ a * R b - (R (R₁ a * b + a * R₁ b) + R₁ (R a * b + a * R b)) := by
    intro a b; rw [map_add R]; abel
  refine ⟨fun h a b ↦ ?_, fun h ↦ MultilinearMap.ext fun v ↦ ?_⟩
  · have hab : inducedHochschildDiff R R.adjointBimodule 1
        ((hochschildCochainOneEquiv k A A).symm R₁) ![a, b] = 0 := by rw [h]; rfl
    rw [inducedHochschildDiff_one_apply] at hab
    simp only [hochschildCochainOneEquiv_symm_apply, adjointBimodule_lsmul_eq,
      adjointBimodule_rsmul_eq, adjointBimodule_op_eq] at hab
    exact sub_eq_zero.mp ((hlin a b).symm.trans hab)
  · have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
    change inducedHochschildDiff R R.adjointBimodule 1 _ v = 0
    rw [hv, inducedHochschildDiff_one_apply]
    simp only [hochschildCochainOneEquiv_symm_apply, adjointBimodule_lsmul_eq,
      adjointBimodule_rsmul_eq, adjointBimodule_op_eq, hlin, sub_eq_zero.mpr (h (v 0) (v 1))]

/-- Formula for $\widetilde{\delta}_{\mathrm{Hoch}}^0(a_0)$ in $C^1(A_R, \widetilde{A})$. -/
theorem adjointInduced_oneCoboundary_apply (R : ModifiedRotaBaxterOp κ A) (a₀ a : A) :
    inducedHochschildDiff R R.adjointBimodule 0
        ((hochschildCochainZeroEquiv k A A).symm a₀) (fun _ ↦ a) =
      (a₀ * R a - R (a₀ * a)) - (R a * a₀ - R (a * a₀)) := by
  rw [inducedHochschildDiff_zero_apply]; rfl

end InducedHochschildCohomology

/-! ### Cochain morphism $\Psi^\bullet$ and counterexample to the literal even-$r$ formula -/

section PsiMapCochainMorphism

variable {k : Type u} {A : Type v} {M₀ : Type w} [CommRing k] [NonUnitalRing A] [Module k A]
  [AddCommGroup M₀] [Module k M₀] {κ : k}

private lemma substBySubset_eq {n : ℕ} (R : A →ₗ[k] A) (s : Finset (Fin n)) (v : Fin n → A)
    (i : Fin n) : substBySubset R s v i = if i ∈ s then v i else R (v i) := rfl

private lemma even_or_odd_card {α : Type*} (s : Finset α) :
    (∃ m, Even s.card ∧ ¬ Even (s.card + 1) ∧ Even (s.card + 2) ∧
      s.card / 2 = m ∧ (s.card + 1 - 1) / 2 = m ∧ (s.card + 2) / 2 = m + 1) ∨
    (∃ m, ¬ Even s.card ∧ Even (s.card + 1) ∧ ¬ Even (s.card + 2) ∧
      (s.card - 1) / 2 = m ∧ (s.card + 1) / 2 = m + 1 ∧ (s.card + 2 - 1) / 2 = m + 1) := by
  by_cases hs : Even s.card
  · obtain ⟨m, hm⟩ := hs
    exact Or.inl ⟨m, ⟨m, hm⟩, fun ⟨t, ht⟩ ↦ by omega, ⟨m + 1, by omega⟩,
      by omega, by omega, by omega⟩
  · have : s.card % 2 = 1 := by by_contra h; exact hs ⟨s.card / 2, by omega⟩
    exact Or.inr ⟨s.card / 2, hs, ⟨s.card / 2 + 1, by omega⟩, fun ⟨t, ht⟩ ↦ by omega,
      by omega, by omega, by omega⟩

private lemma sum_finset_split_elem {α β : Type*} [Fintype α] [DecidableEq α] [AddCommMonoid β]
    (a : α) (P : Finset α → Prop) [DecidablePred P] (hP : ∀ S : Finset α, P (insert a S) ↔ P S)
    (G : Finset α → β) :
    ∑ S ∈ Finset.univ.filter P, G S =
      ∑ S ∈ Finset.univ.filter (fun S ↦ P S ∧ a ∉ S), (G S + G (insert a S)) := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter P) (fun S ↦ a ∈ S) G]
  have hnot : (Finset.univ.filter P).filter (fun S ↦ a ∉ S) =
      Finset.univ.filter (fun S ↦ P S ∧ a ∉ S) := by ext S; simp
  rw [hnot, Finset.sum_add_distrib, add_comm]; congr 1; symm
  refine Finset.sum_bij (fun S _ ↦ insert a S) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro S hS; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    exact ⟨(hP S).mpr hS.1, Finset.mem_insert_self a S⟩
  · intro S₁ hS₁ S₂ hS₂ heq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS₁ hS₂
    simpa [Finset.erase_insert hS₁.2, Finset.erase_insert hS₂.2] using
      congrArg (fun T : Finset α ↦ T.erase a) heq
  · intro T hT; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
    have hPT : P (insert a (T.erase a)) := by simpa [Finset.insert_erase hT.2] using hT.1
    exact ⟨T.erase a, by simp [Finset.mem_filter, (hP (T.erase a)).mp hPT],
      Finset.insert_erase hT.2⟩

private def liftSucc {n : ℕ} (s : Finset (Fin n)) : Finset (Fin (n + 1)) :=
  s.map ⟨Fin.succ, Fin.succ_injective n⟩

private lemma sum_finset_fin_succ {β : Type*} [AddCommMonoid β] {n : ℕ}
    (G : Finset (Fin (n + 1)) → β) :
    ∑ S : Finset (Fin (n + 1)), G S =
      ∑ s : Finset (Fin n), (G (liftSucc s) + G (insert 0 (liftSucc s))) := by
  have huniv : (Finset.univ : Finset (Finset (Fin (n + 1)))) =
      Finset.univ.filter (fun _ ↦ True) := by ext; simp
  rw [huniv, sum_finset_split_elem (0 : Fin (n + 1)) (fun _ ↦ True) (fun _ ↦ Iff.rfl) G]; symm
  refine Finset.sum_bij (fun s _ ↦ liftSucc s) (fun _ _ ↦ by simp [liftSucc])
    (fun _ _ _ _ h ↦ Finset.map_injective _ h) ?_ (fun _ _ ↦ rfl)
  intro S hS; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
  refine ⟨Finset.univ.filter (fun j : Fin n ↦ j.succ ∈ S), Finset.mem_univ _, ?_⟩
  ext x; rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨j, rfl⟩ <;> simp [liftSucc, hS]

private def liftCastSucc {n : ℕ} (s : Finset (Fin n)) : Finset (Fin (n + 1)) :=
  s.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩

private lemma sum_finset_fin_castSucc {β : Type*} [AddCommMonoid β] {n : ℕ}
    (G : Finset (Fin (n + 1)) → β) :
    ∑ S : Finset (Fin (n + 1)), G S =
      ∑ s : Finset (Fin n), (G (liftCastSucc s) + G (insert (Fin.last n) (liftCastSucc s))) := by
  have huniv : (Finset.univ : Finset (Finset (Fin (n + 1)))) =
      Finset.univ.filter (fun _ ↦ True) := by ext; simp
  rw [huniv, sum_finset_split_elem (Fin.last n) (fun _ ↦ True) (fun _ ↦ Iff.rfl) G]; symm
  refine Finset.sum_bij (fun s _ ↦ liftCastSucc s)
    (fun _ _ ↦ by simp [liftCastSucc, (Fin.castSucc_lt_last _).ne])
    (fun _ _ _ _ h ↦ Finset.map_injective _ h) ?_ (fun _ _ ↦ rfl)
  intro S hS; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
  refine ⟨Finset.univ.filter (fun j : Fin n ↦ j.castSucc ∈ S), Finset.mem_univ _, ?_⟩
  ext x; rcases Fin.eq_castSucc_or_eq_last x with ⟨j, rfl⟩ | rfl <;>
    simp [liftCastSucc, (Fin.castSucc_lt_last _).ne, hS]

private theorem psiMap_leftFace (R : ModifiedRotaBaxterOp κ A)
    (M : ModifiedRotaBaxterBimodule κ R.toLinearMap M₀) (n : ℕ)
    (f : HochschildCochain k A M₀ n) (v : Fin (n + 1) → A) :
    M.lsmul (R (v 0)) (psiMap R M n f (Fin.tail v)) -
        M.op (M.lsmul (v 0) (psiMap R M n f (Fin.tail v))) =
      psiMap R M (n + 1) (leftFace M.toBimodule n f) v := by
  rw [psiMap_apply, psiMap_apply, map_sum, map_sum, map_sum, ← Finset.sum_sub_distrib,
    sum_finset_fin_succ]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have h0not : (0 : Fin (n + 1)) ∉ liftSucc s := by simp [liftSucc]
  have hcard0 : (liftSucc s).card = s.card := Finset.card_map _
  have hcard1 : (insert (0 : Fin (n + 1)) (liftSucc s)).card = s.card + 1 := by
    rw [Finset.card_insert_of_notMem h0not, hcard0]
  have htail0 : Fin.tail (substBySubset R.toLinearMap (liftSucc s) v) =
      substBySubset R.toLinearMap s (Fin.tail v) := by
    ext j; simp [Fin.tail, substBySubset_eq, liftSucc]
  have htail1 : Fin.tail (substBySubset R.toLinearMap (insert 0 (liftSucc s)) v) =
      substBySubset R.toLinearMap s (Fin.tail v) := by
    ext j; simp [Fin.tail, substBySubset_eq, liftSucc, Fin.succ_ne_zero]
  have hv0_0 : substBySubset R.toLinearMap (liftSucc s) v 0 = R (v 0) := by
    simp [substBySubset_eq, h0not]
  have hv0_1 : substBySubset R.toLinearMap (insert 0 (liftSucc s)) v 0 = v 0 := by
    simp [substBySubset_eq]
  simp only [leftFace_apply, hcard0, hcard1, htail0, htail1, hv0_0, hv0_1]
  set u := f (substBySubset R.toLinearMap s (Fin.tail v))
  rcases even_or_odd_card s with ⟨m, h0, h1, _, d0, d1, _⟩ | ⟨m, h0, h1, _, d0, d1, _⟩
  · simp only [h0, h1, ↓reduceIte, d0, d1, map_smul, sub_eq_add_neg]
  · simp only [h0, h1, ↓reduceIte, d0, d1, map_neg, map_smul]
    have hmod := M.lsmul_op_eq (v 0) u
    simp only [ModifiedRotaBaxterOp.toLinearMap_apply, map_add] at hmod
    have hp : (-κ) ^ (m + 1) • M.lsmul (v 0) u = -((-κ) ^ m • (κ • M.lsmul (v 0) u)) := by
      rw [pow_succ, mul_smul, neg_smul, smul_neg]
    rw [hmod, hp, smul_add, smul_add]; abel

private theorem psiMap_rightFace (R : ModifiedRotaBaxterOp κ A)
    (M : ModifiedRotaBaxterBimodule κ R.toLinearMap M₀) (n : ℕ)
    (f : HochschildCochain k A M₀ n) (v : Fin (n + 1) → A) :
    M.rsmul (psiMap R M n f (Fin.init v)) (R (v (Fin.last n))) -
        M.op (M.rsmul (psiMap R M n f (Fin.init v)) (v (Fin.last n))) =
      psiMap R M (n + 1) (rightFace M.toBimodule n f) v := by
  rw [psiMap_apply, psiMap_apply, LinearMap.map_sum₂, LinearMap.map_sum₂, map_sum,
    ← Finset.sum_sub_distrib, sum_finset_fin_castSucc]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hlnot : Fin.last n ∉ liftCastSucc s := by simp [liftCastSucc, (Fin.castSucc_lt_last _).ne]
  have hcard0 : (liftCastSucc s).card = s.card := Finset.card_map _
  have hcard1 : (insert (Fin.last n) (liftCastSucc s)).card = s.card + 1 := by
    rw [Finset.card_insert_of_notMem hlnot, hcard0]
  have hinit0 : Fin.init (substBySubset R.toLinearMap (liftCastSucc s) v) =
      substBySubset R.toLinearMap s (Fin.init v) := by
    ext j; simp [Fin.init, substBySubset_eq, liftCastSucc]
  have hinit1 : Fin.init (substBySubset R.toLinearMap (insert (Fin.last n) (liftCastSucc s)) v) =
      substBySubset R.toLinearMap s (Fin.init v) := by
    ext j; simp [Fin.init, substBySubset_eq, liftCastSucc, (Fin.castSucc_lt_last j).ne]
  have hvl_0 : substBySubset R.toLinearMap (liftCastSucc s) v (Fin.last n) = R (v (Fin.last n)) :=
    by simp [substBySubset_eq, hlnot]
  have hvl_1 : substBySubset R.toLinearMap (insert (Fin.last n) (liftCastSucc s)) v (Fin.last n) =
      v (Fin.last n) := by simp [substBySubset_eq]
  simp only [rightFace_apply, hcard0, hcard1, hinit0, hinit1, hvl_0, hvl_1]
  set u := f (substBySubset R.toLinearMap s (Fin.init v))
  set b := v (Fin.last n)
  rcases even_or_odd_card s with ⟨m, h0, h1, _, d0, d1, _⟩ | ⟨m, h0, h1, _, d0, d1, _⟩
  · simp only [h0, h1, ↓reduceIte, d0, d1, map_smul, LinearMap.smul_apply, sub_eq_add_neg]
  · simp only [h0, h1, ↓reduceIte, d0, d1, map_neg, map_smul, LinearMap.neg_apply,
      LinearMap.smul_apply]
    have hmod := M.op_rsmul_eq u b
    simp only [ModifiedRotaBaxterOp.toLinearMap_apply, map_add] at hmod
    have hp : (-κ) ^ (m + 1) • M.rsmul u b = -((-κ) ^ m • (κ • M.rsmul u b)) := by
      rw [pow_succ, mul_smul, neg_smul, smul_neg]
    rw [hmod, hp, smul_add, smul_add]; abel

private def skipIdx {n : ℕ} (i j : Fin n) : Fin (n + 1) :=
  if (j : ℕ) < i then j.castSucc else j.succ

private lemma skipIdx_injective {n : ℕ} (i : Fin n) : Function.Injective (skipIdx i) := by
  intro j₁ j₂ h; have hv := congrArg Fin.val h; simp only [skipIdx] at hv
  split_ifs at hv <;> simp only [Fin.val_castSucc, Fin.val_succ] at hv <;>
    exact Fin.ext (by omega)

private def liftSkip {n : ℕ} (i : Fin n) (s : Finset (Fin n)) : Finset (Fin (n + 1)) :=
  s.map ⟨skipIdx i, skipIdx_injective i⟩

private lemma notMem_liftSkip_castSucc {n : ℕ} (i : Fin n) (s : Finset (Fin n)) :
    i.castSucc ∉ liftSkip i s := by
  simp only [liftSkip, Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
  intro j _ heq; have hv := congrArg Fin.val heq; simp only [skipIdx] at hv
  split_ifs at hv <;> simp only [Fin.val_castSucc, Fin.val_succ] at hv <;> omega

private lemma notMem_liftSkip_succ {n : ℕ} {i : Fin n} {s : Finset (Fin n)} (his : i ∉ s) :
    i.succ ∉ liftSkip i s := by
  simp only [liftSkip, Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
  intro j hjs heq; have hjne : j ≠ i := fun h ↦ his (h ▸ hjs)
  have hv := congrArg Fin.val heq; simp only [skipIdx] at hv
  split_ifs at hv <;> simp only [Fin.val_castSucc, Fin.val_succ] at hv
  · omega
  · exact hjne (Fin.ext (by omega))

private lemma sum_finset_fin_skip_pair {β : Type*} [AddCommMonoid β] {n : ℕ} (i : Fin n)
    (G : Finset (Fin (n + 1)) → β) :
    ∑ S : Finset (Fin (n + 1)), G S =
      ∑ s ∈ Finset.univ.filter (fun s : Finset (Fin n) ↦ i ∉ s),
        (G (liftSkip i s) + G (insert i.succ (liftSkip i s)) +
          (G (insert i.castSucc (liftSkip i s)) +
            G (insert i.castSucc (insert i.succ (liftSkip i s))))) := by
  have huniv : (Finset.univ : Finset (Finset (Fin (n + 1)))) =
      Finset.univ.filter (fun _ ↦ True) := by ext; simp
  have hne_cs : i.castSucc ≠ i.succ := fun h ↦ by
    have := congrArg Fin.val h; simp only [Fin.val_castSucc, Fin.val_succ] at this; omega
  rw [huniv, sum_finset_split_elem i.castSucc (fun _ ↦ True) (fun _ ↦ Iff.rfl) G]
  have hP : ∀ S : Finset (Fin (n + 1)),
      (True ∧ i.castSucc ∉ insert i.succ S) ↔ (True ∧ i.castSucc ∉ S) := fun S ↦ by
    simp [Finset.mem_insert, hne_cs]
  rw [sum_finset_split_elem i.succ (fun S ↦ True ∧ i.castSucc ∉ S) hP]; symm
  refine Finset.sum_bij (fun s _ ↦ liftSkip i s) ?_ (fun _ _ _ _ h ↦ Finset.map_injective _ h) ?_
    (fun _ _ ↦ add_add_add_comm _ _ _ _)
  · intro s hs; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    exact ⟨notMem_liftSkip_castSucc i s, notMem_liftSkip_succ hs⟩
  · intro S hS; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    refine ⟨Finset.univ.filter (fun j : Fin n ↦ j ≠ i ∧ skipIdx i j ∈ S), by simp, ?_⟩
    ext x; rcases lt_trichotomy (x : ℕ) (i : ℕ) with hx | hx | hx
    · let j : Fin n := ⟨x, Nat.lt_trans hx i.isLt⟩
      have hjx : skipIdx i j = x := by simp [skipIdx, j, hx]
      simp only [liftSkip, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨_, ⟨_, hj'S⟩, h⟩ ↦ h ▸ hj'S, fun hxS ↦ ⟨j, ⟨Fin.ne_of_lt hx, hjx ▸ hxS⟩, hjx⟩⟩
    · obtain rfl : x = i.castSucc := Fin.ext hx; simp [notMem_liftSkip_castSucc, hS.1]
    · by_cases hx1 : (x : ℕ) = (i : ℕ) + 1
      · obtain rfl : x = i.succ := Fin.ext hx1
        exact iff_of_false (notMem_liftSkip_succ (by simp)) hS.2
      · let j : Fin n := ⟨(x : ℕ) - 1, by omega⟩
        have hjgt : ¬ (j : ℕ) < i := by simp [j]; omega
        have hjx : skipIdx i j = x := Fin.ext (by simp [skipIdx, hjgt, j]; omega)
        have hjne : j ≠ i := Fin.ext_iff.not.mpr (by simp [j]; omega)
        simp only [liftSkip, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨_, ⟨_, hj'S⟩, h⟩ ↦ h ▸ hj'S, fun hxS ↦ ⟨j, ⟨hjne, hjx ▸ hxS⟩, hjx⟩⟩

private lemma faceMul_subst_liftSkip {n : ℕ} (R : A →ₗ[k] A) (v : Fin (n + 1) → A) (i : Fin n)
    (s : Finset (Fin n)) (S : Finset (Fin (n + 1)))
    (hS : ∀ j : Fin n, j ≠ i → (skipIdx i j ∈ S ↔ j ∈ s)) :
    faceMul (substBySubset R S v) i = Function.update (substBySubset R s (faceMul v i)) i
      (substBySubset R S v i.castSucc * substBySubset R S v i.succ) := by
  ext j; by_cases hji : j = i
  · subst hji; rw [faceMul_eq, Function.update_self]
  · rw [Function.update_of_ne hji]; rcases lt_trichotomy (j : ℕ) (i : ℕ) with hj | hj | hj
    · have hmem : j.castSucc ∈ S ↔ j ∈ s := by simpa [skipIdx, hj] using hS j hji
      rw [faceMul_lt _ _ _ hj, substBySubset_eq, substBySubset_eq, faceMul_lt _ _ _ hj]
      by_cases hjs : j ∈ s <;> simp [hjs, hmem]
    · exact absurd (Fin.ext hj) hji
    · have hnotlt : ¬ (j : ℕ) < i := Nat.not_lt.mpr (Nat.le_of_lt hj)
      have hmem : j.succ ∈ S ↔ j ∈ s := by simpa [skipIdx, hnotlt] using hS j hji
      rw [faceMul_gt _ _ _ hj, substBySubset_eq, substBySubset_eq, faceMul_gt _ _ _ hj]
      by_cases hjs : j ∈ s <;> simp [hjs, hmem]

/-- Literal transcription of the displayed formula for $\Psi^n$ in the preprint, where nonempty
even-cardinality subsets $I$ of size $r \ge 2$ carry $-(-\kappa)^{r/2 + 1} (S \circ f)(\dots)$. -/
def psiMapLit (R : ModifiedRotaBaxterOp κ A)
    (M : ModifiedRotaBaxterBimodule κ R.toLinearMap M₀) (n : ℕ) :
    HochschildCochain k A M₀ n →ₗ[k] HochschildCochain k A M₀ n :=
  ∑ s : Finset (Fin n),
    if s = ∅ then compSubstBySubset R.toLinearMap ∅
    else if ¬ Even s.card then
      (-((-κ) ^ ((s.card - 1) / 2))) •
        ((LinearMap.compMultilinearMapₗ k M.op).comp (compSubstBySubset R.toLinearMap s))
    else
      (-((-κ) ^ (s.card / 2 + 1))) •
        ((LinearMap.compMultilinearMapₗ k M.op).comp (compSubstBySubset R.toLinearMap s))

lemma psiMapLit_apply (R : ModifiedRotaBaxterOp κ A)
    (M : ModifiedRotaBaxterBimodule κ R.toLinearMap M₀) (n : ℕ)
    (f : HochschildCochain k A M₀ n) (v : Fin n → A) :
    psiMapLit R M n f v = ∑ s : Finset (Fin n),
      if s = ∅ then f (substBySubset R.toLinearMap ∅ v)
      else if ¬ Even s.card then
        -((-κ) ^ ((s.card - 1) / 2) • M.op (f (substBySubset R.toLinearMap s v)))
      else -((-κ) ^ (s.card / 2 + 1) • M.op (f (substBySubset R.toLinearMap s v))) := by
  simp only [psiMapLit, LinearMap.sum_apply, sum_apply]
  exact Finset.sum_congr rfl fun s _ ↦ by split_ifs <;> simp [neg_smul]

variable [IsScalarTower k A A] [SMulCommClass k A A]

private theorem psiMap_mulFace (R : ModifiedRotaBaxterOp κ A)
    (M : ModifiedRotaBaxterBimodule κ R.toLinearMap M₀) (n : ℕ) (i : Fin n)
    (f : HochschildCochain k A M₀ n) (v : Fin (n + 1) → A) :
    psiMap R M n f
        (fun j ↦ if (j : ℕ) < i then v j.castSucc
          else if j = i then R (v i.castSucc) * v i.succ + v i.castSucc * R (v i.succ)
          else v j.succ) =
      psiMap R M (n + 1) (mulFace n i f) v := by
  classical
  let w : Fin n → A := fun j ↦
    if (j : ℕ) < i then v j.castSucc
    else if j = i then R (v i.castSucc) * v i.succ + v i.castSucc * R (v i.succ) else v j.succ
  have hwj : ∀ j : Fin n, j ≠ i → w j = faceMul v i j := fun j hji ↦ by
    by_cases hj : (j : ℕ) < i
    · rw [faceMul_lt v i j hj]; exact ite_eq_left_iff.mpr fun h ↦ absurd hj h
    · have hjgt : (i : ℕ) < j := lt_of_le_of_ne (Nat.not_lt.mp hj) fun h ↦ hji (Fin.ext h.symm)
      rw [faceMul_gt v i j hjgt]
      exact (ite_eq_right_iff.mpr fun h ↦ absurd h hj).trans
        (ite_eq_right_iff.mpr fun h ↦ absurd h hji)
  change psiMap R M n f w = psiMap R M (n + 1) (mulFace n i f) v
  rw [psiMap_apply, psiMap_apply]
  have huniv_n : (Finset.univ : Finset (Finset (Fin n))) = Finset.univ.filter (fun _ ↦ True) := by
    ext; simp
  rw [huniv_n, sum_finset_split_elem i (fun _ ↦ True) (fun _ ↦ Iff.rfl),
    sum_finset_fin_skip_pair i]
  have hfilter : Finset.univ.filter (fun s : Finset (Fin n) ↦ True ∧ i ∉ s) =
      Finset.univ.filter (fun s : Finset (Fin n) ↦ i ∉ s) := by ext; simp
  rw [hfilter]; refine Finset.sum_congr rfl fun s hs ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
  set base := substBySubset R.toLinearMap s (faceMul v i)
  have hw0 : substBySubset R.toLinearMap s w =
      Function.update base i (R (v i.castSucc) * R (v i.succ) - κ • (v i.castSucc * v i.succ)) :=
    funext fun j ↦ by
      by_cases hji : j = i
      · subst hji; rw [Function.update_self, substBySubset_eq]
        have hwi : w j = R (v j.castSucc) * v j.succ + v j.castSucc * R (v j.succ) := by simp [w]
        simp only [hs, ↓reduceIte, hwi, ModifiedRotaBaxterOp.toLinearMap_apply]
        simpa only [inducedMul_apply, ModifiedRotaBaxterOp.toLinearMap_apply] using
          R.isModifiedRotaBaxterOp.map_inducedMul (v j.castSucc) (v j.succ)
      · rw [Function.update_of_ne hji, substBySubset_eq, hwj j hji]; rfl
  have hw1 : substBySubset R.toLinearMap (insert i s) w =
      Function.update base i (R (v i.castSucc) * v i.succ + v i.castSucc * R (v i.succ)) :=
    funext fun j ↦ by
      by_cases hji : j = i
      · subst hji; rw [Function.update_self, substBySubset_eq]; simp [w]
      · rw [Function.update_of_ne hji, substBySubset_eq, hwj j hji]
        simp only [base, substBySubset_eq, Finset.mem_insert, hji, false_or]
  set S₀₀ := liftSkip i s; set S₀₁ := insert i.succ S₀₀
  set S₁₀ := insert i.castSucc S₀₀; set S₁₁ := insert i.castSucc S₀₁
  have hne_cs : i.castSucc ≠ i.succ := fun h ↦ by
    have := congrArg Fin.val h; simp only [Fin.val_castSucc, Fin.val_succ] at this; omega
  have hcs_not00 : i.castSucc ∉ S₀₀ := notMem_liftSkip_castSucc i s
  have hs_not00 : i.succ ∉ S₀₀ := notMem_liftSkip_succ hs
  have hcs_not01 : i.castSucc ∉ S₀₁ := by simp [S₀₁, hne_cs, hcs_not00]
  have hskip_ne : ∀ j : Fin n, j ≠ i → skipIdx i j ≠ i.castSucc ∧ skipIdx i j ≠ i.succ := by
    intro j hji; constructor <;> intro h <;> have hv := congrArg Fin.val h <;>
      simp only [skipIdx] at hv
    · split_ifs at hv <;> simp only [Fin.val_castSucc, Fin.val_succ] at hv <;> omega
    · split_ifs at hv <;> simp only [Fin.val_castSucc, Fin.val_succ] at hv
      · omega
      · exact hji (Fin.ext (by omega))
  have hmem00 : ∀ j : Fin n, j ≠ i → (skipIdx i j ∈ S₀₀ ↔ j ∈ s) := fun j _ ↦ by
    simp [S₀₀, liftSkip]
  have hf00 : faceMul (substBySubset R.toLinearMap S₀₀ v) i =
      Function.update base i (R (v i.castSucc) * R (v i.succ)) := by
    rw [faceMul_subst_liftSkip R.toLinearMap v i s S₀₀ hmem00]
    simp [base, substBySubset_eq, hcs_not00, hs_not00]
  have hf01 : faceMul (substBySubset R.toLinearMap S₀₁ v) i =
      Function.update base i (R (v i.castSucc) * v i.succ) := by
    rw [faceMul_subst_liftSkip R.toLinearMap v i s S₀₁ fun j hji ↦ by
      simp [S₀₁, (hskip_ne j hji).2, hmem00 j hji]]
    simp [base, substBySubset_eq, S₀₁, hne_cs, hcs_not00]
  have hf10 : faceMul (substBySubset R.toLinearMap S₁₀ v) i =
      Function.update base i (v i.castSucc * R (v i.succ)) := by
    rw [faceMul_subst_liftSkip R.toLinearMap v i s S₁₀ fun j hji ↦ by
      simp [S₁₀, (hskip_ne j hji).1, hmem00 j hji]]
    simp [base, substBySubset_eq, S₁₀, hne_cs.symm, hs_not00]
  have hf11 : faceMul (substBySubset R.toLinearMap S₁₁ v) i =
      Function.update base i (v i.castSucc * v i.succ) := by
    rw [faceMul_subst_liftSkip R.toLinearMap v i s S₁₁ fun j hji ↦ by
      simp [S₁₁, S₀₁, (hskip_ne j hji).1, (hskip_ne j hji).2, hmem00 j hji]]
    simp [base, substBySubset_eq, S₁₁, S₀₁]
  have hc_ins : (insert i s).card = s.card + 1 := Finset.card_insert_of_notMem hs
  have hc00 : S₀₀.card = s.card := Finset.card_map _
  have hc01 : S₀₁.card = s.card + 1 := by rw [Finset.card_insert_of_notMem hs_not00, hc00]
  have hc10 : S₁₀.card = s.card + 1 := by rw [Finset.card_insert_of_notMem hcs_not00, hc00]
  have hc11 : S₁₁.card = s.card + 2 := by rw [Finset.card_insert_of_notMem hcs_not01, hc01]
  simp only [mulFace_apply, hw0, hw1, hf00, hf01, hf10, hf11, hc_ins, hc00, hc01, hc10, hc11,
    sub_eq_add_neg (R (v i.castSucc) * R (v i.succ)), f.map_update_add, f.map_update_neg,
    f.map_update_smul, RingHom.id_apply]
  have hp : ∀ (m : ℕ) (x : M₀), (-κ) ^ (m + 1) • x = -((-κ) ^ m • (κ • x)) := fun m x ↦ by
    rw [pow_succ, mul_smul, neg_smul, smul_neg]
  rcases even_or_odd_card s with ⟨m, h0, h1, h2, d0, d1, d2⟩ | ⟨m, h0, h1, h2, d0, d1, d2⟩
  · simp only [h0, h1, h2, ↓reduceIte, d0, d1, d2, map_add, smul_add, smul_neg, hp]; abel
  · simp only [h0, h1, h2, ↓reduceIte, d0, d1, d2, map_add, map_neg, map_smul, smul_add,
      smul_neg, hp]; abel

/-- The maps $\Psi^n : C^n(A, M) \to_k C^n(A_R, \widetilde{M})$ form a morphism of cochain
complexes over any commutative ring $k$: $\widetilde{\delta}_{\mathrm{Hoch}}^n \circ \Psi^n =
\Psi^{n+1} \circ \delta_{\mathrm{Hoch}}^n$. -/
theorem inducedHochschildDiff_psiMap (R : ModifiedRotaBaxterOp κ A)
    (M : ModifiedRotaBaxterBimodule κ R.toLinearMap M₀) (n : ℕ) :
    (inducedHochschildDiff R M n).comp (psiMap R M n) =
      (psiMap R M (n + 1)).comp (hochschildDiff M.toBimodule n) := by
  apply LinearMap.ext; intro f; apply MultilinearMap.ext; intro v
  rw [LinearMap.comp_apply, LinearMap.comp_apply, inducedHochschildDiff_apply,
    psiMap_leftFace, psiMap_rightFace]
  have hhd : hochschildDiff M.toBimodule n f =
      ((-1 : ℤ) ^ (n + 1)) • leftFace M.toBimodule n f + rightFace M.toBimodule n f +
        ∑ i : Fin n, ((-1 : ℤ) ^ ((i : ℕ) + n + 2)) • mulFace n i f :=
    MultilinearMap.ext fun w ↦ by
      rw [hochschildDiff_apply]
      simp only [add_apply, smul_apply, sum_apply, leftFace_apply, rightFace_apply, mulFace_apply]
  rw [hhd, map_add, map_add, map_zsmul, map_sum]; simp only [add_apply, smul_apply, sum_apply]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_zsmul, smul_apply, psiMap_mulFace]

@[simp, grind =]
lemma inducedHochschildDiff_psiMap_apply (R : ModifiedRotaBaxterOp κ A)
    (M : ModifiedRotaBaxterBimodule κ R.toLinearMap M₀) (n : ℕ) (f : HochschildCochain k A M₀ n) :
    inducedHochschildDiff R M n (psiMap R M n f) =
      psiMap R M (n + 1) (hochschildDiff M.toBimodule n f) :=
  LinearMap.congr_fun (inducedHochschildDiff_psiMap R M n) f

/-- Concrete counterexample over $\mathbb{Q}$ showing that `psiMapLit` fails to commute with the
Hochschild differentials at degree $n = 1$ on $(\mathbb{Q}, \mathrm{id}_{\mathbb{Q}})$ of weight
$-1$ with its adjoint bimodule. -/
theorem psiMapLit_not_cochainMap_rat :
    let R : ModifiedRotaBaxterOp (-1 : ℚ) ℚ :=
      ModifiedRotaBaxterOp.ofIsModifiedRotaBaxterOp LinearMap.id isModifiedRotaBaxterOp_id_neg_one
    let f : HochschildCochain ℚ ℚ ℚ 1 := (hochschildCochainOneEquiv ℚ ℚ ℚ).symm LinearMap.id
    inducedHochschildDiff R R.adjointBimodule 1 (psiMapLit R R.adjointBimodule 1 f) ≠
      psiMapLit R R.adjointBimodule 2 (hochschildDiff R.adjointBimodule.toBimodule 1 f) := by
  intro R f h
  have hval := congrArg (fun g : HochschildCochain ℚ ℚ ℚ 2 ↦ g ![1, 1]) h
  have hf1 : psiMapLit R R.adjointBimodule 1 f = 0 := MultilinearMap.ext fun v ↦ by
    change psiMapLit R R.adjointBimodule 1 f v = 0
    have huniv : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by decide
    rw [psiMapLit_apply, huniv, Finset.sum_pair (by decide)]
    have hs0 : substBySubset R.toLinearMap ∅ v = v := funext fun i ↦ by simp [substBySubset_eq, R]
    have hs1 : substBySubset R.toLinearMap {0} v = v := funext fun i ↦ by
      fin_cases i; simp [substBySubset_eq]
    have hne : ({0} : Finset (Fin 1)) ≠ ∅ := by decide
    simp only [↓reduceIte, hne, Finset.card_singleton, Nat.not_even_one, not_false_eq_true,
      Nat.sub_self, Nat.zero_div, pow_zero, one_smul, hs0, hs1]
    exact add_neg_cancel (f v)
  have hlhs : inducedHochschildDiff R R.adjointBimodule 1 (psiMapLit R R.adjointBimodule 1 f)
      ![1, 1] = 0 := by rw [hf1, map_zero]; rfl
  have hdiff : ∀ a b : ℚ, hochschildDiff R.adjointBimodule.toBimodule 1 f ![a, b] = a * b := by
    intro a b; rw [hochschildDiff_one_apply]; change a * b - a * b + a * b = a * b; ring
  have hrhs : psiMapLit R R.adjointBimodule 2 (hochschildDiff R.adjointBimodule.toBimodule 1 f)
      ![1, 1] = -2 := by
    have huniv : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide
    rw [psiMapLit_apply, huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    have hsub : ∀ s : Finset (Fin 2), substBySubset R.toLinearMap s ![1, 1] = ![1, 1] :=
      fun s ↦ by ext i; fin_cases i <;> simp [substBySubset_eq, R]
    simp only [hsub, hdiff, mul_one, adjointBimodule_op_eq]
    have hR1 : R (1 : ℚ) = 1 := rfl
    have h0ne : ({0} : Finset (Fin 2)) ≠ ∅ := by decide
    have h1ne : ({1} : Finset (Fin 2)) ≠ ∅ := by decide
    have h01ne : ({0, 1} : Finset (Fin 2)) ≠ ∅ := by decide
    have hc01 : ({0, 1} : Finset (Fin 2)).card = 2 := by decide
    simp only [↓reduceIte, h0ne, h1ne, h01ne, Finset.card_singleton, hc01, Nat.not_even_one,
      not_false_eq_true, even_two, not_true_eq_false, hR1]; norm_num
  rw [hlhs, hrhs] at hval; norm_num at hval

end PsiMapCochainMorphism

/-! ### Modified Rota–Baxter cochain complex and cohomology -/

section MRBACohomology

variable {k : Type u} {A : Type v} {M₀ : Type w} [CommRing k] [NonUnitalRing A] [Module k A]
  [AddCommGroup M₀] [Module k M₀] {κ : k}

/-- The $n$-th modified Rota–Baxter cochain module $C^n_{\mathrm{mRBA}}((A, R), (M, S))$:
`ULift.{v} M₀` in degree $0$ and $C^{n+1}(A, M) \oplus C^n(A_R, \widetilde{M})$ in degree
$n + 1$. -/
abbrev MRBACochain (R : ModifiedRotaBaxterOp κ A)
    (_M : ModifiedRotaBaxterBimodule κ R.toLinearMap M₀) : ℕ → Type (max v w)
  | 0 => ULift.{v} M₀
  | n + 1 => HochschildCochain k A M₀ (n + 1) × HochschildCochain k A M₀ n

instance instAddCommGroupMRBACochain (R : ModifiedRotaBaxterOp κ A)
    (M : ModifiedRotaBaxterBimodule κ R.toLinearMap M₀) :
    (n : ℕ) → AddCommGroup (MRBACochain R M n)
  | 0 => inferInstanceAs (AddCommGroup (ULift.{v} M₀))
  | n + 1 => inferInstanceAs
      (AddCommGroup (HochschildCochain k A M₀ (n + 1) × HochschildCochain k A M₀ n))

instance instModuleMRBACochain (R : ModifiedRotaBaxterOp κ A)
    (M : ModifiedRotaBaxterBimodule κ R.toLinearMap M₀) : (n : ℕ) → Module k (MRBACochain R M n)
  | 0 => inferInstanceAs (Module k (ULift.{v} M₀))
  | n + 1 => inferInstanceAs
      (Module k (HochschildCochain k A M₀ (n + 1) × HochschildCochain k A M₀ n))

/-- Canonical $k$-linear isomorphism $C^0_{\mathrm{mRBA}}((A, R), (M, S)) \simeq_k M_0$. -/
def mRBACochainZeroEquiv (R : ModifiedRotaBaxterOp κ A)
    (M : ModifiedRotaBaxterBimodule κ R.toLinearMap M₀) : MRBACochain R M 0 ≃ₗ[k] M₀ :=
  ULift.moduleEquiv

@[grind =]
lemma mRBACochainZeroEquiv_apply (R : ModifiedRotaBaxterOp κ A)
    (M : ModifiedRotaBaxterBimodule κ R.toLinearMap M₀) (u : MRBACochain R M 0) :
    mRBACochainZeroEquiv R M u = u.down := by rfl

@[grind =]
lemma mRBACochainZeroEquiv_symm_apply (R : ModifiedRotaBaxterOp κ A)
    (M : ModifiedRotaBaxterBimodule κ R.toLinearMap M₀) (m : M₀) :
    (mRBACochainZeroEquiv R M).symm m = ULift.up m := by rfl

lemma MRBACochain.zero_ext {R : ModifiedRotaBaxterOp κ A}
    {M : ModifiedRotaBaxterBimodule κ R.toLinearMap M₀} {u₁ u₂ : MRBACochain R M 0}
    (h : mRBACochainZeroEquiv R M u₁ = mRBACochainZeroEquiv R M u₂) : u₁ = u₂ :=
  (mRBACochainZeroEquiv R M).injective h

lemma MRBACochain.succ_ext {R : ModifiedRotaBaxterOp κ A}
    {M : ModifiedRotaBaxterBimodule κ R.toLinearMap M₀} {n : ℕ}
    {x₁ x₂ : MRBACochain R M (n + 1)} (h₁ : x₁.1 = x₂.1) (h₂ : x₁.2 = x₂.2) : x₁ = x₂ :=
  Prod.ext h₁ h₂

variable [IsScalarTower k A A] [SMulCommClass k A A]

section WithBimodule

variable (R : ModifiedRotaBaxterOp κ A) (M : ModifiedRotaBaxterBimodule κ R.toLinearMap M₀)

/-- Coboundary operator $\delta_{\mathrm{mRBA}}^n : C^n_{\mathrm{mRBA}} \to_k
C^{n+1}_{\mathrm{mRBA}}$. -/
def mRBADiff : (n : ℕ) → MRBACochain R M n →ₗ[k] MRBACochain R M (n + 1)
  | 0 => LinearMap.prod
      ((hochschildDiff M.toBimodule 0).comp ((hochschildCochainZeroEquiv k A M₀).symm.toLinearMap
        |>.comp (mRBACochainZeroEquiv R M).toLinearMap))
      (-((hochschildCochainZeroEquiv k A M₀).symm.toLinearMap.comp
        (mRBACochainZeroEquiv R M).toLinearMap))
  | n + 1 => LinearMap.prod
      ((hochschildDiff M.toBimodule (n + 1)).comp
        (LinearMap.fst k (HochschildCochain k A M₀ (n + 1)) (HochschildCochain k A M₀ n)))
      (-(inducedHochschildDiff R M n).comp
          (LinearMap.snd k (HochschildCochain k A M₀ (n + 1)) (HochschildCochain k A M₀ n)) -
        (psiMap R M (n + 1)).comp
          (LinearMap.fst k (HochschildCochain k A M₀ (n + 1)) (HochschildCochain k A M₀ n)))

@[grind =]
lemma mRBADiff_zero_apply (u : MRBACochain R M 0) :
    mRBADiff R M 0 u =
      (hochschildDiff M.toBimodule 0 ((hochschildCochainZeroEquiv k A M₀).symm u.down),
        -(hochschildCochainZeroEquiv k A M₀).symm u.down) := by rfl

@[grind =]
lemma mRBADiff_succ_apply (n : ℕ) (x : MRBACochain R M (n + 1)) :
    mRBADiff R M (n + 1) x =
      (hochschildDiff M.toBimodule (n + 1) x.1,
        -inducedHochschildDiff R M n x.2 - psiMap R M (n + 1) x.1) := by rfl

lemma mRBADiff_succ_mk (n : ℕ) (χ : HochschildCochain k A M₀ (n + 1))
    (Φ : HochschildCochain k A M₀ n) :
    mRBADiff R M (n + 1) (χ, Φ) =
      (hochschildDiff M.toBimodule (n + 1) χ,
        -inducedHochschildDiff R M n Φ - psiMap R M (n + 1) χ) := by rfl

/-- The modified Rota–Baxter coboundary operator squares to zero. -/
theorem mRBADiff_comp_self (n : ℕ) : (mRBADiff R M (n + 1)).comp (mRBADiff R M n) = 0 := by
  cases n with
  | zero =>
    apply LinearMap.ext; intro u
    rw [LinearMap.comp_apply, mRBADiff_zero_apply, mRBADiff_succ_apply, LinearMap.zero_apply]
    refine Prod.ext (LinearMap.congr_fun (hochschildDiff_comp_self M.toBimodule 0) _) ?_
    change -inducedHochschildDiff R M 0 (-(hochschildCochainZeroEquiv k A M₀).symm u.down) -
        psiMap R M 1
          (hochschildDiff M.toBimodule 0 ((hochschildCochainZeroEquiv k A M₀).symm u.down)) = 0
    simp only [map_neg, neg_neg, ← inducedHochschildDiff_psiMap_apply]
    rw [MultilinearMap.ext (psiMap_zero_apply R M _), sub_self]
  | succ m =>
    apply LinearMap.ext; intro x
    rw [LinearMap.comp_apply, mRBADiff_succ_apply, mRBADiff_succ_apply, LinearMap.zero_apply]
    refine Prod.ext (LinearMap.congr_fun (hochschildDiff_comp_self M.toBimodule (m + 1)) x.1) ?_
    change -inducedHochschildDiff R M (m + 1) (-inducedHochschildDiff R M m x.2 -
        psiMap R M (m + 1) x.1) - psiMap R M (m + 2) (hochschildDiff M.toBimodule (m + 1) x.1) = 0
    simp only [map_sub, map_neg, neg_sub]
    have h1 : inducedHochschildDiff R M (m + 1) (inducedHochschildDiff R M m x.2) = 0 :=
      LinearMap.congr_fun (inducedHochschildDiff_comp_self R M m) x.2
    rw [h1, inducedHochschildDiff_psiMap_apply]; abel

/-- Gauge-shift identity $\delta_{\mathrm{mRBA}}^1(\varphi_1 + \delta_{\mathrm{Hoch}}^0(u), 0) =
\delta_{\mathrm{mRBA}}^1(\varphi_1, u)$. -/
theorem mRBADiff_one_gauge_shift (φ₁ : HochschildCochain k A M₀ 1) (u : M₀) :
    mRBADiff R M 1
        (φ₁ + hochschildDiff M.toBimodule 0 ((hochschildCochainZeroEquiv k A M₀).symm u), 0) =
      mRBADiff R M 1 (φ₁, (hochschildCochainZeroEquiv k A M₀).symm u) := by
  have hdiff :
      ((φ₁ + hochschildDiff M.toBimodule 0 ((hochschildCochainZeroEquiv k A M₀).symm u),
          (0 : HochschildCochain k A M₀ 0)) : MRBACochain R M 1) =
        (φ₁, (hochschildCochainZeroEquiv k A M₀).symm u) +
          mRBADiff R M 0 ((mRBACochainZeroEquiv R M).symm u) :=
    Prod.ext (by rw [mRBADiff_zero_apply]; rfl)
      (by rw [mRBADiff_zero_apply]; exact (add_neg_cancel _).symm)
  rw [hdiff, map_add]
  have hsq := LinearMap.congr_fun (mRBADiff_comp_self R M 0) ((mRBACochainZeroEquiv R M).symm u)
  simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hsq; rw [hsq, add_zero]

/-- Cochain-level variant of `mRBADiff_one_gauge_shift` on $u_0 \in C^0(A, M_0)$. -/
theorem mRBADiff_one_gauge_shift_cochain (φ₁ : HochschildCochain k A M₀ 1)
    (u₀ : HochschildCochain k A M₀ 0) :
    mRBADiff R M 1 (φ₁ + hochschildDiff M.toBimodule 0 u₀, 0) = mRBADiff R M 1 (φ₁, u₀) := by
  have hu : u₀ =
      (hochschildCochainZeroEquiv k A M₀).symm (hochschildCochainZeroEquiv k A M₀ u₀) :=
    ((hochschildCochainZeroEquiv k A M₀).symm_apply_apply u₀).symm
  rw [hu]; exact mRBADiff_one_gauge_shift R M φ₁ (hochschildCochainZeroEquiv k A M₀ u₀)

/-- Space of $n$-cocycles $Z^n_{\mathrm{mRBA}}((A, R), (M, S)) =
\ker(\delta_{\mathrm{mRBA}}^n)$. -/
def mRBACocycles (n : ℕ) : Submodule k (MRBACochain R M n) := LinearMap.ker (mRBADiff R M n)

lemma mRBACocycles_def (n : ℕ) : mRBACocycles R M n = LinearMap.ker (mRBADiff R M n) := by rfl

@[simp, grind =]
lemma mem_mRBACocycles_iff {n : ℕ} {x : MRBACochain R M n} :
    x ∈ mRBACocycles R M n ↔ mRBADiff R M n x = 0 := by rfl

/-- Space of $n$-coboundaries $B^n_{\mathrm{mRBA}}((A, R), (M, S))$. -/
def mRBACoboundaries : (n : ℕ) → Submodule k (MRBACochain R M n)
  | 0 => ⊥
  | n + 1 => LinearMap.range (mRBADiff R M n)

lemma mRBACoboundaries_zero : mRBACoboundaries R M 0 = ⊥ := by rfl

lemma mRBACoboundaries_succ (n : ℕ) :
    mRBACoboundaries R M (n + 1) = LinearMap.range (mRBADiff R M n) := by rfl

@[grind =]
lemma mem_mRBACoboundaries_zero_iff {x : MRBACochain R M 0} :
    x ∈ mRBACoboundaries R M 0 ↔ x = 0 := Submodule.mem_bot k

@[grind =]
lemma mem_mRBACoboundaries_succ_iff {n : ℕ} {x : MRBACochain R M (n + 1)} :
    x ∈ mRBACoboundaries R M (n + 1) ↔ ∃ y : MRBACochain R M n, mRBADiff R M n y = x :=
  LinearMap.mem_range

/-- Every modified Rota–Baxter $n$-coboundary is an $n$-cocycle. -/
lemma mRBACoboundaries_le_cocycles (n : ℕ) : mRBACoboundaries R M n ≤ mRBACocycles R M n := by
  cases n with
  | zero => exact bot_le
  | succ m => rintro _ ⟨y, rfl⟩; exact LinearMap.congr_fun (mRBADiff_comp_self R M m) y

/-- The $n$-th modified Rota–Baxter cohomology module $H^n_{\mathrm{mRBA}}((A, R), (M, S))$. -/
abbrev HmRBA (n : ℕ) : Type (max v w) :=
  mRBACocycles R M n ⧸ (mRBACoboundaries R M n).comap (mRBACocycles R M n).subtype

/-- Canonical quotient map $Z^n_{\mathrm{mRBA}} \to_k H^n_{\mathrm{mRBA}}$. -/
def HmRBA.mk (n : ℕ) : mRBACocycles R M n →ₗ[k] HmRBA R M n := Submodule.mkQ _

lemma HmRBA.mk_def (n : ℕ) : HmRBA.mk R M n = Submodule.mkQ _ := by rfl

lemma HmRBA.mk_surjective (n : ℕ) : Function.Surjective (HmRBA.mk R M n) :=
  Submodule.mkQ_surjective _

@[simp, grind =]
lemma HmRBA.mk_eq_zero_iff (n : ℕ) (z : mRBACocycles R M n) :
    HmRBA.mk R M n z = 0 ↔ (z : MRBACochain R M n) ∈ mRBACoboundaries R M n :=
  Submodule.Quotient.mk_eq_zero _

@[simp, grind =]
lemma HmRBA.mk_eq_mk_iff (n : ℕ) (z₁ z₂ : mRBACocycles R M n) :
    HmRBA.mk R M n z₁ = HmRBA.mk R M n z₂ ↔
      (z₁ - z₂ : MRBACochain R M n) ∈ mRBACoboundaries R M n := by
  rw [← sub_eq_zero, ← map_sub, HmRBA.mk_eq_zero_iff, AddSubgroupClass.coe_sub]

/-- Explicit characterization of modified Rota–Baxter $2$-cocycles $(\chi, \Phi) \in
Z^2_{\mathrm{mRBA}}((A, R), (M, S))$. -/
theorem mRBATwoCocycle_iff (χ : HochschildCochain k A M₀ 2) (Φ : HochschildCochain k A M₀ 1) :
    ((χ, Φ) : MRBACochain R M 2) ∈ mRBACocycles R M 2 ↔
      (∀ a b c : A,
        M.lsmul a (χ ![b, c]) - χ ![a * b, c] + χ ![a, b * c] - M.rsmul (χ ![a, b]) c = 0) ∧
      (∀ a b : A,
        M.lsmul (R a) (Φ (fun _ ↦ b)) - M.op (M.lsmul a (Φ (fun _ ↦ b))) -
          Φ (fun _ ↦ R a * b + a * R b) + M.rsmul (Φ (fun _ ↦ a)) (R b) -
          M.op (M.rsmul (Φ (fun _ ↦ a)) b) + χ ![R a, R b] - κ • χ ![a, b] -
          M.op (χ ![R a, b] + χ ![a, R b]) = 0) := by
  rw [mem_mRBACocycles_iff, mRBADiff_succ_apply, Prod.ext_iff]
  change (hochschildDiff M.toBimodule 2 χ = 0 ∧
      -inducedHochschildDiff R M 1 Φ - psiMap R M 2 χ = 0) ↔ _
  have hre : ∀ a b : A,
      inducedHochschildDiff R M 1 Φ ![a, b] + psiMap R M 2 χ ![a, b] =
        M.lsmul (R a) (Φ (fun _ ↦ b)) - M.op (M.lsmul a (Φ (fun _ ↦ b))) -
          Φ (fun _ ↦ R a * b + a * R b) + M.rsmul (Φ (fun _ ↦ a)) (R b) -
          M.op (M.rsmul (Φ (fun _ ↦ a)) b) + χ ![R a, R b] - κ • χ ![a, b] -
          M.op (χ ![R a, b] + χ ![a, R b]) := fun a b ↦ by
    rw [inducedHochschildDiff_one_apply, psiMap_two_apply, add_comm (χ ![R a, b]) (χ ![a, R b])]
    abel
  refine ⟨fun ⟨hχ, hΦ⟩ ↦ ⟨fun a b c ↦ ?_, fun a b ↦ ?_⟩,
    fun ⟨hχ, hΦ⟩ ↦ ⟨MultilinearMap.ext fun v ↦ ?_, MultilinearMap.ext fun v ↦ ?_⟩⟩
  · have h := congrArg (fun g : HochschildCochain k A M₀ 3 ↦ g ![a, b, c]) hχ
    rw [zero_apply, hochschildDiff_two_apply, neg_eq_zero] at h; exact h
  · have h := congrArg (fun g : HochschildCochain k A M₀ 2 ↦ (-g) ![a, b]) hΦ
    simp only [neg_zero, zero_apply, neg_sub_left, neg_neg, add_apply] at h
    rw [add_comm] at h; exact (hre a b).symm.trans h
  · have hv : v = ![v 0, v 1, v 2] := by ext i; fin_cases i <;> rfl
    rw [hv, zero_apply, hochschildDiff_two_apply, hχ, neg_zero]
  · have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
    rw [hv, zero_apply, sub_apply, neg_apply, sub_eq_add_neg, ← neg_add, hre, hΦ, neg_zero]

/-- Curried characterization of $2$-cocycles under `hochschildCochainTwoEquiv` and
`hochschildCochainOneEquiv`. -/
theorem mRBATwoCocycle_curried_iff (χ₂ : A →ₗ[k] A →ₗ[k] M₀) (Φ₁ : A →ₗ[k] M₀) :
    (((hochschildCochainTwoEquiv k A M₀).symm χ₂,
        (hochschildCochainOneEquiv k A M₀).symm Φ₁) : MRBACochain R M 2) ∈ mRBACocycles R M 2 ↔
      (∀ a b c : A,
        M.lsmul a (χ₂ b c) - χ₂ (a * b) c + χ₂ a (b * c) - M.rsmul (χ₂ a b) c = 0) ∧
      (∀ a b : A,
        M.lsmul (R a) (Φ₁ b) - M.op (M.lsmul a (Φ₁ b)) - Φ₁ (R a * b + a * R b) +
          M.rsmul (Φ₁ a) (R b) - M.op (M.rsmul (Φ₁ a) b) + χ₂ (R a) (R b) - κ • χ₂ a b -
          M.op (χ₂ (R a) b + χ₂ a (R b)) = 0) := by
  rw [mRBATwoCocycle_iff]; rfl

/-- Explicit characterization of modified Rota–Baxter $2$-coboundaries. -/
theorem mRBATwoCoboundary_iff (χ : HochschildCochain k A M₀ 2) (Φ : HochschildCochain k A M₀ 1) :
    ((χ, Φ) : MRBACochain R M 2) ∈ mRBACoboundaries R M 2 ↔
      ∃ (φ₁ : HochschildCochain k A M₀ 1) (u : M₀),
        χ = hochschildDiff M.toBimodule 1 φ₁ ∧
        Φ = -inducedHochschildDiff R M 0 ((hochschildCochainZeroEquiv k A M₀).symm u) -
          psiMap R M 1 φ₁ := by
  rw [mem_mRBACoboundaries_succ_iff]
  refine ⟨fun ⟨⟨φ₁, u₀⟩, h⟩ ↦ ?_, fun ⟨φ₁, u, hχ, hΦ⟩ ↦ ?_⟩
  · rw [mRBADiff_succ_apply, Prod.ext_iff] at h
    refine ⟨φ₁, hochschildCochainZeroEquiv k A M₀ u₀, h.1.symm, ?_⟩
    rw [(hochschildCochainZeroEquiv k A M₀).symm_apply_apply u₀]; exact h.2.symm
  · subst hχ hΦ
    exact ⟨(φ₁, (hochschildCochainZeroEquiv k A M₀).symm u), mRBADiff_succ_mk R M 0 φ₁ _⟩

/-- Every $2$-coboundary in $B^2_{\mathrm{mRBA}}$ has the form
$\delta_{\mathrm{mRBA}}^1(\varphi_1, 0)$ with vanishing $0$-cochain component. -/
theorem mRBATwoCoboundary_iff_exists_snd_zero (χ : HochschildCochain k A M₀ 2)
    (Φ : HochschildCochain k A M₀ 1) :
    ((χ, Φ) : MRBACochain R M 2) ∈ mRBACoboundaries R M 2 ↔
      ∃ φ₁ : HochschildCochain k A M₀ 1, mRBADiff R M 1 (φ₁, 0) = (χ, Φ) := by
  rw [mem_mRBACoboundaries_succ_iff]
  exact ⟨fun ⟨⟨φ₁, u₀⟩, h⟩ ↦ ⟨φ₁ + hochschildDiff M.toBimodule 0 u₀,
    (mRBADiff_one_gauge_shift_cochain R M φ₁ u₀).trans h⟩, fun ⟨φ₁, h⟩ ↦ ⟨(φ₁, 0), h⟩⟩

end WithBimodule

/-- Adjoint modified Rota–Baxter cohomology $H^n_{\mathrm{mRBA}}((A, R), (A, R))$. -/
abbrev AdjointMRBACohomology (R : ModifiedRotaBaxterOp κ A) (n : ℕ) : Type v :=
  HmRBA R R.adjointBimodule n

/-- Specialization of `mRBATwoCocycle_curried_iff` to the adjoint bimodule $(A, R)$. -/
theorem mRBATwoCocycle_adjoint_curried_iff (R : ModifiedRotaBaxterOp κ A)
    (χ₂ : A →ₗ[k] A →ₗ[k] A) (Φ₁ : A →ₗ[k] A) :
    (((hochschildCochainTwoEquiv k A A).symm χ₂,
        (hochschildCochainOneEquiv k A A).symm Φ₁) : MRBACochain R R.adjointBimodule 2) ∈
      mRBACocycles R R.adjointBimodule 2 ↔
      (∀ a b c : A, a * χ₂ b c - χ₂ (a * b) c + χ₂ a (b * c) - χ₂ a b * c = 0) ∧
      (∀ a b : A,
        R a * Φ₁ b - R (a * Φ₁ b) - Φ₁ (R a * b + a * R b) +
          Φ₁ a * R b - R (Φ₁ a * b) + χ₂ (R a) (R b) - κ • χ₂ a b -
          R (χ₂ (R a) b + χ₂ a (R b)) = 0) :=
  mRBATwoCocycle_curried_iff R R.adjointBimodule χ₂ Φ₁

end MRBACohomology

/-! ### Short exact sequence of cochain complexes and long exact sequence in cohomology -/

section LongExactSequence

/-- Underlying degree-$n$ cochain module of $C^{\bullet - 1}(A_R, \widetilde{M})$. -/
abbrev ShiftedInducedCochain (k : Type u) (A : Type v) (M₀ : Type w) [CommRing k]
    [NonUnitalRing A] [Module k A] [AddCommGroup M₀] [Module k M₀] : ℕ → Type (max v w)
  | 0 => PUnit.{max v w + 1}
  | n + 1 => HochschildCochain k A M₀ n

variable {k : Type u} {A : Type v} {M₀ : Type w} [CommRing k] [NonUnitalRing A] [Module k A]
  [AddCommGroup M₀] [Module k M₀] {κ : k}

instance instAddCommGroupShiftedInducedCochain :
    (n : ℕ) → AddCommGroup (ShiftedInducedCochain k A M₀ n)
  | 0 => inferInstanceAs (AddCommGroup PUnit.{max v w + 1})
  | n + 1 => inferInstanceAs (AddCommGroup (HochschildCochain k A M₀ n))

instance instModuleShiftedInducedCochain : (n : ℕ) → Module k (ShiftedInducedCochain k A M₀ n)
  | 0 => inferInstanceAs (Module k PUnit.{max v w + 1})
  | n + 1 => inferInstanceAs (Module k (HochschildCochain k A M₀ n))

section DegreewiseMaps

variable (R : ModifiedRotaBaxterOp κ A) (M : ModifiedRotaBaxterBimodule κ R.toLinearMap M₀)

/-- Degreewise $k$-linear inclusion $\iota_n : C^{n-1}(A_R, \widetilde{M}) \to_k
C^n_{\mathrm{mRBA}}((A, R), (M, S))$ sending $\Phi \mapsto (0, (-1)^n \Phi)$ in degree $n + 1$. -/
def iotaLinearMap : (n : ℕ) → ShiftedInducedCochain k A M₀ n →ₗ[k] MRBACochain R M n
  | 0 => 0
  | n + 1 => LinearMap.prod 0 (((-1 : ℤ) ^ n) • LinearMap.id)

@[grind =]
lemma iotaLinearMap_zero_apply (x : ShiftedInducedCochain k A M₀ 0) :
    iotaLinearMap R M 0 x = 0 := by rfl

@[grind =]
lemma iotaLinearMap_succ_apply (n : ℕ) (Φ : HochschildCochain k A M₀ n) :
    iotaLinearMap R M (n + 1) Φ = (0, ((-1 : ℤ) ^ n) • Φ) := by rfl

/-- Degreewise $k$-linear projection $p_n : C^n_{\mathrm{mRBA}}((A, R), (M, S)) \to_k
C^n(A, M)$. -/
def projLinearMap : (n : ℕ) → MRBACochain R M n →ₗ[k] HochschildCochain k A M₀ n
  | 0 => (hochschildCochainZeroEquiv k A M₀).symm.toLinearMap.comp
      (mRBACochainZeroEquiv R M).toLinearMap
  | n + 1 => LinearMap.fst k (HochschildCochain k A M₀ (n + 1)) (HochschildCochain k A M₀ n)

@[grind =]
lemma projLinearMap_zero_apply (u : MRBACochain R M 0) :
    projLinearMap R M 0 u = (hochschildCochainZeroEquiv k A M₀).symm u.down := by rfl

@[grind =]
lemma projLinearMap_succ_apply (n : ℕ) (x : MRBACochain R M (n + 1)) :
    projLinearMap R M (n + 1) x = x.1 := by rfl

theorem projLinearMap_comp_iotaLinearMap (n : ℕ) :
    (projLinearMap R M n).comp (iotaLinearMap R M n) = 0 := by
  cases n with
  | zero =>
    apply LinearMap.ext; intro _
    rw [LinearMap.comp_apply, iotaLinearMap_zero_apply, map_zero, LinearMap.zero_apply]
  | succ _ => apply LinearMap.ext; intro _; rfl

lemma iotaLinearMap_injective (n : ℕ) : Function.Injective (iotaLinearMap R M n) := by
  cases n with
  | zero => exact fun _ _ _ ↦ Subsingleton.elim _ _
  | succ m =>
    intro Φ₁ Φ₂ h; rw [iotaLinearMap_succ_apply, iotaLinearMap_succ_apply] at h
    have hsmul := congrArg (fun x : HochschildCochain k A M₀ m ↦ ((-1 : ℤ) ^ m) • x)
      (Prod.mk.inj h).2
    simpa only [smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]
      using hsmul

lemma projLinearMap_surjective (n : ℕ) : Function.Surjective (projLinearMap R M n) := by
  cases n with
  | zero => exact fun f ↦ ⟨(mRBACochainZeroEquiv R M).symm (hochschildCochainZeroEquiv k A M₀ f),
      (hochschildCochainZeroEquiv k A M₀).symm_apply_apply f⟩
  | succ _ => exact fun χ ↦ ⟨(χ, 0), rfl⟩

lemma exact_iotaLinearMap_projLinearMap (n : ℕ) :
    Function.Exact (iotaLinearMap R M n) (projLinearMap R M n) := by
  cases n with
  | zero =>
    intro u; refine ⟨fun h ↦ ?_, fun ⟨_, hx⟩ ↦ ?_⟩
    · rw [projLinearMap_zero_apply] at h
      have hu0 : u.down = 0 := by simpa using congrArg (hochschildCochainZeroEquiv k A M₀) h
      exact ⟨PUnit.unit, ULift.ext hu0.symm⟩
    · subst hx; rw [iotaLinearMap_zero_apply, map_zero]
  | succ m =>
    rintro ⟨χ, Φ⟩; rw [projLinearMap_succ_apply]
    refine ⟨fun hχ ↦ ⟨((-1 : ℤ) ^ m) • Φ, ?_⟩, fun ⟨_, h⟩ ↦ (Prod.mk.inj h).1.symm⟩
    subst hχ; refine Prod.ext rfl ?_
    change ((-1 : ℤ) ^ m) • (((-1 : ℤ) ^ m) • Φ) = Φ
    rw [smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]

end DegreewiseMaps

variable [IsScalarTower k A A] [SMulCommClass k A A]

private noncomputable def cochainComplexOfHomologyEquiv
    {V : ℕ → Type*} [∀ n, AddCommGroup (V n)] [∀ n, Module k (V n)]
    (δ : ∀ n, V n →ₗ[k] V (n + 1)) (hsq : ∀ n, (δ (n + 1)).comp (δ n) = 0)
    (Z B : ∀ n, Submodule k (V n)) (hZ_def : ∀ n, Z n = LinearMap.ker (δ n))
    (hB₀ : B 0 = ⊥) (hB_succ : ∀ n, B (n + 1) = LinearMap.range (δ n)) (n : ℕ) :
    (CochainComplex.of (fun m ↦ ModuleCat.of k (V m)) (fun m ↦ ModuleCat.ofHom (δ m))
      (fun m ↦ ModuleCat.hom_ext (by simpa [ModuleCat.hom_comp] using hsq m))).homology n ≃ₗ[k]
      (Z n ⧸ (B n).comap (Z n).subtype) := by
  let K : CochainComplex (ModuleCat k) ℕ :=
    CochainComplex.of (fun m ↦ ModuleCat.of k (V m)) (fun m ↦ ModuleCat.ofHom (δ m))
      (fun m ↦ ModuleCat.hom_ext (by simpa [ModuleCat.hom_comp] using hsq m))
  let e : ∀ m, K.X m ≅ ModuleCat.of k (V m) := fun _ ↦ Iso.refl _
  have hδ : ∀ m, K.d m (m + 1) ≫ (e (m + 1)).hom = (e m).hom ≫ ModuleCat.ofHom (δ m) :=
    fun m ↦ by simp [K, e, CochainComplex.of_d]
  have hZ : ∀ (m : ℕ) (z : V m), z ∈ Z m ↔ K.d m (m + 1) ((e m).inv z) = 0 := fun m z ↦ by
    rw [hZ_def m, LinearMap.mem_ker, (K.moduleCat_d_inv_eq_zero_iff (e := e) δ hδ z).symm]
  have hB := K.moduleCat_mem_iff_exists_d_eq_inv (e := e) B δ hδ hB₀ hB_succ
  let cls : Z n →ₗ[k] K.homology n := K.moduleCatCohomologyClassOfIso V Z e hZ n
  have hker : (B n).comap (Z n).subtype ≤ LinearMap.ker cls := fun z hz ↦
    (K.moduleCatCohomologyClassOfIso_eq_zero_iff V Z B e hZ hB n z).mpr hz
  refine (LinearEquiv.ofBijective (Submodule.liftQ ((B n).comap (Z n).subtype) cls hker)
    ⟨fun x y hxy ↦ ?_, fun h ↦ ?_⟩).symm
  · obtain ⟨zx, rfl⟩ := Submodule.mkQ_surjective _ x
    obtain ⟨zy, rfl⟩ := Submodule.mkQ_surjective _ y
    exact (Submodule.Quotient.eq _).mpr
      ((K.moduleCatCohomologyClassOfIso_eq_iff V Z B e hZ hB n zx zy).mp hxy)
  · obtain ⟨z, rfl⟩ := K.moduleCatCohomologyClassOfIso_surjective V Z e hZ n h
    exact ⟨Submodule.mkQ _ z, rfl⟩

/-- The Hochschild cochain complex $\{C^\bullet(A, M), \delta_{\mathrm{Hoch}}\}$ in
`CochainComplex (ModuleCat.{max v w} k) ℕ`. -/
noncomputable def hochschildComplex (B : RotaBaxter.Bimodule k A M₀) :
    CochainComplex (ModuleCat.{max v w} k) ℕ :=
  CochainComplex.of (fun n ↦ ModuleCat.of k (HochschildCochain k A M₀ n))
    (fun n ↦ ModuleCat.ofHom (hochschildDiff B n))
    (fun n ↦ ModuleCat.hom_ext (by simpa [ModuleCat.hom_comp] using hochschildDiff_comp_self B n))

/-- Canonical $k$-linear equivalence `(hochschildComplex B).homology n ≃ₗ[k]
HochschildCohomology B n`. -/
noncomputable def hochschildComplexHomologyEquiv (B : RotaBaxter.Bimodule k A M₀) (n : ℕ) :
    (hochschildComplex B).homology n ≃ₗ[k] HochschildCohomology B n := by
  exact cochainComplexOfHomologyEquiv (hochschildDiff B) (hochschildDiff_comp_self B)
    (hochschildCocycles B) (hochschildCoboundaries B) (fun _ ↦ rfl) rfl (fun _ ↦ rfl) n

/-- Categorical isomorphism `(hochschildComplex B).homology n ≅
ModuleCat.of k (HochschildCohomology B n)`. -/
noncomputable def hochschildComplexHomologyIso (B : RotaBaxter.Bimodule k A M₀) (n : ℕ) :
    (hochschildComplex B).homology n ≅ ModuleCat.of k (HochschildCohomology B n) :=
  (hochschildComplexHomologyEquiv B n).toModuleIso

section WithBimodule

variable (R : ModifiedRotaBaxterOp κ A) (M : ModifiedRotaBaxterBimodule κ R.toLinearMap M₀)

/-- Differential of $C^{\bullet - 1}(A_R, \widetilde{M})$. -/
def shiftedInducedDiff :
    (n : ℕ) → ShiftedInducedCochain k A M₀ n →ₗ[k] ShiftedInducedCochain k A M₀ (n + 1)
  | 0 => 0
  | n + 1 => inducedHochschildDiff R M n

@[simp, grind =]
lemma shiftedInducedDiff_zero : shiftedInducedDiff R M 0 = 0 := by rfl

@[simp, grind =]
lemma shiftedInducedDiff_succ (n : ℕ) :
    shiftedInducedDiff R M (n + 1) = inducedHochschildDiff R M n := by rfl

theorem shiftedInducedDiff_comp_self (n : ℕ) :
    (shiftedInducedDiff R M (n + 1)).comp (shiftedInducedDiff R M n) = 0 := by
  cases n with
  | zero => exact LinearMap.comp_zero _
  | succ m => exact inducedHochschildDiff_comp_self R M m

theorem mRBADiff_comp_iotaLinearMap (n : ℕ) :
    (mRBADiff R M n).comp (iotaLinearMap R M n) =
      (iotaLinearMap R M (n + 1)).comp (shiftedInducedDiff R M n) := by
  cases n with
  | zero =>
    apply LinearMap.ext; intro _
    rw [LinearMap.comp_apply, iotaLinearMap_zero_apply, map_zero, LinearMap.comp_apply,
      shiftedInducedDiff_zero, LinearMap.zero_apply, map_zero]
  | succ m =>
    apply LinearMap.ext; intro Φ
    rw [LinearMap.comp_apply, iotaLinearMap_succ_apply, mRBADiff_succ_apply,
      LinearMap.comp_apply, shiftedInducedDiff_succ, iotaLinearMap_succ_apply]
    refine Prod.ext (map_zero _) ?_
    change -inducedHochschildDiff R M m (((-1 : ℤ) ^ m) • Φ) - psiMap R M (m + 1) 0 =
      ((-1 : ℤ) ^ (m + 1)) • inducedHochschildDiff R M m Φ
    rw [map_zero, sub_zero, map_zsmul, pow_succ, mul_neg, mul_one, neg_smul]

theorem hochschildDiff_comp_projLinearMap (n : ℕ) :
    (hochschildDiff M.toBimodule n).comp (projLinearMap R M n) =
      (projLinearMap R M (n + 1)).comp (mRBADiff R M n) := by
  cases n <;> (apply LinearMap.ext; intro _; rfl)

/-- The induced Hochschild cochain complex $\{C^\bullet(A_R, \widetilde{M}),
\widetilde{\delta}_{\mathrm{Hoch}}\}$ in `CochainComplex (ModuleCat.{max v w} k) ℕ`. -/
noncomputable def inducedHochschildComplex : CochainComplex (ModuleCat.{max v w} k) ℕ :=
  CochainComplex.of (fun n ↦ ModuleCat.of k (HochschildCochain k A M₀ n))
    (fun n ↦ ModuleCat.ofHom (inducedHochschildDiff R M n))
    (fun n ↦ ModuleCat.hom_ext
      (by simpa [ModuleCat.hom_comp] using inducedHochschildDiff_comp_self R M n))

/-- The degree-shifted induced Hochschild cochain complex $\{C^{\bullet - 1}(A_R, \widetilde{M}),
\widetilde{\delta}_{\mathrm{Hoch}}\}$ in `CochainComplex (ModuleCat.{max v w} k) ℕ`. -/
noncomputable def shiftedInducedComplex : CochainComplex (ModuleCat.{max v w} k) ℕ :=
  CochainComplex.of (fun n ↦ ModuleCat.of k (ShiftedInducedCochain k A M₀ n))
    (fun n ↦ ModuleCat.ofHom (shiftedInducedDiff R M n))
    (fun n ↦ ModuleCat.hom_ext
      (by simpa [ModuleCat.hom_comp] using shiftedInducedDiff_comp_self R M n))

/-- The modified Rota–Baxter cochain complex $\{C^\bullet_{\mathrm{mRBA}}((A, R), (M, S)),
\delta_{\mathrm{mRBA}}\}$ in `CochainComplex (ModuleCat.{max v w} k) ℕ`. -/
noncomputable def mRBAComplex : CochainComplex (ModuleCat.{max v w} k) ℕ :=
  CochainComplex.of (fun n ↦ ModuleCat.of k (MRBACochain R M n))
    (fun n ↦ ModuleCat.ofHom (mRBADiff R M n))
    (fun n ↦ ModuleCat.hom_ext (by simpa [ModuleCat.hom_comp] using mRBADiff_comp_self R M n))

/-- Cochain map $\iota : C^{\bullet - 1}(A_R, \widetilde{M}) \longrightarrow
C^\bullet_{\mathrm{mRBA}}((A, R), (M, S))$. -/
noncomputable def iotaCochainMap : shiftedInducedComplex R M ⟶ mRBAComplex R M :=
  CochainComplex.ofHom (fun n ↦ ModuleCat.ofHom (iotaLinearMap R M n)) (fun n ↦ by
    simp only [shiftedInducedComplex, mRBAComplex, CochainComplex.of_d]
    exact ModuleCat.hom_ext (mRBADiff_comp_iotaLinearMap R M n))

/-- Cochain map $p : C^\bullet_{\mathrm{mRBA}}((A, R), (M, S)) \longrightarrow
C^\bullet(A, M)$. -/
noncomputable def projCochainMap : mRBAComplex R M ⟶ hochschildComplex M.toBimodule :=
  CochainComplex.ofHom (fun n ↦ ModuleCat.ofHom (projLinearMap R M n)) (fun n ↦ by
    simp only [mRBAComplex, hochschildComplex, CochainComplex.of_d]
    exact ModuleCat.hom_ext (hochschildDiff_comp_projLinearMap R M n))

@[reassoc (attr := simp)]
lemma iotaCochainMap_comp_projCochainMap : iotaCochainMap R M ≫ projCochainMap R M = 0 := by
  ext n : 2; exact projLinearMap_comp_iotaLinearMap R M n

/-- Short complex $0 \to C^{\bullet - 1}(A_R, \widetilde{M}) \xrightarrow{\iota}
C^\bullet_{\mathrm{mRBA}}((A, R), (M, S)) \xrightarrow{p} C^\bullet(A, M) \to 0$. -/
@[expose]
noncomputable def mRBAShortComplex : ShortComplex (CochainComplex (ModuleCat.{max v w} k) ℕ) :=
  ShortComplex.mk (iotaCochainMap R M) (projCochainMap R M)
    (iotaCochainMap_comp_projCochainMap R M)

/-- The sequence $0 \to C^{\bullet - 1}(A_R, \widetilde{M}) \xrightarrow{\iota}
C^\bullet_{\mathrm{mRBA}}((A, R), (M, S)) \xrightarrow{p} C^\bullet(A, M) \to 0$ is short
exact. -/
theorem mRBAShortComplex_shortExact : (mRBAShortComplex R M).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦
    ModuleCat.shortComplex_shortExact _ (exact_iotaLinearMap_projLinearMap R M n)
      (iotaLinearMap_injective R M n) (projLinearMap_surjective R M n)

/-- Connecting homomorphism $\delta^n : H^n(C^\bullet(A, M)) \longrightarrow
H^{n+1}(C^{\bullet - 1}(A_R, \widetilde{M}))$. -/
@[expose]
noncomputable def mRBAConnectingHom (n : ℕ) :
    (hochschildComplex M.toBimodule).homology n ⟶ (shiftedInducedComplex R M).homology (n + 1) :=
  (mRBAShortComplex_shortExact R M).δ n (n + 1) rfl

theorem mRBA_homology_exact₁ (n : ℕ) :
    (ShortComplex.mk (mRBAConnectingHom R M n)
      (HomologicalComplex.homologyMap (iotaCochainMap R M) (n + 1))
      ((mRBAShortComplex_shortExact R M).δ_comp n (n + 1) rfl)).Exact :=
  (mRBAShortComplex_shortExact R M).homology_exact₁ n (n + 1) rfl

theorem mRBA_homology_exact₂ (n : ℕ) :
    (ShortComplex.mk (HomologicalComplex.homologyMap (iotaCochainMap R M) n)
      (HomologicalComplex.homologyMap (projCochainMap R M) n)
      (by rw [← HomologicalComplex.homologyMap_comp, iotaCochainMap_comp_projCochainMap,
        HomologicalComplex.homologyMap_zero])).Exact :=
  (mRBAShortComplex_shortExact R M).homology_exact₂ n

theorem mRBA_homology_exact₃ (n : ℕ) :
    (ShortComplex.mk (HomologicalComplex.homologyMap (projCochainMap R M) n)
      (mRBAConnectingHom R M n)
      ((mRBAShortComplex_shortExact R M).comp_δ n (n + 1) rfl)).Exact :=
  (mRBAShortComplex_shortExact R M).homology_exact₃ n (n + 1) rfl

/-- Canonical $k$-linear equivalence `(mRBAComplex R M).homology n ≃ₗ[k] HmRBA R M n`. -/
noncomputable def mRBAComplexHomologyEquiv (n : ℕ) :
    (mRBAComplex R M).homology n ≃ₗ[k] HmRBA R M n := by
  exact cochainComplexOfHomologyEquiv (mRBADiff R M) (mRBADiff_comp_self R M)
    (mRBACocycles R M) (mRBACoboundaries R M) (fun _ ↦ rfl) rfl (fun _ ↦ rfl) n

/-- Categorical isomorphism `(mRBAComplex R M).homology n ≅ ModuleCat.of k (HmRBA R M n)`. -/
noncomputable def mRBAComplexHomologyIso (n : ℕ) :
    (mRBAComplex R M).homology n ≅ ModuleCat.of k (HmRBA R M n) :=
  (mRBAComplexHomologyEquiv R M n).toModuleIso

/-- Canonical $k$-linear equivalence `(inducedHochschildComplex R M).homology n ≃ₗ[k]
InducedHochschildCohomology R M n`. -/
noncomputable def inducedHochschildComplexHomologyEquiv (n : ℕ) :
    (inducedHochschildComplex R M).homology n ≃ₗ[k] InducedHochschildCohomology R M n := by
  exact cochainComplexOfHomologyEquiv (inducedHochschildDiff R M)
    (inducedHochschildDiff_comp_self R M) (inducedHochschildCocycles R M)
    (inducedHochschildCoboundaries R M) (fun _ ↦ rfl) rfl (fun _ ↦ rfl) n

/-- Categorical isomorphism `(inducedHochschildComplex R M).homology n ≅
ModuleCat.of k (InducedHochschildCohomology R M n)`. -/
noncomputable def inducedHochschildComplexHomologyIso (n : ℕ) :
    (inducedHochschildComplex R M).homology n ≅
      ModuleCat.of k (InducedHochschildCohomology R M n) :=
  (inducedHochschildComplexHomologyEquiv R M n).toModuleIso

private def shiftedCocycles (n : ℕ) : Submodule k (ShiftedInducedCochain k A M₀ n) :=
  LinearMap.ker (shiftedInducedDiff R M n)

private def shiftedCoboundaries : (n : ℕ) → Submodule k (ShiftedInducedCochain k A M₀ n)
  | 0 => ⊥
  | n + 1 => LinearMap.range (shiftedInducedDiff R M n)

/-- Degree-$0$ homology of the shifted complex $C^{\bullet - 1}(A_R, \widetilde{M})$ is zero. -/
theorem shiftedInducedComplexHomologyZero_isZero :
    Limits.IsZero ((shiftedInducedComplex R M).homology 0) := by
  have e := cochainComplexOfHomologyEquiv (shiftedInducedDiff R M)
    (shiftedInducedDiff_comp_self R M) (shiftedCocycles R M) (shiftedCoboundaries R M)
    (fun _ ↦ rfl) rfl (fun _ ↦ rfl) 0
  have hsub : Subsingleton (shiftedCocycles R M 0 ⧸
      (shiftedCoboundaries R M 0).comap (shiftedCocycles R M 0).subtype) :=
    ⟨fun x y ↦ by
      obtain ⟨zx, rfl⟩ := Submodule.mkQ_surjective _ x
      obtain ⟨zy, rfl⟩ := Submodule.mkQ_surjective _ y
      exact congrArg _ (Subtype.ext (Subsingleton.elim zx.1 zy.1))⟩
  have : Subsingleton ((shiftedInducedComplex R M).homology 0) := e.subsingleton
  rw [Limits.IsZero.iff_id_eq_zero]
  exact ModuleCat.hom_ext (LinearMap.ext fun _ ↦ Subsingleton.elim _ _)

/-- Canonical $k$-linear equivalence `(shiftedInducedComplex R M).homology (n + 1) ≃ₗ[k]
InducedHochschildCohomology R M n`. -/
noncomputable def shiftedInducedComplexHomologySuccEquiv (n : ℕ) :
    (shiftedInducedComplex R M).homology (n + 1) ≃ₗ[k] InducedHochschildCohomology R M n := by
  let e₁ : (shiftedInducedComplex R M).homology (n + 1) ≃ₗ[k]
      (shiftedCocycles R M (n + 1) ⧸
        (shiftedCoboundaries R M (n + 1)).comap (shiftedCocycles R M (n + 1)).subtype) :=
    cochainComplexOfHomologyEquiv (shiftedInducedDiff R M) (shiftedInducedDiff_comp_self R M)
      (shiftedCocycles R M) (shiftedCoboundaries R M) (fun _ ↦ rfl) rfl (fun _ ↦ rfl) (n + 1)
  have hB : shiftedCoboundaries R M (n + 1) = inducedHochschildCoboundaries R M n := by
    cases n with | zero => exact LinearMap.range_zero | succ _ => rfl
  let e₂ : (shiftedCocycles R M (n + 1) ⧸
        (shiftedCoboundaries R M (n + 1)).comap (shiftedCocycles R M (n + 1)).subtype) ≃ₗ[k]
      InducedHochschildCohomology R M n :=
    Submodule.quotEquivOfEq _ _ (congrArg (Submodule.comap _) hB)
  exact e₁.trans e₂

/-- Categorical isomorphism `(shiftedInducedComplex R M).homology (n + 1) ≅
ModuleCat.of k (InducedHochschildCohomology R M n)`. -/
noncomputable def shiftedInducedComplexHomologySuccIso (n : ℕ) :
    (shiftedInducedComplex R M).homology (n + 1) ≅
      ModuleCat.of k (InducedHochschildCohomology R M n) :=
  (shiftedInducedComplexHomologySuccEquiv R M n).toModuleIso

/-- Induced $k$-linear map $H^n_{\mathrm{mRBA}}((A, R), (M, S)) \to_k H^n_{\mathrm{Hoch}}(A, M)$
in the long exact sequence. -/
noncomputable def mRBAToHochschildCohomology (n : ℕ) :
    HmRBA R M n →ₗ[k] HochschildCohomology M.toBimodule n :=
  (hochschildComplexHomologyEquiv M.toBimodule n).toLinearMap.comp
    ((HomologicalComplex.homologyMap (projCochainMap R M) n).hom.comp
      (mRBAComplexHomologyEquiv R M n).symm.toLinearMap)

/-- Connecting $k$-linear map $H^n_{\mathrm{Hoch}}(A, M) \to_k
H^n_{\mathrm{Hoch}}(A_R, \widetilde{M})$ in the long exact sequence. -/
noncomputable def hochschildToInducedCohomology (n : ℕ) :
    HochschildCohomology M.toBimodule n →ₗ[k] InducedHochschildCohomology R M n :=
  (shiftedInducedComplexHomologySuccEquiv R M n).toLinearMap.comp
    ((mRBAConnectingHom R M n).hom.comp
      (hochschildComplexHomologyEquiv M.toBimodule n).symm.toLinearMap)

/-- Induced $k$-linear map $H^n_{\mathrm{Hoch}}(A_R, \widetilde{M}) \to_k
H^{n+1}_{\mathrm{mRBA}}((A, R), (M, S))$ in the long exact sequence. -/
noncomputable def inducedToMRBACohomology (n : ℕ) :
    InducedHochschildCohomology R M n →ₗ[k] HmRBA R M (n + 1) :=
  (mRBAComplexHomologyEquiv R M (n + 1)).toLinearMap.comp
    ((HomologicalComplex.homologyMap (iotaCochainMap R M) (n + 1)).hom.comp
      (shiftedInducedComplexHomologySuccEquiv R M n).symm.toLinearMap)

end WithBimodule

private lemma function_exact_conj {X₁ X₂ X₃ Y₁ Y₂ Y₃ : Type*}
    [AddCommGroup X₁] [AddCommGroup X₂] [AddCommGroup X₃]
    [AddCommGroup Y₁] [AddCommGroup Y₂] [AddCommGroup Y₃]
    [Module k X₁] [Module k X₂] [Module k X₃] [Module k Y₁] [Module k Y₂] [Module k Y₃]
    (e₁ : X₁ ≃ₗ[k] Y₁) (e₂ : X₂ ≃ₗ[k] Y₂) (e₃ : X₃ ≃ₗ[k] Y₃)
    {f : X₁ →ₗ[k] X₂} {g : X₂ →ₗ[k] X₃} (hex : Function.Exact f g) :
    Function.Exact (e₂.toLinearMap.comp (f.comp e₁.symm.toLinearMap))
      (e₃.toLinearMap.comp (g.comp e₂.symm.toLinearMap)) := fun y₂ ↦ by
  refine ⟨fun hg ↦ ?_, ?_⟩
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hg ⊢
    obtain ⟨x₁, hx₁⟩ := (hex (e₂.symm y₂)).mp (e₃.injective (by simpa using hg))
    exact ⟨e₁ x₁, by simp [hx₁]⟩
  · rintro ⟨y₁, rfl⟩
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, e₂.symm_apply_apply]
    rw [(hex (f (e₁.symm y₁))).mpr ⟨e₁.symm y₁, rfl⟩, map_zero]

/-- Degree-$0$ injectivity $0 \to H^0_{\mathrm{mRBA}}((A, R), (M, S)) \to
H^0_{\mathrm{Hoch}}(A, M)$ at the beginning of the long exact sequence in cohomology. -/
theorem mRBAToHochschildCohomology_zero_injective (R : ModifiedRotaBaxterOp κ A)
    (M : ModifiedRotaBaxterBimodule κ R.toLinearMap M₀) :
    Function.Injective (mRBAToHochschildCohomology R M 0) := by
  have hex := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    (mRBA_homology_exact₂ R M 0)
  have hz := shiftedInducedComplexHomologyZero_isZero R M
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro x hx
  rw [LinearMap.mem_ker, mRBAToHochschildCohomology, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.map_eq_zero_iff] at hx
  obtain ⟨y, hy⟩ := (hex ((mRBAComplexHomologyEquiv R M 0).symm x)).mp hx
  have hy0 : y = 0 := by
    have hid : (𝟙 ((shiftedInducedComplex R M).homology 0)) y = 0 := by
      rw [hz.eq_of_src (𝟙 _) 0]; rfl
    simpa using hid
  rw [hy0, map_zero] at hy
  exact (mRBAComplexHomologyEquiv R M 0).symm.injective (by simpa using hy.symm)

/-- Exactness of $H^n_{\mathrm{mRBA}}((A, R), (M, S)) \to H^n_{\mathrm{Hoch}}(A, M) \to
H^n_{\mathrm{Hoch}}(A_R, \widetilde{M})$ for all $n \ge 0$. -/
theorem exact_mRBAToHochschild_hochschildToInduced (R : ModifiedRotaBaxterOp κ A)
    (M : ModifiedRotaBaxterBimodule κ R.toLinearMap M₀) (n : ℕ) :
    Function.Exact (mRBAToHochschildCohomology R M n) (hochschildToInducedCohomology R M n) :=
  function_exact_conj (mRBAComplexHomologyEquiv R M n)
    (hochschildComplexHomologyEquiv M.toBimodule n)
    (shiftedInducedComplexHomologySuccEquiv R M n)
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (mRBA_homology_exact₃ R M n))

/-- Exactness of $H^n_{\mathrm{Hoch}}(A, M) \to H^n_{\mathrm{Hoch}}(A_R, \widetilde{M}) \to
H^{n+1}_{\mathrm{mRBA}}((A, R), (M, S))$ for all $n \ge 0$. -/
theorem exact_hochschildToInduced_inducedToMRBA (R : ModifiedRotaBaxterOp κ A)
    (M : ModifiedRotaBaxterBimodule κ R.toLinearMap M₀) (n : ℕ) :
    Function.Exact (hochschildToInducedCohomology R M n) (inducedToMRBACohomology R M n) :=
  function_exact_conj (hochschildComplexHomologyEquiv M.toBimodule n)
    (shiftedInducedComplexHomologySuccEquiv R M n) (mRBAComplexHomologyEquiv R M (n + 1))
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (mRBA_homology_exact₁ R M n))

/-- Exactness of $H^n_{\mathrm{Hoch}}(A_R, \widetilde{M}) \to
H^{n+1}_{\mathrm{mRBA}}((A, R), (M, S)) \to H^{n+1}_{\mathrm{Hoch}}(A, M)$ for all $n \ge 0$. -/
theorem exact_inducedToMRBA_mRBAToHochschild (R : ModifiedRotaBaxterOp κ A)
    (M : ModifiedRotaBaxterBimodule κ R.toLinearMap M₀) (n : ℕ) :
    Function.Exact (inducedToMRBACohomology R M n) (mRBAToHochschildCohomology R M (n + 1)) :=
  function_exact_conj (shiftedInducedComplexHomologySuccEquiv R M n)
    (mRBAComplexHomologyEquiv R M (n + 1)) (hochschildComplexHomologyEquiv M.toBimodule (n + 1))
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (mRBA_homology_exact₂ R M (n + 1)))

end LongExactSequence

end Papers.arxiv_2207_02273
