module

public import Papers.arxiv_2209_02507.PureBreadthClassification
public import Papers.arxiv_2209_02507.MixedBreadthClassification
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Explicit Realizations and Counterexample for Superbreadth-Two Classifications

This module constructs explicit finite-dimensional nilpotent Lie superalgebras over every field `K`
of characteristic `≠ 2` realizing every non-empty branch of Theorems 4.1, 4.2, and 4.3 of
Shamsaki, Niroomand, and Ladra (`arXiv:2209.02507`), proved under standard Lean axioms, together
with a 6-dimensional counterexample refuting the literal `(1, 2)`-only disjunction in
Theorem 4.3(ii):

- `not_thm4_3_literal`: a 6-dimensional nilpotent Lie superalgebra `(L, ℒ)` over any field `K` of
  characteristic `≠ 2` with `b(L) = (1, 1)`, `superdim [L, L] = (1, 2)`,
  `quotSuperdim (Z(L)) = (2, 1)`, and `[w, w] = 0` for all `w ∈ L`.
- `not_thm2_3_char_two`: a 3-dimensional nilpotent Lie superalgebra over `ZMod 2` (which admits
  square roots) with `b(L) = (1, 0)` not isomorphic to any `H_e` or `H_o`, showing
  `[NeZero (2 : K)]` is essential in Theorem 2.4.
- `exists_thm4_1_branch_i`, `exists_thm4_1_branch_ii`, `exists_thm4_1_branch_iii`: non-vacuity
  witnesses for all three branches of Theorem 4.1 (`b(L) = (2, 0)`).
- `exists_thm4_2`: non-vacuity witness for Theorem 4.2 (`b(L) = (0, 2)`).
- `exists_thm4_3_branch_i`, `exists_thm4_3_branch_ii`: non-vacuity witnesses for both branches of
  sharp Theorem 4.3 (`b(L) = (1, 1)`).

## Main declarations

- `Papers.arxiv_2209_02507.not_thm4_3_literal`: 6-dimensional counterexample over any field of
  characteristic `≠ 2` refuting the literal `(1, 2)`-only disjunction of Theorem 4.3.
- `Papers.arxiv_2209_02507.not_thm2_3_char_two`: 3-dimensional counterexample over `ZMod 2`
  showing `[NeZero (2 : K)]` is essential in Theorem 2.4.
- `Papers.arxiv_2209_02507.exists_thm4_1_branch_i`,
  `Papers.arxiv_2209_02507.exists_thm4_1_branch_ii`,
  `Papers.arxiv_2209_02507.exists_thm4_1_branch_iii`,
  `Papers.arxiv_2209_02507.exists_thm4_2`,
  `Papers.arxiv_2209_02507.exists_thm4_3_branch_i`,
  `Papers.arxiv_2209_02507.exists_thm4_3_branch_ii`: non-vacuity realizations.

## Source correspondence

- `main.tex` (`arXiv:2209.02507`, Section 2 lines 135–147, Section 4 lines 762–880):
  Theorem 2.4 characteristic counterexample, non-vacuity realizations for Theorems 4.1–4.3, and
  counterexample to literal Theorem 4.3(ii).

## Formalization notes

- In `main.tex:838`, Theorem 4.3(ii) asks for `dim L / Z(L) = (1, 2)` together with `[w, w] = 0`
  for all `w ∈ L`, which is impossible in characteristic `≠ 2` (`not_thm4_3_literal_branch_ii`);
  in `main.tex:863`, the proof of Theorem 4.3 erroneously dismisses `dim L / Z(L) = (2, 1)` and
  omits `(2, 1)` from Theorem 4.3(ii), which is realized by `not_thm4_3_literal` over every field
  of characteristic `≠ 2`.
-/

public section

namespace Papers.arxiv_2209_02507

open LieSuperalgebra hiding Module Subalgebra
open Superalgebra
open scoped LieSuperalgebra

/-! ### Counterexample to Literal Theorem 4.3 and Non-Vacuity Realizations -/

section NonVacuity

private def twoStepBracket {K : Type*} [Field K] {m n : ℕ}
    (b00 : (Fin m → K) →ₗ[K] (Fin m → K) →ₗ[K] (Fin m → K))
    (b01 : (Fin m → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin n → K))
    (b11 : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin m → K)) :
    ((Fin m → K) × (Fin n → K)) →ₗ[K] ((Fin m → K) × (Fin n → K)) →ₗ[K]
      ((Fin m → K) × (Fin n → K)) where
  toFun u :=
    { toFun := fun v ↦ (b00 u.1 v.1 + b11 u.2 v.2, b01 u.1 v.2 - b01 v.1 u.2)
      map_add' := fun v₁ v₂ ↦ Prod.ext
        (funext fun k ↦ by
          simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add]; ring)
        (funext fun k ↦ by
          simp only [Prod.fst_add, Prod.snd_add, Pi.sub_apply, Pi.add_apply, map_add,
            LinearMap.add_apply]; ring)
      map_smul' := fun r v ↦ Prod.ext
        (funext fun k ↦ by
          simp only [Prod.smul_fst, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, map_smul,
            smul_eq_mul, RingHom.id_apply]; ring)
        (funext fun k ↦ by
          simp only [Prod.smul_fst, Prod.smul_snd, Pi.sub_apply, Pi.smul_apply, map_smul,
            LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]; ring) }
  map_add' u₁ u₂ := LinearMap.ext fun v ↦ Prod.ext
    (funext fun k ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
        Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add]; ring)
    (funext fun k ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
        Prod.fst_add, Prod.snd_add, Pi.sub_apply, Pi.add_apply, map_add]; ring)
  map_smul' r u := LinearMap.ext fun v ↦ Prod.ext
    (funext fun k ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
        Prod.smul_fst, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, map_smul, smul_eq_mul,
        RingHom.id_apply]; ring)
    (funext fun k ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
        Prod.smul_fst, Prod.smul_snd, Pi.sub_apply, Pi.smul_apply, map_smul, smul_eq_mul,
        RingHom.id_apply]; ring)

@[simp] private theorem twoStepBracket_apply {K : Type*} [Field K] {m n : ℕ}
    (b00 : (Fin m → K) →ₗ[K] (Fin m → K) →ₗ[K] (Fin m → K))
    (b01 : (Fin m → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin n → K))
    (b11 : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin m → K))
    (u v : (Fin m → K) × (Fin n → K)) :
    twoStepBracket b00 b01 b11 u v = (b00 u.1 v.1 + b11 u.2 v.2, b01 u.1 v.2 - b01 v.1 u.2) := rfl

@[instance_reducible]
private def twoStepLieSuperalgebra {K : Type*} [Field K] {m n : ℕ}
    (b00 : (Fin m → K) →ₗ[K] (Fin m → K) →ₗ[K] (Fin m → K))
    (b01 : (Fin m → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin n → K))
    (b11 : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin m → K))
    (skew00 : ∀ x y, b00 x y = -b00 y x)
    (symm11 : ∀ x y, b11 x y = b11 y x)
    (h00_zero : ∀ u v w : (Fin m → K) × (Fin n → K), b00 u.1 (b00 v.1 w.1 + b11 v.2 w.2) = 0)
    (h11_zero : ∀ u v w : (Fin m → K) × (Fin n → K), b11 u.2 (b01 v.1 w.2 - b01 w.1 v.2) = 0)
    (h01_zero : ∀ u v w : (Fin m → K) × (Fin n → K), b01 u.1 (b01 v.1 w.2 - b01 w.1 v.2) = 0)
    (h10_zero : ∀ u v w : (Fin m → K) × (Fin n → K), b01 (b00 v.1 w.1 + b11 v.2 w.2) u.2 = 0) :
    LieSuperalgebra K (prodGrading K (Fin m → K) (Fin n → K)) where
  bracket := twoStepBracket b00 b01 b11
  bracket_mem_grading {i j u v} hu hv := by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · rw [mem_prodGrading_zero_iff] at hu hv; rw [add_zero, mem_prodGrading_zero_iff]
      simp [hu, hv]
    · rw [mem_prodGrading_zero_iff] at hu; rw [mem_prodGrading_one_iff] at hv
      rw [zero_add, mem_prodGrading_one_iff]; simp [hu, hv]
    · rw [mem_prodGrading_one_iff] at hu; rw [mem_prodGrading_zero_iff] at hv
      rw [add_zero, mem_prodGrading_one_iff]; simp [hu, hv]
    · rw [mem_prodGrading_one_iff] at hu hv
      rw [show (1 : ZMod 2) + 1 = 0 by decide, mem_prodGrading_zero_iff]; simp [hu, hv]
  bracket_skew {i j u v} hu hv := by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · rw [mem_prodGrading_zero_iff] at hu hv; rw [koszulSign_zero_left, one_smul]
      refine Prod.ext ?_ (by simp [hu, hv])
      simp only [twoStepBracket_apply, hu, hv, map_zero, add_zero, Prod.fst_neg]
      exact skew00 u.1 v.1
    · rw [mem_prodGrading_zero_iff] at hu; rw [mem_prodGrading_one_iff] at hv
      rw [koszulSign_zero_left, one_smul]; ext <;> simp [hu, hv]
    · rw [mem_prodGrading_one_iff] at hu; rw [mem_prodGrading_zero_iff] at hv
      rw [koszulSign_zero_right, one_smul]; ext <;> simp [hu, hv]
    · rw [mem_prodGrading_one_iff] at hu hv; rw [koszulSign_one_one]
      refine Prod.ext ?_ (by simp [hu, hv])
      simp only [twoStepBracket_apply, hu, hv, map_zero, LinearMap.zero_apply, zero_add,
        Units.neg_smul, one_smul, neg_neg]
      exact symm11 u.2 v.2
  bracket_jacobi {_ _ x y z} _ _ := by
    change twoStepBracket b00 b01 b11 x (twoStepBracket b00 b01 b11 y z) =
      twoStepBracket b00 b01 b11 (twoStepBracket b00 b01 b11 x y) z +
        _ • twoStepBracket b00 b01 b11 y (twoStepBracket b00 b01 b11 x z)
    have htwo (u v w : (Fin m → K) × (Fin n → K)) :
        twoStepBracket b00 b01 b11 u (twoStepBracket b00 b01 b11 v w) = 0 := by
      refine Prod.ext ?_ ?_
      · simp only [twoStepBracket_apply]; rw [h00_zero, h11_zero, add_zero]; rfl
      · simp only [twoStepBracket_apply]; rw [h01_zero, h10_zero, sub_zero]; rfl
    have htwoL (u v w : (Fin m → K) × (Fin n → K)) :
        twoStepBracket b00 b01 b11 (twoStepBracket b00 b01 b11 u v) w = 0 := by
      refine Prod.ext ?_ ?_
      · simp only [twoStepBracket_apply]
        rw [skew00 _ w.1, h00_zero w u v, symm11 _ w.2, h11_zero w u v, neg_zero, add_zero]; rfl
      · simp only [twoStepBracket_apply]; rw [h10_zero w u v, h01_zero w u v, sub_zero]; rfl
    rw [htwo, htwoL, htwo, smul_zero, add_zero]

private lemma isNilpotent_twoStepLieSuperalgebra {K : Type*} [Field K] {m n : ℕ}
    (b00 : (Fin m → K) →ₗ[K] (Fin m → K) →ₗ[K] (Fin m → K))
    (b01 : (Fin m → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin n → K))
    (b11 : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin m → K))
    (skew00 : ∀ x y, b00 x y = -b00 y x)
    (symm11 : ∀ x y, b11 x y = b11 y x)
    (h00_zero : ∀ u v w : (Fin m → K) × (Fin n → K), b00 u.1 (b00 v.1 w.1 + b11 v.2 w.2) = 0)
    (h11_zero : ∀ u v w : (Fin m → K) × (Fin n → K), b11 u.2 (b01 v.1 w.2 - b01 w.1 v.2) = 0)
    (h01_zero : ∀ u v w : (Fin m → K) × (Fin n → K), b01 u.1 (b01 v.1 w.2 - b01 w.1 v.2) = 0)
    (h10_zero : ∀ u v w : (Fin m → K) × (Fin n → K), b01 (b00 v.1 w.1 + b11 v.2 w.2) u.2 = 0) :
    @IsNilpotent K _ _ _ _ (prodGrading K (Fin m → K) (Fin n → K)) _
      (twoStepLieSuperalgebra b00 b01 b11 skew00 symm11 h00_zero h11_zero h01_zero h10_zero) := by
  let inst := twoStepLieSuperalgebra b00 b01 b11 skew00 symm11 h00_zero h11_zero h01_zero h10_zero
  refine ⟨2, eq_bot_iff.mpr ?_⟩
  rw [lowerCentralSeries_succ, lowerCentralSeries_succ, lowerCentralSeries_zero,
    bracketSubmodule_le_iff]
  intro x _ y hy
  change y ∈ bracketSubmodule (prodGrading K (Fin m → K) (Fin n → K)) ⊤ ⊤ at hy
  rw [Submodule.mem_bot]; change twoStepBracket b00 b01 b11 x y = 0
  rw [bracketSubmodule_def] at hy
  induction hy using Submodule.span_induction with
  | mem z hz =>
    rcases hz with ⟨v, _, w, _, rfl⟩
    change twoStepBracket b00 b01 b11 x (twoStepBracket b00 b01 b11 v w) = 0
    refine Prod.ext ?_ ?_
    · simp only [twoStepBracket_apply]; rw [h00_zero, h11_zero, add_zero]; rfl
    · simp only [twoStepBracket_apply]; rw [h01_zero, h10_zero, sub_zero]; rfl
  | zero => exact map_zero (twoStepBracket b00 b01 b11 x)
  | add a b _ _ iha ihb => rw [map_add, iha, ihb, add_zero]
  | smul c a _ iha => rw [map_smul, iha, smul_zero]

private lemma superdim_and_quotSuperdim_of_coord_span {K : Type*} [Field K] {m n r s : ℕ}
    (f : Fin r → Fin m) (hf : Function.Injective f)
    (g : Fin s → Fin n) (hg : Function.Injective g)
    (S : Submodule K ((Fin m → K) × (Fin n → K)))
    (hS : ∀ u : (Fin m → K) × (Fin n → K),
      u ∈ S ↔ (∀ k : Fin m, (∀ i : Fin r, f i ≠ k) → u.1 k = 0) ∧
              (∀ k : Fin n, (∀ j : Fin s, g j ≠ k) → u.2 k = 0)) :
    superdim (prodGrading K (Fin m → K) (Fin n → K)) S = (r, s) ∧
      quotSuperdim (prodGrading K (Fin m → K) (Fin n → K)) S = (m - r, n - s) := by
  have hpart {N R : ℕ} (φ : Fin R → Fin N) (hφ : Function.Injective φ) :
      let T : Submodule K (Fin N → K) :=
        Submodule.span K (Set.range (fun i : Fin R ↦ Pi.single (φ i) (1 : K)))
      (∀ x : Fin N → K, x ∈ T ↔ ∀ k : Fin N, (∀ i : Fin R, φ i ≠ k) → x k = 0) ∧
      Module.finrank K T = R := by
    intro T
    refine ⟨fun x ↦ ⟨fun hx k hk ↦ ?_, fun hx ↦ ?_⟩, ?_⟩
    · induction hx using Submodule.span_induction with
      | mem y hy => rcases hy with ⟨i, rfl⟩; simp [hk i]
      | zero => simp
      | add a b _ _ iha ihb => simp [iha, ihb]
      | smul c a _ iha => simp [iha]
    · have hsum : x = ∑ i : Fin R, x (φ i) • Pi.single (φ i) (1 : K) := by
        ext k; simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite,
          mul_one, mul_zero]
        by_cases hex : ∃ i, φ i = k
        · rcases hex with ⟨i₀, rfl⟩
          rw [Finset.sum_eq_single i₀
            (fun b _ hb ↦ by simp [hφ.eq_iff, Ne.symm hb])
            (fun h ↦ absurd (Finset.mem_univ _) h)]
          simp
        · push Not at hex
          rw [Finset.sum_eq_zero (fun i _ ↦ by simp [Ne.symm (hex i)]), hx k hex]
      rw [hsum]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · let v : Fin R → (Fin N → K) := fun i ↦ Pi.single (φ i) (1 : K)
      have hli : LinearIndependent K v := by
        rw [Fintype.linearIndependent_iff]; intro c hc i
        have h1 := congrFun hc (φ i)
        simp only [Finset.sum_apply, Pi.smul_apply, v, Pi.single_apply, hφ.eq_iff,
          smul_eq_mul, mul_ite, mul_one, mul_zero] at h1
        simpa [eq_comm] using h1
      rw [show T = Submodule.span K (Set.range v) from rfl, finrank_span_eq_card hli,
        Fintype.card_fin]
  rcases hpart f hf with ⟨hmem₀, hfin₀⟩
  rcases hpart g hg with ⟨hmem₁, hfin₁⟩
  let ℒ := prodGrading K (Fin m → K) (Fin n → K)
  let inl : (Fin m → K) →ₗ[K] (Fin m → K) × (Fin n → K) := LinearMap.inl K _ _
  let inr : (Fin n → K) →ₗ[K] (Fin m → K) × (Fin n → K) := LinearMap.inr K _ _
  have hrg0 : LinearMap.range inl = ℒ 0 := by ext ⟨x, y⟩; simp [inl, ℒ, eq_comm]
  have hrg1 : LinearMap.range inr = ℒ 1 := by ext ⟨x, y⟩; simp [inr, ℒ, eq_comm]
  have hcom0 : S.comap inl =
      Submodule.span K (Set.range (fun i : Fin r ↦ Pi.single (f i) (1 : K))) := by
    ext x; simp [inl, hS, hmem₀]
  have hcom1 : S.comap inr =
      Submodule.span K (Set.range (fun j : Fin s ↦ Pi.single (g j) (1 : K))) := by
    ext y; simp [inr, hS, hmem₁]
  have hsd0 : Module.finrank K ↥(S ⊓ ℒ 0) = r := by
    let f₀ : ↥(S.comap inl) →ₗ[K] (Fin m → K) × (Fin n → K) := inl.domRestrict (S.comap inl)
    have hrg : LinearMap.range f₀ = S ⊓ ℒ 0 := by
      ext ⟨x, y⟩; constructor
      · rintro ⟨⟨x', hx'⟩, h⟩
        simp only [f₀, inl, LinearMap.domRestrict_apply, LinearMap.inl_apply] at h
        cases h; exact ⟨hx', ⟨x, rfl⟩⟩
      · rintro ⟨hxy, hy0⟩
        have hyz : y = 0 := by simpa [ℒ] using hy0
        subst hyz; exact ⟨⟨x, hxy⟩, rfl⟩
    have hf₀ : Function.Injective f₀ := fun _ _ h ↦ Subtype.ext (LinearMap.inl_injective h)
    rw [← hrg, ← (LinearEquiv.ofInjective f₀ hf₀).finrank_eq, hcom0, hfin₀]
  have hsd1 : Module.finrank K ↥(S ⊓ ℒ 1) = s := by
    let f₁ : ↥(S.comap inr) →ₗ[K] (Fin m → K) × (Fin n → K) := inr.domRestrict (S.comap inr)
    have hrg : LinearMap.range f₁ = S ⊓ ℒ 1 := by
      ext ⟨x, y⟩; constructor
      · rintro ⟨⟨y', hy'⟩, h⟩
        simp only [f₁, inr, LinearMap.domRestrict_apply, LinearMap.inr_apply] at h
        cases h; exact ⟨hy', ⟨y, rfl⟩⟩
      · rintro ⟨hxy, hx0⟩
        have hxz : x = 0 := by simpa [ℒ] using hx0
        subst hxz; exact ⟨⟨y, hxy⟩, rfl⟩
    have hf₁ : Function.Injective f₁ := fun _ _ h ↦ Subtype.ext (LinearMap.inr_injective h)
    rw [← hrg, ← (LinearEquiv.ofInjective f₁ hf₁).finrank_eq, hcom1, hfin₁]
  have hq0 : Module.finrank K ↥((ℒ 0).map S.mkQ) = m - r := by
    have hrk := LinearMap.finrank_range_add_finrank_ker (S.mkQ.comp inl)
    have hker : LinearMap.ker (S.mkQ.comp inl) = S.comap inl := by ext x; simp
    rw [LinearMap.range_comp, hrg0, hker, hcom0, hfin₀, Module.finrank_pi, Fintype.card_fin] at hrk
    omega
  have hq1 : Module.finrank K ↥((ℒ 1).map S.mkQ) = n - s := by
    have hrk := LinearMap.finrank_range_add_finrank_ker (S.mkQ.comp inr)
    have hker : LinearMap.ker (S.mkQ.comp inr) = S.comap inr := by ext y; simp
    rw [LinearMap.range_comp, hrg1, hker, hcom1, hfin₁, Module.finrank_pi, Fintype.card_fin] at hrk
    omega
  exact ⟨Prod.ext hsd0 hsd1, Prod.ext hq0 hq1⟩

private def mkSimpleBilin {K : Type*} [Field K] {m n p : ℕ}
    (terms : List (Fin p × Fin m × Fin n × K)) :
    (Fin m → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin p → K) where
  toFun x :=
    { toFun := fun y k ↦
        (terms.filter (fun t ↦ t.1 = k)).foldr
          (fun t acc ↦ t.2.2.2 * (x t.2.1 * y t.2.2.1) + acc) 0
      map_add' := fun y₁ y₂ ↦ by
        ext k; dsimp only [Pi.add_apply]
        induction terms.filter (fun t ↦ t.1 = k) with
        | nil => simp
        | cons t ts ih => simp only [List.foldr_cons, ih]; ring
      map_smul' := fun r y ↦ by
        ext k; dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        induction terms.filter (fun t ↦ t.1 = k) with
        | nil => simp
        | cons t ts ih => simp only [List.foldr_cons, ih]; ring }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ by
    ext k; dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply]
    induction terms.filter (fun t ↦ t.1 = k) with
    | nil => simp
    | cons t ts ih => simp only [List.foldr_cons, ih]; ring
  map_smul' r x := LinearMap.ext fun y ↦ by
    ext k; dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
      smul_eq_mul, RingHom.id_apply]
    induction terms.filter (fun t ↦ t.1 = k) with
    | nil => simp
    | cons t ts ih => simp only [List.foldr_cons, ih]; ring

private lemma derivedSubmodule_fst_eq_zero_of_br {K : Type*} [Field K] {m n : ℕ}
    (inst : LieSuperalgebra K (prodGrading K (Fin m → K) (Fin n → K))) (k : Fin m)
    (hk : ∀ a b : (Fin m → K) × (Fin n → K),
      (@bracket K _ _ _ _ (prodGrading K (Fin m → K) (Fin n → K)) _ inst a b).1 k = 0) :
    let ℒ := prodGrading K (Fin m → K) (Fin n → K)
    ∀ u ∈ @derivedSubmodule K _ _ _ _ ℒ _ inst, u.1 k = 0 := by
  intro ℒ u hu
  let Kker : Submodule K ((Fin m → K) × (Fin n → K)) :=
    { carrier := {w | w.1 k = 0}
      zero_mem' := rfl
      add_mem' := fun ha hb ↦ by
        simp only [Set.mem_ofPred_eq, Prod.fst_add, Pi.add_apply] at ha hb ⊢
        rw [ha, hb, add_zero]
      smul_mem' := fun c _ ha ↦ by
        simp only [Set.mem_ofPred_eq, Prod.smul_fst, Pi.smul_apply, smul_eq_mul] at ha ⊢
        rw [ha, mul_zero] }
  exact ((@derivedSubmodule_le_iff K _ _ _ _ ℒ _ inst Kker).mpr hk) hu

private lemma derivedSubmodule_snd_eq_zero_of_br {K : Type*} [Field K] {m n : ℕ}
    (inst : LieSuperalgebra K (prodGrading K (Fin m → K) (Fin n → K))) (k : Fin n)
    (hk : ∀ a b : (Fin m → K) × (Fin n → K),
      (@bracket K _ _ _ _ (prodGrading K (Fin m → K) (Fin n → K)) _ inst a b).2 k = 0) :
    let ℒ := prodGrading K (Fin m → K) (Fin n → K)
    ∀ u ∈ @derivedSubmodule K _ _ _ _ ℒ _ inst, u.2 k = 0 := by
  intro ℒ u hu
  let Kker : Submodule K ((Fin m → K) × (Fin n → K)) :=
    { carrier := {w | w.2 k = 0}
      zero_mem' := rfl
      add_mem' := fun ha hb ↦ by
        simp only [Set.mem_ofPred_eq, Prod.snd_add, Pi.add_apply] at ha hb ⊢
        rw [ha, hb, add_zero]
      smul_mem' := fun c _ ha ↦ by
        simp only [Set.mem_ofPred_eq, Prod.smul_snd, Pi.smul_apply, smul_eq_mul] at ha ⊢
        rw [ha, mul_zero] }
  exact ((@derivedSubmodule_le_iff K _ _ _ _ ℒ _ inst Kker).mpr hk) hu

private lemma mem_derivedSubmodule_of_add_br {K L : Type*} [CommRing K] [AddCommGroup L]
    [Module K L] (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ]
    [LieSuperalgebra K ℒ] {u a₁ b₁ a₂ b₂ : L}
    (hu : u = bracket ℒ a₁ b₁ + bracket ℒ a₂ b₂) :
    u ∈ derivedSubmodule ℒ := by
  rw [hu]; exact (derivedSubmodule ℒ).add_mem
    (bracket_mem_derivedSubmodule ℒ a₁ b₁) (bracket_mem_derivedSubmodule ℒ a₂ b₂)

section
universe u

/-- **Counterexample to literal Theorem 4.3 (`main.tex:834`)**: Over every field `K` of
characteristic `≠ 2`, the 6-dimensional nilpotent Lie superalgebra `(Fin 3 → K) × (Fin 3 → K)` with
even basis `v₁, v₂, w`, odd basis `v₃, e₁, e₂`, and nonzero brackets `[v₁, v₂] = -[v₂, v₁] = w`,
`[v₁, v₃] = -[v₃, v₁] = e₁`, `[v₂, v₃] = -[v₃, v₂] = e₂` satisfies `b(L) = (1, 1)`,
`superdim [L, L] = (1, 2)`, `quotSuperdim (Z(L)) = (2, 1)`, and `[w, w] = 0` for all `w ∈ L`,
refuting the literal `(1, 2)`-only disjunction in `main.tex:834-840`. -/
theorem not_thm4_3_literal (K : Type u) [Field K] [NeZero (2 : K)] :
    ∃ (L : Type u) (_ : AddCommGroup L) (_ : Module K L) (_ : Module.Finite K L)
      (ℒ : ZMod 2 → Submodule K L) (_ : DirectSum.Decomposition ℒ)
      (_ : LieSuperalgebra K ℒ),
      IsNilpotent ℒ ∧ HasSuperbreadth ℒ 1 1 ∧
        superdim ℒ (derivedSubmodule ℒ) = (1, 2) ∧
        quotSuperdim ℒ (centerSubmodule ℒ) = (2, 1) ∧
        (∀ w : L, bracket ℒ w w = 0) ∧
        ¬ (superdim ℒ (derivedSubmodule ℒ) = (1, 1) ∨
          (superdim ℒ (derivedSubmodule ℒ) = (1, 2) ∧
            quotSuperdim ℒ (centerSubmodule ℒ) = (1, 2) ∧
            ∀ w : L, bracket ℒ w w = 0)) := by
  let b00 := mkSimpleBilin (K := K) (p := 3) (m := 3) (n := 3) [(2, 0, 1, 1), (2, 1, 0, -1)]
  let b01 := mkSimpleBilin (K := K) (p := 3) (m := 3) (n := 3) [(1, 0, 0, 1), (2, 1, 0, 1)]
  let b11 : (Fin 3 → K) →ₗ[K] (Fin 3 → K) →ₗ[K] (Fin 3 → K) := 0
  have skew00 : ∀ x y, b00 x y = -b00 y x :=
    fun _ _ ↦ by ext i; fin_cases i <;> simp [b00, mkSimpleBilin]; ring
  have symm11 : ∀ x y, b11 x y = b11 y x := fun _ _ ↦ rfl
  have h00z : ∀ u v w : (Fin 3 → K) × (Fin 3 → K), b00 u.1 (b00 v.1 w.1 + b11 v.2 w.2) = 0 :=
    fun _ _ _ ↦ by ext i; fin_cases i <;> simp [b00, b11, mkSimpleBilin]
  have h11z : ∀ u v w : (Fin 3 → K) × (Fin 3 → K), b11 u.2 (b01 v.1 w.2 - b01 w.1 v.2) = 0 :=
    fun _ _ _ ↦ rfl
  have h01z : ∀ u v w : (Fin 3 → K) × (Fin 3 → K), b01 u.1 (b01 v.1 w.2 - b01 w.1 v.2) = 0 :=
    fun _ _ _ ↦ by ext i; fin_cases i <;> simp [b01, mkSimpleBilin]
  have h10z : ∀ u v w : (Fin 3 → K) × (Fin 3 → K), b01 (b00 v.1 w.1 + b11 v.2 w.2) u.2 = 0 :=
    fun _ _ _ ↦ by ext i; fin_cases i <;> simp [b00, b01, b11, mkSimpleBilin]
  let ℒ := prodGrading K (Fin 3 → K) (Fin 3 → K)
  let inst := twoStepLieSuperalgebra b00 b01 b11 skew00 symm11 h00z h11z h01z h10z
  have hnil := isNilpotent_twoStepLieSuperalgebra b00 b01 b11 skew00 symm11 h00z h11z h01z h10z
  have hbr (a b : (Fin 3 → K) × (Fin 3 → K)) :
      @bracket K _ _ _ _ ℒ _ inst a b = (b00 a.1 b.1, b01 a.1 b.2 - b01 b.1 a.2) := by
    change twoStepBracket b00 b01 b11 a b = _; simp [b11]
  have hcoord (u : (Fin 3 → K) × (Fin 3 → K)) :
      (u.1 0 = 0 ∧ u.1 1 = 0 ∧ u.2 0 = 0) ↔
      (∀ k : Fin 3, (∀ i : Fin 1, (![2] : Fin 1 → Fin 3) i ≠ k) → u.1 k = 0) ∧
      (∀ k : Fin 3, (∀ j : Fin 2, (![1, 2] : Fin 2 → Fin 3) j ≠ k) → u.2 k = 0) := by
    refine ⟨fun ⟨h0, h1, h2⟩ ↦ ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
    · fin_cases k
      · exact h0
      · exact h1
      · exact False.elim (hk 0 rfl)
    · fin_cases k
      · exact h2
      · exact False.elim (hk 0 rfl)
      · exact False.elim (hk 1 rfl)
    · exact ⟨h1 0 (by decide), h1 1 (by decide), h2 0 (by decide)⟩
  have hD := (superdim_and_quotSuperdim_of_coord_span (![2] : Fin 1 → Fin 3) (by decide)
    (![1, 2] : Fin 2 → Fin 3) (by decide) (@derivedSubmodule K _ _ _ _ ℒ _ inst) (fun u ↦ by
      rw [← hcoord u]; refine ⟨fun hu ↦ ⟨?_, ?_, ?_⟩, fun ⟨h0, h1, h2⟩ ↦ ?_⟩
      · exact derivedSubmodule_fst_eq_zero_of_br inst 0
          (fun a b ↦ by rw [hbr]; simp [b00, mkSimpleBilin]) u hu
      · exact derivedSubmodule_fst_eq_zero_of_br inst 1
          (fun a b ↦ by rw [hbr]; simp [b00, mkSimpleBilin]) u hu
      · exact derivedSubmodule_snd_eq_zero_of_br inst 0
          (fun a b ↦ by rw [hbr]; simp [b01, mkSimpleBilin]) u hu
      · exact @mem_derivedSubmodule_of_add_br K _ _ _ _ ℒ _ inst u
          (Pi.single 0 1, 0) (Pi.single 1 (u.1 2), Pi.single 0 (u.2 1))
          (Pi.single 1 1, 0) (0, Pi.single 0 (u.2 2)) (by
            rw [hbr, hbr]
            ext i <;> fin_cases i <;> simp [b00, b01, mkSimpleBilin, h0, h1, h2]))).1
  have hZ := (superdim_and_quotSuperdim_of_coord_span (![2] : Fin 1 → Fin 3) (by decide)
    (![1, 2] : Fin 2 → Fin 3) (by decide) (@centerSubmodule K _ _ _ _ ℒ _ inst) (fun u ↦ by
      rw [← hcoord u, @mem_centerSubmodule_iff K _ _ _ _ ℒ _ inst]
      refine ⟨fun hu ↦ ⟨?_, ?_, ?_⟩, fun ⟨h0, h1, h2⟩ y ↦ ?_⟩
      · have h := congrFun (congrArg Prod.fst (hu (Pi.single 1 1, 0))) 2
        rw [hbr] at h; simpa [b00, mkSimpleBilin] using h
      · have h := congrFun (congrArg Prod.fst (hu (Pi.single 0 1, 0))) 2
        rw [hbr] at h; simpa [b00, mkSimpleBilin] using h
      · have h := congrFun (congrArg Prod.snd (hu (Pi.single 0 1, 0))) 1
        rw [hbr] at h; simpa [b01, mkSimpleBilin] using h
      · rw [hbr]; ext i <;> fin_cases i <;> simp [b00, b01, mkSimpleBilin, h0, h1, h2])).2
  have hself :
      ∀ w : (Fin 3 → K) × (Fin 3 → K), @bracket K _ _ _ _ ℒ _ inst w w = 0 := fun w ↦ by
    rw [hbr]; ext i <;> fin_cases i <;> simp [b00, b01, mkSimpleBilin]; ring
  exact ⟨(Fin 3 → K) × (Fin 3 → K), inferInstance, inferInstance, inferInstance, ℒ, inferInstance,
    inst, hnil,
    (@hasSuperbreadth_one_one_iff K _ _ _ _ _ _ ℒ _ inst hnil).mpr
      (Or.inr ⟨hD, hZ, hself⟩),
    hD, hZ, hself, fun h ↦ by
      rcases h with h11 | ⟨_, h12, _⟩
      · exact absurd (congrArg Prod.snd (hD.symm.trans h11)) (by decide)
      · exact absurd (congrArg Prod.fst (hZ.symm.trans h12)) (by decide)⟩

/-- **Non-vacuity for Theorem 4.1(i)**: Over every field `K` of characteristic `≠ 2`, there exists
a 5-dimensional nilpotent Lie superalgebra `(L, ℒ)` with `b(L) = (2, 0)` and
`superdim [L, L] = (2, 0)`. -/
theorem exists_thm4_1_branch_i (K : Type u) [Field K] [NeZero (2 : K)] :
    ∃ (L : Type u) (_ : AddCommGroup L) (_ : Module K L) (_ : Module.Finite K L)
      (ℒ : ZMod 2 → Submodule K L) (_ : DirectSum.Decomposition ℒ)
      (_ : LieSuperalgebra K ℒ),
      IsNilpotent ℒ ∧ HasSuperbreadth ℒ 2 0 ∧
        superdim ℒ (derivedSubmodule ℒ) = (2, 0) := by
  let b00 := mkSimpleBilin (K := K) (p := 4) (m := 4) (n := 4) [(2, 0, 1, 1), (2, 1, 0, -1)]
  let b01 : (Fin 4 → K) →ₗ[K] (Fin 1 → K) →ₗ[K] (Fin 1 → K) := 0
  let b11 := mkSimpleBilin (K := K) (p := 4) (m := 1) (n := 1) [(3, 0, 0, 1)]
  have skew00 : ∀ x y, b00 x y = -b00 y x :=
    fun _ _ ↦ by ext i; fin_cases i <;> simp [b00, mkSimpleBilin]; ring
  have symm11 : ∀ x y, b11 x y = b11 y x :=
    fun _ _ ↦ by ext i; fin_cases i <;> simp [b11, mkSimpleBilin]; ring
  have h00z : ∀ u v w : (Fin 4 → K) × (Fin 1 → K), b00 u.1 (b00 v.1 w.1 + b11 v.2 w.2) = 0 :=
    fun _ _ _ ↦ by ext i; fin_cases i <;> simp [b00, b11, mkSimpleBilin]
  have h11z : ∀ u v w : (Fin 4 → K) × (Fin 1 → K), b11 u.2 (b01 v.1 w.2 - b01 w.1 v.2) = 0 :=
    fun _ _ _ ↦ by simp [b01]
  have h01z : ∀ u v w : (Fin 4 → K) × (Fin 1 → K), b01 u.1 (b01 v.1 w.2 - b01 w.1 v.2) = 0 :=
    fun _ _ _ ↦ rfl
  have h10z : ∀ u v w : (Fin 4 → K) × (Fin 1 → K), b01 (b00 v.1 w.1 + b11 v.2 w.2) u.2 = 0 :=
    fun _ _ _ ↦ rfl
  let ℒ := prodGrading K (Fin 4 → K) (Fin 1 → K)
  let inst := twoStepLieSuperalgebra b00 b01 b11 skew00 symm11 h00z h11z h01z h10z
  have hnil := isNilpotent_twoStepLieSuperalgebra b00 b01 b11 skew00 symm11 h00z h11z h01z h10z
  have hbr (a b : (Fin 4 → K) × (Fin 1 → K)) :
      @bracket K _ _ _ _ ℒ _ inst a b = (b00 a.1 b.1 + b11 a.2 b.2, 0) := by
    change twoStepBracket b00 b01 b11 a b = _; simp [b01]
  have hD := (superdim_and_quotSuperdim_of_coord_span (![2, 3] : Fin 2 → Fin 4) (by decide)
    Fin.elim0 (fun a ↦ Fin.elim0 a) (@derivedSubmodule K _ _ _ _ ℒ _ inst) (fun u ↦ by
      refine ⟨fun hu ↦ ⟨fun k hk ↦ ?_, fun k _ ↦ ?_⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
      · fin_cases k
        · exact derivedSubmodule_fst_eq_zero_of_br inst 0
            (fun a b ↦ by rw [hbr]; simp [b00, b11, mkSimpleBilin]) u hu
        · exact derivedSubmodule_fst_eq_zero_of_br inst 1
            (fun a b ↦ by rw [hbr]; simp [b00, b11, mkSimpleBilin]) u hu
        · exact False.elim (hk 0 rfl)
        · exact False.elim (hk 1 rfl)
      · exact derivedSubmodule_snd_eq_zero_of_br inst k
          (fun a b ↦ by rw [hbr]; rfl) u hu
      · exact @mem_derivedSubmodule_of_add_br K _ _ _ _ ℒ _ inst u
          (Pi.single 0 1, 0) (Pi.single 1 (u.1 2), 0)
          (0, Pi.single 0 1) (0, Pi.single 0 (u.1 3)) (by
            rw [hbr, hbr]
            ext i <;> fin_cases i <;> simp [b00, b11, mkSimpleBilin,
              h1 0 (by decide), h1 1 (by decide), h2 0 (fun j ↦ Fin.elim0 j)]))).1
  exact ⟨(Fin 4 → K) × (Fin 1 → K), inferInstance, inferInstance, inferInstance, ℒ, inferInstance,
    inst, hnil,
    (@hasSuperbreadth_two_zero_iff K _ _ _ _ _ _ ℒ _ inst hnil).mpr (Or.inl hD), hD⟩

/-- **Non-vacuity for Theorem 4.1(ii) (first sub-branch)**: Over every field `K` of characteristic
`≠ 2`, there exists a 5-dimensional nilpotent Lie superalgebra `(L, ℒ)` with `b(L) = (2, 0)`,
`superdim [L, L] = (3, 0)`, and `quotSuperdim (Z(L)) = (0, 2)`. -/
theorem exists_thm4_1_branch_ii (K : Type u) [Field K] [NeZero (2 : K)] :
    ∃ (L : Type u) (_ : AddCommGroup L) (_ : Module K L) (_ : Module.Finite K L)
      (ℒ : ZMod 2 → Submodule K L) (_ : DirectSum.Decomposition ℒ)
      (_ : LieSuperalgebra K ℒ),
      IsNilpotent ℒ ∧ HasSuperbreadth ℒ 2 0 ∧
        superdim ℒ (derivedSubmodule ℒ) = (3, 0) ∧
        quotSuperdim ℒ (centerSubmodule ℒ) = (0, 2) := by
  let b00 : (Fin 3 → K) →ₗ[K] (Fin 3 → K) →ₗ[K] (Fin 3 → K) := 0
  let b01 : (Fin 3 → K) →ₗ[K] (Fin 2 → K) →ₗ[K] (Fin 2 → K) := 0
  let b11 := mkSimpleBilin (K := K) (p := 3) (m := 2) (n := 2)
    [(0, 0, 0, 1), (1, 1, 1, 1), (2, 0, 1, 1), (2, 1, 0, 1)]
  have skew00 : ∀ x y, b00 x y = -b00 y x := fun _ _ ↦ by simp [b00]
  have symm11 : ∀ x y, b11 x y = b11 y x :=
    fun _ _ ↦ by ext i; fin_cases i <;> simp [b11, mkSimpleBilin] <;> ring
  have h00z : ∀ u v w : (Fin 3 → K) × (Fin 2 → K), b00 u.1 (b00 v.1 w.1 + b11 v.2 w.2) = 0 :=
    fun _ _ _ ↦ rfl
  have h11z : ∀ u v w : (Fin 3 → K) × (Fin 2 → K), b11 u.2 (b01 v.1 w.2 - b01 w.1 v.2) = 0 :=
    fun _ _ _ ↦ by simp [b01]
  have h01z : ∀ u v w : (Fin 3 → K) × (Fin 2 → K), b01 u.1 (b01 v.1 w.2 - b01 w.1 v.2) = 0 :=
    fun _ _ _ ↦ rfl
  have h10z : ∀ u v w : (Fin 3 → K) × (Fin 2 → K), b01 (b00 v.1 w.1 + b11 v.2 w.2) u.2 = 0 :=
    fun _ _ _ ↦ rfl
  let ℒ := prodGrading K (Fin 3 → K) (Fin 2 → K)
  let inst := twoStepLieSuperalgebra b00 b01 b11 skew00 symm11 h00z h11z h01z h10z
  have hnil := isNilpotent_twoStepLieSuperalgebra b00 b01 b11 skew00 symm11 h00z h11z h01z h10z
  have hbr (a b : (Fin 3 → K) × (Fin 2 → K)) :
      @bracket K _ _ _ _ ℒ _ inst a b = (b11 a.2 b.2, 0) := by
    change twoStepBracket b00 b01 b11 a b = _; simp [b00, b01]
  have hD := (superdim_and_quotSuperdim_of_coord_span (![0, 1, 2] : Fin 3 → Fin 3) (by decide)
    Fin.elim0 (fun a ↦ Fin.elim0 a) (@derivedSubmodule K _ _ _ _ ℒ _ inst) (fun u ↦ by
      refine ⟨fun hu ↦ ⟨fun k hk ↦ ?_, fun k _ ↦ ?_⟩, fun ⟨_, h2⟩ ↦ ?_⟩
      · exact False.elim (hk k (by fin_cases k <;> rfl))
      · exact derivedSubmodule_snd_eq_zero_of_br inst k (fun a b ↦ by rw [hbr]; rfl) u hu
      · exact @mem_derivedSubmodule_of_add_br K _ _ _ _ ℒ _ inst u
          (0, Pi.single 0 1) (0, Pi.single 0 (u.1 0) + Pi.single 1 (u.1 2))
          (0, Pi.single 1 1) (0, Pi.single 1 (u.1 1)) (by
            rw [hbr, hbr]
            ext i <;> fin_cases i <;> simp [b11, mkSimpleBilin,
              h2 0 (fun j ↦ Fin.elim0 j), h2 1 (fun j ↦ Fin.elim0 j)]))).1
  have hZ := (superdim_and_quotSuperdim_of_coord_span (![0, 1, 2] : Fin 3 → Fin 3) (by decide)
    Fin.elim0 (fun a ↦ Fin.elim0 a) (@centerSubmodule K _ _ _ _ ℒ _ inst) (fun u ↦ by
      rw [@mem_centerSubmodule_iff K _ _ _ _ ℒ _ inst]
      refine ⟨fun hu ↦ ⟨fun k hk ↦ ?_, fun k _ ↦ ?_⟩, fun ⟨_, h2⟩ y ↦ ?_⟩
      · exact False.elim (hk k (by fin_cases k <;> rfl))
      · fin_cases k
        · have h := congrFun (congrArg Prod.fst (hu (0, Pi.single 0 1))) 0
          rw [hbr] at h; simpa [b11, mkSimpleBilin] using h
        · have h := congrFun (congrArg Prod.fst (hu (0, Pi.single 1 1))) 1
          rw [hbr] at h; simpa [b11, mkSimpleBilin] using h
      · rw [hbr]; ext i <;> fin_cases i <;> simp [b11, mkSimpleBilin,
          h2 0 (fun j ↦ Fin.elim0 j), h2 1 (fun j ↦ Fin.elim0 j)])).2
  exact ⟨(Fin 3 → K) × (Fin 2 → K), inferInstance, inferInstance, inferInstance, ℒ, inferInstance,
    inst, hnil,
    (@hasSuperbreadth_two_zero_iff K _ _ _ _ _ _ ℒ _ inst hnil).mpr
      (Or.inr (Or.inl ⟨hD, hZ⟩)), hD, hZ⟩

/-- **Non-vacuity for Theorem 4.1(ii) (second sub-branch)**: Over every field `K` of characteristic
`≠ 2`, there exists a 6-dimensional nilpotent Lie superalgebra `(L, ℒ)` with `b(L) = (2, 0)`,
`superdim [L, L] = (3, 0)`, and `quotSuperdim (Z(L)) = (3, 0)`. -/
theorem exists_thm4_1_branch_iii (K : Type u) [Field K] [NeZero (2 : K)] :
    ∃ (L : Type u) (_ : AddCommGroup L) (_ : Module K L) (_ : Module.Finite K L)
      (ℒ : ZMod 2 → Submodule K L) (_ : DirectSum.Decomposition ℒ)
      (_ : LieSuperalgebra K ℒ),
      IsNilpotent ℒ ∧ HasSuperbreadth ℒ 2 0 ∧
        superdim ℒ (derivedSubmodule ℒ) = (3, 0) ∧
        quotSuperdim ℒ (centerSubmodule ℒ) = (3, 0) := by
  let b00 := mkSimpleBilin (K := K) (p := 6) (m := 6) (n := 6)
    [(3, 0, 1, 1), (3, 1, 0, -1), (4, 0, 2, 1), (4, 2, 0, -1), (5, 1, 2, 1), (5, 2, 1, -1)]
  let b01 : (Fin 6 → K) →ₗ[K] (Fin 0 → K) →ₗ[K] (Fin 0 → K) := 0
  let b11 : (Fin 0 → K) →ₗ[K] (Fin 0 → K) →ₗ[K] (Fin 6 → K) := 0
  have skew00 : ∀ x y, b00 x y = -b00 y x :=
    fun _ _ ↦ by ext i; fin_cases i <;> simp [b00, mkSimpleBilin] <;> ring
  have symm11 : ∀ x y, b11 x y = b11 y x := fun _ _ ↦ rfl
  have h00z : ∀ u v w : (Fin 6 → K) × (Fin 0 → K), b00 u.1 (b00 v.1 w.1 + b11 v.2 w.2) = 0 :=
    fun _ _ _ ↦ by ext i; fin_cases i <;> simp [b00, b11, mkSimpleBilin]
  have h11z : ∀ u v w : (Fin 6 → K) × (Fin 0 → K), b11 u.2 (b01 v.1 w.2 - b01 w.1 v.2) = 0 :=
    fun _ _ _ ↦ rfl
  have h01z : ∀ u v w : (Fin 6 → K) × (Fin 0 → K), b01 u.1 (b01 v.1 w.2 - b01 w.1 v.2) = 0 :=
    fun _ _ _ ↦ rfl
  have h10z : ∀ u v w : (Fin 6 → K) × (Fin 0 → K), b01 (b00 v.1 w.1 + b11 v.2 w.2) u.2 = 0 :=
    fun _ _ _ ↦ rfl
  let ℒ := prodGrading K (Fin 6 → K) (Fin 0 → K)
  let inst := twoStepLieSuperalgebra b00 b01 b11 skew00 symm11 h00z h11z h01z h10z
  have hnil := isNilpotent_twoStepLieSuperalgebra b00 b01 b11 skew00 symm11 h00z h11z h01z h10z
  have hbr (a b : (Fin 6 → K) × (Fin 0 → K)) :
      @bracket K _ _ _ _ ℒ _ inst a b = (b00 a.1 b.1, 0) := by
    change twoStepBracket b00 b01 b11 a b = _; simp [b01, b11]
  have hD := (superdim_and_quotSuperdim_of_coord_span (![3, 4, 5] : Fin 3 → Fin 6) (by decide)
    Fin.elim0 (fun a ↦ Fin.elim0 a) (@derivedSubmodule K _ _ _ _ ℒ _ inst) (fun u ↦ by
      refine ⟨fun hu ↦ ⟨fun k hk ↦ ?_, fun k _ ↦ Fin.elim0 k⟩, fun ⟨h1, _⟩ ↦ ?_⟩
      · fin_cases k
        · exact derivedSubmodule_fst_eq_zero_of_br inst 0
            (fun a b ↦ by rw [hbr]; simp [b00, mkSimpleBilin]) u hu
        · exact derivedSubmodule_fst_eq_zero_of_br inst 1
            (fun a b ↦ by rw [hbr]; simp [b00, mkSimpleBilin]) u hu
        · exact derivedSubmodule_fst_eq_zero_of_br inst 2
            (fun a b ↦ by rw [hbr]; simp [b00, mkSimpleBilin]) u hu
        · exact False.elim (hk 0 rfl)
        · exact False.elim (hk 1 rfl)
        · exact False.elim (hk 2 rfl)
      · exact @mem_derivedSubmodule_of_add_br K _ _ _ _ ℒ _ inst u
          (Pi.single 0 1, 0) (Pi.single 1 (u.1 3) + Pi.single 2 (u.1 4), 0)
          (Pi.single 1 1, 0) (Pi.single 2 (u.1 5), 0) (by
            rw [hbr, hbr]
            ext i <;> fin_cases i <;> simp [b00, mkSimpleBilin,
              h1 0 (by decide), h1 1 (by decide), h1 2 (by decide)]))).1
  have hZ := (superdim_and_quotSuperdim_of_coord_span (![3, 4, 5] : Fin 3 → Fin 6) (by decide)
    Fin.elim0 (fun a ↦ Fin.elim0 a) (@centerSubmodule K _ _ _ _ ℒ _ inst) (fun u ↦ by
      rw [@mem_centerSubmodule_iff K _ _ _ _ ℒ _ inst]
      refine ⟨fun hu ↦ ⟨fun k hk ↦ ?_, fun k _ ↦ Fin.elim0 k⟩, fun ⟨h1, _⟩ y ↦ ?_⟩
      · fin_cases k
        · have h := congrFun (congrArg Prod.fst (hu (Pi.single 1 1, 0))) 3
          rw [hbr] at h; simpa [b00, mkSimpleBilin] using h
        · have h := congrFun (congrArg Prod.fst (hu (Pi.single 0 1, 0))) 3
          rw [hbr] at h; simpa [b00, mkSimpleBilin] using h
        · have h := congrFun (congrArg Prod.fst (hu (Pi.single 0 1, 0))) 4
          rw [hbr] at h; simpa [b00, mkSimpleBilin] using h
        · exact False.elim (hk 0 rfl)
        · exact False.elim (hk 1 rfl)
        · exact False.elim (hk 2 rfl)
      · rw [hbr]; ext i <;> fin_cases i <;> simp [b00, mkSimpleBilin,
          h1 0 (by decide), h1 1 (by decide), h1 2 (by decide)])).2
  exact ⟨(Fin 6 → K) × (Fin 0 → K), inferInstance, inferInstance, inferInstance, ℒ, inferInstance,
    inst, hnil,
    (@hasSuperbreadth_two_zero_iff K _ _ _ _ _ _ ℒ _ inst hnil).mpr
      (Or.inr (Or.inr ⟨hD, hZ⟩)), hD, hZ⟩

/-- **Non-vacuity for Theorem 4.2**: Over every field `K` of characteristic `≠ 2`, there exists
a 5-dimensional nilpotent Lie superalgebra `(L, ℒ)` with `b(L) = (0, 2)` and
`superdim [L, L] = (0, 2)`. -/
theorem exists_thm4_2 (K : Type u) [Field K] [NeZero (2 : K)] :
    ∃ (L : Type u) (_ : AddCommGroup L) (_ : Module K L) (_ : Module.Finite K L)
      (ℒ : ZMod 2 → Submodule K L) (_ : DirectSum.Decomposition ℒ)
      (_ : LieSuperalgebra K ℒ),
      IsNilpotent ℒ ∧ HasSuperbreadth ℒ 0 2 ∧
        superdim ℒ (derivedSubmodule ℒ) = (0, 2) := by
  let b00 : (Fin 2 → K) →ₗ[K] (Fin 2 → K) →ₗ[K] (Fin 2 → K) := 0
  let b01 := mkSimpleBilin (K := K) (p := 3) (m := 2) (n := 3) [(1, 0, 0, 1), (2, 1, 0, 1)]
  let b11 : (Fin 3 → K) →ₗ[K] (Fin 3 → K) →ₗ[K] (Fin 2 → K) := 0
  have skew00 : ∀ x y, b00 x y = -b00 y x := fun _ _ ↦ by simp [b00]
  have symm11 : ∀ x y, b11 x y = b11 y x := fun _ _ ↦ rfl
  have h00z : ∀ u v w : (Fin 2 → K) × (Fin 3 → K), b00 u.1 (b00 v.1 w.1 + b11 v.2 w.2) = 0 :=
    fun _ _ _ ↦ rfl
  have h11z : ∀ u v w : (Fin 2 → K) × (Fin 3 → K), b11 u.2 (b01 v.1 w.2 - b01 w.1 v.2) = 0 :=
    fun _ _ _ ↦ rfl
  have h01z : ∀ u v w : (Fin 2 → K) × (Fin 3 → K), b01 u.1 (b01 v.1 w.2 - b01 w.1 v.2) = 0 :=
    fun _ _ _ ↦ by ext i; fin_cases i <;> simp [b01, mkSimpleBilin]
  have h10z : ∀ u v w : (Fin 2 → K) × (Fin 3 → K), b01 (b00 v.1 w.1 + b11 v.2 w.2) u.2 = 0 :=
    fun _ _ _ ↦ by simp [b00, b11]
  let ℒ := prodGrading K (Fin 2 → K) (Fin 3 → K)
  let inst := twoStepLieSuperalgebra b00 b01 b11 skew00 symm11 h00z h11z h01z h10z
  have hnil := isNilpotent_twoStepLieSuperalgebra b00 b01 b11 skew00 symm11 h00z h11z h01z h10z
  have hbr (a b : (Fin 2 → K) × (Fin 3 → K)) :
      @bracket K _ _ _ _ ℒ _ inst a b = (0, b01 a.1 b.2 - b01 b.1 a.2) := by
    change twoStepBracket b00 b01 b11 a b = _; simp [b00, b11]
  have hD := (superdim_and_quotSuperdim_of_coord_span Fin.elim0 (fun a ↦ Fin.elim0 a)
    (![1, 2] : Fin 2 → Fin 3) (by decide) (@derivedSubmodule K _ _ _ _ ℒ _ inst) (fun u ↦ by
      refine ⟨fun hu ↦ ⟨fun k _ ↦ ?_, fun k hk ↦ ?_⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
      · exact derivedSubmodule_fst_eq_zero_of_br inst k (fun a b ↦ by rw [hbr]; rfl) u hu
      · fin_cases k
        · exact derivedSubmodule_snd_eq_zero_of_br inst 0
            (fun a b ↦ by rw [hbr]; simp [b01, mkSimpleBilin]) u hu
        · exact False.elim (hk 0 rfl)
        · exact False.elim (hk 1 rfl)
      · exact @mem_derivedSubmodule_of_add_br K _ _ _ _ ℒ _ inst u
          (Pi.single 0 1, 0) (0, Pi.single 0 (u.2 1))
          (Pi.single 1 1, 0) (0, Pi.single 0 (u.2 2)) (by
            rw [hbr, hbr]
            ext i <;> fin_cases i <;> simp [b01, mkSimpleBilin,
              h1 0 (fun j ↦ Fin.elim0 j), h1 1 (fun j ↦ Fin.elim0 j), h2 0 (by decide)]))).1
  exact ⟨(Fin 2 → K) × (Fin 3 → K), inferInstance, inferInstance, inferInstance, ℒ, inferInstance,
    inst, hnil, (@hasSuperbreadth_zero_two_iff K _ _ _ _ _ _ ℒ _ inst hnil).mpr hD, hD⟩

/-- **Non-vacuity for Theorem 4.3(i)**: Over every field `K` of characteristic `≠ 2`, there exists
a 4-dimensional nilpotent Lie superalgebra `(L, ℒ)` with `b(L) = (1, 1)` and
`superdim [L, L] = (1, 1)`. -/
theorem exists_thm4_3_branch_i (K : Type u) [Field K] [NeZero (2 : K)] :
    ∃ (L : Type u) (_ : AddCommGroup L) (_ : Module K L) (_ : Module.Finite K L)
      (ℒ : ZMod 2 → Submodule K L) (_ : DirectSum.Decomposition ℒ)
      (_ : LieSuperalgebra K ℒ),
      IsNilpotent ℒ ∧ HasSuperbreadth ℒ 1 1 ∧
        superdim ℒ (derivedSubmodule ℒ) = (1, 1) := by
  let b00 : (Fin 2 → K) →ₗ[K] (Fin 2 → K) →ₗ[K] (Fin 2 → K) := 0
  let b01 := mkSimpleBilin (K := K) (p := 2) (m := 2) (n := 2) [(1, 0, 0, 1)]
  let b11 := mkSimpleBilin (K := K) (p := 2) (m := 2) (n := 2) [(1, 0, 0, 1)]
  have skew00 : ∀ x y, b00 x y = -b00 y x := fun _ _ ↦ by simp [b00]
  have symm11 : ∀ x y, b11 x y = b11 y x :=
    fun _ _ ↦ by ext i; fin_cases i <;> simp [b11, mkSimpleBilin]; ring
  have h00z : ∀ u v w : (Fin 2 → K) × (Fin 2 → K), b00 u.1 (b00 v.1 w.1 + b11 v.2 w.2) = 0 :=
    fun _ _ _ ↦ rfl
  have h11z : ∀ u v w : (Fin 2 → K) × (Fin 2 → K), b11 u.2 (b01 v.1 w.2 - b01 w.1 v.2) = 0 :=
    fun _ _ _ ↦ by ext i; fin_cases i <;> simp [b01, b11, mkSimpleBilin]
  have h01z : ∀ u v w : (Fin 2 → K) × (Fin 2 → K), b01 u.1 (b01 v.1 w.2 - b01 w.1 v.2) = 0 :=
    fun _ _ _ ↦ by ext i; fin_cases i <;> simp [b01, mkSimpleBilin]
  have h10z : ∀ u v w : (Fin 2 → K) × (Fin 2 → K), b01 (b00 v.1 w.1 + b11 v.2 w.2) u.2 = 0 :=
    fun _ _ _ ↦ by ext i; fin_cases i <;> simp [b00, b01, b11, mkSimpleBilin]
  let ℒ := prodGrading K (Fin 2 → K) (Fin 2 → K)
  let inst := twoStepLieSuperalgebra b00 b01 b11 skew00 symm11 h00z h11z h01z h10z
  have hnil := isNilpotent_twoStepLieSuperalgebra b00 b01 b11 skew00 symm11 h00z h11z h01z h10z
  have hbr (a b : (Fin 2 → K) × (Fin 2 → K)) :
      @bracket K _ _ _ _ ℒ _ inst a b = (b11 a.2 b.2, b01 a.1 b.2 - b01 b.1 a.2) := by
    change twoStepBracket b00 b01 b11 a b = _; simp [b00]
  have hD := (superdim_and_quotSuperdim_of_coord_span (![1] : Fin 1 → Fin 2) (by decide)
    (![1] : Fin 1 → Fin 2) (by decide) (@derivedSubmodule K _ _ _ _ ℒ _ inst) (fun u ↦ by
      refine ⟨fun hu ↦ ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
      · fin_cases k
        · exact derivedSubmodule_fst_eq_zero_of_br inst 0
            (fun a b ↦ by rw [hbr]; simp [b11, mkSimpleBilin]) u hu
        · exact False.elim (hk 0 rfl)
      · fin_cases k
        · exact derivedSubmodule_snd_eq_zero_of_br inst 0
            (fun a b ↦ by rw [hbr]; simp [b01, mkSimpleBilin]) u hu
        · exact False.elim (hk 0 rfl)
      · exact @mem_derivedSubmodule_of_add_br K _ _ _ _ ℒ _ inst u
          (0, Pi.single 0 1) (0, Pi.single 0 (u.1 1))
          (Pi.single 0 1, 0) (0, Pi.single 0 (u.2 1)) (by
            rw [hbr, hbr]
            ext i <;> fin_cases i <;> simp [b01, b11, mkSimpleBilin,
              h1 0 (by decide), h2 0 (by decide)]))).1
  exact ⟨(Fin 2 → K) × (Fin 2 → K), inferInstance, inferInstance, inferInstance, ℒ, inferInstance,
    inst, hnil,
    (@hasSuperbreadth_one_one_iff K _ _ _ _ _ _ ℒ _ inst hnil).mpr (Or.inl hD), hD⟩

/-- **Non-vacuity for sharp Theorem 4.3(ii)**: Over every field `K` of characteristic `≠ 2`, there
exists a 6-dimensional nilpotent Lie superalgebra `(L, ℒ)` with `b(L) = (1, 1)`,
`superdim [L, L] = (1, 2)`, `quotSuperdim (Z(L)) = (2, 1)`, and `[w, w] = 0` for all `w ∈ L`. -/
theorem exists_thm4_3_branch_ii (K : Type u) [Field K] [NeZero (2 : K)] :
    ∃ (L : Type u) (_ : AddCommGroup L) (_ : Module K L) (_ : Module.Finite K L)
      (ℒ : ZMod 2 → Submodule K L) (_ : DirectSum.Decomposition ℒ)
      (_ : LieSuperalgebra K ℒ),
      IsNilpotent ℒ ∧ HasSuperbreadth ℒ 1 1 ∧
        superdim ℒ (derivedSubmodule ℒ) = (1, 2) ∧
        quotSuperdim ℒ (centerSubmodule ℒ) = (2, 1) ∧
        ∀ w : L, bracket ℒ w w = 0 := by
  rcases not_thm4_3_literal K with ⟨L, h1, h2, h3, ℒ, h4, h5, hN, hsb, hD, hZ, hself, _⟩
  exact ⟨L, h1, h2, h3, ℒ, h4, h5, hN, hsb, hD, hZ, hself⟩

end

/-- Over `ZMod 2` (where every element has a square root, yet `char = 2`), there exists a field
`K` satisfying `∀ a : K, ∃ b : K, b ^ 2 = a` and a 3-dimensional nilpotent Lie superalgebra
over `K` with superbreadth `(1, 0)` that is not isomorphic to any canonical Heisenberg Lie
superalgebra `H_e(m, n, k₀, k₁)` or `H_o(m, k₀, k₁)`, showing that `[NeZero (2 : K)]` in
Theorem 2.4 (`exists_add_eq_one_hasSuperbreadth_iff_iso_heisenberg`) is essential. -/
theorem not_thm2_3_char_two :
    ∃ (K : Type) (_ : Field K),
      (∀ a : K, ∃ b : K, b ^ 2 = a) ∧
        ∃ (L : Type) (_ : AddCommGroup L) (_ : Module K L) (_ : Module.Finite K L)
          (ℒ : ZMod 2 → Submodule K L) (_ : DirectSum.Decomposition ℒ)
          (_ : LieSuperalgebra K ℒ),
          IsNilpotent ℒ ∧ HasSuperbreadth ℒ 1 0 ∧
            ¬ ((∃ (m n k₀ k₁ : ℕ), 1 ≤ m + n ∧
                  Nonempty (ℒ ≃ₗₛ[K] heisenbergEvenGrading K m n k₀ k₁)) ∨
                (∃ (m k₀ k₁ : ℕ), 1 ≤ m ∧
                  Nonempty (ℒ ≃ₗₛ[K] heisenbergOddGrading K m k₀ k₁))) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨ZMod 2, inferInstance, fun a ↦ ⟨a, by fin_cases a <;> rfl⟩, ?_⟩
  let b00 : (Fin 1 → ZMod 2) →ₗ[ZMod 2]
      (Fin 1 → ZMod 2) →ₗ[ZMod 2] (Fin 1 → ZMod 2) := 0
  let b01 : (Fin 1 → ZMod 2) →ₗ[ZMod 2]
      (Fin 2 → ZMod 2) →ₗ[ZMod 2] (Fin 2 → ZMod 2) := 0
  let b11 := mkSimpleBilin (K := ZMod 2) (p := 1) (m := 2) (n := 2) [(0, 0, 1, 1), (0, 1, 0, 1)]
  have skew00 : ∀ x y, b00 x y = -b00 y x := fun _ _ ↦ by simp [b00]
  have symm11 : ∀ x y, b11 x y = b11 y x :=
    fun _ _ ↦ by ext i; fin_cases i; simp [b11, mkSimpleBilin]; ring
  have h00z : ∀ u v w : (Fin 1 → ZMod 2) × (Fin 2 → ZMod 2),
      b00 u.1 (b00 v.1 w.1 + b11 v.2 w.2) = 0 := fun _ _ _ ↦ rfl
  have h11z : ∀ u v w : (Fin 1 → ZMod 2) × (Fin 2 → ZMod 2),
      b11 u.2 (b01 v.1 w.2 - b01 w.1 v.2) = 0 := fun _ _ _ ↦ by simp [b01, map_zero]
  have h01z : ∀ u v w : (Fin 1 → ZMod 2) × (Fin 2 → ZMod 2),
      b01 u.1 (b01 v.1 w.2 - b01 w.1 v.2) = 0 := fun _ _ _ ↦ rfl
  have h10z : ∀ u v w : (Fin 1 → ZMod 2) × (Fin 2 → ZMod 2),
      b01 (b00 v.1 w.1 + b11 v.2 w.2) u.2 = 0 := fun _ _ _ ↦ rfl
  let ℒ := prodGrading (ZMod 2) (Fin 1 → ZMod 2) (Fin 2 → ZMod 2)
  let inst := twoStepLieSuperalgebra b00 b01 b11 skew00 symm11 h00z h11z h01z h10z
  let _ := inst
  have hnil := isNilpotent_twoStepLieSuperalgebra b00 b01 b11 skew00 symm11 h00z h11z h01z h10z
  have hbr (a b : (Fin 1 → ZMod 2) × (Fin 2 → ZMod 2)) :
      bracket ℒ a b = (b11 a.2 b.2, 0) := by
    change twoStepBracket b00 b01 b11 a b = _; simp [b00, b01]
  have hD := (superdim_and_quotSuperdim_of_coord_span (![0] : Fin 1 → Fin 1) (by decide)
    Fin.elim0 (fun a ↦ Fin.elim0 a) (derivedSubmodule ℒ) (fun u ↦ by
      refine ⟨fun hu ↦ ⟨fun k hk ↦ ?_, fun k _ ↦ ?_⟩, fun ⟨_, h2⟩ ↦ ?_⟩
      · fin_cases k; exact False.elim (hk 0 rfl)
      · exact derivedSubmodule_snd_eq_zero_of_br inst k (fun a b ↦ by rw [hbr]; rfl) u hu
      · exact @mem_derivedSubmodule_of_add_br (ZMod 2) _ _ _ _ ℒ _ inst u
          (0, Pi.single 0 1) (0, Pi.single 1 (u.1 0)) (0, 0) (0, 0) (by
            rw [hbr, hbr]
            ext i <;> fin_cases i <;> simp [b11, mkSimpleBilin,
              h2 0 (fun j ↦ Fin.elim0 j), h2 1 (fun j ↦ Fin.elim0 j)]))).1
  have hsb : HasSuperbreadth ℒ 1 0 := (hasSuperbreadth_one_zero_iff ℒ).mpr hD
  refine ⟨(Fin 1 → ZMod 2) × (Fin 2 → ZMod 2), inferInstance, inferInstance, inferInstance,
    ℒ, inferInstance, inst, hnil, hsb, ?_⟩
  rintro (⟨m, n, k₀, k₁, hmn, ⟨e⟩⟩ | ⟨m, k₀, k₁, hm, ⟨e⟩⟩)
  · have hdim0 : Module.finrank (ZMod 2) ↥(ℒ 0) =
        Module.finrank (ZMod 2) ↥(heisenbergEvenGrading (ZMod 2) m n k₀ k₁ 0) := by
      have hmap := (e.toLinearEquiv.submoduleMap (ℒ 0)).finrank_eq
      rwa [equiv_map_grading e 0] at hmap
    have hlhs0 : Module.finrank (ZMod 2) ↥(ℒ 0) = 1 := by
      rw [show ℒ 0 = prodGrading (ZMod 2) (Fin 1 → ZMod 2) (Fin 2 → ZMod 2) 0 from rfl,
        prodGrading_zero, (LinearEquiv.ofInjective _ LinearMap.inl_injective).finrank_eq.symm,
        Module.finrank_pi, Fintype.card_fin]
    have hrhs0 : Module.finrank (ZMod 2) ↥(heisenbergEvenGrading (ZMod 2) m n k₀ k₁ 0) =
        2 * m + 1 + k₀ := by
      rw [heisenbergEvenGrading_zero, prodGrading_zero,
        (LinearEquiv.ofInjective _ LinearMap.inl_injective).finrank_eq.symm,
        Module.finrank_pi, Fintype.card_fin]
    have hm0 : m = 0 := by omega
    have hk₀0 : k₀ = 0 := by omega
    subst hm0 hk₀0
    have hn : 1 ≤ n := by omega
    let w : HeisenbergEvenCarrier (ZMod 2) 0 n 0 k₁ := (0, Pi.single ⟨0, by omega⟩ 1)
    have hw1 : w ∈ heisenbergEvenGrading (ZMod 2) 0 n 0 k₁ 1 := by
      rw [heisenbergEvenGrading_def, mem_prodGrading_one_iff]
    let u := e.symm w
    have hu1 : u ∈ ℒ 1 := e.symm.map_mem hw1
    have hbr_u : bracket ℒ u u = 0 := by
      rw [hbr]
      ext i
      · fin_cases i
        have hz : ∀ a : ZMod 2, a + a = 0 := fun a ↦ by fin_cases a <;> rfl
        have hsum : u.2 0 * u.2 1 + u.2 1 * u.2 0 = 0 := by
          rw [mul_comm (u.2 0) (u.2 1)]
          exact hz _
        simpa [b11, mkSimpleBilin] using hsum
      · fin_cases i <;> rfl
    have hbr_w : bracket (heisenbergEvenGrading (ZMod 2) 0 n 0 k₁) w w ≠ 0 := by
      intro h0
      have hfst := congrFun (congrArg Prod.fst h0) ⟨0, by omega⟩
      simp only [heisenbergEvenLieSuperalgebra_bracket_apply, heisenbergEvenPairing_def,
        Finset.univ_eq_empty, Finset.sum_empty, zero_add, w, Pi.smul_apply, Pi.single_apply,
        smul_eq_mul, Pi.zero_apply] at hfst
      rw [Finset.sum_eq_single ⟨0, by omega⟩] at hfst
      · simp at hfst
      · intro j _ hj
        have hj0 : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h)
        simp [hj0]
      · intro h; exact absurd (Finset.mem_univ _) h
    apply hbr_w
    have heu : e u = w := e.apply_symm_apply w
    rw [← heu, ← e.map_bracket u u, hbr_u, map_zero]
  · have hsb_odd : HasSuperbreadth ℒ 0 1 :=
      (equiv_hasSuperbreadth_iff e 0 1).mpr (hasSuperbreadth_heisenbergOdd (ZMod 2) m k₀ k₁ hm)
    have h1 := (hasSuperbreadth_one_zero_iff ℒ).mp hsb
    have h2 := (hasSuperbreadth_zero_one_iff ℒ).mp hsb_odd
    rw [h1] at h2; exact absurd (congr_arg Prod.fst h2) one_ne_zero

end NonVacuity

end Papers.arxiv_2209_02507
