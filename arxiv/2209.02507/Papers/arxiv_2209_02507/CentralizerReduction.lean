module

public import Papers.arxiv_2209_02507.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.LinearCombination

/-!
# Centralizer Reduction and Small-Superbreadth Bounds for Nilpotent Lie Superalgebras

Formalization of Section 3 of Shamsaki, Niroomand, and Ladra (`arXiv:2209.02507`), proved under
standard Lean axioms.

## Main declarations

- `centralizerSubmodule_eq_of_hasSuperbreadth_zero_left` (Lemma 3.1)
- `bracket_self_ne_zero_of_mem_odd_sdiff_of_mem_centralizer`, `not_lem3_2_unrestricted` (Lemma 3.2)
- `even_eq_center_and_bracket_even_even_eq_zero` (Lemma 3.3)
- `pr3_4` (Proposition 3.4),
  `not_hasSuperbreadth_zero_two_of_subSuperbreadth_zero` (Proposition 3.5)
- `exists_hasElemSuperbreadth_one_one` (Lemma 3.6)
- `not_hasSuperbreadth_one_one_of_subSuperbreadth_zero`, `pr3_6` (Proposition 3.7)
- `pro3_8_i`, `pro3_8_ii`, `pro3_8_iii` (Proposition 3.8)

## Source correspondence & formalization notes

- `main.tex` (`arXiv:2209.02507`), Section 3 (`\label{lem3.1}`,
  `\label{lem3.2}`, `\label{lem3.3}`, `\label{Pr3.4}`, `\label{pr3.3}`, `\label{ll}`,
  `\label{pr3.6}`, `\label{pro3.8}`).
- Lemma 3.2 omits `x ∈ C_L(A)` (`not_lem3_2_unrestricted` gives a 6-dimensional counterexample over
  every field `K`; `bracket_self_ne_zero_of_mem_odd_sdiff_of_mem_centralizer` proves the sharp
  bound). Proposition 3.7's hypotheses `b(L) = (1, 1)` and `b_A(L) = (0, 0)` are inconsistent over
  fields of characteristic `≠ 2` by Lemma 3.3, so `pr3_6` holds vacuously.
-/

public section

namespace Papers.arxiv_2209_02507

open LieSuperalgebra hiding Module Subalgebra
open Superalgebra
open scoped LieSuperalgebra

/-! ### Private structural helpers -/

private lemma bracket_self_eq_zero_of_mem_zero' {K L : Type*} [Field K] [NeZero (2 : K)]
    [AddCommGroup L] [Module K L] (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ]
    [LieSuperalgebra K ℒ] {x : L} (hx : x ∈ ℒ 0) : bracket ℒ x x = 0 :=
  have : Invertible (2 : K) := invertibleOfNonzero (NeZero.ne 2)
  bracket_self_eq_zero_of_mem_zero ℒ hx

private lemma bracket_odd_comm {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
    (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]
    {x y : L} (hx : x ∈ ℒ 1) (hy : y ∈ ℒ 1) : bracket ℒ y x = bracket ℒ x y := by
  rw [bracket_skew hy hx, koszulSign_one_one]; simp

private lemma isGradedSubmodule_single {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
    (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] {i : ZMod 2} {x : L} (hx : x ∈ ℒ i) :
    IsGradedSubmodule ℒ (K ∙ x) := fun j y hy ↦ by
  rcases Submodule.mem_span_singleton.mp hy with ⟨c, rfl⟩; rw [map_smul]
  by_cases hji : j = i
  · subst hji; rw [proj_of_mem_same ℒ hx]
    exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self x)
  · rw [proj_of_mem_ne ℒ hx (Ne.symm hji), smul_zero]; exact zero_mem _

private lemma isGradedSubmodule_component {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
    (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] (i : ZMod 2) :
    IsGradedSubmodule ℒ (ℒ i) := fun j y hy ↦ by
  by_cases hji : j = i
  · subst hji; rwa [proj_of_mem_same ℒ hy]
  · rw [proj_of_mem_ne ℒ hy (Ne.symm hji)]; exact zero_mem _

private lemma isGradedSubmodule_sup {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
    (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] {I J : Submodule K L}
    (hI : IsGradedSubmodule ℒ I) (hJ : IsGradedSubmodule ℒ J) : IsGradedSubmodule ℒ (I ⊔ J) :=
  fun i _ hx ↦ by
    rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
    rw [map_add]; exact Submodule.add_mem_sup (hI i a ha) (hJ i b hb)

private lemma mem_of_isMaximalAbelianIdeal_adjoin {K L : Type*} [Field K] [AddCommGroup L]
    [Module K L] (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]
    {A : Submodule K L} (hA : IsMaximalAbelianIdeal ℒ A) {i : ZMod 2} {x : L} (hxi : x ∈ ℒ i)
    (hxC : x ∈ centralizerSubmodule ℒ (A : Set L)) (hbrA : ∀ y : L, bracket ℒ y x ∈ A)
    (hxx : bracket ℒ x x = 0) : x ∈ A := by
  let A' : Submodule K L := A ⊔ (K ∙ x)
  have hA'_ideal : IsGradedIdeal ℒ A' := (isGradedIdeal_iff ℒ).mpr
    ⟨isGradedSubmodule_sup ℒ hA.1.isGradedSubmodule (isGradedSubmodule_single ℒ hxi),
      fun z hz y ↦ by
      rcases Submodule.mem_sup.mp hz with ⟨a, ha, u, hu, rfl⟩
      rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
      rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply]
      refine Submodule.mem_sup_left (A.add_mem (hA.1.bracket_mem_left ha y) (A.smul_mem c ?_))
      rw [← proj_zero_add_proj_one ℒ y, map_add]; refine A.add_mem ?_ ?_
      · rw [bracket_skew hxi (proj_mem ℒ 0 y), koszulSign_zero_right, one_smul]
        exact A.neg_mem (hbrA _)
      · rw [bracket_skew hxi (proj_mem ℒ 1 y), Units.smul_def]
        exact A.neg_mem (zsmul_mem (hbrA _) _)⟩
  have hA'_ab : IsAbelianSubalgebra ℒ A' := fun u hu v hv ↦ by
    rcases Submodule.mem_sup.mp hu with ⟨a₁, ha₁, w₁, hw₁, rfl⟩
    rcases Submodule.mem_sup.mp hv with ⟨a₂, ha₂, w₂, hw₂, rfl⟩
    rcases Submodule.mem_span_singleton.mp hw₁ with ⟨c₁, rfl⟩
    rcases Submodule.mem_span_singleton.mp hw₂ with ⟨c₂, rfl⟩
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
    rw [hA.2.1 a₁ ha₁ a₂ ha₂,
      bracket_eq_zero_right_of_mem_centralizer ℒ hA.1.isGradedSubmodule hxC ha₁,
      (mem_centralizerSubmodule_iff ℒ).mp hxC a₂ ha₂, hxx]; simp only [smul_zero, add_zero]
  rw [← hA.2.2 A' hA'_ideal hA'_ab le_sup_left]
  exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)

private lemma centralizer_eq_top_of_hasSubSuperbreadth_zero {K L : Type*} [Field K] [AddCommGroup L]
    [Module K L] [Module.Finite K L] (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ]
    [LieSuperalgebra K ℒ] {A : Submodule K L} (hsub : HasSubSuperbreadth ℒ A 0 0) :
    centralizerSubmodule ℒ (A : Set L) = ⊤ := by
  have htot : subTotalBreadth ℒ A = 0 := by simpa using hsub.1
  rw [eq_top_iff]; intro x _; rw [← subBreadthElem_eq_zero_iff_mem_centralizer]
  have hle := subBreadthElem_le_subTotalBreadth ℒ A x; omega

private lemma th2_6 {K L : Type*} [Field K] [AddCommGroup L] [Module K L] [Module.Finite K L]
    (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]
    (_htot : 0 < totalBreadth ℒ) :
    totalBreadth ℒ ≤ Module.finrank K (L ⧸ centerSubmodule ℒ) := by
  rcases exists_elemBreadth_eq_totalBreadth ℒ with ⟨x, hx⟩
  let Z := centerSubmodule ℒ
  let f : (L ⧸ Z) →ₗ[K] L := Z.liftQ (ad ℒ x) fun z hz ↦ bracket_eq_zero_of_mem_center_right ℒ x hz
  have hrange : LinearMap.range f = LinearMap.range (ad ℒ x) := by
    ext y; simp only [LinearMap.mem_range, f]
    exact ⟨fun ⟨q, hq⟩ ↦ Submodule.Quotient.induction_on Z q (fun u hu ↦ ⟨u, hu⟩) hq,
      fun ⟨u, hu⟩ ↦ ⟨Z.mkQ u, hu⟩⟩
  have hdim := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, ← elemBreadth_def, hx] at hdim; dsimp only [Z] at hdim; omega

private def InUpperCentral {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ] [LieSuperalgebra R ℳ] :
    ℕ → M → Prop
  | 0, q => q = 0
  | n + 1, q => ∀ y : M, InUpperCentral ℳ n (bracket ℳ y q)

private lemma inUpperCentral_of_mem_lowerCentralSeries {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ] [LieSuperalgebra R ℳ]
    {N : ℕ} (hN : lowerCentralSeries ℳ N = ⊥) :
    ∀ (n m : ℕ) {q : M}, q ∈ lowerCentralSeries ℳ m → N ≤ m + n → InUpperCentral ℳ n q
  | 0, m, q, hq, _ =>
    (Submodule.mem_bot R).mp ((hN ▸ lowerCentralSeries_antitone ℳ (by omega) :
      lowerCentralSeries ℳ m ≤ ⊥) hq)
  | n + 1, m, q, hq, _ => fun y ↦
    inUpperCentral_of_mem_lowerCentralSeries ℳ hN n (m + 1)
      (lowerCentralSeries_succ ℳ m ▸ bracket_mem_bracketSubmodule ℳ trivial hq) (by omega)

private lemma elemBreadth_eq_sum_proj_of_mem_grading {K L : Type*} [Field K] [AddCommGroup L]
    [Module K L] [Module.Finite K L] (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ]
    [LieSuperalgebra K ℒ] {i : ZMod 2} {x : L} (hx : x ∈ ℒ i) :
    elemBreadth ℒ x =
      Module.finrank K ↥((LinearMap.range (ad ℒ x)).map (proj ℒ 0)) +
        Module.finrank K ↥((LinearMap.range (ad ℒ x)).map (proj ℒ 1)) := by
  let R := LinearMap.range (ad ℒ x)
  have hR_graded : IsGradedSubmodule ℒ R := by
    rintro j _ ⟨y, rfl⟩
    rw [ad_apply, ← proj_zero_add_proj_one ℒ y, map_add, map_add]
    have hcell (k : ZMod 2) : proj ℒ j (bracket ℒ x (proj ℒ k y)) ∈ R := by
      by_cases hjk : i + k = j
      · rw [proj_of_mem_same ℒ (hjk ▸ bracket_mem_grading hx (proj_mem ℒ k y))]
        exact ⟨proj ℒ k y, rfl⟩
      · rw [proj_of_mem_ne ℒ (bracket_mem_grading hx (proj_mem ℒ k y)) hjk]
        exact zero_mem _
    exact R.add_mem (hcell 0) (hcell 1)
  have hmap (j : ZMod 2) : R.map (proj ℒ j) = R ⊓ ℒ j := by
    refine le_antisymm ?_ fun y ⟨hyR, hyj⟩ ↦ ⟨y, hyR, proj_of_mem_same ℒ hyj⟩
    rintro _ ⟨y, hyR, rfl⟩
    exact ⟨hR_graded j y hyR, proj_mem ℒ j y⟩
  rw [elemBreadth_def, ← superdim_add_eq_finrank ℒ hR_graded, superdim_fst, superdim_snd,
    hmap 0, hmap 1]

private def LinIndep2 {K L : Type*} [Field K] [AddCommGroup L] [Module K L] (z₁ z₂ : L) : Prop :=
  ∀ a b : K, a • z₁ + b • z₂ = 0 → a = 0 ∧ b = 0

private def LinIndep3 {K L : Type*} [Field K] [AddCommGroup L] [Module K L] (z₁ z₂ z₃ : L) : Prop :=
  ∀ a b c : K, a • z₁ + b • z₂ + c • z₃ = 0 → a = 0 ∧ b = 0 ∧ c = 0

private lemma finrank_span_pair_eq_two {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
    {z₁ z₂ : L} (hli : LinIndep2 (K := K) z₁ z₂) :
    Module.finrank K ↥(Submodule.span K ({z₁, z₂} : Set L)) = 2 := by
  have hli' : LinearIndependent K (fun i : Fin 2 ↦ if i = 0 then z₁ else z₂) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_two, ↓reduceIte, one_ne_zero] at hg
    rcases hli (g 0) (g 1) hg with ⟨h0, h1⟩
    intro i; fin_cases i <;> assumption
  have hcard := finrank_span_eq_card hli'
  have hrange : Set.range (fun i : Fin 2 ↦ if i = 0 then z₁ else z₂) = ({z₁, z₂} : Set L) := by
    ext x; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp_all,
      fun h ↦ h.elim (fun h1 ↦ ⟨0, by simp [h1]⟩) (fun h2 ↦ ⟨1, by simp [h2]⟩)⟩
  rw [hrange] at hcard
  simpa using hcard

private lemma det_eq_zero_of_finrank_le_two {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
    [Module.Finite K L] {z₁ z₂ z₃ : L} (hli : LinIndep3 (K := K) z₁ z₂ z₃) {R : Submodule K L}
    (hR : Module.finrank K R ≤ 2) {a₁ b₁ c₁ p₂ q₂ p₃ q₃ : K} (ha₁ : a₁ ≠ 0)
    (hu₁ : a₁ • z₁ + b₁ • z₂ + c₁ • z₃ ∈ R) (hu₂ : p₂ • z₂ + q₂ • z₃ ∈ R)
    (hu₃ : p₃ • z₂ + q₃ • z₃ ∈ R) : p₂ * q₃ - p₃ * q₂ = 0 := by
  by_contra hdet
  let u : Fin 3 → R := fun i ↦ match i with
    | 0 => ⟨a₁ • z₁ + b₁ • z₂ + c₁ • z₃, hu₁⟩
    | 1 => ⟨p₂ • z₂ + q₂ • z₃, hu₂⟩
    | 2 => ⟨p₃ • z₂ + q₃ • z₃, hu₃⟩
  have hli_u : LinearIndependent K u := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg0 : g 0 • (a₁ • z₁ + b₁ • z₂ + c₁ • z₃) + g 1 • (p₂ • z₂ + q₂ • z₃) +
        g 2 • (p₃ • z₂ + q₃ • z₃) = 0 := by
      simpa [Fin.sum_univ_three, u, add_assoc] using congrArg Subtype.val hg
    have hcomb : (g 0 * a₁) • z₁ + (g 0 * b₁ + g 1 * p₂ + g 2 * p₃) • z₂ +
        (g 0 * c₁ + g 1 * q₂ + g 2 * q₃) • z₃ = 0 := by
      rw [← hg0]; module
    rcases hli _ _ _ hcomb with ⟨hc0, hc1, hc2⟩
    have hg_zero : g 0 = 0 := (mul_eq_zero.mp hc0).resolve_right ha₁
    rw [hg_zero, zero_mul, zero_add] at hc1 hc2
    have hg1 : g 1 = 0 := by
      have h1 : g 1 * (p₂ * q₃ - p₃ * q₂) = 0 := by
        calc g 1 * (p₂ * q₃ - p₃ * q₂) =
              (g 1 * p₂ + g 2 * p₃) * q₃ - (g 1 * q₂ + g 2 * q₃) * p₃ := by ring
          _ = 0 := by rw [hc1, hc2]; ring
      exact (mul_eq_zero.mp h1).resolve_right hdet
    have hg2 : g 2 = 0 := by
      have h2 : g 2 * (p₂ * q₃ - p₃ * q₂) = 0 := by
        calc g 2 * (p₂ * q₃ - p₃ * q₂) =
              (g 1 * q₂ + g 2 * q₃) * p₂ - (g 1 * p₂ + g 2 * p₃) * q₂ := by ring
          _ = 0 := by rw [hc1, hc2]; ring
      exact (mul_eq_zero.mp h2).resolve_right hdet
    intro i; fin_cases i <;> assumption
  have hcard := hli_u.fintype_card_le_finrank
  simp only [Fintype.card_fin] at hcard
  omega

private lemma finrank_span_range_le {K L : Type*} [Field K] [AddCommGroup L] [Module K L] {n : ℕ}
    (v : Fin n → L) : Module.finrank K ↥(Submodule.span K (Set.range v)) ≤ n := by
  classical
  refine (finrank_span_le_card (Set.range v)).trans ?_
  rw [Set.toFinset_range]
  exact Finset.card_image_le.trans (by simp)

private lemma odd_bracket_square_unique_of_totalBreadth_two {K L : Type*} [Field K] [NeZero (2 : K)]
    [AddCommGroup L] [Module K L] [Module.Finite K L] (ℒ : ZMod 2 → Submodule K L)
    [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ] (htot : totalBreadth ℒ = 2)
    (hodd_sq : ∀ v ∈ ℒ 1, v ∉ centerSubmodule ℒ → bracket ℒ v v ≠ 0)
    {a x w : L} (ha1 : a ∈ ℒ 1) (hx1 : x ∈ ℒ 1) (hw1 : w ∈ ℒ 1)
    (hli12 : LinIndep2 (K := K) (bracket ℒ a a) (bracket ℒ a x))
    (hw_not : bracket ℒ w w ∉ Submodule.span K ({bracket ℒ a a, bracket ℒ a x} : Set L)) :
    w ∈ Submodule.span K ({a, x} : Set L) ⊔ centerSubmodule ℒ ∧
      bracket ℒ x x ∉ Submodule.span K ({bracket ℒ a a, bracket ℒ a x} : Set L) := by
  set z₁ := bracket ℒ a a
  set z₂ := bracket ℒ a x
  have hmem_ad {v u y : L} (h : bracket ℒ v u = y) : y ∈ LinearMap.range (ad ℒ v) := ⟨u, h⟩
  have hle_ad (v : L) : Module.finrank K (LinearMap.range (ad ℒ v)) ≤ 2 :=
    htot ▸ elemBreadth_le_totalBreadth ℒ v
  have hspan_eq_ad {v p q : L} (hli : LinIndep2 (K := K) p q)
      (hp : p ∈ LinearMap.range (ad ℒ v)) (hq : q ∈ LinearMap.range (ad ℒ v)) :
      Submodule.span K ({p, q} : Set L) = LinearMap.range (ad ℒ v) := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [Submodule.span_le]; rintro _ (rfl | rfl) <;> assumption
    · have h2 := finrank_span_pair_eq_two hli
      have hge : 2 ≤ Module.finrank K (LinearMap.range (ad ℒ v)) :=
        h2 ▸ Submodule.finrank_mono (Submodule.span_le.mpr (by rintro _ (rfl | rfl) <;> assumption))
      have hle := hle_ad v
      omega
  have had_a_eq : Submodule.span K ({z₁, z₂} : Set L) = LinearMap.range (ad ℒ a) :=
    hspan_eq_ad hli12 (hmem_ad rfl) (hmem_ad rfl)
  have haw_span : bracket ℒ a w ∈ Submodule.span K ({z₁, z₂} : Set L) := had_a_eq ▸ ⟨w, rfl⟩
  rw [Submodule.mem_span_pair] at haw_span
  rcases haw_span with ⟨α, β, haw_eq⟩
  let w' : L := w - α • a
  have hw'1 : w' ∈ ℒ 1 := (ℒ 1).sub_mem hw1 ((ℒ 1).smul_mem α ha1)
  have haw' : bracket ℒ a w' = β • z₂ := by
    simp only [w', map_sub, map_smul, ← haw_eq, z₁]; abel
  set z₃ := bracket ℒ w' w'
  have hz₃_not : z₃ ∉ Submodule.span K ({z₁, z₂} : Set L) := by
    have heq_w : bracket ℒ w w = z₃ + (2 * α * α - α * α) • z₁ + (2 * α * β) • z₂ := by
      conv_lhs => rw [show w = w' + α • a by simp [w']]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        bracket_odd_comm ℒ ha1 hw'1, haw', z₁, z₃]; module
    intro hmem; apply hw_not; rw [heq_w]
    exact Submodule.add_mem _ (Submodule.add_mem _ hmem
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have hli123 : LinIndep3 (K := K) z₁ z₂ z₃ := by
    intro c₁ c₂ c₃ hcomb
    have hc3 : c₃ = 0 := by
      by_contra hc3; apply hz₃_not
      have hz3_eq : z₃ = (-(c₃⁻¹ * c₁)) • z₁ + (-(c₃⁻¹ * c₂)) • z₂ := by
        have h1 := congrArg (fun v ↦ c₃⁻¹ • v) hcomb
        simp only [smul_add, smul_smul, inv_mul_cancel₀ hc3, one_smul, smul_zero] at h1
        rw [eq_neg_of_add_eq_zero_right h1, neg_add, ← neg_smul, ← neg_smul]
      rw [hz3_eq]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    rw [hc3, zero_smul, add_zero] at hcomb
    rcases hli12 c₁ c₂ hcomb with ⟨hc1, hc2⟩
    exact ⟨hc1, hc2, hc3⟩
  have hspan_aw'_eq : Submodule.span K ({z₁ + β • z₂, β • z₂ + z₃} : Set L) =
      LinearMap.range (ad ℒ (a + w')) :=
    hspan_eq_ad (fun p q hpq ↦ by
        have hcomb : p • z₁ + (p * β + q * β) • z₂ + q • z₃ = 0 := by rw [← hpq]; module
        rcases hli123 p (p * β + q * β) q hcomb with ⟨hp, _, hq⟩; exact ⟨hp, hq⟩)
      (hmem_ad (u := a) (by
        rw [map_add, LinearMap.add_apply, bracket_odd_comm ℒ ha1 hw'1, haw']))
      (hmem_ad (u := w') (by rw [map_add, LinearMap.add_apply, haw']))
  have hwx_pair : z₂ + bracket ℒ w' x ∈ Submodule.span K ({z₁ + β • z₂, β • z₂ + z₃} : Set L) :=
    hspan_aw'_eq ▸ hmem_ad (u := x) (by simp only [map_add, LinearMap.add_apply, z₂])
  rw [Submodule.mem_span_pair] at hwx_pair
  rcases hwx_pair with ⟨s, r, hwx_eq⟩
  have hwx_val : bracket ℒ w' x = s • z₁ + (s * β + r * β - 1) • z₂ + r • z₃ := by
    have h1 : bracket ℒ w' x = s • (z₁ + β • z₂) + r • (β • z₂ + z₃) - z₂ :=
      eq_sub_of_add_eq' hwx_eq.symm
    rw [h1]; module
  have hs0 : s = 0 := by
    by_contra hs_ne
    have hw'_1 : s • z₁ + (s * β + r * β - 1) • z₂ + r • z₃ ∈ LinearMap.range (ad ℒ w') :=
      hwx_val ▸ ⟨x, rfl⟩
    have hw'_3 : (0 : K) • z₂ + (1 : K) • z₃ ∈ LinearMap.range (ad ℒ w') :=
      hmem_ad (u := w') (by simp [z₃])
    have hdet := det_eq_zero_of_finrank_le_two hli123 (hle_ad w') hs_ne hw'_1
      (p₂ := β) (q₂ := 0)
      (hmem_ad (u := a) (by rw [← bracket_odd_comm ℒ hw'1 ha1, haw', zero_smul, add_zero]))
      hw'_3
    simp only [mul_one, zero_mul, sub_zero] at hdet; subst hdet
    have h2ne : (2 : K) ≠ 0 := NeZero.ne 2
    have ha_2 : (2 : K) • z₁ + (0 : K) • z₂ + (0 : K) • z₃ ∈
        LinearMap.range (ad ℒ ((2 : K) • a + w')) :=
      hmem_ad (u := a) (by
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
          bracket_odd_comm ℒ ha1 hw'1, haw', z₁]; module)
    have hw_2 : (0 : K) • z₂ + (1 : K) • z₃ ∈ LinearMap.range (ad ℒ ((2 : K) • a + w')) :=
      hmem_ad (u := w') (by
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
          haw', z₃]; module)
    have hx_2 : s • z₁ + (1 : K) • z₂ + r • z₃ ∈ LinearMap.range (ad ℒ ((2 : K) • a + w')) :=
      hmem_ad (u := x) (by
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
          z₂, hwx_val]; module)
    have hx_2_red : (1 : K) • z₂ + r • z₃ ∈ LinearMap.range (ad ℒ ((2 : K) • a + w')) := by
      have h2s : (2 : K)⁻¹ * s * 2 = s := by
        rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ h2ne, one_mul]
      have heq : (s • z₁ + (1 : K) • z₂ + r • z₃) -
          ((2 : K)⁻¹ * s) • ((2 : K) • z₁ + (0 : K) • z₂ + (0 : K) • z₃) =
          (1 : K) • z₂ + r • z₃ := by
        calc s • z₁ + (1 : K) • z₂ + r • z₃ -
              ((2 : K)⁻¹ * s) • ((2 : K) • z₁ + (0 : K) • z₂ + (0 : K) • z₃)
            = (s - ((2 : K)⁻¹ * s * 2)) • z₁ + (1 : K) • z₂ + r • z₃ := by module
          _ = (1 : K) • z₂ + r • z₃ := by rw [h2s, sub_self, zero_smul, zero_add]
      exact heq ▸ (LinearMap.range (ad ℒ ((2 : K) • a + w'))).sub_mem hx_2
        ((LinearMap.range (ad ℒ ((2 : K) • a + w'))).smul_mem ((2 : K)⁻¹ * s) ha_2)
    have hdet2 := det_eq_zero_of_finrank_le_two hli123 (hle_ad ((2 : K) • a + w')) h2ne ha_2
      (p₂ := 0) (q₂ := 1) hw_2 (p₃ := 1) (q₃ := r) hx_2_red
    simp only [mul_one, zero_mul, zero_sub, neg_eq_zero, one_ne_zero] at hdet2
  rw [hs0, zero_smul, zero_mul, zero_add, zero_add] at hwx_val
  have hcore (x₀ y : L) (hx₀1 : x₀ ∈ ℒ 1) (hy1 : y ∈ ℒ 1) (β₀ r₀ : K)
      (hax₀ : bracket ℒ a x₀ = z₂) (hay : bracket ℒ a y = β₀ • z₂) (hyy : bracket ℒ y y = z₃)
      (hyx₀ : bracket ℒ y x₀ = (r₀ * β₀ - 1) • z₂ + r₀ • z₃) (hr₀ : r₀ ≠ 0) :
      β₀ ≠ 0 ∧ r₀ = β₀⁻¹ ∧ bracket ℒ x₀ x₀ = (β₀ ^ 2)⁻¹ • z₃ := by
    have hx_span : Submodule.span K ({z₂, (r₀ * β₀ - 1) • z₂ + r₀ • z₃} : Set L) =
        LinearMap.range (ad ℒ x₀) :=
      hspan_eq_ad (fun p q hpq ↦ by
          rcases hli123 0 (p + q * (r₀ * β₀ - 1)) (q * r₀) (by rw [← hpq]; module) with
            ⟨_, h1, h2⟩
          have hq := (mul_eq_zero.mp h2).resolve_right hr₀
          rw [hq, zero_mul, add_zero] at h1; exact ⟨h1, hq⟩)
        (hmem_ad (u := a) (by rw [bracket_odd_comm ℒ ha1 hx₀1, hax₀]))
        (hmem_ad (u := y) (by rw [bracket_odd_comm ℒ hy1 hx₀1, hyx₀]))
    have hxx_mem :
        bracket ℒ x₀ x₀ ∈ Submodule.span K ({z₂, (r₀ * β₀ - 1) • z₂ + r₀ • z₃} : Set L) := by
      rw [hx_span]; exact ⟨x₀, rfl⟩
    rw [Submodule.mem_span_pair] at hxx_mem
    rcases hxx_mem with ⟨m₁, m₂, hm⟩
    set u₂ := m₁ + m₂ * (r₀ * β₀ - 1)
    set u₃ := m₂ * r₀
    have hxx_val : bracket ℒ x₀ x₀ = u₂ • z₂ + u₃ • z₃ := by rw [← hm]; simp only [u₂, u₃]; module
    have hdet_c (c : K) (hc : c ≠ 0) : (c + u₂) * r₀ - (c * β₀ + r₀ * β₀ - 1) * u₃ = 0 :=
      det_eq_zero_of_finrank_le_two hli123 (hle_ad (c • a + x₀)) hc (b₁ := 1) (c₁ := 0)
        (hmem_ad (u := a) (by
          simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
            bracket_odd_comm ℒ ha1 hx₀1, hax₀]; module))
        (p₂ := c + u₂) (q₂ := u₃)
        (hmem_ad (u := x₀) (by
          simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
            hax₀, hxx_val]; module))
        (p₃ := c * β₀ + r₀ * β₀ - 1) (q₃ := r₀)
        (hmem_ad (u := y) (by
          simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
            bracket_odd_comm ℒ hy1 hx₀1, hay, hyx₀]; module))
    have h2ne : (2 : K) ≠ 0 := NeZero.ne 2
    have h1_eq := hdet_c 1 one_ne_zero
    have hm1_eq := hdet_c (-1) (neg_ne_zero.mpr one_ne_zero)
    have hr_rel : r₀ = u₃ * β₀ := sub_eq_zero.mp ((mul_eq_zero.mp (by
      linear_combination h1_eq - hm1_eq : (2 : K) * (r₀ - u₃ * β₀) = 0)).resolve_left h2ne)
    have hu₃_ne : u₃ ≠ 0 := fun h0 ↦ hr₀ (by rw [hr_rel, h0, zero_mul])
    have hu₂_rel : u₂ * β₀ = u₃ * β₀ ^ 2 - 1 := eq_of_sub_eq_zero (by
      linear_combination (mul_eq_zero.mp (by
        linear_combination h1_eq - (1 + u₂ - u₃ * β₀) * hr_rel :
          u₃ * (u₂ * β₀ - u₃ * β₀ ^ 2 + 1) = 0)).resolve_left hu₃_ne)
    have hdet_axy := det_eq_zero_of_finrank_le_two hli123 (hle_ad (a + x₀ + y))
      (a₁ := 1) one_ne_zero (b₁ := 1 + β₀) (c₁ := 0)
      (hmem_ad (u := a) (by
        simp only [map_add, LinearMap.add_apply, bracket_odd_comm ℒ ha1 hx₀1,
          bracket_odd_comm ℒ ha1 hy1, hax₀, hay]; module))
      (p₂ := u₂ + r₀ * β₀) (q₂ := u₃ + r₀)
      (hmem_ad (u := x₀) (by
        simp only [map_add, LinearMap.add_apply, hax₀, hxx_val, hyx₀]; module))
      (p₃ := β₀ + r₀ * β₀ - 1) (q₃ := r₀ + 1)
      (hmem_ad (u := y) (by
        simp only [map_add, LinearMap.add_apply, bracket_odd_comm ℒ hy1 hx₀1,
          hay, hyx₀, hyy]; module))
    have hu₂_0 : u₂ = 0 := eq_of_sub_eq_zero (by linear_combination hdet_axy - h1_eq)
    have hu₃_β : u₃ * β₀ ^ 2 = 1 := eq_of_sub_eq_zero (by
      linear_combination -hu₂_rel + β₀ * hu₂_0)
    have hβ₀_ne : β₀ ≠ 0 := fun h0 ↦ one_ne_zero (by rw [← hu₃_β, h0]; ring)
    have hu₃_eq : u₃ = (β₀ ^ 2)⁻¹ := eq_inv_of_mul_eq_one_left (by linear_combination hu₃_β)
    have hr₀_eq : r₀ = β₀⁻¹ := by
      rw [hr_rel, hu₃_eq, sq, mul_inv, mul_assoc, inv_mul_cancel₀ hβ₀_ne, mul_one]
    refine ⟨hβ₀_ne, hr₀_eq, ?_⟩
    rw [hxx_val, hu₂_0, zero_smul, zero_add, hu₃_eq]
  by_cases hr0 : r = 0
  · subst hr0
    rw [zero_mul, zero_sub, zero_smul, add_zero] at hwx_val
    by_cases hβ0 : β = 0
    · subst hβ0; rw [zero_smul] at haw'
      have hz12 : z₁ + z₂ ∈ LinearMap.range (ad ℒ (a + x)) :=
        hmem_ad (u := a) (by rw [map_add, LinearMap.add_apply, bracket_odd_comm ℒ ha1 hx1])
      have hnz2 : -z₂ ∈ LinearMap.range (ad ℒ (a + x)) :=
        hmem_ad (u := w') (by
          rw [map_add, LinearMap.add_apply, bracket_odd_comm ℒ hw'1 hx1, haw', hwx_val, zero_add]
          module)
      have hz2_r : z₂ ∈ LinearMap.range (ad ℒ (a + x)) := by
        simpa using (LinearMap.range (ad ℒ (a + x))).neg_mem hnz2
      have hz1_r : z₁ ∈ LinearMap.range (ad ℒ (a + x)) := by
        simpa using (LinearMap.range (ad ℒ (a + x))).add_mem hz12 hnz2
      have hspan_ax : Submodule.span K ({z₁, z₂} : Set L) = LinearMap.range (ad ℒ (a + x)) :=
        hspan_eq_ad hli12 hz1_r hz2_r
      have hxx_mem : bracket ℒ x x ∈ Submodule.span K ({z₁, z₂} : Set L) := by
        rw [hspan_ax]
        have hsub : z₂ + bracket ℒ x x - z₂ ∈ LinearMap.range (ad ℒ (a + x)) :=
          (LinearMap.range (ad ℒ (a + x))).sub_mem
            (hmem_ad (u := x) (by simp only [map_add, LinearMap.add_apply]; rfl)) hz2_r
        simpa only [add_sub_cancel_left] using hsub
      rw [Submodule.mem_span_pair] at hxx_mem
      rcases hxx_mem with ⟨d₁, d₂, hd⟩
      have ha_p :
          (1 : K) • z₁ + (1 : K) • z₂ + (0 : K) • z₃ ∈ LinearMap.range (ad ℒ (a + x + w')) :=
        hmem_ad (u := a) (by
          simp only [map_add, LinearMap.add_apply, bracket_odd_comm ℒ ha1 hx1,
            bracket_odd_comm ℒ ha1 hw'1, haw']; module)
      have hx_p : d₁ • z₁ + d₂ • z₂ + (0 : K) • z₃ ∈ LinearMap.range (ad ℒ (a + x + w')) :=
        hmem_ad (u := x) (by simp only [map_add, LinearMap.add_apply, hwx_val, ← hd]; module)
      have hw_p : (-1 : K) • z₂ + (1 : K) • z₃ ∈ LinearMap.range (ad ℒ (a + x + w')) :=
        hmem_ad (u := w') (by
          simp only [map_add, LinearMap.add_apply, bracket_odd_comm ℒ hw'1 hx1,
            haw', hwx_val, z₃]; module)
      have hxp_red : (d₂ - d₁) • z₂ + (0 : K) • z₃ ∈ LinearMap.range (ad ℒ (a + x + w')) := by
        convert (LinearMap.range (ad ℒ (a + x + w'))).sub_mem hx_p
          ((LinearMap.range (ad ℒ (a + x + w'))).smul_mem d₁ ha_p) using 1
        module
      have hdet1' := det_eq_zero_of_finrank_le_two hli123 (hle_ad (a + x + w'))
        (a₁ := 1) one_ne_zero (b₁ := 1) (c₁ := 0) ha_p
        (p₂ := d₂ - d₁) (q₂ := 0) hxp_red (p₃ := -1) (q₃ := 1) hw_p
      have ha_m :
          (1 : K) • z₁ + (-1 : K) • z₂ + (0 : K) • z₃ ∈ LinearMap.range (ad ℒ (a - x + w')) :=
        hmem_ad (u := a) (by
          simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
            bracket_odd_comm ℒ ha1 hx1, bracket_odd_comm ℒ ha1 hw'1, haw']; module)
      have hx_m : (-d₁) • z₁ + (-d₂) • z₂ + (0 : K) • z₃ ∈ LinearMap.range (ad ℒ (a - x + w')) :=
        hmem_ad (u := x) (by
          simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
            hwx_val, ← hd]; module)
      have hw_m : (1 : K) • z₂ + (1 : K) • z₃ ∈ LinearMap.range (ad ℒ (a - x + w')) :=
        hmem_ad (u := w') (by
          simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
            bracket_odd_comm ℒ hw'1 hx1, haw', hwx_val, z₃]; module)
      have hxm_red : (-(d₁ + d₂)) • z₂ + (0 : K) • z₃ ∈ LinearMap.range (ad ℒ (a - x + w')) := by
        convert (LinearMap.range (ad ℒ (a - x + w'))).add_mem hx_m
          ((LinearMap.range (ad ℒ (a - x + w'))).smul_mem d₁ ha_m) using 1
        module
      have hdet2' := det_eq_zero_of_finrank_le_two hli123 (hle_ad (a - x + w'))
        (a₁ := 1) one_ne_zero (b₁ := -1) (c₁ := 0) ha_m
        (p₂ := -(d₁ + d₂)) (q₂ := 0) hxm_red (p₃ := 1) (q₃ := 1) hw_m
      simp only [mul_one, mul_zero, sub_zero] at hdet1' hdet2'
      have hd1_0 : d₁ = 0 := (mul_eq_zero.mp (by
        linear_combination -hdet1' - hdet2' : (2 : K) * d₁ = 0)).resolve_left (NeZero.ne 2)
      have hd2_0 : d₂ = 0 := eq_of_sub_eq_zero (by linear_combination hdet1' + hd1_0)
      have hxx0 : bracket ℒ x x = 0 := by
        rw [← hd, hd1_0, hd2_0, zero_smul, zero_smul, add_zero]
      have hxZ : x ∈ centerSubmodule ℒ := by by_contra hxZ; exact hodd_sq x hx1 hxZ hxx0
      exact False.elim (one_ne_zero (hli12 0 1 (by
        simp [z₂, bracket_eq_zero_of_mem_center_right ℒ a hxZ])).2)
    · have h2ne : (2 : K) ≠ 0 := NeZero.ne 2
      let x' : L := (2 : K)⁻¹ • (x + β⁻¹ • w')
      have hx'1 : x' ∈ ℒ 1 := (ℒ 1).smul_mem _ ((ℒ 1).add_mem hx1 ((ℒ 1).smul_mem _ hw'1))
      have hax' : bracket ℒ a x' = z₂ := by
        simp only [x', map_smul, map_add, z₂, haw', smul_smul, inv_mul_cancel₀ hβ0, one_smul,
          ← two_smul K]
        rw [inv_mul_cancel₀ h2ne, one_smul]
      have hwx' : bracket ℒ w' x' = (((2 : K)⁻¹ * β⁻¹) * β - 1) • z₂ + ((2 : K)⁻¹ * β⁻¹) • z₃ := by
        have h1 : bracket ℒ w' x' = (2 : K)⁻¹ • ((-1 : K) • z₂ + β⁻¹ • z₃) := by
          simp only [x', map_smul, map_add, hwx_val]; rfl
        have h2 : ((2 : K)⁻¹ * β⁻¹) * β - 1 = (2 : K)⁻¹ * (-1 : K) := by
          rw [mul_assoc, inv_mul_cancel₀ hβ0, mul_one]
          have htwo : (2 : K) * ((2 : K)⁻¹ - 1) = -1 := by
            rw [mul_sub, mul_inv_cancel₀ h2ne, mul_one]; ring
          calc (2 : K)⁻¹ - 1 = (2 : K)⁻¹ * ((2 : K) * ((2 : K)⁻¹ - 1)) := by
                rw [← mul_assoc, inv_mul_cancel₀ h2ne, one_mul]
            _ = (2 : K)⁻¹ * (-1 : K) := by rw [htwo]
        rw [h1, h2, smul_add, smul_smul, smul_smul]
      rcases hcore x' w' hx'1 hw'1 β ((2 : K)⁻¹ * β⁻¹) hax' haw' rfl hwx'
        (mul_ne_zero (inv_ne_zero h2ne) (inv_ne_zero hβ0)) with ⟨_, hr1, _⟩
      have htwo1 : (2 : K) = 1 := by
        have h := congrArg (fun t : K ↦ ((2 : K) * β) * t) hr1
        have hl : ((2 : K) * β) * ((2 : K)⁻¹ * β⁻¹) = 1 := by
          calc ((2 : K) * β) * ((2 : K)⁻¹ * β⁻¹) = ((2 : K) * (2 : K)⁻¹) * (β * β⁻¹) := by ring
            _ = 1 := by rw [mul_inv_cancel₀ h2ne, mul_inv_cancel₀ hβ0, mul_one]
        have hr : ((2 : K) * β) * β⁻¹ = 2 := by rw [mul_assoc, mul_inv_cancel₀ hβ0, mul_one]
        rw [hl, hr] at h; exact h.symm
      exact False.elim ((one_ne_zero : (1 : K) ≠ 0) (by linear_combination htwo1))
  · rcases hcore x w' hx1 hw'1 β r rfl haw' rfl hwx_val hr0 with ⟨hβ_ne, hr_eq, hxx_eq⟩
    refine ⟨?_, ?_⟩
    · have hrβ : r * β = 1 := by rw [hr_eq, inv_mul_cancel₀ hβ_ne]
      have hβ2 : β ^ 2 * (β ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hβ_ne)
      have hsq0 : bracket ℒ (w' - β • x) (w' - β • x) = 0 := by
        have hexp : bracket ℒ (w' - β • x) (w' - β • x) =
            (1 - (2 : K) * (r * β) + β ^ 2 * (β ^ 2)⁻¹) • z₃ -
              ((2 : K) * β * (r * β - 1)) • z₂ := by
          simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
            bracket_odd_comm ℒ hw'1 hx1, z₃, hwx_val, hxx_eq]
          module
        rw [hexp, hrβ, hβ2, mul_one, sub_self, mul_zero, zero_smul, sub_zero]
        have h0 : (1 - (2 : K) + 1) = 0 := by ring
        rw [h0, zero_smul]
      have hw'x_Z : w' - β • x ∈ centerSubmodule ℒ := by
        by_contra hnot
        exact hodd_sq (w' - β • x) ((ℒ 1).sub_mem hw'1 ((ℒ 1).smul_mem β hx1)) hnot hsq0
      have hdecomp : w = (α • a + β • x) + (w' - β • x) := by simp only [w']; abel
      rw [hdecomp]
      exact Submodule.add_mem_sup (Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))) hw'x_Z
    · rw [hxx_eq]
      intro hmem; apply hz₃_not
      have hsmul := Submodule.smul_mem _ (β ^ 2) hmem
      rwa [smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 hβ_ne), one_smul] at hsmul

/-! ### Private 6-dimensional counterexample construction for Lemma 3.2 -/

private abbrev CounterexSpace (K : Type*) := (Fin 2 → K) × (Fin 4 → K)

private def counterexL0 (K : Type*) [Field K] : Submodule K (CounterexSpace K) :=
  LinearMap.range (LinearMap.inl K (Fin 2 → K) (Fin 4 → K))

private def counterexL1 (K : Type*) [Field K] : Submodule K (CounterexSpace K) :=
  LinearMap.range (LinearMap.inr K (Fin 2 → K) (Fin 4 → K))

private lemma counterexIsCompl (K : Type*) [Field K] : IsCompl (counterexL0 K) (counterexL1 K) := by
  refine ⟨disjoint_iff_inf_le.mpr ?_, codisjoint_iff_le_sup.mpr ?_⟩
  · rintro ⟨u, v⟩ ⟨⟨u', hu'⟩, ⟨v', hv'⟩⟩
    rw [Submodule.mem_bot]
    exact Prod.ext (congrArg Prod.fst hv').symm (congrArg Prod.snd hu').symm
  · rintro ⟨u, v⟩ _
    have hsum : (⟨u, 0⟩ : CounterexSpace K) + ⟨0, v⟩ = ⟨u, v⟩ := by ext <;> simp
    rw [← hsum]
    exact Submodule.add_mem_sup ⟨u, rfl⟩ ⟨v, rfl⟩

private def counterexGrading (K : Type*) [Field K] : ZMod 2 → Submodule K (CounterexSpace K) :=
  complGrading (counterexL0 K) (counterexL1 K)

@[instance_reducible]
private noncomputable def instDecompositionCounterexGrading (K : Type*) [Field K] :
    DirectSum.Decomposition (counterexGrading K) :=
  decompositionComplGrading (counterexIsCompl K)

private def counterexBracket (K : Type*) [Field K] :
    CounterexSpace K →ₗ[K] CounterexSpace K →ₗ[K] CounterexSpace K :=
  LinearMap.mk₂ K
    (fun x y ↦ ((fun i : Fin 2 ↦
      if i = 0 then x.2 0 * y.2 1 + x.2 1 * y.2 0 else x.2 2 * y.2 3 + x.2 3 * y.2 2), 0))
    (fun _ _ _ ↦ Prod.ext (funext fun i ↦ by simp; split_ifs <;> ring) (funext fun i ↦ by simp))
    (fun _ _ _ ↦ Prod.ext (funext fun i ↦ by simp; split_ifs <;> ring) (funext fun i ↦ by simp))
    (fun _ _ _ ↦ Prod.ext (funext fun i ↦ by simp; split_ifs <;> ring) (funext fun i ↦ by simp))
    (fun _ _ _ ↦ Prod.ext (funext fun i ↦ by simp; split_ifs <;> ring) (funext fun i ↦ by simp))

@[instance_reducible]
private noncomputable def instLieSuperalgebraCounterex (K : Type*) [Field K] :
    let _ := instDecompositionCounterexGrading K
    LieSuperalgebra K (counterexGrading K) :=
  let _ := instDecompositionCounterexGrading K
  { bracket := counterexBracket K
    bracket_mem_grading := fun {i j x y} hx hy ↦ by
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
      · rcases hx with ⟨u, rfl⟩; refine ⟨0, ?_⟩; ext k <;> simp [counterexBracket]
      · rcases hx with ⟨u, rfl⟩; refine ⟨0, ?_⟩; ext k <;> simp [counterexBracket]
      · rcases hy with ⟨u, rfl⟩; refine ⟨0, ?_⟩; ext k <;> simp [counterexBracket]
      · refine ⟨fun k : Fin 2 ↦ if k = 0 then x.2 0 * y.2 1 + x.2 1 * y.2 0 else
          x.2 2 * y.2 3 + x.2 3 * y.2 2, rfl⟩
    bracket_skew := fun {i j x y} hx hy ↦ by
      rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
      · rcases hx with ⟨u, rfl⟩; ext k <;> simp [counterexBracket]
      · rcases hx with ⟨u, rfl⟩; ext k <;> simp [counterexBracket]
      · rcases hy with ⟨u, rfl⟩; ext k <;> simp [counterexBracket]
      · rw [koszulSign_one_one]
        exact Prod.ext (funext fun k ↦ by simp [counterexBracket]; split_ifs <;> ring)
          (funext fun k ↦ by simp [counterexBracket])
    bracket_jacobi := fun {i j x y} z _ _ ↦ by
      rw [show counterexBracket K y z = ((counterexBracket K y z).1, 0) from Prod.ext rfl rfl,
        show counterexBracket K x y = ((counterexBracket K x y).1, 0) from Prod.ext rfl rfl,
        show counterexBracket K x z = ((counterexBracket K x z).1, 0) from Prod.ext rfl rfl]
      ext k <;> simp [counterexBracket] }

private lemma counterex_bracket_eq (K : Type*) [Field K] (x y : CounterexSpace K) :
    let _ := instDecompositionCounterexGrading K
    let _ := instLieSuperalgebraCounterex K
    bracket (counterexGrading K) x y = counterexBracket K x y := rfl

/-! ### Main Section 3 theorems -/

/-- **Lemma 3.1 (`\label{lem3.1}`)**: If `(L, ℒ)` is a nilpotent Lie superalgebra with
superbreadth `(0, r)` (`r ≥ 2`) and `A` is a maximal abelian graded ideal, then `C_L(A) = A`. -/
theorem centralizerSubmodule_eq_of_hasSuperbreadth_zero_left {K L : Type*} [Field K]
    [AddCommGroup L] [Module K L] (ℒ : ZMod 2 → Submodule K L)
    [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ] (hN : IsNilpotent ℒ) {r : ℕ}
    (hb : HasSuperbreadth ℒ 0 r) (_hr : 2 ≤ r) {A : Submodule K L}
    (hA : IsMaximalAbelianIdeal ℒ A) :
    centralizerSubmodule ℒ (A : Set L) = A := by
  have hle : A ≤ centralizerSubmodule ℒ (A : Set L) :=
    (isAbelianSubalgebra_iff_le_centralizerSubmodule ℒ).mp hA.2.1
  refine le_antisymm (fun y hy ↦ ?_) hle
  by_contra hyA
  have hlt : A < centralizerSubmodule ℒ (A : Set L) :=
    lt_of_le_of_ne hle fun heq ↦ hyA (heq ▸ hy)
  rcases exists_homogeneous_mem_sdiff_bracket_le ℒ hN
    (isGradedIdeal_centralizerSubmodule ℒ hA.1) hlt with ⟨i, x, hxC, hxi, hxA, hbrA⟩
  have hder0 : derivedSubmodule ℒ ⊓ ℒ 0 = ⊥ := ((hasSuperbreadth_iff ℒ).mp hb).2.1.mp rfl
  rcases (bracket_even_odd_self_eq_zero_of_derived_inf_zero_eq_bot ℒ).mp hder0 with ⟨h00, h11⟩
  have hxx : bracket ℒ x x = 0 := by
    rcases eq_zero_or_eq_one i with rfl | rfl
    · exact h00 x hxi x hxi
    · exact h11 x hxi x hxi
  exact hxA (mem_of_isMaximalAbelianIdeal_adjoin ℒ hA hxi hxC hbrA hxx)

/-- **Lemma 3.2 (`\label{lem3.2}`, sharp repair)**: If `(L, ℒ)` is a Lie superalgebra with
`HasSuperbreadth ℒ r 0` (`r ≥ 2`), `A` is a maximal abelian graded ideal, `[L₀, L₀] = 0`, and
`x ∈ ℒ 1 \ A` centralizes `A`, then `[x, x] ≠ 0`. -/
theorem bracket_self_ne_zero_of_mem_odd_sdiff_of_mem_centralizer {K L : Type*} [Field K]
    [AddCommGroup L] [Module K L] (ℒ : ZMod 2 → Submodule K L)
    [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ] {r : ℕ} (hb : HasSuperbreadth ℒ r 0)
    (_hr : 2 ≤ r) {A : Submodule K L} (hA : IsMaximalAbelianIdeal ℒ A)
    (h00 : ∀ x ∈ ℒ 0, ∀ y ∈ ℒ 0, bracket ℒ x y = 0) {x : L} (hx1 : x ∈ ℒ 1) (hxA : x ∉ A)
    (hxC : x ∈ centralizerSubmodule ℒ (A : Set L)) :
    bracket ℒ x x ≠ 0 := by
  intro hxx
  have hder1 : derivedSubmodule ℒ ⊓ ℒ 1 = ⊥ := ((hasSuperbreadth_iff ℒ).mp hb).2.2.mp rfl
  have h01 : ∀ u ∈ ℒ 0, ∀ v ∈ ℒ 1, bracket ℒ u v = 0 :=
    (bracket_zero_one_eq_zero_of_derived_inf_one_eq_bot ℒ).mp hder1
  have h0_center : ∀ u ∈ ℒ 0, u ∈ centerSubmodule ℒ := fun u hu ↦
    (mem_centerSubmodule_iff ℒ).mpr fun y ↦ by
      rw [← proj_zero_add_proj_one ℒ y, map_add, h00 u hu _ (proj_mem ℒ 0 y),
        h01 u hu _ (proj_mem ℒ 1 y), add_zero]
  let H : Submodule K L := A ⊔ (ℒ 0 ⊔ (K ∙ x))
  have hH_ideal : IsGradedIdeal ℒ H := by
    refine (isGradedIdeal_iff ℒ).mpr ⟨isGradedSubmodule_sup ℒ hA.1.isGradedSubmodule
      (isGradedSubmodule_sup ℒ (isGradedSubmodule_component ℒ 0) (isGradedSubmodule_single ℒ hx1)),
      fun z hz y ↦ ?_⟩
    rcases Submodule.mem_sup.mp hz with ⟨a, ha, w, hw, rfl⟩
    rcases Submodule.mem_sup.mp hw with ⟨u, hu, v, hv, rfl⟩
    rcases Submodule.mem_span_singleton.mp hv with ⟨c, rfl⟩
    rw [map_add, map_add, map_smul, LinearMap.add_apply, LinearMap.add_apply, LinearMap.smul_apply]
    refine Submodule.add_mem_sup (hA.1.bracket_mem_left ha y) (add_mem (Submodule.mem_sup_left ?_)
      (Submodule.mem_sup_left ?_))
    · rw [(mem_centerSubmodule_iff ℒ).mp (h0_center u hu) y]; exact zero_mem _
    · rw [← proj_zero_add_proj_one ℒ y, map_add,
        (bracket_eq_zero_comm_of_mem ℒ hx1 (proj_mem ℒ 0 y)).mpr (h01 _ (proj_mem ℒ 0 y) x hx1),
        zero_add]
      have h11 : bracket ℒ x (proj ℒ 1 y) ∈ ℒ 0 := by
        simpa only [show (1 : ZMod 2) + 1 = 0 by decide] using
          bracket_mem_grading hx1 (proj_mem ℒ 1 y)
      exact (ℒ 0).smul_mem c h11
  have hH_ab : IsAbelianSubalgebra ℒ H := by
    intro p hp q hq
    rcases Submodule.mem_sup.mp hp with ⟨a₁, ha₁, w₁, hw₁, rfl⟩
    rcases Submodule.mem_sup.mp hw₁ with ⟨u₁, hu₁, v₁, hv₁, rfl⟩
    rcases Submodule.mem_span_singleton.mp hv₁ with ⟨c₁, rfl⟩
    rcases Submodule.mem_sup.mp hq with ⟨a₂, ha₂, w₂, hw₂, rfl⟩
    rcases Submodule.mem_sup.mp hw₂ with ⟨u₂, hu₂, v₂, hv₂, rfl⟩
    rcases Submodule.mem_span_singleton.mp hv₂ with ⟨c₂, rfl⟩
    have hc1 : ∀ z : L, bracket ℒ u₁ z = 0 := (mem_centerSubmodule_iff ℒ).mp (h0_center u₁ hu₁)
    have hc2 : ∀ z : L, bracket ℒ z u₂ = 0 := fun z ↦
      bracket_eq_zero_of_mem_center_right ℒ z (h0_center u₂ hu₂)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
    rw [hA.2.1 a₁ ha₁ a₂ ha₂, hc2 a₁,
      bracket_eq_zero_right_of_mem_centralizer ℒ hA.1.isGradedSubmodule hxC ha₁,
      hc1 a₂, hc1 u₂, hc1 x, (mem_centralizerSubmodule_iff ℒ).mp hxC a₂ ha₂, hc2 x, hxx]
    simp only [smul_zero, add_zero]
  apply hxA
  rw [← hA.2.2 H hH_ideal hH_ab le_sup_left]
  exact Submodule.mem_sup_right (Submodule.mem_sup_right (Submodule.mem_span_singleton_self x))

section
universe u
/-- **Lemma 3.2 (`\label{lem3.2}`, counterexample without `x ∈ C_L(A)`)**: Over every field `K`,
there exists a 6-dimensional nilpotent Lie superalgebra `(L, ℒ)` with `HasSuperbreadth ℒ 2 0` and
`[L₀, L₀] = 0`, together with a maximal abelian graded ideal `A` and an element `e₂ ∈ ℒ 1 \ A`
satisfying `[e₂, e₂] = 0`. -/
theorem not_lem3_2_unrestricted (K : Type u) [Field K] :
    ∃ (L : Type u) (_ : AddCommGroup L) (_ : Module K L) (_ : Module.Finite K L)
      (ℒ : ZMod 2 → Submodule K L) (_ : DirectSum.Decomposition ℒ) (_ : LieSuperalgebra K ℒ),
      IsNilpotent ℒ ∧ HasSuperbreadth ℒ 2 0 ∧
        (∀ x ∈ ℒ 0, ∀ y ∈ ℒ 0, bracket ℒ x y = 0) ∧
        ∃ (A : Submodule K L) (x : L),
          IsMaximalAbelianIdeal ℒ A ∧ x ∈ ℒ 1 ∧ x ∉ A ∧ bracket ℒ x x = 0 := by
  let _ := instDecompositionCounterexGrading K
  let _ := instLieSuperalgebraCounterex K
  let ℒ := counterexGrading K
  let z₁ : CounterexSpace K := (fun i : Fin 2 ↦ if i = 0 then (1 : K) else 0, 0)
  let z₂ : CounterexSpace K := (fun i : Fin 2 ↦ if i = 1 then (1 : K) else 0, 0)
  let e₁ : CounterexSpace K := (0, fun j : Fin 4 ↦ if j = 0 then (1 : K) else 0)
  let e₂ : CounterexSpace K := (0, fun j : Fin 4 ↦ if j = 1 then (1 : K) else 0)
  let e₃ : CounterexSpace K := (0, fun j : Fin 4 ↦ if j = 2 then (1 : K) else 0)
  let e₄ : CounterexSpace K := (0, fun j : Fin 4 ↦ if j = 3 then (1 : K) else 0)
  have hbr_e1e2 : bracket ℒ e₁ e₂ = z₁ := by
    rw [counterex_bracket_eq]; ext i <;> fin_cases i <;> simp [counterexBracket, e₁, e₂, z₁]
  have hbr_e3e4 : bracket ℒ e₃ e₄ = z₂ := by
    rw [counterex_bracket_eq]; ext i <;> fin_cases i <;> simp [counterexBracket, e₃, e₄, z₂]
  have hder_le : derivedSubmodule ℒ ≤ ℒ 0 := by
    rw [derivedSubmodule_le_iff]; exact fun x y ↦ ⟨(counterexBracket K x y).1, rfl⟩
  have hnilp : IsNilpotent ℒ := by
    refine ⟨2, eq_bot_iff.mpr ?_⟩
    rw [lowerCentralSeries_succ, lowerCentralSeries_one_eq_derivedSubmodule,
      bracketSubmodule_le_iff]
    rintro x _ y hy; rcases hder_le hy with ⟨u, rfl⟩
    rw [Submodule.mem_bot, counterex_bracket_eq]; ext i <;> simp [counterexBracket]
  have hfin_L0 : Module.finrank K ↥(ℒ 0) = 2 := by
    have heq : ℒ 0 = LinearMap.range (LinearMap.inl K (Fin 2 → K) (Fin 4 → K)) := rfl
    rw [heq, ← (LinearEquiv.ofInjective (LinearMap.inl K (Fin 2 → K) (Fin 4 → K))
      LinearMap.inl_injective).finrank_eq, Module.finrank_pi, Fintype.card_fin]
  have hspan_L0 : ℒ 0 ≤ LinearMap.range (ad ℒ (e₁ + e₃)) := by
    rintro _ ⟨u, rfl⟩; refine ⟨u 0 • e₂ + u 1 • e₄, ?_⟩
    simp only [ad_apply, map_add, map_smul, LinearMap.add_apply]
    have h14 : bracket ℒ e₁ e₄ = 0 := by
      rw [counterex_bracket_eq]; ext i <;> fin_cases i <;> simp [counterexBracket, e₁, e₄]
    have h32 : bracket ℒ e₃ e₂ = 0 := by
      rw [counterex_bracket_eq]; ext i <;> fin_cases i <;> simp [counterexBracket, e₃, e₂]
    rw [hbr_e1e2, h14, h32, hbr_e3e4]; ext i <;> fin_cases i <;> simp [z₁, z₂]
  have hsb : HasSuperbreadth ℒ 2 0 := by
    rw [hasSuperbreadth_iff]
    refine ⟨?_, Iff.intro (fun h ↦ by nomatch h) (fun hbot ↦ ?_),
      Iff.intro (fun _ ↦ ?_) (fun _ ↦ rfl)⟩
    · have hle : totalBreadth ℒ ≤ 2 := (totalBreadth_le_finrank_derivedSubmodule ℒ).trans
        ((Submodule.finrank_mono hder_le).trans_eq hfin_L0)
      have hge : 2 ≤ totalBreadth ℒ := by
        calc 2 = Module.finrank K ↥(ℒ 0) := hfin_L0.symm
          _ ≤ elemBreadth ℒ (e₁ + e₃) := Submodule.finrank_mono hspan_L0
          _ ≤ totalBreadth ℒ := elemBreadth_le_totalBreadth ℒ (e₁ + e₃)
      omega
    · have hz₁_mem : z₁ ∈ derivedSubmodule ℒ ⊓ ℒ 0 :=
        ⟨hbr_e1e2 ▸ bracket_mem_derivedSubmodule ℒ e₁ e₂, ⟨z₁.1, rfl⟩⟩
      rw [hbot, Submodule.mem_bot] at hz₁_mem
      exact False.elim ((one_ne_zero : (1 : K) ≠ 0)
        (by simpa [z₁] using congrArg (fun z ↦ z.1 0) hz₁_mem))
    · rw [eq_bot_iff]; intro v hv
      have hv01 : v ∈ ℒ 0 ⊓ ℒ 1 := ⟨hder_le hv.1, hv.2⟩
      rwa [Superalgebra.inf_eq_bot ℒ] at hv01
  have h00 : ∀ x ∈ ℒ 0, ∀ y ∈ ℒ 0, bracket ℒ x y = 0 := by
    rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩; rw [counterex_bracket_eq]; ext i <;> simp [counterexBracket]
  let A : Submodule K (CounterexSpace K) :=
    ℒ 0 ⊔ Submodule.span K ({e₁, e₃} : Set (CounterexSpace K))
  have hA_prop : ∀ a ∈ A, a.2 1 = 0 ∧ a.2 3 = 0 := by
    intro a ha; rcases Submodule.mem_sup.mp ha with ⟨_, ⟨u, rfl⟩, w, hw, rfl⟩
    rw [Submodule.mem_span_pair] at hw; rcases hw with ⟨c₁, c₃, rfl⟩; simp [e₁, e₃]
  have he1_mem : e₁ ∈ ℒ 1 := ⟨e₁.2, rfl⟩; have he2_mem : e₂ ∈ ℒ 1 := ⟨e₂.2, rfl⟩
  have he3_mem : e₃ ∈ ℒ 1 := ⟨e₃.2, rfl⟩
  have hA_ideal : IsGradedIdeal ℒ A := (isGradedIdeal_iff ℒ).mpr
    ⟨isGradedSubmodule_sup ℒ (isGradedSubmodule_component ℒ 0) (by
      rw [Submodule.span_insert]
      exact isGradedSubmodule_sup ℒ (isGradedSubmodule_single ℒ he1_mem)
        (isGradedSubmodule_single ℒ he3_mem)),
     fun x _ y ↦ Submodule.mem_sup_left (hder_le (bracket_mem_derivedSubmodule ℒ x y))⟩
  have hA_ab : IsAbelianSubalgebra ℒ A := by
    intro a ha b hb; rcases hA_prop a ha with ⟨ha1, ha3⟩; rcases hA_prop b hb with ⟨hb1, hb3⟩
    rw [counterex_bracket_eq]; ext i <;> fin_cases i <;> simp [counterexBracket, ha1, ha3, hb1, hb3]
  have hA_max : IsMaximalAbelianIdeal ℒ A := by
    refine ⟨hA_ideal, hA_ab, fun B hB_ideal hB_ab hAB ↦ le_antisymm (fun b hb ↦ ?_) hAB⟩
    have hb0 : (b.1, (0 : Fin 4 → K)) ∈ A := Submodule.mem_sup_left ⟨b.1, rfl⟩
    have hb1 : ((0 : Fin 2 → K), b.2) ∈ B := by
      have hsub : b - (b.1, (0 : Fin 4 → K)) ∈ B := B.sub_mem hb (hAB hb0)
      convert hsub using 1; ext <;> simp
    have he1B : e₁ ∈ B := hAB (Submodule.mem_sup_right (Submodule.subset_span (by simp)))
    have he3B : e₃ ∈ B := hAB (Submodule.mem_sup_right (Submodule.subset_span (by simp)))
    have hv1 : b.2 1 = 0 := by
      have h0 := congrArg (fun z : CounterexSpace K ↦ z.1 0) (hB_ab e₁ he1B _ hb1)
      rw [counterex_bracket_eq] at h0; simpa [counterexBracket, e₁] using h0
    have hv3 : b.2 3 = 0 := by
      have h0 := congrArg (fun z : CounterexSpace K ↦ z.1 1) (hB_ab e₃ he3B _ hb1)
      rw [counterex_bracket_eq] at h0; simpa [counterexBracket, e₃] using h0
    have hb1A : ((0 : Fin 2 → K), b.2) ∈ A := by
      have heq : ((0 : Fin 2 → K), b.2) = b.2 0 • e₁ + b.2 2 • e₃ := by
        ext i <;> fin_cases i <;> simp [e₁, e₃, hv1, hv3]
      rw [heq]; exact Submodule.mem_sup_right (Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
    have hb_eq : b = (b.1, (0 : Fin 4 → K)) + ((0 : Fin 2 → K), b.2) := by ext <;> simp
    rw [hb_eq]; exact A.add_mem hb0 hb1A
  have he2_notA : e₂ ∉ A := fun h ↦ by have h1 := (hA_prop e₂ h).1; simp [e₂] at h1
  have he2_sq : bracket ℒ e₂ e₂ = 0 := by
    rw [counterex_bracket_eq]; ext i <;> fin_cases i <;> simp [counterexBracket, e₂]
  exact ⟨CounterexSpace K, inferInstance, inferInstance, inferInstance, ℒ, inferInstance,
    inferInstance, hnilp, hsb, h00, A, e₂, hA_max, he2_mem, he2_notA, he2_sq⟩
end

/-- **Lemma 3.3 (`\label{lem3.3}`)**: If `(L, ℒ)` is a finite-dimensional nilpotent Lie
superalgebra over a field of characteristic `≠ 2` with `HasSuperbreadth ℒ r s` (`r ≥ 1`) and `A`
is a maximal abelian graded ideal with `HasSubSuperbreadth ℒ A 0 0`, then
`ℒ 0 = A ⊓ ℒ 0 = Z(L) ⊓ ℒ 0` and `[L₀, L₀] = 0`. -/
theorem even_eq_center_and_bracket_even_even_eq_zero {K L : Type*} [Field K] [NeZero (2 : K)]
    [AddCommGroup L] [Module K L] [Module.Finite K L] (ℒ : ZMod 2 → Submodule K L)
    [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ] (hN : IsNilpotent ℒ) {r s : ℕ}
    (_hb : HasSuperbreadth ℒ r s) (_hr : 1 ≤ r) {A : Submodule K L}
    (hA : IsMaximalAbelianIdeal ℒ A) (hsub : HasSubSuperbreadth ℒ A 0 0) :
    ℒ 0 = A ⊓ ℒ 0 ∧ ℒ 0 = centerSubmodule ℒ ⊓ ℒ 0 ∧
      ∀ x ∈ ℒ 0, ∀ y ∈ ℒ 0, bracket ℒ x y = 0 := by
  have hCtop := centralizer_eq_top_of_hasSubSuperbreadth_zero ℒ hsub
  have hAZ : A = centerSubmodule ℒ := hA.eq_centerSubmodule_of_centralizer_eq_top ℒ hCtop
  have h0Z : ℒ 0 = centerSubmodule ℒ ⊓ ℒ 0 := by
    refine le_antisymm (le_inf ?_ le_rfl) inf_le_right
    by_contra hnot; rw [IsConcreteLE.not_le_iff_exists] at hnot
    rcases hnot with ⟨x₀, hx₀0, hx₀Z⟩; let Z := centerSubmodule ℒ
    let _ := decompositionQuotientGrading ℒ (isGradedSubmodule_centerSubmodule ℒ)
    let _ := quotientLieSuperalgebra ℒ (isGradedIdeal_centerSubmodule ℒ)
    let ℳ := quotientGrading ℒ Z
    have hmkQ_br (u v : L) : bracket ℳ (Z.mkQ u) (Z.mkQ v) = Z.mkQ (bracket ℒ u v) :=
      quotientLieSuperalgebra_bracket_mk ℒ (isGradedIdeal_centerSubmodule ℒ) u v
    rcases isNilpotent_quotient ℒ (isGradedIdeal_centerSubmodule ℒ) hN with ⟨N, hMN⟩
    let P : ℕ → Prop := fun k ↦ ∃ x ∈ ℒ 0, InUpperCentral ℳ (k + 1) (Z.mkQ x) ∧
      ¬ InUpperCentral ℳ k (Z.mkQ x)
    have hexP : ∃ k : ℕ, P k := by
      have h0 : ¬ InUpperCentral ℳ 0 (Z.mkQ x₀) := fun hmem ↦
        hx₀Z ((Submodule.Quotient.mk_eq_zero Z).mp hmem)
      have hN_x₀ : InUpperCentral ℳ N (Z.mkQ x₀) :=
        inUpperCentral_of_mem_lowerCentralSeries ℳ hMN N 0 trivial (by omega)
      let Q : ℕ → Prop := fun n ↦ InUpperCentral ℳ n (Z.mkQ x₀)
      have hexQ : ∃ n, Q n := ⟨N, hN_x₀⟩
      classical
      let n := Nat.find hexQ
      have hn : InUpperCentral ℳ n (Z.mkQ x₀) := Nat.find_spec hexQ
      have hn_ne : n ≠ 0 := fun h ↦ h0 (h ▸ hn)
      rcases Nat.exists_eq_succ_of_ne_zero hn_ne with ⟨k, hk_eq⟩
      rw [hk_eq] at hn
      exact ⟨k, x₀, hx₀0, hn, Nat.find_min hexQ (by omega)⟩
    classical
    obtain ⟨k, ⟨x, hx0, hxk1, hxk⟩, hk_min⟩ : ∃ k, P k ∧ ∀ j < k, ¬ P j :=
      ⟨Nat.find hexP, Nat.find_spec hexP, fun _ hj ↦ Nat.find_min hexP hj⟩
    have hzero_uc : ∀ s : ℕ, InUpperCentral ℳ s (0 : L ⧸ Z) := by
      intro s; induction s with
      | zero => rfl
      | succ s ih => intro v; rw [map_zero]; exact ih
    have hmono : ∀ p t : ℕ, p ≤ t → ∀ z : L ⧸ Z, InUpperCentral ℳ p z → InUpperCentral ℳ t z := by
      intro p; induction p with
      | zero =>
        intro t _ z hz0; cases t with
        | zero => exact hz0
        | succ t => intro v; rw [hz0, map_zero]; exact hzero_uc t
      | succ p ihp =>
        intro t hpt z hzp; cases t with
        | zero => omega
        | succ t => intro v; exact ihp t (by omega) _ (hzp v)
    have hmin_even : ∀ u ∈ ℒ 0, InUpperCentral ℳ k (Z.mkQ u) → u ∈ Z := by
      have hdown : ∀ m ≤ k, ∀ u ∈ ℒ 0, InUpperCentral ℳ m (Z.mkQ u) → u ∈ Z := by
        intro m; induction m with
        | zero => intro _ u _ hu0; simpa [InUpperCentral, Submodule.Quotient.mk_eq_zero] using hu0
        | succ m ih =>
          intro _ u hu0 hum1
          by_cases hum : InUpperCentral ℳ m (Z.mkQ u)
          · exact ih (by omega) u hu0 hum
          · exact False.elim (hk_min m (by omega) ⟨u, hu0, hum1, hum⟩)
      exact hdown k le_rfl
    have hadjoin_odd (w : L) (hw1 : w ∈ ℒ 1) (hwZ : w ∉ Z)
        (hbrZ : ∀ y : L, bracket ℒ y w ∈ Z) (hww : bracket ℒ w w = 0) : False := by
      have hwA : w ∈ A := mem_of_isMaximalAbelianIdeal_adjoin ℒ hA hw1 (hCtop ▸ trivial)
        (fun y ↦ hAZ ▸ hbrZ y) hww
      dsimp only [Z] at hwZ
      rw [← hAZ] at hwZ; exact hwZ hwA
    cases k with
    | zero =>
      have hxZ : x ∉ Z := by simpa [InUpperCentral, Submodule.Quotient.mk_eq_zero] using hxk
      have hbrZ : ∀ y : L, bracket ℒ y x ∈ Z := fun y ↦ by
        have h1 := hxk1 (Z.mkQ y); rw [hmkQ_br] at h1; exact (Submodule.Quotient.mk_eq_zero Z).mp h1
      have hxx : bracket ℒ x x = 0 := bracket_self_eq_zero_of_mem_zero' ℒ hx0
      have hxA : x ∈ A := mem_of_isMaximalAbelianIdeal_adjoin ℒ hA hx0 (hCtop ▸ trivial)
        (fun y ↦ hAZ ▸ hbrZ y) hxx
      dsimp only [Z] at hxZ
      rw [← hAZ] at hxZ; exact hxZ hxA
    | succ m =>
      have heven_kill : ∀ y₀ ∈ ℒ 0, bracket ℒ y₀ x ∈ Z := fun y₀ hy₀ ↦
        hmin_even _ (by simpa only [zero_add] using bracket_mem_grading hy₀ hx0)
          (by have h := hxk1 (Z.mkQ y₀); rwa [hmkQ_br] at h)
      have hex_q : ∃ q : L ⧸ Z, ¬ InUpperCentral ℳ m (bracket ℳ q (Z.mkQ x)) := by
        by_contra hall; push Not at hall; exact hxk hall
      rcases hex_q with ⟨q, hq⟩
      rcases Submodule.mkQ_surjective Z q with ⟨y, rfl⟩
      have hy1_not : ¬ InUpperCentral ℳ m (Z.mkQ (bracket ℒ (proj ℒ 1 y) x)) := by
        intro hmem; apply hq
        have hy0_zero : Z.mkQ (bracket ℒ (proj ℒ 0 y) x) = 0 :=
          (Submodule.Quotient.mk_eq_zero Z).mpr (heven_kill _ (proj_mem ℒ 0 y))
        have heq : bracket ℳ (Z.mkQ y) (Z.mkQ x) = Z.mkQ (bracket ℒ (proj ℒ 1 y) x) := by
          rw [hmkQ_br]; conv_lhs => rw [← proj_zero_add_proj_one ℒ y]
          rw [map_add, LinearMap.add_apply, map_add, hy0_zero, zero_add]
        rwa [heq]
      have hdesc : ∀ d : ℕ, d ≤ m → ∀ (i j : ZMod 2) (a b : L), a ∈ ℒ i → b ∈ ℒ j →
          bracket ℒ a b ∈ ℒ 1 → InUpperCentral ℳ (d + 1) (Z.mkQ (bracket ℒ a b)) →
          ¬ InUpperCentral ℳ d (Z.mkQ (bracket ℒ a b)) → False := by
        intro d
        induction d with
        | zero =>
          intro _ i j a b hai hbj hw1 hw_in1 hw_not0
          have hwZ : bracket ℒ a b ∉ Z := by
            simpa [InUpperCentral, Submodule.Quotient.mk_eq_zero] using hw_not0
          have hbrZ : ∀ u : L, bracket ℒ u (bracket ℒ a b) ∈ Z := fun u ↦ by
            have h1 := hw_in1 (Z.mkQ u)
            rw [hmkQ_br] at h1
            exact (Submodule.Quotient.mk_eq_zero Z).mp h1
          have hww : bracket ℒ (bracket ℒ a b) (bracket ℒ a b) = 0 := by
            simp only [bracket_bracket_left ℒ (bracket ℒ a b) hai hbj,
              bracket_eq_zero_of_mem_center_right ℒ b (hbrZ a),
              bracket_eq_zero_of_mem_center_right ℒ a (hbrZ b), smul_zero, sub_self]
          exact hadjoin_odd (bracket ℒ a b) hw1 hwZ hbrZ hww
        | succ d ih =>
          intro hdm i j a b hai hbj hw1 hw_ind2 hw_notd1
          set w := bracket ℒ a b
          have hex_u : ∃ q' : L ⧸ Z, ¬ InUpperCentral ℳ d (bracket ℳ q' (Z.mkQ w)) := by
            by_contra hall; push Not at hall; exact hw_notd1 hall
          rcases hex_u with ⟨q', hq'⟩
          rcases Submodule.mkQ_surjective Z q' with ⟨u, rfl⟩
          have hu1_zero : ¬ InUpperCentral ℳ d (Z.mkQ (bracket ℒ (proj ℒ 1 u) w)) → False := by
            intro hnot1
            have hu1w_even : bracket ℒ (proj ℒ 1 u) w ∈ ℒ 0 := by
              simpa only [show (1 : ZMod 2) + 1 = 0 by decide] using
                bracket_mem_grading (proj_mem ℒ 1 u) hw1
            have h_in_d1 : InUpperCentral ℳ (d + 1) (Z.mkQ (bracket ℒ (proj ℒ 1 u) w)) := by
              have h := hw_ind2 (Z.mkQ (proj ℒ 1 u)); rwa [hmkQ_br] at h
            have hu1w_Z := hmin_even _ hu1w_even (hmono (d + 1) (m + 1) (by omega) _ h_in_d1)
            have hz0 : Z.mkQ (bracket ℒ (proj ℒ 1 u) w) = 0 :=
              (Submodule.Quotient.mk_eq_zero Z).mpr hu1w_Z
            exact hnot1 (by rw [hz0]; exact hzero_uc d)
          have hu0_not : ¬ InUpperCentral ℳ d (Z.mkQ (bracket ℒ (proj ℒ 0 u) w)) := by
            intro hmem0
            by_cases hmem1 : InUpperCentral ℳ d (Z.mkQ (bracket ℒ (proj ℒ 1 u) w))
            · apply hq'
              have hadd_lin : ∀ t : ℕ, ∀ p q : L ⧸ Z,
                  InUpperCentral ℳ t p → InUpperCentral ℳ t q → InUpperCentral ℳ t (p + q) := by
                intro t; induction t with
                | zero =>
                  intro p q hp hq; simp [InUpperCentral] at hp hq; simp [InUpperCentral, hp, hq]
                | succ t iht => intro p q hp hq v; rw [map_add]; exact iht _ _ (hp v) (hq v)
              have heq : bracket ℳ (Z.mkQ u) (Z.mkQ w) =
                  Z.mkQ (bracket ℒ (proj ℒ 0 u) w) + Z.mkQ (bracket ℒ (proj ℒ 1 u) w) := by
                rw [hmkQ_br]
                conv_lhs => rw [← proj_zero_add_proj_one ℒ u]
                rw [map_add, LinearMap.add_apply, map_add]
              rw [heq]
              exact hadd_lin d _ _ hmem0 hmem1
            · exact hu1_zero hmem1
          exact ih (by omega) 0 1 (proj ℒ 0 u) w (proj_mem ℒ 0 u) hw1
            (by simpa only [zero_add] using bracket_mem_grading (proj_mem ℒ 0 u) hw1)
            (by have h := hw_ind2 (Z.mkQ (proj ℒ 0 u)); rwa [hmkQ_br] at h) hu0_not
      exact hdesc m le_rfl 1 0 (proj ℒ 1 y) x (proj_mem ℒ 1 y) hx0
        (by simpa only [add_zero] using bracket_mem_grading (proj_mem ℒ 1 y) hx0)
        (by have h := hxk1 (Z.mkQ (proj ℒ 1 y)); rwa [hmkQ_br] at h) hy1_not
  refine ⟨hAZ ▸ h0Z, h0Z, fun x hx y hy ↦ ?_⟩
  have hxZ : x ∈ centerSubmodule ℒ := (h0Z ▸ hx).1
  exact (mem_centerSubmodule_iff ℒ).mp hxZ y

/-- **Proposition 3.4 (`\label{Pr3.4}`)**: If `(L, ℒ)` is a finite-dimensional nilpotent Lie
superalgebra over a field of characteristic `≠ 2` with `HasSuperbreadth ℒ 2 0` and `A` is a
maximal abelian graded ideal with `HasSubSuperbreadth ℒ A 0 0`, then either
`superdim [L, L] = (2, 0)` or `superdim [L, L] = (3, 0)` and `quotSuperdim (Z(L)) = (0, 2)`. -/
theorem pr3_4 {K L : Type*} [Field K] [NeZero (2 : K)] [AddCommGroup L] [Module K L]
    [Module.Finite K L] (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ]
    [LieSuperalgebra K ℒ] (hN : IsNilpotent ℒ) {A : Submodule K L}
    (hA : IsMaximalAbelianIdeal ℒ A) (hb : HasSuperbreadth ℒ 2 0)
    (hsub : HasSubSuperbreadth ℒ A 0 0) :
    superdim ℒ (derivedSubmodule ℒ) = (2, 0) ∨
      (superdim ℒ (derivedSubmodule ℒ) = (3, 0) ∧ quotSuperdim ℒ (centerSubmodule ℒ) = (0, 2)) := by
  have hCtop := centralizer_eq_top_of_hasSubSuperbreadth_zero ℒ hsub
  have hAZ : A = centerSubmodule ℒ := hA.eq_centerSubmodule_of_centralizer_eq_top ℒ hCtop
  rcases even_eq_center_and_bracket_even_even_eq_zero ℒ hN hb (by omega) hA hsub with
    ⟨_, h0Z, h00⟩
  have h0_le_Z : ℒ 0 ≤ centerSubmodule ℒ := fun u hu ↦ (h0Z ▸ hu).1
  have htot2 : totalBreadth ℒ = 2 := by simpa using hb.1
  have hder1 : derivedSubmodule ℒ ⊓ ℒ 1 = ⊥ := ((hasSuperbreadth_iff ℒ).mp hb).2.2.mp rfl
  have hsdim2 : (superdim ℒ (derivedSubmodule ℒ)).2 = 0 := by
    rw [superdim_snd, hder1, finrank_bot]
  have hder_fin : (superdim ℒ (derivedSubmodule ℒ)).1 = Module.finrank K (derivedSubmodule ℒ) := by
    have h := superdim_add_eq_finrank ℒ (isGradedSubmodule_derivedSubmodule ℒ)
    omega
  have hder_ge2 : 2 ≤ Module.finrank K (derivedSubmodule ℒ) :=
    htot2 ▸ totalBreadth_le_finrank_derivedSubmodule ℒ
  have hodd_sq : ∀ v ∈ ℒ 1, v ∉ centerSubmodule ℒ → bracket ℒ v v ≠ 0 := by
    intro v hv1 hvZ
    exact bracket_self_ne_zero_of_mem_odd_sdiff_of_mem_centralizer ℒ hb le_rfl hA h00 hv1
      (hAZ ▸ hvZ) (hCtop ▸ trivial)
  by_cases hder_eq2 : Module.finrank K (derivedSubmodule ℒ) = 2
  · left; exact Prod.ext (by omega) hsdim2
  · right
    rcases exists_elemBreadth_eq_totalBreadth ℒ with ⟨a₀, ha₀⟩
    rw [htot2] at ha₀
    let a : L := proj ℒ 1 a₀
    have ha1 : a ∈ ℒ 1 := proj_mem ℒ 1 a₀
    have had_a_eq_a₀ : ad ℒ a = ad ℒ a₀ := by
      ext y
      have h0 : bracket ℒ (proj ℒ 0 a₀) y = 0 :=
        (mem_centerSubmodule_iff ℒ).mp (h0_le_Z (proj_mem ℒ 0 a₀)) y
      calc bracket ℒ (proj ℒ 1 a₀) y
          = bracket ℒ (proj ℒ 0 a₀ + proj ℒ 1 a₀) y := by
              rw [map_add, LinearMap.add_apply, h0, zero_add]
        _ = ad ℒ a₀ y := by rw [proj_zero_add_proj_one]; rfl
    have ha_br : elemBreadth ℒ a = 2 := by rw [elemBreadth_def, had_a_eq_a₀, ← elemBreadth_def, ha₀]
    have haZ : a ∉ centerSubmodule ℒ := fun h ↦ by
      have h0 := elemBreadth_eq_zero_iff_mem_center ℒ |>.mpr h
      omega
    set z₁ := bracket ℒ a a
    have hz₁_ne : z₁ ≠ 0 := hodd_sq a ha1 haZ
    have hex_x₀ : ∃ x₀ : L, bracket ℒ a x₀ ∉ (K ∙ z₁) := by
      by_contra hall; push Not at hall
      have hsp1 : Module.finrank K (K ∙ z₁) ≤ 1 := by rw [finrank_span_singleton hz₁_ne]
      have hle1 : elemBreadth ℒ a ≤ 1 :=
        (Submodule.finrank_mono (by rintro _ ⟨y, rfl⟩; exact hall y)).trans hsp1
      omega
    rcases hex_x₀ with ⟨x₀, hx₀_not⟩
    let x : L := proj ℒ 1 x₀
    have hx1 : x ∈ ℒ 1 := proj_mem ℒ 1 x₀
    set z₂ := bracket ℒ a x
    have hz₂_eq : z₂ = bracket ℒ a x₀ := by
      have h0 : bracket ℒ a (proj ℒ 0 x₀) = 0 :=
        bracket_eq_zero_of_mem_center_right ℒ a (h0_le_Z (proj_mem ℒ 0 x₀))
      calc bracket ℒ a x = bracket ℒ a (proj ℒ 0 x₀ + proj ℒ 1 x₀) := by rw [map_add, h0, zero_add]
        _ = bracket ℒ a x₀ := by rw [proj_zero_add_proj_one]
    have hz₂_not : z₂ ∉ (K ∙ z₁) := hz₂_eq ▸ hx₀_not
    have hli12 : LinIndep2 (K := K) z₁ z₂ := by
      intro p q hpq
      by_cases hq : q = 0
      · subst hq; rw [zero_smul, add_zero] at hpq
        exact ⟨(smul_eq_zero.mp hpq).resolve_right hz₁_ne, rfl⟩
      · exfalso; apply hz₂_not
        have hz2_sol : z₂ = (-q⁻¹ * p) • z₁ := by
          have h1 := congrArg (fun v ↦ q⁻¹ • v) hpq
          simp only [smul_add, smul_smul, inv_mul_cancel₀ hq, one_smul, smul_zero] at h1
          rw [eq_neg_of_add_eq_zero_right h1, ← neg_smul, neg_mul]
        rw [hz2_sol]; exact Submodule.mem_span_singleton.mpr ⟨-q⁻¹ * p, rfl⟩
    have hex_uv : ∃ u ∈ ℒ 1, ∃ v ∈ ℒ 1, bracket ℒ u v ∉ Submodule.span K ({z₁, z₂} : Set L) := by
      by_contra hall; push Not at hall
      have hder_le_sp : derivedSubmodule ℒ ≤ Submodule.span K ({z₁, z₂} : Set L) := by
        rw [derivedSubmodule_le_iff]
        intro u₀ v₀
        have hu0 : bracket ℒ (proj ℒ 0 u₀) v₀ = 0 :=
          (mem_centerSubmodule_iff ℒ).mp (h0_le_Z (proj_mem ℒ 0 u₀)) v₀
        have hv0 : bracket ℒ (proj ℒ 1 u₀) (proj ℒ 0 v₀) = 0 :=
          bracket_eq_zero_of_mem_center_right ℒ _ (h0_le_Z (proj_mem ℒ 0 v₀))
        have heq : bracket ℒ u₀ v₀ = bracket ℒ (proj ℒ 1 u₀) (proj ℒ 1 v₀) := by
          have hu_eq : bracket ℒ u₀ v₀ = bracket ℒ (proj ℒ 1 u₀) v₀ := by
            conv_lhs => rw [← proj_zero_add_proj_one ℒ u₀]
            rw [map_add, LinearMap.add_apply, hu0, zero_add]
          rw [hu_eq]
          conv_lhs => rw [← proj_zero_add_proj_one ℒ v₀]
          rw [map_add, hv0, zero_add]
        rw [heq]; exact hall _ (proj_mem ℒ 1 u₀) _ (proj_mem ℒ 1 v₀)
      have hle2 : Module.finrank K (derivedSubmodule ℒ) ≤ 2 :=
        (Submodule.finrank_mono hder_le_sp).trans (by rw [finrank_span_pair_eq_two hli12])
      omega
    rcases hex_uv with ⟨u, hu1, v, hv1, huv_not⟩
    have hex_w : ∃ w ∈ ℒ 1, bracket ℒ w w ∉ Submodule.span K ({z₁, z₂} : Set L) := by
      by_cases hu_sq : bracket ℒ u u ∉ Submodule.span K ({z₁, z₂} : Set L)
      · exact ⟨u, hu1, hu_sq⟩
      · by_cases hv_sq : bracket ℒ v v ∉ Submodule.span K ({z₁, z₂} : Set L)
        · exact ⟨v, hv1, hv_sq⟩
        · refine ⟨u + v, (ℒ 1).add_mem hu1 hv1, fun huv_sq ↦ huv_not ?_⟩
          rw [not_not] at hu_sq hv_sq
          have hpol : bracket ℒ u v =
              (2 : K)⁻¹ • (bracket ℒ (u + v) (u + v) - bracket ℒ u u - bracket ℒ v v) := by
            have hsum : bracket ℒ (u + v) (u + v) =
                bracket ℒ u u + (2 : K) • bracket ℒ u v + bracket ℒ v v := by
              simp only [map_add, LinearMap.add_apply, bracket_odd_comm ℒ hv1 hu1]; module
            have hsub : bracket ℒ (u + v) (u + v) - bracket ℒ u u - bracket ℒ v v =
                (2 : K) • bracket ℒ u v := by rw [hsum]; module
            rw [hsub, smul_smul, inv_mul_cancel₀ (NeZero.ne 2), one_smul]
          rw [hpol]
          exact Submodule.smul_mem _ _
            (Submodule.sub_mem _ (Submodule.sub_mem _ huv_sq hu_sq) hv_sq)
    rcases hex_w with ⟨w₀, hw₀1, hw₀_not⟩
    have hxx_not := (odd_bracket_square_unique_of_totalBreadth_two ℒ htot2 hodd_sq
      ha1 hx1 hw₀1 hli12 hw₀_not).2
    have hodd_span : ∀ y ∈ ℒ 1, y ∈ Submodule.span K ({a, x} : Set L) ⊔ centerSubmodule ℒ := by
      intro y hy1
      by_cases hyZ : y ∈ centerSubmodule ℒ
      · exact Submodule.mem_sup_right hyZ
      · by_cases hy_sq : bracket ℒ y y ∈ Submodule.span K ({z₁, z₂} : Set L)
        · have hyx_not : bracket ℒ (y + x) (y + x) ∉ Submodule.span K ({z₁, z₂} : Set L) ∨
              bracket ℒ (y - x) (y - x) ∉ Submodule.span K ({z₁, z₂} : Set L) := by
            by_contra hboth; push Not at hboth
            apply hxx_not
            have hpol : bracket ℒ x x = (2 : K)⁻¹ • (bracket ℒ (y + x) (y + x) +
                bracket ℒ (y - x) (y - x) - (2 : K) • bracket ℒ y y) := by
              have h1 : bracket ℒ (y + x) (y + x) =
                  bracket ℒ y y + (2 : K) • bracket ℒ y x + bracket ℒ x x := by
                simp only [map_add, LinearMap.add_apply, bracket_odd_comm ℒ hx1 hy1]; module
              have h2 : bracket ℒ (y - x) (y - x) =
                  bracket ℒ y y - (2 : K) • bracket ℒ y x + bracket ℒ x x := by
                simp only [map_sub, LinearMap.sub_apply, bracket_odd_comm ℒ hx1 hy1]; module
              have h3 : bracket ℒ (y + x) (y + x) + bracket ℒ (y - x) (y - x) -
                  (2 : K) • bracket ℒ y y = (2 : K) • bracket ℒ x x := by rw [h1, h2]; module
              rw [h3, smul_smul, inv_mul_cancel₀ (NeZero.ne 2), one_smul]
            rw [hpol]
            exact Submodule.smul_mem _ _ (Submodule.sub_mem _
              (Submodule.add_mem _ hboth.1 hboth.2) (Submodule.smul_mem _ _ hy_sq))
          have hx_mem : x ∈ Submodule.span K ({a, x} : Set L) ⊔ centerSubmodule ℒ :=
            Submodule.mem_sup_left (Submodule.subset_span (by simp))
          rcases hyx_not with hplus | hminus
          · have hmem := (odd_bracket_square_unique_of_totalBreadth_two ℒ htot2 hodd_sq
              ha1 hx1 ((ℒ 1).add_mem hy1 hx1) hli12 hplus).1
            rw [show y = (y + x) - x by abel]
            exact Submodule.sub_mem _ hmem hx_mem
          · have hmem := (odd_bracket_square_unique_of_totalBreadth_two ℒ htot2 hodd_sq
              ha1 hx1 ((ℒ 1).sub_mem hy1 hx1) hli12 hminus).1
            rw [show y = (y - x) + x by abel]
            exact Submodule.add_mem _ hmem hx_mem
        · exact (odd_bracket_square_unique_of_totalBreadth_two ℒ htot2 hodd_sq
            ha1 hx1 hy1 hli12 hy_sq).1
    let Z := centerSubmodule ℒ
    have hq0 : (quotSuperdim ℒ Z).1 = 0 := by
      rw [quotSuperdim_fst, Submodule.finrank_eq_zero, eq_bot_iff]
      rintro _ ⟨u, hu, rfl⟩
      exact (Submodule.Quotient.mk_eq_zero Z).mpr (h0_le_Z hu)
    have hq1_le : (quotSuperdim ℒ Z).2 ≤ 2 := by
      rw [quotSuperdim_snd]
      have hmap_le : (ℒ 1).map Z.mkQ ≤ Submodule.span K ({Z.mkQ a, Z.mkQ x} : Set (L ⧸ Z)) := by
        rintro _ ⟨y, hy1, rfl⟩
        rcases Submodule.mem_sup.mp (hodd_span y hy1) with ⟨u, hu, z, hzZ, rfl⟩
        rw [Submodule.mem_span_pair] at hu
        rcases hu with ⟨c₁, c₂, rfl⟩
        have hz0 : Z.mkQ z = 0 := (Submodule.Quotient.mk_eq_zero Z).mpr hzZ
        simp only [map_add, map_smul, hz0, add_zero]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      have hsp2 : Module.finrank K ↥(Submodule.span K ({Z.mkQ a, Z.mkQ x} : Set (L ⧸ Z))) ≤ 2 := by
        have hrg : ({Z.mkQ a, Z.mkQ x} : Set (L ⧸ Z)) =
            Set.range (fun i : Fin 2 ↦ if i = 0 then Z.mkQ a else Z.mkQ x) := by
          ext u; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
          exact ⟨by rintro (rfl | rfl) <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩],
            fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> simp⟩
        rw [hrg]; exact finrank_span_range_le _
      exact (Submodule.finrank_mono hmap_le).trans hsp2
    have hq_ge2 : 2 ≤ (quotSuperdim ℒ Z).1 + (quotSuperdim ℒ Z).2 := by
      rw [quotSuperdim_add_eq_finrank_quotient ℒ (isGradedSubmodule_centerSubmodule ℒ)]
      exact htot2 ▸ th2_6 ℒ (by omega)
    have hq_eq : quotSuperdim ℒ Z = (0, 2) := Prod.ext hq0 (by omega)
    have hder_le3 : Module.finrank K (derivedSubmodule ℒ) ≤ 3 := by
      have hder_le_sp :
          derivedSubmodule ℒ ≤ Submodule.span K ({z₁, z₂, bracket ℒ x x} : Set L) := by
        rw [derivedSubmodule_le_iff]; intro u₀ v₀
        rcases Submodule.mem_sup.mp (hodd_span _ (proj_mem ℒ 1 u₀)) with ⟨ua, hua, zu, hzu, hu_eq⟩
        rcases Submodule.mem_sup.mp (hodd_span _ (proj_mem ℒ 1 v₀)) with ⟨va, hva, zv, hzv, hv_eq⟩
        rw [Submodule.mem_span_pair] at hua hva
        rcases hua with ⟨p₁, q₁, rfl⟩; rcases hva with ⟨p₂, q₂, rfl⟩
        have hbr_eq : bracket ℒ u₀ v₀ =
            (p₁ * p₂) • z₁ + (p₁ * q₂ + q₁ * p₂) • z₂ + (q₁ * q₂) • bracket ℒ x x := by
          rw [← proj_zero_add_proj_one ℒ u₀, ← proj_zero_add_proj_one ℒ v₀, ← hu_eq, ← hv_eq]
          simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
            (mem_centerSubmodule_iff ℒ).mp (h0_le_Z (proj_mem ℒ 0 u₀)),
            (mem_centerSubmodule_iff ℒ).mp hzu,
            bracket_eq_zero_of_mem_center_right ℒ _ (h0_le_Z (proj_mem ℒ 0 v₀)),
            bracket_eq_zero_of_mem_center_right ℒ _ hzv, bracket_odd_comm ℒ hx1 ha1, z₁, z₂]
          module
        rw [hbr_eq]
        exact Submodule.add_mem _ (Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      have hsp3 : Module.finrank K ↥(Submodule.span K ({z₁, z₂, bracket ℒ x x} : Set L)) ≤ 3 := by
        have hrg : ({z₁, z₂, bracket ℒ x x} : Set L) =
            Set.range (fun i : Fin 3 ↦ match i with | 0 => z₁ | 1 => z₂ | 2 => bracket ℒ x x) := by
          ext u; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
          exact ⟨by rintro (rfl | rfl | rfl) <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩],
            fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> simp⟩
        rw [hrg]; exact finrank_span_range_le _
      exact (Submodule.finrank_mono hder_le_sp).trans hsp3
    exact ⟨Prod.ext (by omega) hsdim2, hq_eq⟩

/-- **Proposition 3.5 (`\label{pr3.3}`)**: There is no finite-dimensional nilpotent Lie superalgebra
`(L, ℒ)` with `HasSuperbreadth ℒ 0 2` admitting a maximal abelian graded ideal `A` with
`HasSubSuperbreadth ℒ A 0 0`. -/
theorem not_hasSuperbreadth_zero_two_of_subSuperbreadth_zero {K L : Type*} [Field K]
    [AddCommGroup L] [Module K L] [Module.Finite K L] (ℒ : ZMod 2 → Submodule K L)
    [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ] (hN : IsNilpotent ℒ) {A : Submodule K L}
    (hA : IsMaximalAbelianIdeal ℒ A) :
    ¬ (HasSuperbreadth ℒ 0 2 ∧ HasSubSuperbreadth ℒ A 0 0) := by
  rintro ⟨hb, hsub⟩
  have hCtop := centralizer_eq_top_of_hasSubSuperbreadth_zero ℒ hsub
  have hZtop : centerSubmodule ℒ = ⊤ := by
    rw [← hA.eq_centerSubmodule_of_centralizer_eq_top ℒ hCtop,
      ← centralizerSubmodule_eq_of_hasSuperbreadth_zero_left ℒ hN hb le_rfl hA, hCtop]
  have htot0 : totalBreadth ℒ = 0 := by
    rw [totalBreadth_def, show Set.range (elemBreadth ℒ) = {0} by
      ext n; simp only [Set.mem_range, Set.mem_singleton_iff]
      exact ⟨fun ⟨x, hx⟩ ↦ by rw [← hx, elemBreadth_eq_zero_iff_mem_center, hZtop]; trivial,
        fun hn ↦ ⟨0, by simp [hn, elemBreadth_eq_zero_iff_mem_center]⟩⟩, csSup_singleton]
  have htot2 : totalBreadth ℒ = 2 := by simpa using hb.1
  omega

/-- **Lemma 3.6 (`\label{ll}`)**: If `(L, ℒ)` is a finite-dimensional nilpotent Lie superalgebra
with `HasSuperbreadth ℒ 1 1`, then there exists `x : L` with `HasElemSuperbreadth ℒ x 1 1`. -/
theorem exists_hasElemSuperbreadth_one_one {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
    [Module.Finite K L] (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ]
    [LieSuperalgebra K ℒ] (_hN : IsNilpotent ℒ) (hb : HasSuperbreadth ℒ 1 1) :
    ∃ x : L, HasElemSuperbreadth ℒ x 1 1 := by
  have htot2 : totalBreadth ℒ = 2 := by simpa using hb.1
  have hder0_ne : derivedSubmodule ℒ ⊓ ℒ 0 ≠ ⊥ := fun h ↦
    one_ne_zero (((hasSuperbreadth_iff ℒ).mp hb).2.1.mpr h)
  have hder1_ne : derivedSubmodule ℒ ⊓ ℒ 1 ≠ ⊥ := fun h ↦
    one_ne_zero (((hasSuperbreadth_iff ℒ).mp hb).2.2.mpr h)
  have hex01 : ∃ y₀ ∈ ℒ 0, ∃ y₁ ∈ ℒ 1, bracket ℒ y₀ y₁ ≠ 0 := by
    by_contra hall; push Not at hall
    exact hder1_ne ((bracket_zero_one_eq_zero_of_derived_inf_one_eq_bot ℒ).mpr hall)
  have hex_same : ∃ (i : ZMod 2) (a b : L), a ∈ ℒ i ∧ b ∈ ℒ i ∧ bracket ℒ a b ≠ 0 := by
    by_contra hall; push Not at hall
    exact hder0_ne ((bracket_even_odd_self_eq_zero_of_derived_inf_zero_eq_bot ℒ).mpr
      ⟨fun a ha b hb' ↦ hall 0 a b ha hb', fun a ha b hb' ↦ hall 1 a b ha hb'⟩)
  rcases hex01 with ⟨y₀, hy₀, y₁, hy₁, hy₀y₁_ne⟩
  rcases hex_same with ⟨i₀, a₀, b₀, ha₀, hb₀, ha₀b₀_ne⟩
  rcases exists_elemBreadth_eq_totalBreadth ℒ with ⟨x, hx⟩
  rw [htot2] at hx
  let R (p : ZMod 2) (z : L) : Submodule K L := (LinearMap.range (ad ℒ z)).map (proj ℒ p)
  have hR_inf (z : L) : R 0 z ⊓ R 1 z = ⊥ := eq_bot_iff.mpr fun v ⟨hv0, hv1⟩ ↦ by
    rcases hv0 with ⟨_, _, rfl⟩
    rcases hv1 with ⟨w, _, hw⟩
    have h01 : proj ℒ 0 _ ∈ ℒ 0 ⊓ ℒ 1 := ⟨proj_mem ℒ 0 _, hw ▸ proj_mem ℒ 1 w⟩
    rwa [Superalgebra.inf_eq_bot ℒ] at h01
  have hmake (z : L) (hz : elemBreadth ℒ z = 2) (h0 : R 0 z ≠ ⊥) (h1 : R 1 z ≠ ⊥) :
      HasElemSuperbreadth ℒ z 1 1 :=
    (hasElemSuperbreadth_iff ℒ).mpr ⟨hz, ⟨fun h ↦ by omega, fun h ↦ absurd h h0⟩,
      ⟨fun h ↦ by omega, fun h ↦ absurd h h1⟩⟩
  have hperturb (p q : ZMod 2) (hpq : p + q = 1) (hx_p : R p x = ⊥) {j : ZMod 2} {u v : L}
      (hu : u ∈ ℒ j) (huv_mem : bracket ℒ u v ∈ ℒ p) (huv_ne : bracket ℒ u v ≠ 0) :
      ∃ z : L, HasElemSuperbreadth ℒ z 1 1 := by
    have hpq_cases : (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0) := by
      rcases eq_zero_or_eq_one p with rfl | rfl <;> rcases eq_zero_or_eq_one q with rfl | rfl <;>
        simp_all
    have hp_x (w : L) : proj ℒ p (bracket ℒ x w) = 0 := by
      have hm : proj ℒ p (ad ℒ x w) ∈ (⊥ : Submodule K L) := hx_p ▸ ⟨ad ℒ x w, ⟨w, rfl⟩, rfl⟩
      exact (Submodule.mem_bot K).mp hm
    have hq_x (w : L) : proj ℒ q (bracket ℒ x w) = bracket ℒ x w := by
      have hsum := proj_zero_add_proj_one ℒ (bracket ℒ x w)
      rcases hpq_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (rw [hp_x] at hsum; simpa using hsum)
    have hRp_xu : R p (x + u) ≠ ⊥ := by
      intro hbot
      have hm : proj ℒ p (ad ℒ (x + u) v) ∈ (⊥ : Submodule K L) :=
        hbot ▸ ⟨ad ℒ (x + u) v, ⟨v, rfl⟩, rfl⟩
      have h0 : proj ℒ p (ad ℒ (x + u) v) = 0 := (Submodule.mem_bot K).mp hm
      simp only [ad_apply, map_add, LinearMap.add_apply, hp_x, zero_add,
        proj_of_mem_same ℒ huv_mem] at h0
      exact huv_ne h0
    have hp_u_ne : R p u ≠ ⊥ := by
      intro hbot
      have hm : proj ℒ p (ad ℒ u v) ∈ (⊥ : Submodule K L) := hbot ▸ ⟨ad ℒ u v, ⟨v, rfl⟩, rfl⟩
      have h0 : proj ℒ p (bracket ℒ u v) = 0 := (Submodule.mem_bot K).mp hm
      rw [proj_of_mem_same ℒ huv_mem] at h0
      exact huv_ne h0
    have hfinish_u (hq_u_pos : 1 ≤ Module.finrank K ↥(R q u)) :
        ∃ z : L, HasElemSuperbreadth ℒ z 1 1 := by
      have hp_u_pos : 1 ≤ Module.finrank K ↥(R p u) :=
        Nat.pos_of_ne_zero fun h ↦ hp_u_ne ((Submodule.finrank_eq_zero).mp h)
      have hsum_u := elemBreadth_eq_sum_proj_of_mem_grading ℒ hu
      have hle_u2 := elemBreadth_le_totalBreadth ℒ u
      rw [htot2] at hle_u2
      have hq_u_ne : R q u ≠ ⊥ := fun h ↦ by
        have h0 : Module.finrank K ↥(R q u) = 0 := (Submodule.finrank_eq_zero).mpr h
        omega
      dsimp only [R] at hp_u_pos hq_u_pos
      rcases hpq_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨u, hmake u (by omega) hp_u_ne hq_u_ne⟩
      · exact ⟨u, hmake u (by omega) hq_u_ne hp_u_ne⟩
    by_cases hRq_xu : R q (x + u) = ⊥
    · have hle_u : LinearMap.range (ad ℒ x) ≤ R q u := by
        rintro _ ⟨w, rfl⟩
        change bracket ℒ x w ∈ R q u
        have hm : proj ℒ q (ad ℒ (x + u) w) ∈ (⊥ : Submodule K L) :=
          hRq_xu ▸ ⟨ad ℒ (x + u) w, ⟨w, rfl⟩, rfl⟩
        have h0 : proj ℒ q (bracket ℒ x w) + proj ℒ q (bracket ℒ u w) = 0 := by
          simpa [ad_apply, map_add, LinearMap.add_apply] using (Submodule.mem_bot K).mp hm
        rw [hq_x] at h0
        have heq : bracket ℒ x w = proj ℒ q (bracket ℒ u (-w)) := by
          rw [map_neg, map_neg]; exact eq_neg_of_add_eq_zero_left h0
        rw [heq]; exact ⟨ad ℒ u (-w), ⟨-w, rfl⟩, rfl⟩
      have hq_u_ge : 2 ≤ Module.finrank K ↥(R q u) := hx ▸ Submodule.finrank_mono hle_u
      exact hfinish_u (by omega)
    · by_cases hbr_xu : elemBreadth ℒ (x + u) = 2
      · rcases hpq_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨x + u, hmake (x + u) hbr_xu hRp_xu hRq_xu⟩
        · exact ⟨x + u, hmake (x + u) hbr_xu hRq_xu hRp_xu⟩
      · have hle_xu1 : Module.finrank K ↥(R q (x + u)) ≤ 1 := by
          have h1 : elemBreadth ℒ (x + u) ≤ 1 := by
            have hle2 := elemBreadth_le_totalBreadth ℒ (x + u); omega
          exact (Submodule.finrank_map_le (proj ℒ q) (LinearMap.range (ad ℒ (x + u)))).trans h1
        have hle_sum : LinearMap.range (ad ℒ x) ≤ R q (x + u) ⊔ R q u := by
          rintro _ ⟨w, rfl⟩
          change bracket ℒ x w ∈ R q (x + u) ⊔ R q u
          have heq : bracket ℒ x w =
              proj ℒ q (bracket ℒ (x + u) w) + proj ℒ q (bracket ℒ u (-w)) := by
            simp only [map_add, map_neg, LinearMap.add_apply, hq_x]; abel
          rw [heq]
          exact Submodule.add_mem_sup ⟨ad ℒ (x + u) w, ⟨w, rfl⟩, rfl⟩ ⟨ad ℒ u (-w), ⟨-w, rfl⟩, rfl⟩
        have hfin_sup := Submodule.finrank_sup_add_finrank_inf_eq (R q (x + u)) (R q u)
        have h2_le : 2 ≤ Module.finrank K ↥(R q (x + u)) + Module.finrank K ↥(R q u) := by
          rw [elemBreadth_def] at hx
          have h := hx ▸ Submodule.finrank_mono hle_sum
          omega
        exact hfinish_u (by omega)
  by_cases hx0 : R 0 x = ⊥
  · refine hperturb 0 1 (by decide) hx0 ha₀ ?_ ha₀b₀_ne
    have hsum : i₀ + i₀ = 0 := by rcases eq_zero_or_eq_one i₀ with rfl | rfl <;> decide
    simpa only [hsum] using bracket_mem_grading ha₀ hb₀
  · by_cases hx1 : R 1 x = ⊥
    · refine hperturb 1 0 (by decide) hx1 hy₀ ?_ hy₀y₁_ne
      simpa only [zero_add] using bracket_mem_grading hy₀ hy₁
    · exact ⟨x, hmake x hx hx0 hx1⟩

/-- **Proposition 3.7 (`\label{pr3.6}`, sharpness via Lemma 3.3)**: Over any field of
characteristic `≠ 2`, no finite-dimensional nilpotent Lie superalgebra `(L, ℒ)` has both
`HasSuperbreadth ℒ 1 1` and a maximal abelian graded ideal `A` with `HasSubSuperbreadth ℒ A 0 0`. -/
theorem not_hasSuperbreadth_one_one_of_subSuperbreadth_zero {K L : Type*} [Field K] [NeZero (2 : K)]
    [AddCommGroup L] [Module K L] [Module.Finite K L] (ℒ : ZMod 2 → Submodule K L)
    [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ] (hN : IsNilpotent ℒ) {A : Submodule K L}
    (hA : IsMaximalAbelianIdeal ℒ A) :
    ¬ (HasSuperbreadth ℒ 1 1 ∧ HasSubSuperbreadth ℒ A 0 0) := by
  rintro ⟨hb, hsub⟩
  rcases even_eq_center_and_bracket_even_even_eq_zero ℒ hN hb le_rfl hA hsub with ⟨_, h0Z, _⟩
  have h01 : ∀ x ∈ ℒ 0, ∀ y ∈ ℒ 1, bracket ℒ x y = 0 := fun x hx y _ ↦
    (mem_centerSubmodule_iff ℒ).mp (h0Z ▸ hx).1 y
  have hder1 : derivedSubmodule ℒ ⊓ ℒ 1 = ⊥ :=
    (bracket_zero_one_eq_zero_of_derived_inf_one_eq_bot ℒ).mpr h01
  exact one_ne_zero (((hasSuperbreadth_iff ℒ).mp hb).2.2.mpr hder1)

/-- **Proposition 3.7 (`\label{pr3.6}`)**: Under `HasSuperbreadth ℒ 1 1` and
`HasSubSuperbreadth ℒ A 0 0` over a field of characteristic `≠ 2`, the classification disjunction
holds (vacuously, by `not_hasSuperbreadth_one_one_of_subSuperbreadth_zero`). -/
theorem pr3_6 {K L : Type*} [Field K] [NeZero (2 : K)] [AddCommGroup L] [Module K L]
    [Module.Finite K L] (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ]
    [LieSuperalgebra K ℒ] (hN : IsNilpotent ℒ) {A : Submodule K L}
    (hA : IsMaximalAbelianIdeal ℒ A) (hb : HasSuperbreadth ℒ 1 1)
    (hsub : HasSubSuperbreadth ℒ A 0 0) :
    superdim ℒ (derivedSubmodule ℒ) = (1, 1) ∨
      (superdim ℒ (derivedSubmodule ℒ) = (1, 2) ∧
        quotSuperdim ℒ (centerSubmodule ℒ) = (1, 2) ∧ ∀ w : L, bracket ℒ w w = 0) :=
  False.elim (not_hasSuperbreadth_one_one_of_subSuperbreadth_zero ℒ hN hA ⟨hb, hsub⟩)

private lemma finrank_comap_subtype_eq_of_le {K L : Type*} [DivisionRing K] [AddCommGroup L]
    [Module K L] {Z A : Submodule K L} (hZA : Z ≤ A) :
    Module.finrank K ↥(Z.comap A.subtype) = Module.finrank K Z := by
  have hmap : (Z.comap A.subtype).map A.subtype = Z := by
    rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_of_le_right hZA]
  conv_rhs => rw [← hmap]
  exact (Submodule.equivMapOfInjective A.subtype (Submodule.subtype_injective A)
    (Z.comap A.subtype)).finrank_eq

/-- **Proposition 3.8 (i) (`\label{pro3.8}`)**: If `A` is a maximal abelian graded ideal of a
finite-dimensional nilpotent Lie superalgebra `(L, ℒ)` with `HasSubSuperbreadth ℒ A r₁ s₁`
(`r₁ + s₁ = 1`) and `ker (ad x|_A)` is independent of `x ∈ L \ C_L(A)`, then `A / Z(L)` has
total dimension `1` and `A ⊓ ker (ad z) = Z(L)` for every `z ∈ T_A`. -/
theorem pro3_8_i {K L : Type*} [Field K] [AddCommGroup L] [Module K L] [Module.Finite K L]
    (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]
    (_hN : IsNilpotent ℒ) {A : Submodule K L} (hA : IsMaximalAbelianIdeal ℒ A)
    {r₁ s₁ : ℕ} (hsub : HasSubSuperbreadth ℒ A r₁ s₁) (hrs : r₁ + s₁ = 1)
    (hker : ∀ x ∉ centralizerSubmodule ℒ (A : Set L), ∀ y ∉ centralizerSubmodule ℒ (A : Set L),
      LinearMap.ker ((ad ℒ x).domRestrict A) = LinearMap.ker ((ad ℒ y).domRestrict A)) :
    Module.finrank K (A ⧸ (centerSubmodule ℒ).comap A.subtype) = 1 ∧
      ((quotSuperdim ℒ (centerSubmodule ℒ)).1 - (quotSuperdim ℒ A).1) +
        ((quotSuperdim ℒ (centerSubmodule ℒ)).2 - (quotSuperdim ℒ A).2) = 1 ∧
      ∀ z ∈ unitSubBreadthSet ℒ A, A ⊓ LinearMap.ker (ad ℒ z) = centerSubmodule ℒ := by
  let Z := centerSubmodule ℒ
  let C := centralizerSubmodule ℒ (A : Set L)
  have hZ_le_A : Z ≤ A := hA.centerSubmodule_le ℒ
  have hker_eq_Z : ∀ z ∈ unitSubBreadthSet ℒ A, A ⊓ LinearMap.ker (ad ℒ z) = Z := by
    intro z hz
    have hzC : z ∉ C := fun hzC ↦ by
      have h0 := (subBreadthElem_eq_zero_iff_mem_centralizer ℒ).mpr hzC
      have h1 : subBreadthElem ℒ A z = 1 := hz; omega
    refine le_antisymm ?_ (le_inf hZ_le_A fun c hc ↦ ?_)
    · intro a ⟨haA, hza⟩
      rw [mem_centerSubmodule_iff]; intro y
      have hy_part (i : ZMod 2) : bracket ℒ a (proj ℒ i y) = 0 := by
        by_cases hyiC : proj ℒ i y ∈ C
        · exact bracket_eq_zero_right_of_mem_centralizer ℒ hA.1.isGradedSubmodule hyiC haA
        · have hmem_z : (⟨a, haA⟩ : ↥A) ∈ LinearMap.ker ((ad ℒ z).domRestrict A) :=
            LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp (SetLike.mem_coe.mp hza))
          rw [hker z hzC (proj ℒ i y) hyiC] at hmem_z
          have hyia : bracket ℒ (proj ℒ i y) a = 0 := LinearMap.mem_ker.mp hmem_z
          rcases eq_zero_or_eq_one i with rfl | rfl
          · rw [bracket_skew_of_mem_zero_left ℒ (proj_mem ℒ 0 y) (y := a)] at hyia
            exact neg_eq_zero.mp hyia
          · have h0 : bracket ℒ (proj ℒ 1 y) (proj ℒ 0 a) +
                bracket ℒ (proj ℒ 1 y) (proj ℒ 1 a) = 0 := by
              rw [← map_add, proj_zero_add_proj_one, hyia]
            have hcell0 : bracket ℒ (proj ℒ 1 y) (proj ℒ 0 a) ∈ ℒ 1 := by
              simpa only [show (1 : ZMod 2) + 0 = 1 by decide] using
                bracket_mem_grading (proj_mem ℒ 1 y) (proj_mem ℒ 0 a)
            have hcell1 : bracket ℒ (proj ℒ 1 y) (proj ℒ 1 a) ∈ ℒ 0 := by
              simpa only [show (1 : ZMod 2) + 1 = 0 by decide] using
                bracket_mem_grading (proj_mem ℒ 1 y) (proj_mem ℒ 1 a)
            have hcell1' : bracket ℒ (proj ℒ 1 y) (proj ℒ 0 a) ∈ ℒ ((1 : ZMod 2) + 1) := by
              rw [show (1 : ZMod 2) + 1 = 0 by decide, eq_neg_of_add_eq_zero_left h0]
              exact (ℒ 0).neg_mem hcell1
            have hc0 : bracket ℒ (proj ℒ 1 y) (proj ℒ 0 a) = 0 :=
              eq_zero_of_mem_of_mem_add_one ℒ hcell0 hcell1'
            have hc1 : bracket ℒ (proj ℒ 1 y) (proj ℒ 1 a) = 0 := by rwa [hc0, zero_add] at h0
            rw [← proj_zero_add_proj_one ℒ a, map_add, LinearMap.add_apply,
              (bracket_eq_zero_comm_of_mem ℒ (proj_mem ℒ 1 y) (proj_mem ℒ 0 a)).mp hc0,
              (bracket_eq_zero_comm_of_mem ℒ (proj_mem ℒ 1 y) (proj_mem ℒ 1 a)).mp hc1, add_zero]
      rw [← proj_zero_add_proj_one ℒ y, map_add, hy_part 0, hy_part 1, add_zero]
    · rw [LinearMap.mem_ker, ad_apply, bracket_eq_zero_of_mem_center_right ℒ z hc]
  rcases exists_subBreadthElem_eq_subTotalBreadth ℒ A with ⟨x₀, hx₀⟩
  have hx₀_unit : x₀ ∈ unitSubBreadthSet ℒ A := by rw [mem_unitSubBreadthSet_iff, hx₀, hsub.1, hrs]
  have hker_dom_fin (z : L) : Module.finrank K (LinearMap.ker ((ad ℒ z).domRestrict A)) =
      Module.finrank K ↥(A ⊓ LinearMap.ker (ad ℒ z)) := by
    have hrange : LinearMap.range (A.subtype.domRestrict (LinearMap.ker ((ad ℒ z).domRestrict A))) =
        A ⊓ LinearMap.ker (ad ℒ z) := by
      ext v; simp only [LinearMap.mem_range, LinearMap.domRestrict_apply, Submodule.coe_subtype,
        LinearMap.mem_ker, Submodule.mem_inf, Subtype.exists]
      exact ⟨fun ⟨_, ha, hza, hv⟩ ↦ hv ▸ ⟨ha, hza⟩, fun ⟨hvA, hzv⟩ ↦ ⟨v, hvA, hzv, rfl⟩⟩
    rw [← hrange]
    exact (LinearEquiv.ofInjective _ fun _ _ h ↦ Subtype.ext (Subtype.ext h)).finrank_eq
  have hZA_fin : Module.finrank K (centerSubmodule ℒ) + 1 = Module.finrank K A := by
    have hrk := subBreadthElem_add_finrank_ker_ad_domRestrict ℒ A x₀
    rw [show subBreadthElem ℒ A x₀ = 1 from hx₀_unit, hker_dom_fin x₀, hker_eq_Z x₀ hx₀_unit] at hrk
    dsimp only [Z] at hrk; omega
  have hquot_A_Z : Module.finrank K (A ⧸ (centerSubmodule ℒ).comap A.subtype) = 1 := by
    have hq := Submodule.finrank_quotient_add_finrank ((centerSubmodule ℒ).comap A.subtype)
    have hcf := finrank_comap_subtype_eq_of_le (hA.centerSubmodule_le ℒ); omega
  have hq0_Z := quotSuperdim_fst_add_superdim_fst ℒ (centerSubmodule ℒ)
  have hq0_A := quotSuperdim_fst_add_superdim_fst ℒ A
  have hq1_Z := quotSuperdim_snd_add_superdim_snd ℒ (centerSubmodule ℒ)
  have hq1_A := quotSuperdim_snd_add_superdim_snd ℒ A
  have hs0_le : (superdim ℒ (centerSubmodule ℒ)).1 ≤ (superdim ℒ A).1 :=
    Submodule.finrank_mono (inf_le_inf_right _ (hA.centerSubmodule_le ℒ))
  have hs1_le : (superdim ℒ (centerSubmodule ℒ)).2 ≤ (superdim ℒ A).2 :=
    Submodule.finrank_mono (inf_le_inf_right _ (hA.centerSubmodule_le ℒ))
  have hs_A := superdim_add_eq_finrank ℒ hA.1.isGradedSubmodule
  have hs_Z := superdim_add_eq_finrank ℒ (isGradedSubmodule_centerSubmodule ℒ)
  refine ⟨hquot_A_Z, by omega, hker_eq_Z⟩

private lemma finrank_sup_ker_add_elemBreadth_eq {K L : Type*} [Field K] [AddCommGroup L]
    [Module K L] [Module.Finite K L] (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ]
    [LieSuperalgebra K ℒ] (hN : IsNilpotent ℒ) {A : Submodule K L} (hA : IsMaximalAbelianIdeal ℒ A)
    {r₁ s₁ : ℕ} (hsub : HasSubSuperbreadth ℒ A r₁ s₁) (hrs : r₁ + s₁ = 1)
    (hker : ∀ x ∉ centralizerSubmodule ℒ (A : Set L), ∀ y ∉ centralizerSubmodule ℒ (A : Set L),
      LinearMap.ker ((ad ℒ x).domRestrict A) = LinearMap.ker ((ad ℒ y).domRestrict A))
    {z : L} (hz : z ∈ unitSubBreadthSet ℒ A) :
    Module.finrank K ↥(A ⊔ LinearMap.ker (ad ℒ z)) + elemBreadth ℒ z = Module.finrank K L + 1 := by
  rcases pro3_8_i ℒ hN hA hsub hrs hker with ⟨hq1, _, hinf⟩
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq A (LinearMap.ker (ad ℒ z))
  have hrk := elemBreadth_add_finrank_ker_ad ℒ z
  have hq := Submodule.finrank_quotient_add_finrank ((centerSubmodule ℒ).comap A.subtype)
  have hcomap_fin := finrank_comap_subtype_eq_of_le (hA.centerSubmodule_le ℒ)
  rw [hinf z hz] at hsup; omega

/-- **Proposition 3.8 (ii) (`\label{pro3.8}`)**: Under the hypotheses of Proposition 3.8, if
`C_L(A)` is abelian, then `dim M_z + b(z) = dim L + 1` for every `z ∈ T_A`. -/
theorem pro3_8_ii {K L : Type*} [Field K] [AddCommGroup L] [Module K L] [Module.Finite K L]
    (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]
    (hN : IsNilpotent ℒ) {A : Submodule K L} (hA : IsMaximalAbelianIdeal ℒ A)
    {r₁ s₁ : ℕ} (hsub : HasSubSuperbreadth ℒ A r₁ s₁) (hrs : r₁ + s₁ = 1)
    (hker : ∀ x ∉ centralizerSubmodule ℒ (A : Set L), ∀ y ∉ centralizerSubmodule ℒ (A : Set L),
      LinearMap.ker ((ad ℒ x).domRestrict A) = LinearMap.ker ((ad ℒ y).domRestrict A))
    (hab : IsAbelianSubalgebra ℒ (centralizerSubmodule ℒ (A : Set L)))
    {z : L} (hz : z ∈ unitSubBreadthSet ℒ A) :
    Module.finrank K ↥(centralizerKerSum ℒ A z) + elemBreadth ℒ z = Module.finrank K L + 1 := by
  rw [centralizerKerSum_def, hA.centralizerSubmodule_eq_of_isAbelian ℒ hab]
  exact finrank_sup_ker_add_elemBreadth_eq ℒ hN hA hsub hrs hker hz

/-- **Proposition 3.8 (iii) (`\label{pro3.8}`)**: Under the hypotheses of Proposition 3.8, if
`C_L(A)` is non-abelian, then `dim L < dim M_z + b(z)` for every `z ∈ T_A`. -/
theorem pro3_8_iii {K L : Type*} [Field K] [AddCommGroup L] [Module K L] [Module.Finite K L]
    (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]
    (hN : IsNilpotent ℒ) {A : Submodule K L} (hA : IsMaximalAbelianIdeal ℒ A)
    {r₁ s₁ : ℕ} (hsub : HasSubSuperbreadth ℒ A r₁ s₁) (hrs : r₁ + s₁ = 1)
    (hker : ∀ x ∉ centralizerSubmodule ℒ (A : Set L), ∀ y ∉ centralizerSubmodule ℒ (A : Set L),
      LinearMap.ker ((ad ℒ x).domRestrict A) = LinearMap.ker ((ad ℒ y).domRestrict A))
    (_hnab : ¬ IsAbelianSubalgebra ℒ (centralizerSubmodule ℒ (A : Set L)))
    {z : L} (hz : z ∈ unitSubBreadthSet ℒ A) :
    Module.finrank K L < Module.finrank K ↥(centralizerKerSum ℒ A z) + elemBreadth ℒ z := by
  have hmono : Module.finrank K ↥(A ⊔ LinearMap.ker (ad ℒ z)) ≤
      Module.finrank K ↥(centralizerKerSum ℒ A z) :=
    Submodule.finrank_mono
      (sup_le_sup_right ((isAbelianSubalgebra_iff_le_centralizerSubmodule ℒ).mp hA.2.1) _)
  have heq := finrank_sup_ker_add_elemBreadth_eq ℒ hN hA hsub hrs hker hz; omega
end Papers.arxiv_2209_02507
