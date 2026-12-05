module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Ceballos, David A. Towers, "Abelian
   subalgebras and ideals of maximal dimension in Zinbiel algebras", arXiv:2202.03214,
   https://arxiv.org/abs/2202.03214, DOI: https://doi.org/10.1080/00927872.2022.2134409.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_03214.FiliformClassification
public import Papers.arxiv_2202_03214.TablesDim2to4

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FinCases

/-!
# Filiform Zinbiel Algebras ($n \ge 5$): Repaired Invariants and Low-Dimensional Sharpness

Repaired invariants and maximal-dimension abelian ideal structure for complex $n$-dimensional
($5 \le n$) $1$-filiform Zinbiel algebras (`filiform_alpha_beta_dichotomy`,
`filiform_even_invariants_and_unique_ideal`, `filiform_odd_invariants_and_ideals`), together with
sharpness counterexamples in dimensions $3$ and $4$ (`Z3_2_filiform_three_max_ideals`,
`Z4_5_filiform_not_iso_models`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2202_03214.filiform_alpha_beta_dichotomy`,
  `Papers.arxiv_2202_03214.filiform_even_invariants_and_unique_ideal`,
  `Papers.arxiv_2202_03214.filiform_odd_invariants_and_ideals`
- `Papers.arxiv_2202_03214.Z3_2_filiform_three_max_ideals`,
  `Papers.arxiv_2202_03214.Z4_5_filiform_not_iso_models`

## Source correspondence

- `main.tex` (`arXiv:2202.03214`):
  - Section 4, Proposition and proof citing `[AKO]` Theorem 2.2 (L211–224).
  - Section 5, Table 1 entries $Z_3^2$ and $Z_4^5$ (L246, L267–269).

## Formalization Notes

- At L213, the unamended proposition claims a unique maximal abelian ideal and invariants
  $n - \lfloor (n+1)/2 \rfloor$ or $n - \lfloor (n+1)/2 + 1 \rfloor$. As established via
  `FiliformModelIdeals`, the true invariants for $n \ge 5$ are $n + 1 - \lfloor (n+1)/2 \rfloor$
  for $\mathcal{F}_n^1, \mathcal{F}_n^2$, and for $\mathcal{F}_n^3$ are
  $n - \lfloor (n+1)/2 \rfloor$ when $n$ is even (unique ideal) and
  $n + 1 - \lfloor (n+1)/2 \rfloor$ when $n$ is odd (two distinct maximal abelian ideals).
-/

public section

namespace Papers.arxiv_2202_03214

/-! ### 1. Repaired filiform invariants and maximal abelian ideals ($n \ge 5$) -/

section FiliformInvariants

variable {A : Type*} [AddCommGroup A] [Module ℂ A] [Module.Finite ℂ A]

private theorem exists_unique_ideal_congr {B : Type*} [AddCommGroup B] [Module ℂ B]
    [Module.Finite ℂ B] {Z₁ : ZinbielAlgebra ℂ A} {Z₂ : ZinbielAlgebra ℂ B}
    (e : A ≃ₗ[ℂ] B) (he : IsZinbielHom Z₁.prec Z₂.prec e.toLinearMap) :
    (∃! I : Submodule ℂ A, IsIdeal Z₁ I ∧ IsAbelian Z₁ I ∧ Module.finrank ℂ I = betaInv Z₁) ↔
      (∃! J : Submodule ℂ B,
        IsIdeal Z₂ J ∧ IsAbelian Z₂ J ∧ Module.finrank ℂ J = betaInv Z₂) := by
  have hβ : betaInv Z₁ = betaInv Z₂ := betaInv_congr e he
  have he' : IsZinbielHom Z₂.prec Z₁.prec e.symm.toLinearMap := fun x y ↦ e.injective <| by
    simpa using (he (e.symm x) (e.symm y)).symm
  have hmap_inv : ∀ I : Submodule ℂ A, (I.map e.toLinearMap).map e.symm.toLinearMap = I := by
    intro I; ext x; simp
  have hmap_inv' : ∀ J : Submodule ℂ B, (J.map e.symm.toLinearMap).map e.toLinearMap = J := by
    intro J; ext y; simp
  constructor
  · rintro ⟨I, ⟨hI, habI, hdimI⟩, huniq⟩
    refine ⟨I.map e.toLinearMap, ⟨(isIdeal_map_iff e he I).mpr hI,
      (isAbelian_map_iff e he I).mpr habI, by rw [← (e.submoduleMap I).finrank_eq, hdimI, hβ]⟩, ?_⟩
    rintro J ⟨hJ, habJ, hdimJ⟩
    have hpre : J.map e.symm.toLinearMap = I :=
      huniq _ ⟨(isIdeal_map_iff e.symm he' J).mpr hJ,
        (isAbelian_map_iff e.symm he' J).mpr habJ,
        by rw [← (e.symm.submoduleMap J).finrank_eq, hdimJ, hβ]⟩
    rw [← hmap_inv' J, hpre]
  · rintro ⟨J, ⟨hJ, habJ, hdimJ⟩, huniq⟩
    refine ⟨J.map e.symm.toLinearMap, ⟨(isIdeal_map_iff e.symm he' J).mpr hJ,
      (isAbelian_map_iff e.symm he' J).mpr habJ,
      by rw [← (e.symm.submoduleMap J).finrank_eq, hdimJ, hβ]⟩, ?_⟩
    rintro I ⟨hI, habI, hdimI⟩
    have himg : I.map e.toLinearMap = J :=
      huniq _ ⟨(isIdeal_map_iff e he I).mpr hI,
        (isAbelian_map_iff e he I).mpr habI,
        by rw [← (e.submoduleMap I).finrank_eq, hdimI, hβ]⟩
    rw [← hmap_inv I, himg]

private theorem exists_two_ideals_congr {B : Type*} [AddCommGroup B] [Module ℂ B]
    [Module.Finite ℂ B] {Z₁ : ZinbielAlgebra ℂ A} {Z₂ : ZinbielAlgebra ℂ B}
    (e : A ≃ₗ[ℂ] B) (he : IsZinbielHom Z₁.prec Z₂.prec e.toLinearMap) :
    (∃ I₁ I₂ : Submodule ℂ A, I₁ ≠ I₂ ∧ ∀ I : Submodule ℂ A,
        IsIdeal Z₁ I ∧ IsAbelian Z₁ I ∧ Module.finrank ℂ I = betaInv Z₁ ↔ I = I₁ ∨ I = I₂) ↔
      (∃ J₁ J₂ : Submodule ℂ B, J₁ ≠ J₂ ∧ ∀ J : Submodule ℂ B,
        IsIdeal Z₂ J ∧ IsAbelian Z₂ J ∧ Module.finrank ℂ J = betaInv Z₂ ↔ J = J₁ ∨ J = J₂) := by
  have hβ : betaInv Z₁ = betaInv Z₂ := betaInv_congr e he
  have he' : IsZinbielHom Z₂.prec Z₁.prec e.symm.toLinearMap := fun x y ↦ e.injective <| by
    simpa using (he (e.symm x) (e.symm y)).symm
  have hmap_inv : ∀ I : Submodule ℂ A, (I.map e.toLinearMap).map e.symm.toLinearMap = I := by
    intro I; ext x; simp
  have hmap_inv' : ∀ J : Submodule ℂ B, (J.map e.symm.toLinearMap).map e.toLinearMap = J := by
    intro J; ext y; simp
  constructor
  · rintro ⟨I₁, I₂, hne, hiff⟩
    refine ⟨I₁.map e.toLinearMap, I₂.map e.toLinearMap, ?_, fun J ↦ ?_⟩
    · intro h
      apply hne
      calc I₁ = (I₁.map e.toLinearMap).map e.symm.toLinearMap := (hmap_inv I₁).symm
        _ = (I₂.map e.toLinearMap).map e.symm.toLinearMap := by rw [h]
        _ = I₂ := hmap_inv I₂
    · have h0 := hiff (J.map e.symm.toLinearMap)
      constructor
      · rintro ⟨hJ, habJ, hdimJ⟩
        rcases h0.mp ⟨(isIdeal_map_iff e.symm he' J).mpr hJ,
            (isAbelian_map_iff e.symm he' J).mpr habJ,
            by rw [← (e.symm.submoduleMap J).finrank_eq, hdimJ, hβ]⟩ with h | h
        · left; rw [← hmap_inv' J, h]
        · right; rw [← hmap_inv' J, h]
      · rintro (rfl | rfl)
        · obtain ⟨hI, habI, hdimI⟩ := (hiff I₁).mpr (Or.inl rfl)
          exact ⟨(isIdeal_map_iff e he I₁).mpr hI, (isAbelian_map_iff e he I₁).mpr habI,
            by rw [← (e.submoduleMap I₁).finrank_eq, hdimI, hβ]⟩
        · obtain ⟨hI, habI, hdimI⟩ := (hiff I₂).mpr (Or.inr rfl)
          exact ⟨(isIdeal_map_iff e he I₂).mpr hI, (isAbelian_map_iff e he I₂).mpr habI,
            by rw [← (e.submoduleMap I₂).finrank_eq, hdimI, hβ]⟩
  · rintro ⟨J₁, J₂, hne, hiff⟩
    refine ⟨J₁.map e.symm.toLinearMap, J₂.map e.symm.toLinearMap, ?_, fun I ↦ ?_⟩
    · intro h
      apply hne
      calc J₁ = (J₁.map e.symm.toLinearMap).map e.toLinearMap := (hmap_inv' J₁).symm
        _ = (J₂.map e.symm.toLinearMap).map e.toLinearMap := by rw [h]
        _ = J₂ := hmap_inv' J₂
    · have h0 := hiff (I.map e.toLinearMap)
      constructor
      · rintro ⟨hI, habI, hdimI⟩
        rcases h0.mp ⟨(isIdeal_map_iff e he I).mpr hI,
            (isAbelian_map_iff e he I).mpr habI,
            by rw [← (e.submoduleMap I).finrank_eq, hdimI, hβ]⟩ with h | h
        · left; rw [← hmap_inv I, h]
        · right; rw [← hmap_inv I, h]
      · rintro (rfl | rfl)
        · obtain ⟨hJ, habJ, hdimJ⟩ := (hiff J₁).mpr (Or.inl rfl)
          exact ⟨(isIdeal_map_iff e.symm he' J₁).mpr hJ,
            (isAbelian_map_iff e.symm he' J₁).mpr habJ,
            by rw [← (e.symm.submoduleMap J₁).finrank_eq, hdimJ, hβ]⟩
        · obtain ⟨hJ, habJ, hdimJ⟩ := (hiff J₂).mpr (Or.inr rfl)
          exact ⟨(isIdeal_map_iff e.symm he' J₂).mpr hJ,
            (isAbelian_map_iff e.symm he' J₂).mpr habJ,
            by rw [← (e.symm.submoduleMap J₂).finrank_eq, hdimJ, hβ]⟩

/-- For any `n`-dimensional (`5 ≤ n`) complex $1$-filiform Zinbiel algebra `Z`, `α(Z) = β(Z)`
equals either `n + 1 - ⌊(n + 1) / 2⌋` or `n - ⌊(n + 1) / 2⌋`. -/
theorem filiform_alpha_beta_dichotomy {Z : ZinbielAlgebra ℂ A} (hZ : IsPFiliform Z 1)
    (hn : 5 ≤ Module.finrank ℂ A) :
    alphaInv Z = betaInv Z ∧
      (alphaInv Z = Module.finrank ℂ A + 1 - (Module.finrank ℂ A + 1) / 2 ∨
       alphaInv Z = Module.finrank ℂ A - (Module.finrank ℂ A + 1) / 2) := by
  obtain ⟨e, he | he | he⟩ := filiform_classification_ge_five hZ hn
  · have hα := alphaInv_congr e he
    have hβ := betaInv_congr e he
    obtain ⟨h1, h2, _⟩ := filiformModel1_alpha_beta_unique (n := Module.finrank ℂ A) (by omega)
    exact ⟨by omega, Or.inl (by omega)⟩
  · have hα := alphaInv_congr e he
    have hβ := betaInv_congr e he
    obtain ⟨h1, h2, _⟩ := filiformModel2_alpha_beta_unique (n := Module.finrank ℂ A) (by omega)
    exact ⟨by omega, Or.inl (by omega)⟩
  · have hα := alphaInv_congr e he
    have hβ := betaInv_congr e he
    rcases Nat.even_or_odd (Module.finrank ℂ A) with hev | hod
    · obtain ⟨h1, h2, _⟩ :=
        filiformModel3_even_alpha_beta_unique (n := Module.finrank ℂ A) (by omega) hev
      exact ⟨by omega, Or.inr (by omega)⟩
    · obtain ⟨h1, h2, _⟩ :=
        filiformModel3_odd_alpha_beta_two_ideals (n := Module.finrank ℂ A) (by omega) hod
      exact ⟨by omega, Or.inl (by omega)⟩

/-- For any even-dimensional (`5 ≤ n`) complex $1$-filiform Zinbiel algebra `Z`, `α(Z) = β(Z)`
equals either `n + 1 - ⌊(n + 1) / 2⌋` or `n - ⌊(n + 1) / 2⌋`, and `Z` has a unique abelian ideal
of maximal dimension `β(Z)`. -/
theorem filiform_even_invariants_and_unique_ideal {Z : ZinbielAlgebra ℂ A} (hZ : IsPFiliform Z 1)
    (hn : 5 ≤ Module.finrank ℂ A) (heven : Even (Module.finrank ℂ A)) :
    ((alphaInv Z = Module.finrank ℂ A + 1 - (Module.finrank ℂ A + 1) / 2 ∧
        betaInv Z = Module.finrank ℂ A + 1 - (Module.finrank ℂ A + 1) / 2) ∨
       (alphaInv Z = Module.finrank ℂ A - (Module.finrank ℂ A + 1) / 2 ∧
        betaInv Z = Module.finrank ℂ A - (Module.finrank ℂ A + 1) / 2)) ∧
      ∃! I : Submodule ℂ A, IsIdeal Z I ∧ IsAbelian Z I ∧ Module.finrank ℂ I = betaInv Z := by
  obtain ⟨e, he | he | he⟩ := filiform_classification_ge_five hZ hn
  · have hα := alphaInv_congr e he
    have hβ := betaInv_congr e he
    obtain ⟨h1, h2, h3⟩ := filiformModel1_alpha_beta_unique (n := Module.finrank ℂ A) (by omega)
    exact ⟨Or.inl ⟨by omega, by omega⟩, (exists_unique_ideal_congr e he).mpr h3⟩
  · have hα := alphaInv_congr e he
    have hβ := betaInv_congr e he
    obtain ⟨h1, h2, h3⟩ := filiformModel2_alpha_beta_unique (n := Module.finrank ℂ A) (by omega)
    exact ⟨Or.inl ⟨by omega, by omega⟩, (exists_unique_ideal_congr e he).mpr h3⟩
  · have hα := alphaInv_congr e he
    have hβ := betaInv_congr e he
    obtain ⟨h1, h2, h3⟩ :=
      filiformModel3_even_alpha_beta_unique (n := Module.finrank ℂ A) (by omega) heven
    exact ⟨Or.inr ⟨by omega, by omega⟩, (exists_unique_ideal_congr e he).mpr h3⟩

/-- For any odd-dimensional (`5 ≤ n`) complex $1$-filiform Zinbiel algebra `Z`,
`α(Z) = β(Z) = n + 1 - ⌊(n + 1) / 2⌋`, and `Z` has either a unique maximal abelian ideal or
exactly two distinct maximal abelian ideals. -/
theorem filiform_odd_invariants_and_ideals {Z : ZinbielAlgebra ℂ A} (hZ : IsPFiliform Z 1)
    (hn : 5 ≤ Module.finrank ℂ A) (hodd : Odd (Module.finrank ℂ A)) :
    alphaInv Z = Module.finrank ℂ A + 1 - (Module.finrank ℂ A + 1) / 2 ∧
    betaInv Z = Module.finrank ℂ A + 1 - (Module.finrank ℂ A + 1) / 2 ∧
    ((∃! I : Submodule ℂ A, IsIdeal Z I ∧ IsAbelian Z I ∧ Module.finrank ℂ I = betaInv Z) ∨
     (∃ I₁ I₂ : Submodule ℂ A, I₁ ≠ I₂ ∧ ∀ I : Submodule ℂ A,
       IsIdeal Z I ∧ IsAbelian Z I ∧ Module.finrank ℂ I = betaInv Z ↔ I = I₁ ∨ I = I₂)) := by
  obtain ⟨e, he | he | he⟩ := filiform_classification_ge_five hZ hn
  · have hα := alphaInv_congr e he
    have hβ := betaInv_congr e he
    obtain ⟨h1, h2, h3⟩ := filiformModel1_alpha_beta_unique (n := Module.finrank ℂ A) (by omega)
    exact ⟨by omega, by omega, Or.inl ((exists_unique_ideal_congr e he).mpr h3)⟩
  · have hα := alphaInv_congr e he
    have hβ := betaInv_congr e he
    obtain ⟨h1, h2, h3⟩ := filiformModel2_alpha_beta_unique (n := Module.finrank ℂ A) (by omega)
    exact ⟨by omega, by omega, Or.inl ((exists_unique_ideal_congr e he).mpr h3)⟩
  · have hα := alphaInv_congr e he
    have hβ := betaInv_congr e he
    obtain ⟨h1, h2, h3⟩ :=
      filiformModel3_odd_alpha_beta_two_ideals (n := Module.finrank ℂ A) (by omega) hodd
    exact ⟨by omega, by omega, Or.inr ((exists_two_ideals_congr e he).mpr h3)⟩

end FiliformInvariants

/-! ### 2. Sharpness of $5 \le n$ in low dimensions ($n = 3$ and $n = 4$) -/

section SharpnessLowDim

/-- The 3-dimensional complex algebra `Z3_2` is $1$-filiform with `β(Z3_2) = 2`, and possesses at
least three pairwise distinct $2$-dimensional abelian ideals, showing that `5 ≤ n` is sharp for
the uniqueness/two-ideal dichotomy in odd dimensions. -/
theorem Z3_2_filiform_three_max_ideals :
    IsPFiliform Z3_2 1 ∧
      ∃ I₁ I₂ I₃ : Submodule ℂ (Fin 3 → ℂ),
        I₁ ≠ I₂ ∧ I₁ ≠ I₃ ∧ I₂ ≠ I₃ ∧
        (IsIdeal Z3_2 I₁ ∧ IsAbelian Z3_2 I₁ ∧ Module.finrank ℂ I₁ = betaInv Z3_2) ∧
        (IsIdeal Z3_2 I₂ ∧ IsAbelian Z3_2 I₂ ∧ Module.finrank ℂ I₂ = betaInv Z3_2) ∧
        (IsIdeal Z3_2 I₃ ∧ IsAbelian Z3_2 I₃ ∧ Module.finrank ℂ I₃ = betaInv Z3_2) := by
  have hβ : betaInv Z3_2 = 2 := Z3_2_alpha_beta.2
  have hls2 : lowerSeries Z3_2 2 = Submodule.span ℂ {Pi.single (2 : Fin 3) (1 : ℂ)} := by
    rw [lowerSeries_two]
    refine le_antisymm (mulSubmodule_le_iff.mpr fun x _ y _ ↦ ?_) (Submodule.span_le.mpr ?_)
    · rw [Z3_2_prec_apply]
      have heq : (![0, 0, x 0 * y 1 - x 1 * y 0] : Fin 3 → ℂ) =
          (x 0 * y 1 - x 1 * y 0) • Pi.single (2 : Fin 3) 1 := by
        ext i; fin_cases i <;> simp
      rw [heq]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    · rintro _ rfl
      have h01 : Z3_2.prec (Pi.single 0 1) (Pi.single 1 1) = Pi.single 2 1 := by
        ext i; fin_cases i <;> simp
      rw [← h01]
      exact prec_mem_mulSubmodule Submodule.mem_top Submodule.mem_top
  have hls3 : lowerSeries Z3_2 3 = ⊥ := by
    rw [lowerSeries_succ Z3_2 (by omega), hls2, mulSubmodule_eq_bot_iff]
    intro x _ y hy
    rcases Submodule.mem_span_singleton.mp hy with ⟨c, rfl⟩
    ext i; fin_cases i <;> simp
  have hfil : IsPFiliform Z3_2 1 := by
    rw [isPFiliform_iff, isNilpotent_iff, Module.finrank_fin_fun ℂ]
    refine ⟨⟨3, by omega, hls3⟩, Or.inl (by omega), fun i hi2 hi3 ↦ ?_⟩
    rcases eq_or_lt_of_le hi2 with rfl | hi3'
    · have hne : (Pi.single (2 : Fin 3) (1 : ℂ) : Fin 3 → ℂ) ≠ 0 := fun h ↦ by
        have := congrFun h 2; simp at this
      rw [hls2, finrank_span_singleton hne]
    · have hieq : i = 3 := by omega
      subst hieq
      rw [hls3, finrank_bot]
  let e₀ : Fin 3 → ℂ := Pi.single 0 1
  let e₁ : Fin 3 → ℂ := Pi.single 1 1
  let e₂ : Fin 3 → ℂ := Pi.single 2 1
  let v₁ : Fin 2 → (Fin 3 → ℂ) := ![e₀, e₂]
  let v₂ : Fin 2 → (Fin 3 → ℂ) := ![e₁, e₂]
  let v₃ : Fin 2 → (Fin 3 → ℂ) := ![e₀ + e₁, e₂]
  let I₁ := Submodule.span ℂ (Set.range v₁)
  let I₂ := Submodule.span ℂ (Set.range v₂)
  let I₃ := Submodule.span ℂ (Set.range v₃)
  have hmk : ∀ (v : Fin 2 → (Fin 3 → ℂ)) (p : Fin 2 → Fin 3),
      (∀ i, v i (p i) ≠ 0) → (∀ i j, j < i → v i (p j) = 0) →
      (∀ a b : Fin 2, Z3_2.prec (v a) (v b) = 0) →
      e₂ ∈ Submodule.span ℂ (Set.range v) →
      IsIdeal Z3_2 (Submodule.span ℂ (Set.range v)) ∧
        IsAbelian Z3_2 (Submodule.span ℂ (Set.range v)) ∧
        Module.finrank ℂ (Submodule.span ℂ (Set.range v)) = betaInv Z3_2 := by
    intro v p hdiag hbelow hab he2_mem
    refine ⟨isIdeal_iff.mpr fun x _ y ↦ ?_, (isAbelian_span_range_iff v).mpr hab, ?_⟩
    · refine ⟨?_, ?_⟩ <;> rw [Z3_2_prec_apply]
      · have heq : (![0, 0, x 0 * y 1 - x 1 * y 0] : Fin 3 → ℂ) =
            (x 0 * y 1 - x 1 * y 0) • e₂ := by ext i; fin_cases i <;> simp [e₂]
        rw [heq]; exact Submodule.smul_mem _ _ he2_mem
      · have heq : (![0, 0, y 0 * x 1 - y 1 * x 0] : Fin 3 → ℂ) =
            (y 0 * x 1 - y 1 * x 0) • e₂ := by ext i; fin_cases i <;> simp [e₂]
        rw [heq]; exact Submodule.smul_mem _ _ he2_mem
    · rw [finrank_span_range_eq_of_tri v p hdiag hbelow, hβ]
  have hI₁ : IsIdeal Z3_2 I₁ ∧ IsAbelian Z3_2 I₁ ∧ Module.finrank ℂ I₁ = betaInv Z3_2 :=
    hmk v₁ ![0, 2] (fun i ↦ by fin_cases i <;> simp [v₁, e₀, e₂])
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [v₁, e₀, e₂])
      (fun a b ↦ by fin_cases a <;> fin_cases b <;> ext i <;> fin_cases i <;> simp [v₁, e₀, e₂])
      (Submodule.subset_span ⟨1, rfl⟩)
  have hI₂ : IsIdeal Z3_2 I₂ ∧ IsAbelian Z3_2 I₂ ∧ Module.finrank ℂ I₂ = betaInv Z3_2 :=
    hmk v₂ ![1, 2] (fun i ↦ by fin_cases i <;> simp [v₂, e₁, e₂])
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [v₂, e₁, e₂])
      (fun a b ↦ by fin_cases a <;> fin_cases b <;> ext i <;> fin_cases i <;> simp [v₂, e₁, e₂])
      (Submodule.subset_span ⟨1, rfl⟩)
  have hI₃ : IsIdeal Z3_2 I₃ ∧ IsAbelian Z3_2 I₃ ∧ Module.finrank ℂ I₃ = betaInv Z3_2 :=
    hmk v₃ ![0, 2] (fun i ↦ by fin_cases i <;> simp [v₃, e₀, e₁, e₂])
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [v₃, e₀, e₁, e₂])
      (fun a b ↦ by
        fin_cases a <;> fin_cases b <;> ext i <;> fin_cases i <;> simp [v₃, e₀, e₁, e₂])
      (Submodule.subset_span ⟨1, rfl⟩)
  have h12 : I₁ ≠ I₂ := by
    intro heq
    have hm : e₀ ∈ I₂ := heq ▸ Submodule.subset_span ⟨0, rfl⟩
    have hzero : ∀ x ∈ I₂, x 0 = 0 := by
      intro x hx
      refine Submodule.span_induction (p := fun y _ ↦ y 0 = 0) ?_ rfl
        (fun a b _ _ ha hb ↦ by simp [ha, hb]) (fun r a _ ha ↦ by simp [ha]) hx
      rintro _ ⟨i, rfl⟩; fin_cases i <;> simp [v₂, e₁, e₂]
    have h0 := hzero e₀ hm
    simp [e₀] at h0
  have h13 : I₁ ≠ I₃ := by
    intro heq
    have hm : e₀ + e₁ ∈ I₁ := heq.symm ▸ Submodule.subset_span ⟨0, rfl⟩
    have hzero : ∀ x ∈ I₁, x 1 = 0 := by
      intro x hx
      refine Submodule.span_induction (p := fun y _ ↦ y 1 = 0) ?_ rfl
        (fun a b _ _ ha hb ↦ by simp [ha, hb]) (fun r a _ ha ↦ by simp [ha]) hx
      rintro _ ⟨i, rfl⟩; fin_cases i <;> simp [v₁, e₀, e₂]
    have h0 := hzero (e₀ + e₁) hm
    simp [e₀, e₁] at h0
  have h23 : I₂ ≠ I₃ := by
    intro heq
    have hm : e₀ + e₁ ∈ I₂ := heq.symm ▸ Submodule.subset_span ⟨0, rfl⟩
    have hzero : ∀ x ∈ I₂, x 0 = 0 := by
      intro x hx
      refine Submodule.span_induction (p := fun y _ ↦ y 0 = 0) ?_ rfl
        (fun a b _ _ ha hb ↦ by simp [ha, hb]) (fun r a _ ha ↦ by simp [ha]) hx
      rintro _ ⟨i, rfl⟩; fin_cases i <;> simp [v₂, e₁, e₂]
    have h0 := hzero (e₀ + e₁) hm
    simp [e₀, e₁] at h0
  exact ⟨hfil, I₁, I₂, I₃, h12, h13, h23, hI₁, hI₂, hI₃⟩

/-- The 4-dimensional complex algebra `Z4_5` is $1$-filiform, yet not isomorphic to
`filiformModel1 ℂ 4`, `filiformModel2 ℂ 4`, or `filiformModel3 ℂ 4`, showing that `5 ≤ n` is
sharp for the filiform classification. -/
theorem Z4_5_filiform_not_iso_models :
    IsPFiliform Z4_5 1 ∧
      ¬ (∃ e : (Fin 4 → ℂ) ≃ₗ[ℂ] (Fin 4 → ℂ),
          IsZinbielHom Z4_5.prec (filiformModel1 ℂ 4 (by decide)).prec e.toLinearMap ∨
          IsZinbielHom Z4_5.prec (filiformModel2 ℂ 4 (by decide)).prec e.toLinearMap ∨
          IsZinbielHom Z4_5.prec (filiformModel3 ℂ 4 (by decide)).prec e.toLinearMap) := by
  have hls2 : lowerSeries Z4_5 2 =
      Submodule.span ℂ {x : Fin 4 → ℂ | ∃ j : Fin 4, 2 ≤ j.1 ∧ j.1 < 4 ∧ x = Pi.single j 1} := by
    rw [lowerSeries_two]
    refine le_antisymm (mulSubmodule_le_iff.mpr fun x _ y _ ↦ ?_) (Submodule.span_le.mpr ?_)
    · rw [mem_span_piSingle_Ico_iff]
      intro j hj
      rw [Z4_5_prec_apply]
      fin_cases j
      · simp
      · simp
      · exfalso; exact hj ⟨by decide, by decide⟩
      · exfalso; exact hj ⟨by decide, by decide⟩
    · rintro _ ⟨j, hj2, _, rfl⟩
      fin_cases j <;> dsimp only at hj2 ⊢
      · omega
      · omega
      · change (Pi.single (2 : Fin 4) (1 : ℂ) : Fin 4 → ℂ) ∈ mulSubmodule Z4_5 ⊤ ⊤
        have h01 : Z4_5.prec (Pi.single 0 1) (Pi.single 1 1) = Pi.single 2 1 := by
          ext i; fin_cases i <;> simp
        rw [← h01]
        exact prec_mem_mulSubmodule Submodule.mem_top Submodule.mem_top
      · change (Pi.single (3 : Fin 4) (1 : ℂ) : Fin 4 → ℂ) ∈ mulSubmodule Z4_5 ⊤ ⊤
        have h11 : Z4_5.prec (Pi.single 1 1) (Pi.single 1 1) = Pi.single 3 1 := by
          ext i; fin_cases i <;> simp
        rw [← h11]
        exact prec_mem_mulSubmodule Submodule.mem_top Submodule.mem_top
  have hls3 : lowerSeries Z4_5 3 =
      Submodule.span ℂ {x : Fin 4 → ℂ | ∃ j : Fin 4, 3 ≤ j.1 ∧ j.1 < 4 ∧ x = Pi.single j 1} := by
    rw [lowerSeries_succ Z4_5 (by omega), hls2]
    refine le_antisymm (mulSubmodule_le_iff.mpr fun x _ y hy ↦ ?_) (Submodule.span_le.mpr ?_)
    · rw [mem_span_piSingle_Ico_iff] at hy ⊢
      intro j hj
      rw [Z4_5_prec_apply]
      have hy0 : y 0 = 0 := hy 0 (by simp)
      have hy1 : y 1 = 0 := hy 1 (by simp)
      fin_cases j
      · simp
      · simp
      · simp [hy0, hy1]
      · exfalso; exact hj ⟨by decide, by decide⟩
    · rintro _ ⟨j, hj3, _, rfl⟩
      have hjeq : j = 3 := Fin.ext (by omega)
      subst hjeq
      have h02 : Z4_5.prec (Pi.single 0 1) (Pi.single 2 1) = Pi.single 3 1 := by
        ext i; fin_cases i <;> simp
      rw [← h02]
      exact prec_mem_mulSubmodule Submodule.mem_top
        (Submodule.subset_span ⟨2, by decide, by decide, rfl⟩)
  have hls4 : lowerSeries Z4_5 4 = ⊥ := by
    rw [lowerSeries_succ Z4_5 (by omega), hls3, mulSubmodule_eq_bot_iff]
    intro x _ y hy
    rw [mem_span_piSingle_Ico_iff] at hy
    have hy0 : y 0 = 0 := hy 0 (by simp)
    have hy1 : y 1 = 0 := hy 1 (by simp)
    have hy2 : y 2 = 0 := hy 2 (by simp)
    ext i; fin_cases i <;> simp [hy0, hy1, hy2]
  have hfil : IsPFiliform Z4_5 1 := by
    rw [isPFiliform_iff, isNilpotent_iff, Module.finrank_fin_fun ℂ]
    refine ⟨⟨4, by omega, hls4⟩, Or.inl (by omega), fun i hi2 hi4 ↦ ?_⟩
    rcases eq_or_lt_of_le hi2 with rfl | hi3
    · rw [hls2, finrank_span_piSingle_Ico ℂ (a := 2) (b := 4) le_rfl]
    · rcases eq_or_lt_of_le (by omega : 3 ≤ i) with rfl | hi4'
      · rw [hls3, finrank_span_piSingle_Ico ℂ (a := 3) (b := 4) le_rfl]
      · have hieq : i = 4 := by omega
        subst hieq
        rw [hls4, finrank_bot]
  refine ⟨hfil, ?_⟩
  rintro ⟨e, he | he | he⟩
  · have hα := alphaInv_congr e he
    have hαZ : alphaInv Z4_5 = 2 := Z4_5_alpha_beta.1
    obtain ⟨h1, _, _⟩ := filiformModel1_alpha_beta_unique (n := 4) (by decide)
    omega
  · have hα := alphaInv_congr e he
    have hαZ : alphaInv Z4_5 = 2 := Z4_5_alpha_beta.1
    obtain ⟨h1, _, _⟩ := filiformModel2_alpha_beta_unique (n := 4) (by decide)
    omega
  · have hla := finrank_leftAnnihilator_congr e he
    rw [finrank_leftAnnihilator_filiformModel3 (n := 4) (by decide)] at hla
    let S : Set (Fin 4 → ℂ) := {Pi.single (2 : Fin 4) 1, Pi.single (3 : Fin 4) 1}
    have hle : Submodule.span ℂ S ≤ leftAnnihilator Z4_5 := by
      rw [Submodule.span_le]
      rintro _ (rfl | rfl) <;> rw [SetLike.mem_coe, mem_leftAnnihilator_iff] <;>
        intro y <;> ext i <;> fin_cases i <;> simp
    have hdim2 : Module.finrank ℂ (Submodule.span ℂ S) = 2 := by
      have hrng : Set.range (fun a : Fin 2 ↦ (Pi.single (![2, 3] a : Fin 4) (1 : ℂ) : Fin 4 → ℂ)) =
          S := by
        ext x; simp only [S, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨a, rfl⟩; fin_cases a <;> simp
        · rintro (rfl | rfl)
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
      rw [← hrng]
      exact finrank_span_range_eq_of_tri _ ![2, 3] (fun a ↦ by fin_cases a <;> simp)
        (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all)
    have hge2 : 2 ≤ Module.finrank ℂ (leftAnnihilator Z4_5) :=
      hdim2 ▸ Submodule.finrank_mono hle
    omega

end SharpnessLowDim

end Papers.arxiv_2202_03214
