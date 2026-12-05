module

/- Source paper attribution (adapted work): Taras Radul, "Some remarks on characterization of
t-normed integrals on compacta", arXiv:2208.07152 (https://arxiv.org/abs/2208.07152).
Copyright © 2022 Taras Radul, licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0, https://creativecommons.org/licenses/by/4.0/,
https://creativecommons.org/licenses/by/4.0/legalcode); provided without warranties (Section 5 of
CC BY 4.0). Modified/adapted as an AI-generated Lean 4 formalization; no endorsement by the
author or arXiv is implied. -/

public import Papers.arxiv_2208_07152.Characterization

import Mathlib.Data.Fin.Tuple.Sort

/-!
# Finite Characterization of t-Normed Integrals and Monotonicity on Compacta

This module proves the Section 4 finite-space characterization of t-normed and Sugeno integrals
(Grabisch's theorem and its extension to continuous t-norms) together with the Section 5 finite
comonotone-maxitivity-implies-monotonicity theorem, the open monotonicity problem on general
compact Hausdorff spaces, and concrete non-vacuity witnesses on `Fin 3`.

## Main declarations

- `Papers.«arxiv-2208.07152».monotone_of_comonotoneMaxitive_fin`,
  `Papers.«arxiv-2208.07152».monotone_of_comonotoneMaxitive_fun_finite`,
  `Papers.«arxiv-2208.07152».monotone_of_isComonotoneMaxitive_finite`: every comonotonically
  maxitive functional on a finite discrete space is globally monotone (`\label{finite1}`).
- `Papers.«arxiv-2208.07152».tNormIntegral_finite_characterization`,
  `Papers.«arxiv-2208.07152».tNormIntegral_fin_characterization`,
  `Papers.«arxiv-2208.07152».sugenoIntegral_finite_characterization`: characterization of t-normed
  and Sugeno integrals on finite spaces via normalization, comonotone maxitivity, and
  homogeneity on characteristic functions `charFun A` (`\label{finite}`).
- `Papers.«arxiv-2208.07152».ComonotonicallyMaxitiveImpliesMonotone`: the Section 5 open problem
  asking whether every comonotonically maxitive functional on $C(X, I)$ for a compact $T_2$ space
  $X$ is monotone (`line 332`).
- `Papers.«arxiv-2208.07152».comonotoneMaxitive_monotone_of_finite`,
  `Papers.«arxiv-2208.07152».comonotoneMaxitive_monotone_of_inClassB`: positive special cases of
  `Papers.«arxiv-2208.07152».ComonotonicallyMaxitiveImpliesMonotone`.
- `Papers.«arxiv-2208.07152».tNormIntegral_finite_characterization_witness_fin3`: concrete
  non-vacuity witness on `Fin 3` using `TNorm.product` and Dirac capacities at $0$ and $1$.

## Source correspondence

From `main.tex` (`arXiv:2208.07152`):

- Section 4 (`lines 234–242`) & Theorem `\label{finite}` (`lines 246–255`):
  `Papers.«arxiv-2208.07152».sugenoIntegral_finite_characterization`,
  `Papers.«arxiv-2208.07152».tNormIntegral_finite_characterization`,
  `Papers.«arxiv-2208.07152».tNormIntegral_fin_characterization`
- Theorem `\label{finite1}` (`lines 317–328`):
  `Papers.«arxiv-2208.07152».monotone_of_comonotoneMaxitive_fin`,
  `Papers.«arxiv-2208.07152».monotone_of_comonotoneMaxitive_fun_finite`,
  `Papers.«arxiv-2208.07152».monotone_of_isComonotoneMaxitive_finite`
- Problem (`line 332`):
  `Papers.«arxiv-2208.07152».ComonotonicallyMaxitiveImpliesMonotone`,
  `Papers.«arxiv-2208.07152».comonotoneMaxitive_monotone_of_finite`,
  `Papers.«arxiv-2208.07152».comonotoneMaxitive_monotone_of_inClassB`
-/

public section

namespace Papers.arxiv_2208_07152

open Set TopologicalSpace unitInterval
open scoped Topology unitInterval

/-! ### Comonotone maxitivity implies monotonicity on finite sets -/

section FiniteMonotonicity

private def chainStep {n : ℕ} (k : Fin n) (f : Fin n → I) : Fin n → I :=
  fun j ↦ if j < k then f j else max (f k) (f j)

private lemma le_chainStep {n : ℕ} (k : Fin n) (f : Fin n → I) : f ≤ chainStep k f := fun j ↦ by
  dsimp [chainStep]
  split_ifs
  · exact le_rfl
  · exact le_max_right _ _

private lemma chainStep_le {n : ℕ} (k : Fin n) {f φ : Fin n → I} (hfφ : f ≤ φ)
    (hφ : Monotone φ) : chainStep k f ≤ φ := fun j ↦ by
  dsimp [chainStep]
  split_ifs with hjk
  · exact hfφ j
  · exact max_le ((hfφ k).trans (hφ (not_lt.mp hjk))) (hfφ j)

private lemma chainStep_comonotone {n : ℕ} (k : Fin n) {f : Fin n → I}
    (hf_prefix : ∀ i j : Fin n, i < k → i ≤ j → f i ≤ f j) :
    FunComonotone f (chainStep k f) := by
  rw [FunComonotone.iff_lt_imp_le]
  intro x₁ x₂ hlt
  dsimp [chainStep]
  split_ifs with hx₁ hx₂ hx₂
  · exact hlt.le
  · exact (hf_prefix x₁ k hx₁ hx₁.le).trans (le_max_left _ _)
  · exact absurd (hf_prefix x₂ x₁ hx₂ (hx₂.trans_le (not_lt.mp hx₁)).le) hlt.not_ge
  · exact max_le_max le_rfl hlt.le

private lemma chainStep_prefix_succ {n : ℕ} (k : Fin n) {f : Fin n → I}
    (hf_prefix : ∀ i j : Fin n, i < k → i ≤ j → f i ≤ f j) :
    ∀ i j : Fin n, i ≤ k → i ≤ j → chainStep k f i ≤ chainStep k f j := by
  intro i j hik hij
  dsimp [chainStep]
  split_ifs with hi hj hj
  · exact hf_prefix i j hi hij
  · exact (hf_prefix i k hi hik).trans (le_max_left _ _)
  · exact absurd (hj.trans_le (le_trans (not_lt.mp hi) hij)) (lt_irrefl j)
  · have hik_eq : i = k := le_antisymm hik (not_lt.mp hi)
    rw [hik_eq, max_self]
    exact le_max_left _ _

private lemma chainStep_mono_ind {n : ℕ} {μ : (Fin n → I) → I}
    (hμ : ∀ ⦃φ ψ : Fin n → I⦄, FunComonotone φ ψ → μ (φ ⊔ ψ) = μ φ ⊔ μ ψ)
    {φ : Fin n → I} (hφ : Monotone φ) :
    ∀ (m : ℕ), m ≤ n → ∀ (f : Fin n → I), f ≤ φ →
      (∀ i j : Fin n, (i : ℕ) < n - m → i ≤ j → f i ≤ f j) → μ f ≤ μ φ := by
  intro m
  induction m with
  | zero =>
    intro _ f hfφ hf_mono
    have hf_monotone : Monotone f := fun i j hij ↦ hf_mono i j (by simp) hij
    have hf_com : FunComonotone f φ := by
      rw [FunComonotone.iff_lt_imp_le]
      intro x₁ x₂ hlt
      have hx_lt : x₁ < x₂ := lt_of_not_ge fun hge ↦ hlt.not_ge (hf_monotone hge)
      exact hφ hx_lt.le
    calc
      μ f ≤ μ f ⊔ μ φ := le_sup_left
      _ = μ (f ⊔ φ) := (hμ hf_com).symm
      _ = μ φ := congrArg μ (sup_eq_right.mpr hfφ)
  | succ m ih =>
    intro hm f hfφ hf_prefix
    let k : Fin n := ⟨n - (m + 1), by omega⟩
    have hk_val : (k : ℕ) = n - (m + 1) := rfl
    have hf_prefix' : ∀ i j : Fin n, i < k → i ≤ j → f i ≤ f j :=
      fun i j hi hij ↦ hf_prefix i j (by simpa [Fin.lt_def, hk_val] using hi) hij
    let f' : Fin n → I := chainStep k f
    have hle : f ≤ f' := le_chainStep k f
    have hcom : FunComonotone f f' := chainStep_comonotone k hf_prefix'
    have hμ_step : μ f ≤ μ f' := by
      calc
        μ f ≤ μ f ⊔ μ f' := le_sup_left
        _ = μ (f ⊔ f') := (hμ hcom).symm
        _ = μ f' := congrArg μ (sup_eq_right.mpr hle)
    have hf'_prefix : ∀ i j : Fin n, (i : ℕ) < n - m → i ≤ j → f' i ≤ f' j := by
      intro i j hi hij
      have hik : i ≤ k := by
        rw [Fin.le_def, hk_val]
        omega
      exact chainStep_prefix_succ k hf_prefix' i j hik hij
    exact hμ_step.trans (ih (by omega) f' (chainStep_le k hfφ hφ) hf'_prefix)

private lemma comonotone_comp_equiv {α β : Type*} (e : α ≃ β) {μ : (β → I) → I}
    (hμ : ∀ ⦃φ ψ : β → I⦄, FunComonotone φ ψ → μ (φ ⊔ ψ) = μ φ ⊔ μ ψ) :
    ∀ ⦃f g : α → I⦄, FunComonotone f g →
      μ (f ∘ e.symm) ⊔ μ (g ∘ e.symm) = μ ((f ⊔ g) ∘ e.symm) := by
  intro f g hfg
  have hcom : FunComonotone (f ∘ e.symm) (g ∘ e.symm) :=
    fun x₁ x₂ ↦ hfg (e.symm x₁) (e.symm x₂)
  exact (hμ hcom).symm

/-- Comonotone maxitivity implies monotonicity on `Fin n → I`. -/
theorem monotone_of_comonotoneMaxitive_fin {n : ℕ} {μ : (Fin n → I) → I}
    (hμ : ∀ ⦃φ ψ : Fin n → I⦄, FunComonotone φ ψ → μ (φ ⊔ ψ) = μ φ ⊔ μ ψ) :
    Monotone μ := by
  intro ψ φ hψφ
  let perm : Equiv.Perm (Fin n) := Tuple.sort φ
  let μ' : (Fin n → I) → I := fun g ↦ μ (g ∘ perm.symm)
  have hμ' : ∀ ⦃f g : Fin n → I⦄, FunComonotone f g → μ' (f ⊔ g) = μ' f ⊔ μ' g :=
    fun _ _ hfg ↦ (comonotone_comp_equiv perm hμ hfg).symm
  have h_le : μ' (ψ ∘ perm) ≤ μ' (φ ∘ perm) :=
    chainStep_mono_ind hμ' (Tuple.monotone_sort φ) n le_rfl (ψ ∘ perm)
      (fun i ↦ hψφ (perm i)) (fun i _ hi _ ↦ by simp at hi)
  have hψ_id : (ψ ∘ perm) ∘ perm.symm = ψ := by ext i; simp
  have hφ_id : (φ ∘ perm) ∘ perm.symm = φ := by ext i; simp
  simpa [μ', hψ_id, hφ_id] using h_le

/-- Comonotone maxitivity implies monotonicity on `X → I` for any finite type `X`. -/
theorem monotone_of_comonotoneMaxitive_fun_finite {X : Type*} [Finite X] {μ : (X → I) → I}
    (hμ : ∀ ⦃φ ψ : X → I⦄, FunComonotone φ ψ → μ (φ ⊔ ψ) = μ φ ⊔ μ ψ) :
    Monotone μ := by
  cases nonempty_fintype X with
  | intro hfin =>
    intro ψ φ hψφ
    let e : Fin (Fintype.card X) ≃ X := (Fintype.equivFin X).symm
    let μ' : (Fin (Fintype.card X) → I) → I := fun g ↦ μ (g ∘ e.symm)
    have hμ' : ∀ ⦃f g : Fin (Fintype.card X) → I⦄,
        FunComonotone f g → μ' (f ⊔ g) = μ' f ⊔ μ' g :=
      fun _ _ hfg ↦ (comonotone_comp_equiv e hμ hfg).symm
    have h_le : μ' (ψ ∘ e) ≤ μ' (φ ∘ e) :=
      monotone_of_comonotoneMaxitive_fin hμ' fun i ↦ hψφ (e i)
    have hψ_id : (ψ ∘ e) ∘ e.symm = ψ := by ext x; simp
    have hφ_id : (φ ∘ e) ∘ e.symm = φ := by ext x; simp
    simpa [μ', hψ_id, hφ_id] using h_le

/-- Every comonotonically maxitive functional on $C(X, I)$ for a finite $T_2$ space $X$ is
monotone. -/
theorem monotone_of_isComonotoneMaxitive_finite {X : Type*} [Finite X] [TopologicalSpace X]
    [T2Space X] {μ : C(X, I) → I} (hμ : IsComonotoneMaxitive μ) : Monotone μ := by
  let μ' : (X → I) → I := fun f ↦ μ ⟨f, continuous_of_discreteTopology⟩
  have hμ' : ∀ ⦃f g : X → I⦄, FunComonotone f g → μ' (f ⊔ g) = μ' f ⊔ μ' g := fun f g hfg ↦
    hμ (φ := ⟨f, continuous_of_discreteTopology⟩) (ψ := ⟨g, continuous_of_discreteTopology⟩) hfg
  exact fun φ ψ hφψ ↦ monotone_of_comonotoneMaxitive_fun_finite hμ' hφψ

end FiniteMonotonicity

/-! ### Finite characterization of t-normed integrals -/

section FiniteCharacterization

private lemma charFun_univ {X : Type*} : charFun (univ : Set X) = fun _ ↦ 1 := by
  classical ext x; simp

private lemma charFun_empty {X : Type*} : charFun (∅ : Set X) = fun _ ↦ 0 := by
  classical ext x; simp

private lemma charFun_mono {X : Type*} {A B : Set X} (hAB : A ⊆ B) : charFun A ≤ charFun B := by
  classical intro x; simp only [charFun_apply]
  split_ifs with hxA hxB hxB
  exacts [le_rfl, absurd (hAB hxA) hxB, nonneg', le_rfl]

private noncomputable def capacityOfFinite {X : Type*} [Finite X] [TopologicalSpace X]
    [T2Space X] (μ : (X → I) → I) (h1 : μ (fun _ ↦ 1) = 1)
    (hsup : ∀ ⦃φ ψ : X → I⦄, FunComonotone φ ψ → μ (φ ⊔ ψ) = μ φ ⊔ μ ψ)
    (hbot : μ (fun _ ↦ 0) = 0) : USCCapacity X where
  toFun F := μ (charFun (F : Set X))
  map_top' := by simpa [charFun_univ] using h1
  map_bot' := by simpa [Closeds.coe_bot, charFun_empty] using hbot
  mono' _ _ hFG := monotone_of_comonotoneMaxitive_fun_finite hsup (charFun_mono hFG)
  upperSemicontinuous' F a hF :=
    ⟨⟨(F : Set X), isOpen_discrete _⟩, subset_rfl, fun B hB ↦
      (monotone_of_comonotoneMaxitive_fun_finite hsup (charFun_mono hB)).trans_lt hF⟩

private noncomputable def finTerm (T : TNorm) {X : Type*} (φ : X → I) (t : I) : X → I :=
  fun x ↦ T t (charFun {y : X | t ≤ φ y} x)

private lemma finTerm_eq (T : TNorm) {X : Type*} (φ : X → I) (t : I) :
    finTerm T φ t = fun x ↦ T t (charFun {y : X | t ≤ φ y} x) := rfl

private lemma finTerm_apply {X : Type*} (T : TNorm) (φ : X → I) (t : I) (x : X)
    [Decidable (t ≤ φ x)] : finTerm T φ t x = if t ≤ φ x then t else 0 := by
  classical simp only [finTerm, charFun_apply, mem_ofPred_eq]
  split_ifs; exacts [T.one_right t, T.zero_right t]

private lemma finTerm_le {X : Type*} (T : TNorm) (φ : X → I) (t : I) : finTerm T φ t ≤ φ := by
  classical intro x; rw [finTerm_apply]; split_ifs with hx
  exacts [hx, nonneg']

private noncomputable def finSupTerm (T : TNorm) {X : Type*} (φ : X → I) : List I → X → I
  | [] => fun _ ↦ 0
  | s :: rest => finSupTerm T φ rest ⊔ finTerm T φ s

private lemma finSupTerm_le {X : Type*} (T : TNorm) (φ : X → I) (L : List I) :
    finSupTerm T φ L ≤ φ := by
  induction L with
  | nil => intro x; exact nonneg'
  | cons s rest ih => exact sup_le ih (finTerm_le T φ s)

private lemma le_finSupTerm_of_mem {X : Type*} (T : TNorm) (φ : X → I) {t : I} {L : List I}
    (ht : t ∈ L) : finTerm T φ t ≤ finSupTerm T φ L := by
  induction L with
  | nil => exact absurd ht List.not_mem_nil
  | cons s rest ih =>
    rcases List.mem_cons.mp ht with rfl | hmem
    exacts [le_sup_right, (ih hmem).trans le_sup_left]

private lemma finSupTerm_le_of_le {X : Type*} (T : TNorm) (φ : X → I) (s : I) {x : X}
    (hs : s ≤ φ x) : ∀ rest : List I, (∀ t ∈ rest, t ≤ s) →
      ∀ y : X, finSupTerm T φ rest y ≤ finSupTerm T φ rest x := by
  intro rest
  induction rest with
  | nil => intro _ _; exact le_rfl
  | cons t rest' ih =>
    intro hrest y
    have ht_le : t ≤ s := hrest t List.mem_cons_self
    have h1 := ih (fun r hr ↦ hrest r (List.mem_cons_of_mem t hr)) y
    have h2 : finTerm T φ t y ≤ finTerm T φ t x := by
      classical simp only [finTerm_apply, ht_le.trans hs, ↓reduceIte]
      split_ifs; exacts [le_rfl, nonneg']
    exact sup_le_sup h1 h2

private lemma comonotone_finSupTerm {X : Type*} (T : TNorm) (φ : X → I) (s : I)
    (rest : List I) (hrest : ∀ t ∈ rest, t ≤ s) :
    FunComonotone (finSupTerm T φ rest) (finTerm T φ s) := by
  classical rw [FunComonotone.iff_lt_imp_le]; intro x₁ x₂ hlt
  rcases le_or_gt s (φ x₂) with hs₂ | hs₂
  · simp only [finTerm_apply, hs₂, ↓reduceIte]; split_ifs; exacts [le_rfl, nonneg']
  · have hns₁ : ¬ (s ≤ φ x₁) := fun hs₁ ↦ hlt.not_ge (finSupTerm_le_of_le T φ s hs₁ rest hrest x₂)
    simp only [finTerm_apply, hns₁, hs₂.not_ge, ↓reduceIte, le_rfl]

private lemma mu_finSupTerm_le {X : Type*} [Finite X] [TopologicalSpace X] [T2Space X]
    (T : TNorm) (μ : (X → I) → I) (h1 : μ (fun _ ↦ 1) = 1)
    (hsup : ∀ ⦃φ ψ : X → I⦄, FunComonotone φ ψ → μ (φ ⊔ ψ) = μ φ ⊔ μ ψ)
    (hhom : ∀ (c : I) (A : Set X), μ (fun x ↦ T c (charFun A x)) = T c (μ (charFun A)))
    (hbot : μ (fun _ ↦ 0) = 0) (φ : X → I) : ∀ L : List I, L.Pairwise (· ≥ ·) →
      μ (finSupTerm T φ L) ≤
        tNormIntegral T (capacityOfFinite μ h1 hsup hbot) ⟨φ, continuous_of_discreteTopology⟩ := by
  let ν := capacityOfFinite μ h1 hsup hbot
  let φc : C(X, I) := ⟨φ, continuous_of_discreteTopology⟩
  intro L
  induction L with
  | nil => intro _; change μ (fun _ ↦ 0) ≤ _; rw [hbot]; exact nonneg'
  | cons s rest ih =>
    intro hpair
    rw [List.pairwise_cons] at hpair
    rw [finSupTerm, hsup (comonotone_finSupTerm T φ s rest hpair.1)]
    refine sup_le (ih hpair.2) ?_
    have hterm_eq : μ (finTerm T φ s) = T (ν (levelSet φc s)) s := by
      rw [finTerm_eq, hhom s {y : X | s ≤ φ y}, T.comm]; rfl
    exact hterm_eq ▸ le_tNormIntegral T ν φc s

private lemma finSupTerm_eq_self {X : Type*} (T : TNorm) (φ : X → I) (L : List I)
    (hL : ∀ x : X, φ x ∈ L) : finSupTerm T φ L = φ := by
  ext x; refine le_antisymm (finSupTerm_le T φ L x) ?_
  have h1 : φ x ≤ finTerm T φ (φ x) x := by classical simp only [finTerm_apply, le_rfl, ↓reduceIte]
  exact h1.trans (le_finSupTerm_of_mem T φ (hL x) x)

/-- Characterization of t-normed integrals on a finite $T_2$ space: a functional
$\mu : (X \to I) \to I$ is represented by a unique upper-semicontinuous capacity iff it is
normed, comonotonically maxitive, and $T$-homogeneous on characteristic functions $\chi_A$. -/
theorem tNormIntegral_finite_characterization {X : Type*} [Finite X] [TopologicalSpace X]
    [T2Space X] (T : TNorm) (hT : Continuous fun p : I × I ↦ T p.1 p.2)
    (μ : (X → I) → I) :
    (μ (fun _ ↦ 1) = 1 ∧
      (∀ ⦃φ ψ : X → I⦄, FunComonotone φ ψ → μ (φ ⊔ ψ) = μ φ ⊔ μ ψ) ∧
      (∀ (c : I) (A : Set X),
        μ (fun x ↦ T c (charFun A x)) = T c (μ (charFun A)))) ↔
      ∃! ν : USCCapacity X, ∀ φ : C(X, I), μ φ = tNormIntegral T ν φ := by
  rcases isEmpty_or_nonempty X with hEmpty | hNonempty
  · constructor
    · rintro ⟨h1, -, hhom⟩
      have h01 : (fun x : X ↦ T 0 (charFun (univ : Set X) x)) = fun _ ↦ 1 := by
        ext x; exact IsEmpty.elim hEmpty x
      have hconst := hhom 0 univ
      rw [h01, h1, T.zero_left] at hconst
      exact absurd hconst.symm zero_ne_one
    · rintro ⟨ν, -, -⟩
      have htop : (⊤ : Closeds X) = ⊥ := Closeds.ext (Subsingleton.elim _ _)
      have h1 := ν.map_top; rw [htop, ν.map_bot] at h1; exact absurd h1 zero_ne_one
  · cases nonempty_fintype X with
    | intro hfin =>
      constructor
      · rintro ⟨h1, hsup, hhom⟩
        have hbot : μ (fun _ ↦ 0) = 0 := by
          have h0 : (fun _ : X ↦ (0 : I)) = fun x ↦ T 0 (charFun (univ : Set X) x) := by
            ext x; simp [T.zero_left]
          rw [h0, hhom 0 univ, T.zero_left]
        let ν : USCCapacity X := capacityOfFinite μ h1 hsup hbot
        have hrep : ∀ φ : C(X, I), μ φ = tNormIntegral T ν φ := fun φ ↦ by
          refine le_antisymm ?_ (tNormIntegral_le_iff.mpr fun t ↦ ?_)
          · let L : List I := ((Finset.univ : Finset X).image φ).sort (· ≥ ·)
            have hL_mem : ∀ x : X, φ x ∈ L := fun x ↦ by
              rw [Finset.mem_sort, Finset.mem_image]; exact ⟨x, Finset.mem_univ x, rfl⟩
            have hle := mu_finSupTerm_le T μ h1 hsup hhom hbot φ L (Finset.pairwise_sort _ _)
            have hφc : (⟨⇑φ, continuous_of_discreteTopology⟩ : C(X, I)) = φ := by ext x; rfl
            simpa [ν, finSupTerm_eq_self T φ L hL_mem, hφc] using hle
          · have hhom_t : μ (finTerm T φ t) = T (ν (levelSet φ t)) t := by
              rw [finTerm_eq, hhom t {y : X | t ≤ φ y}, T.comm]; rfl
            exact hhom_t ▸ monotone_of_comonotoneMaxitive_fun_finite hsup (finTerm_le T φ t)
        exact ⟨ν, hrep, fun ν' hν' ↦ tNormIntegral_unique T fun φ ↦ (hν' φ).symm.trans (hrep φ)⟩
      · rintro ⟨ν, hν, -⟩
        let toCont : (X → I) → C(X, I) := fun f ↦ ⟨f, continuous_of_discreteTopology⟩
        have hrep : ∀ f : X → I, μ f = tNormIntegral T ν (toCont f) := fun f ↦ hν (toCont f)
        refine ⟨?_, ?_, ?_⟩
        · have hone : toCont (fun _ ↦ 1) = 1 := by ext x; rfl
          rw [hrep, hone, tNormIntegral_one]
        · intro φ ψ hcom
          have hsup_eq : toCont (φ ⊔ ψ) = toCont φ ⊔ toCont ψ := by ext x; rfl
          rw [hrep (φ ⊔ ψ), hrep φ, hrep ψ, hsup_eq]
          exact tNormIntegral_isComonotoneMaxitive T ν hcom
        · intro c A
          have hmul_eq : toCont (fun x ↦ T c (charFun A x)) =
              tNormConstMul T hT c (toCont (charFun A)) := by ext x; rfl
          rw [hrep, hrep, hmul_eq]
          exact tNormIntegral_isTHomogeneous T hT ν c _

/-- Specialization of `tNormIntegral_finite_characterization` to `Fin n → I`. -/
theorem tNormIntegral_fin_characterization {n : ℕ} (T : TNorm)
    (hT : Continuous fun p : I × I ↦ T p.1 p.2) (μ : (Fin n → I) → I) :
    (μ (fun _ ↦ 1) = 1 ∧
      (∀ ⦃φ ψ : Fin n → I⦄, FunComonotone φ ψ → μ (φ ⊔ ψ) = μ φ ⊔ μ ψ) ∧
      (∀ (c : I) (A : Set (Fin n)),
        μ (fun x ↦ T c (charFun A x)) = T c (μ (charFun A)))) ↔
      ∃! ν : USCCapacity (Fin n), ∀ φ : C(Fin n, I), μ φ = tNormIntegral T ν φ :=
  tNormIntegral_finite_characterization T hT μ

/-- Characterization of the Sugeno integral on a finite $T_2$ space: specialization of
`tNormIntegral_finite_characterization` to the Gödel t-norm (Grabisch's theorem). -/
theorem sugenoIntegral_finite_characterization {X : Type*} [Finite X] [TopologicalSpace X]
    [T2Space X] (μ : (X → I) → I) :
    (μ (fun _ ↦ 1) = 1 ∧
      (∀ ⦃φ ψ : X → I⦄, FunComonotone φ ψ → μ (φ ⊔ ψ) = μ φ ⊔ μ ψ) ∧
      (∀ (c : I) (A : Set X),
        μ (fun x ↦ c ⊓ charFun A x) = c ⊓ μ (charFun A))) ↔
      ∃! ν : USCCapacity X, ∀ φ : C(X, I), μ φ = sugenoIntegral ν φ :=
  tNormIntegral_finite_characterization TNorm.godel TNorm.continuous_godel μ

end FiniteCharacterization

/-! ### Open monotonicity problem on compacta and positive special cases -/

section OpenProblem

/-- The open problem on whether every comonotonically maxitive functional on $C(X, I)$ over a
compact $T_2$ space $X$ is monotone. -/
def ComonotonicallyMaxitiveImpliesMonotone.{u} : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X] (μ : C(X, I) → I),
    IsComonotoneMaxitive μ → Monotone μ

/-- Positive special case of `ComonotonicallyMaxitiveImpliesMonotone` on finite $T_2$ spaces. -/
theorem comonotoneMaxitive_monotone_of_finite {X : Type*} [TopologicalSpace X] [Finite X]
    [T2Space X] {μ : C(X, I) → I} (hμ : IsComonotoneMaxitive μ) : Monotone μ :=
  monotone_of_isComonotoneMaxitive_finite hμ

/-- Positive special case of `ComonotonicallyMaxitiveImpliesMonotone` for normed,
$T$-homogeneous functionals on compact $T_2$ spaces (with $T$ a continuous t-norm). -/
theorem comonotoneMaxitive_monotone_of_inClassB {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {T : TNorm} {hT : Continuous fun p : I × I ↦ T p.1 p.2} {μ : C(X, I) → I}
    (hNorm : IsNormed μ) (hCom : IsComonotoneMaxitive μ) (hHom : IsTHomogeneous T hT μ) :
    Monotone μ :=
  inClassB_monotone (hB := ⟨hNorm, hCom, hHom⟩)

end OpenProblem

/-! ### Concrete non-vacuity witness on `Fin 3` -/

section NonVacuity

/-- Concrete non-vacuity witness on `Fin 3`: using `TNorm.product` and the Dirac capacities at $0$
and $1$, the induced functionals on `Fin 3 → I` are distinct, both satisfy the three finite
characterization conditions of `tNormIntegral_fin_characterization`, and each admits a unique
representing upper-semicontinuous capacity. -/
theorem tNormIntegral_finite_characterization_witness_fin3 :
    let μ₀ : (Fin 3 → I) → I := fun f ↦
      tNormIntegral TNorm.product (diracUSCCapacity (0 : Fin 3))
        ⟨f, continuous_of_discreteTopology⟩
    let μ₁ : (Fin 3 → I) → I := fun f ↦
      tNormIntegral TNorm.product (diracUSCCapacity (1 : Fin 3))
        ⟨f, continuous_of_discreteTopology⟩
    (μ₀ (fun _ ↦ 1) = 1 ∧
      (∀ ⦃φ ψ : Fin 3 → I⦄, FunComonotone φ ψ → μ₀ (φ ⊔ ψ) = μ₀ φ ⊔ μ₀ ψ) ∧
      (∀ (c : I) (A : Set (Fin 3)),
        μ₀ (fun x ↦ TNorm.product c (charFun A x)) = TNorm.product c (μ₀ (charFun A)))) ∧
    (∃! ν : USCCapacity (Fin 3), ∀ φ : C(Fin 3, I), μ₀ φ = tNormIntegral TNorm.product ν φ) ∧
    (μ₁ (fun _ ↦ 1) = 1 ∧
      (∀ ⦃φ ψ : Fin 3 → I⦄, FunComonotone φ ψ → μ₁ (φ ⊔ ψ) = μ₁ φ ⊔ μ₁ ψ) ∧
      (∀ (c : I) (A : Set (Fin 3)),
        μ₁ (fun x ↦ TNorm.product c (charFun A x)) = TNorm.product c (μ₁ (charFun A)))) ∧
    (∃! ν : USCCapacity (Fin 3), ∀ φ : C(Fin 3, I), μ₁ φ = tNormIntegral TNorm.product ν φ) ∧
    μ₀ ≠ μ₁ := by
  dsimp only
  let μ₀ : (Fin 3 → I) → I := fun f ↦
    tNormIntegral TNorm.product (diracUSCCapacity (0 : Fin 3))
      ⟨f, continuous_of_discreteTopology⟩
  let μ₁ : (Fin 3 → I) → I := fun f ↦
    tNormIntegral TNorm.product (diracUSCCapacity (1 : Fin 3))
      ⟨f, continuous_of_discreteTopology⟩
  have hu₀ : ∃! ν : USCCapacity (Fin 3), ∀ φ : C(Fin 3, I), μ₀ φ =
    tNormIntegral TNorm.product ν φ :=
    ⟨diracUSCCapacity (0 : Fin 3), fun _ ↦ rfl,
      fun ν' hν' ↦ tNormIntegral_unique TNorm.product fun φ ↦ (hν' φ).symm⟩
  have hu₁ : ∃! ν : USCCapacity (Fin 3), ∀ φ : C(Fin 3, I), μ₁ φ =
    tNormIntegral TNorm.product ν φ :=
    ⟨diracUSCCapacity (1 : Fin 3), fun _ ↦ rfl,
      fun ν' hν' ↦ tNormIntegral_unique TNorm.product fun φ ↦ (hν' φ).symm⟩
  refine ⟨(tNormIntegral_fin_characterization TNorm.product TNorm.continuous_product μ₀).mpr hu₀,
    hu₀,
    (tNormIntegral_fin_characterization TNorm.product TNorm.continuous_product μ₁).mpr hu₁,
    hu₁, fun h ↦ ?_⟩
  have heval := congrFun h (fun i : Fin 3 ↦ if i = 1 then 1 else 0)
  simp only [tNormIntegral_diracUSCCapacity, ContinuousMap.coe_mk] at heval
  change (if (0 : Fin 3) = 1 then (1 : I) else 0) = if (1 : Fin 3) = 1 then 1 else 0 at heval
  simp at heval

end NonVacuity

end Papers.arxiv_2208_07152
