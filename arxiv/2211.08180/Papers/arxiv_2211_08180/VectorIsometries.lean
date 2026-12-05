module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga Polverino, Paolo Santonastaso, John
   Sheekey, Ferdinando Zullo, "Divisible Linear Rank Metric Codes", arXiv:2211.08180,
   https://arxiv.org/abs/2211.08180, DOI: https://doi.org/10.1109/tit.2023.3241780. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.Gabidulin
public import Papers.arxiv_2211_08180.ModelsAndSystems
public import TauCeti.InformationTheory.Coding.Matrix

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Divisible Linear Rank Metric Codes: Vector Rank Isometries and Non-Degeneracy

Formalizes the first half of Subsection 3.4 (`Rank metric codes and q-systems`,
`main.tex:414-427`) of Polverino, Santonastaso, Sheekey, Zullo,
*"Divisible Linear Rank Metric Codes"*, `arXiv:2211.08180`, under standard Lean axioms:

1. **Vector rank isometries and equivalence (`main.tex:416-422`)**: `IsVectorRankIsometry`,
   `berger_isometry_classification`, `AreEquivVectorCodes`, `vecMulGLEquiv`,
   `areEquivVectorCodesSetoid`, `areEquivVectorCodes_iff_exists_isometry`, and parameter
   invariance (`finrank_eq`, `minVectorRankDist_eq`, `isDivisibleVectorCode_iff`,
   `isVectorRankCodeParams_iff`).
2. **Non-degenerate vector codes (`main.tex:425-427`)**: `IsNondegenerateVectorCode`,
   `isNondegenerateVectorCode_iff_forall_generatorMatrix`,
   `isNondegenerateVectorCode_iff_exists_generatorMatrix`,
   `AreEquivVectorCodes.isNondegenerateVectorCode_iff`, `IsNondegenerateVectorCode.finrank_le`.

## Main declarations

* `Papers.arxiv_2211_08180.IsVectorRankIsometry`
* `Papers.arxiv_2211_08180.berger_isometry_classification`
* `Papers.arxiv_2211_08180.AreEquivVectorCodes`,
  `Papers.arxiv_2211_08180.areEquivVectorCodesSetoid`,
  `Papers.arxiv_2211_08180.areEquivVectorCodes_iff_exists_isometry`
* `Papers.arxiv_2211_08180.IsNondegenerateVectorCode`,
  `Papers.arxiv_2211_08180.isNondegenerateVectorCode_iff_forall_generatorMatrix`,
  `Papers.arxiv_2211_08180.isNondegenerateVectorCode_iff_exists_generatorMatrix`,
  `Papers.arxiv_2211_08180.IsNondegenerateVectorCode.finrank_le`

## Source correspondence

* `main.tex` (`arXiv:2211.08180`, Subsection 3.4, lines 414–427):
  * Berger's isometry theorem and vector-code equivalence (`main.tex:416-422`):
    `IsVectorRankIsometry`, `berger_isometry_classification`, `AreEquivVectorCodes`,
    `areEquivVectorCodes_iff_exists_isometry`.
  * Non-degenerate vector rank metric codes (`main.tex:425-427`): `IsNondegenerateVectorCode`,
    `isNondegenerateVectorCode_iff_forall_generatorMatrix`,
    `isNondegenerateVectorCode_iff_exists_generatorMatrix`,
    `IsNondegenerateVectorCode.finrank_le`.
-/

public section

namespace Papers.arxiv_2211_08180

open scoped Matrix

/-! ### 1. Vector Rank Isometries and Equivalence (`main.tex:416-422`) -/

section VectorIsometries

/-- An `E`-linear equivalence `φ : (n → E) ≃ₗ[E] (n → E)` is an `F`-vector rank isometry if
it preserves `RankMetric.vectorRankWeight F` (`main.tex:416-417`). -/
def IsVectorRankIsometry (F : Type*) [Field F] {E n : Type*} [Field E] [Algebra F E]
    (φ : (n → E) ≃ₗ[E] (n → E)) : Prop :=
  ∀ x : n → E, RankMetric.vectorRankWeight F (φ x) = RankMetric.vectorRankWeight F x

theorem isVectorRankIsometry_def (F : Type*) [Field F] {E n : Type*} [Field E] [Algebra F E]
    (φ : (n → E) ≃ₗ[E] (n → E)) :
    IsVectorRankIsometry F φ =
      ∀ x : n → E, RankMetric.vectorRankWeight F (φ x) = RankMetric.vectorRankWeight F x := by
  rfl

@[simp, grind =]
theorem isVectorRankIsometry_iff {F E n : Type*} [Field F] [Field E] [Algebra F E]
    {φ : (n → E) ≃ₗ[E] (n → E)} :
    IsVectorRankIsometry F φ ↔
      ∀ x : n → E, RankMetric.vectorRankWeight F (φ x) = RankMetric.vectorRankWeight F x := by
  rfl

theorem IsVectorRankIsometry.dist_eq {F E n : Type*} [Field F] [Field E] [Algebra F E]
    {φ : (n → E) ≃ₗ[E] (n → E)} (hφ : IsVectorRankIsometry F φ) (x y : n → E) :
    vectorRankDist F (φ x) (φ y) = vectorRankDist F x y := by
  rw [vectorRankDist_def, vectorRankDist_def, ← map_sub]
  exact hφ (x - y)

theorem isVectorRankIsometry_iff_dist {F E n : Type*} [Field F] [Field E] [Algebra F E]
    (φ : (n → E) ≃ₗ[E] (n → E)) :
    IsVectorRankIsometry F φ ↔
      ∀ x y : n → E, vectorRankDist F (φ x) (φ y) = vectorRankDist F x y := by
  refine ⟨fun h ↦ h.dist_eq, fun h x ↦ ?_⟩
  have hx := h x 0
  rwa [map_zero, vectorRankDist_def, vectorRankDist_def, sub_zero, sub_zero] at hx

theorem isVectorRankIsometry_refl (F : Type*) [Field F] (E n : Type*) [Field E] [Algebra F E] :
    IsVectorRankIsometry F (LinearEquiv.refl E (n → E)) := by
  rw [isVectorRankIsometry_iff]; exact fun _ ↦ rfl

theorem isVectorRankIsometry_symm {F E n : Type*} [Field F] [Field E] [Algebra F E]
    {φ : (n → E) ≃ₗ[E] (n → E)} (hφ : IsVectorRankIsometry F φ) :
    IsVectorRankIsometry F φ.symm := by
  rw [isVectorRankIsometry_iff] at hφ ⊢
  exact fun x ↦ by simpa using (hφ (φ.symm x)).symm

theorem isVectorRankIsometry_trans {F E n : Type*} [Field F] [Field E] [Algebra F E]
    {φ₁ φ₂ : (n → E) ≃ₗ[E] (n → E)}
    (h₁ : IsVectorRankIsometry F φ₁) (h₂ : IsVectorRankIsometry F φ₂) :
    IsVectorRankIsometry F (φ₁.trans φ₂) := by
  rw [isVectorRankIsometry_iff] at h₁ h₂ ⊢
  exact fun x ↦ by change RankMetric.vectorRankWeight F (φ₂ (φ₁ x)) = _; rw [h₂, h₁]

theorem vectorRankWeight_eq_zero_iff {F E n : Type*} [Field F] [Field E] [Algebra F E]
    [Finite n] (v : n → E) :
    RankMetric.vectorRankWeight F v = 0 ↔ v = 0 := by
  rw [RankMetric.vectorRankWeight_def]
  have _ : Module.Finite F (Submodule.span F (Set.range v)) :=
    Module.Finite.span_of_finite F (Set.finite_range v)
  rw [Submodule.finrank_eq_zero, Submodule.span_eq_bot]
  exact ⟨fun h ↦ funext fun i ↦ h (v i) ⟨i, rfl⟩, fun h _ ⟨i, hi⟩ ↦ hi ▸ h ▸ rfl⟩

/-- Any `E`-linear endomorphism of `n → E` (`n` finite) preserving `vectorRankWeight F` is
automatically bijective and defines an `IsVectorRankIsometry`. -/
noncomputable def isVectorRankIsometry_of_linearMap {F E n : Type*} [Field F] [Field E]
    [Algebra F E] [Fintype n] (φ : (n → E) →ₗ[E] (n → E))
    (hφ : ∀ x : n → E, RankMetric.vectorRankWeight F (φ x) = RankMetric.vectorRankWeight F x) :
    {e : (n → E) ≃ₗ[E] (n → E) // IsVectorRankIsometry F e ∧ e.toLinearMap = φ} := by
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    rw [← vectorRankWeight_eq_zero_iff (F := F) x, ← hφ x, hx, RankMetric.vectorRankWeight_zero]
  exact ⟨LinearEquiv.ofBijective φ ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩,
    isVectorRankIsometry_iff.mpr hφ, rfl⟩

/-- Right multiplication by `A.1.map (algebraMap F E)` for `A ∈ GL(n, F)` preserves
`RankMetric.vectorRankWeight F`. -/
theorem vectorRankWeight_vecMul_map_gl {F E n : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype n] [DecidableEq n] (A : Matrix.GeneralLinearGroup n F) (x : n → E) :
    RankMetric.vectorRankWeight F (Matrix.vecMul x (A.1.map (algebraMap F E))) =
      RankMetric.vectorRankWeight F x := by
  rw [RankMetric.vectorRankWeight_def, RankMetric.vectorRankWeight_def]
  have hle : ∀ (M : Matrix n n F) (y : n → E),
      Submodule.span F (Set.range (Matrix.vecMul y (M.map (algebraMap F E)))) ≤
        Submodule.span F (Set.range y) := fun M y ↦ by
    rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    change y i * algebraMap F E (M i j) ∈ Submodule.span F (Set.range y)
    rw [mul_comm, ← Algebra.smul_def]
    exact Submodule.smul_mem _ (M i j) (Submodule.subset_span ⟨i, rfl⟩)
  have hinv : Matrix.vecMul (Matrix.vecMul x (A.1.map (algebraMap F E)))
      ((A⁻¹).1.map (algebraMap F E)) = x := by
    rw [Matrix.vecMul_vecMul, ← Matrix.map_mul, Units.mul_inv,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.vecMul_one]
  have hle₂ := hle (A⁻¹).1 (Matrix.vecMul x (A.1.map (algebraMap F E)))
  rw [hinv] at hle₂; rw [le_antisymm (hle A.1 x) hle₂]

/-- Every map `x ↦ (c : E) • (x ᵥ* A.1.map (algebraMap F E))` is an `IsVectorRankIsometry`. -/
theorem isVectorRankIsometry_smul_vecMul {F E n : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype n] [DecidableEq n] {φ : (n → E) ≃ₗ[E] (n → E)} (c : Eˣ)
    (A : Matrix.GeneralLinearGroup n F)
    (hφ : ∀ x : n → E, φ x = (c : E) • Matrix.vecMul x (A.1.map (algebraMap F E))) :
    IsVectorRankIsometry F φ := by
  rw [isVectorRankIsometry_iff]
  exact fun x ↦ by rw [hφ x, vectorRankWeight_smul_unit F c, vectorRankWeight_vecMul_map_gl A x]

private lemma vectorRankWeight_single_unit {F E n : Type*} [Field F] [Field E] [Algebra F E]
    [DecidableEq n] (i : n) :
    RankMetric.vectorRankWeight F (Pi.single i (1 : E)) = 1 := by
  rw [RankMetric.vectorRankWeight_def]
  have hspan : Submodule.span F (Set.range (Pi.single i (1 : E) : n → E)) =
      Submodule.span F {(1 : E)} := by
    apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
      by_cases hij : j = i
      · subst hij; exact Submodule.subset_span (by simp)
      · simp [Pi.single_eq_of_ne hij]
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact Submodule.subset_span ⟨i, Pi.single_eq_same i 1⟩
  rw [hspan, finrank_span_singleton (one_ne_zero : (1 : E) ≠ 0)]

private lemma vectorRankWeight_add_single_unit {F E n : Type*} [Field F] [Field E] [Algebra F E]
    [DecidableEq n] {i j : n} (hij : j ≠ i) :
    RankMetric.vectorRankWeight F ((Pi.single i 1 + Pi.single j 1 : n → E)) = 1 := by
  rw [RankMetric.vectorRankWeight_def]
  let v : n → E := Pi.single i 1 + Pi.single j 1
  have hspan : Submodule.span F (Set.range v) = Submodule.span F {(1 : E)} := by
    apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
      by_cases hki : k = i
      · subst hki; exact Submodule.subset_span (by simp [v, Pi.single_eq_of_ne hij.symm])
      · by_cases hkj : k = j
        · subst hkj; exact Submodule.subset_span (by simp [v, Pi.single_eq_of_ne hij])
        · simp [v, Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj]
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact Submodule.subset_span ⟨i, by simp [v, Pi.single_eq_of_ne hij.symm]⟩
  rw [hspan, finrank_span_singleton (one_ne_zero : (1 : E) ≠ 0)]

private lemma exists_factor_of_vectorRankWeight_eq_one {F E n : Type*} [Field F] [Field E]
    [Algebra F E] [Finite n] {v : n → E} (hv : RankMetric.vectorRankWeight F v = 1) :
    ∃ (u : E) (a : n → F), u ≠ 0 ∧ a ≠ 0 ∧ ∀ k : n, v k = algebraMap F E (a k) * u := by
  have hvne : v ≠ 0 := fun h0 ↦ by
    rw [(vectorRankWeight_eq_zero_iff (F := F) v).mpr h0] at hv
    omega
  obtain ⟨k₀, hk₀⟩ : ∃ k₀ : n, v k₀ ≠ 0 := by
    by_contra h; push Not at h; exact hvne (funext h)
  let u : E := v k₀
  rw [RankMetric.vectorRankWeight_def] at hv
  have _ : Module.Finite F (Submodule.span F (Set.range v)) :=
    Module.Finite.span_of_finite F (Set.finite_range v)
  have heq : Submodule.span F {u} = Submodule.span F (Set.range v) :=
    Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.subset_span ⟨k₀, rfl⟩)))
      (by rw [finrank_span_singleton hk₀, hv])
  have hmem : ∀ k : n, ∃ c : F, algebraMap F E c * u = v k := fun k ↦ by
    have hk_mem : v k ∈ Submodule.span F {u} := heq ▸ Submodule.subset_span ⟨k, rfl⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hk_mem
    exact ⟨c, by rwa [Algebra.smul_def] at hc⟩
  let a : n → F := fun k ↦ Classical.choose (hmem k)
  have ha_spec : ∀ k : n, v k = algebraMap F E (a k) * u :=
    fun k ↦ (Classical.choose_spec (hmem k)).symm
  exact ⟨u, a, hk₀, fun h0 ↦ hk₀ (by rw [ha_spec k₀, h0]; simp), ha_spec⟩

/-- **Berger's Isometry Classification** (`main.tex:417-418`, citing `\cite{berger2003isometries}`):
an `E`-linear equivalence `φ : (Fin n → E) ≃ₗ[E] (Fin n → E)` is an `F`-vector rank isometry if
and only if `φ x = (c : E) • Matrix.vecMul x (A.1.map (algebraMap F E))` for some `c : Eˣ` and
`A : Matrix.GeneralLinearGroup (Fin n) F`. -/
theorem berger_isometry_classification {F E : Type*} [Field F] [Field E] [Algebra F E]
    {n : ℕ} (φ : (Fin n → E) ≃ₗ[E] (Fin n → E)) :
    IsVectorRankIsometry F φ ↔
      ∃ (c : Eˣ) (A : Matrix.GeneralLinearGroup (Fin n) F),
        ∀ x : Fin n → E,
          φ x = (c : E) • Matrix.vecMul x (A.1.map (algebraMap F E)) := by
  refine ⟨fun hφ ↦ ?_, fun ⟨c, A, h⟩ ↦ isVectorRankIsometry_smul_vecMul c A h⟩
  rw [isVectorRankIsometry_iff] at hφ
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, 1, fun x ↦ Subsingleton.elim _ _⟩
  · let e : Fin n → Fin n → E := fun j ↦ Pi.single j 1
    have hfactor : ∀ j : Fin n, ∃ (u : E) (a : Fin n → F),
        u ≠ 0 ∧ a ≠ 0 ∧ ∀ k : Fin n, φ (e j) k = algebraMap F E (a k) * u := fun j ↦
      exists_factor_of_vectorRankWeight_eq_one (by rw [hφ, vectorRankWeight_single_unit])
    let u : Fin n → E := fun j ↦ Classical.choose (hfactor j)
    let a : Fin n → Fin n → F := fun j ↦ Classical.choose (Classical.choose_spec (hfactor j))
    have hu_ne : ∀ j, u j ≠ 0 :=
      fun j ↦ (Classical.choose_spec (Classical.choose_spec (hfactor j))).1
    have ha_ne : ∀ j, a j ≠ 0 :=
      fun j ↦ (Classical.choose_spec (Classical.choose_spec (hfactor j))).2.1
    have hφe : ∀ j k, φ (e j) k = algebraMap F E (a j k) * u j :=
      fun j k ↦ (Classical.choose_spec (Classical.choose_spec (hfactor j))).2.2 k
    let i₀ : Fin n := ⟨0, hn⟩
    have hcollin : ∀ j : Fin n, ∃ d : F, u j = algebraMap F E d * u i₀ := by
      intro j
      by_cases hji : j = i₀
      · subst hji; exact ⟨1, by simp⟩
      · have hnot_smul : ∀ r : F, a j ≠ r • a i₀ := fun r hr ↦ by
          let v : Fin n → E := (algebraMap F E r * u j) • e i₀ - u i₀ • e j
          have hv_ne : v ≠ 0 := fun hv0 ↦ hu_ne i₀ (by simpa [v, e, hji] using congr_fun hv0 j)
          have hφv : φ v = 0 := by
            ext k
            have hrk : algebraMap F E (a j k) = algebraMap F E r * algebraMap F E (a i₀ k) := by
              rw [congr_fun hr k, Pi.smul_apply, smul_eq_mul, map_mul]
            simp only [v, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
              hφe i₀ k, hφe j k, Pi.zero_apply, hrk]; ring
          exact hv_ne (φ.injective (hφv.trans (map_zero φ).symm))
        obtain ⟨k₁, hk₁⟩ : ∃ k₁ : Fin n, a i₀ k₁ ≠ 0 := by
          by_contra h; push Not at h; exact ha_ne i₀ (funext h)
        obtain ⟨k₂, hk₂⟩ : ∃ k₂ : Fin n, a j k₂ ≠ (a j k₁ * (a i₀ k₁)⁻¹) * a i₀ k₂ := by
          by_contra h; push Not at h; exact hnot_smul (a j k₁ * (a i₀ k₁)⁻¹) (funext h)
        let det : F := a i₀ k₁ * a j k₂ - a i₀ k₂ * a j k₁
        have hdet : det ≠ 0 := fun h0 ↦ hk₂ (by
          have hmul : a i₀ k₁ * a j k₂ = a j k₁ * a i₀ k₂ := by rw [sub_eq_zero.mp h0, mul_comm]
          calc a j k₂ = (a i₀ k₁)⁻¹ * (a i₀ k₁ * a j k₂) := by
                rw [← mul_assoc, inv_mul_cancel₀ hk₁, one_mul]
            _ = (a j k₁ * (a i₀ k₁)⁻¹) * a i₀ k₂ := by rw [hmul]; ring)
        have hdetE : algebraMap F E det ≠ 0 := (map_ne_zero (algebraMap F E)).mpr hdet
        have hw_wt : RankMetric.vectorRankWeight F (φ (e i₀ + e j)) = 1 := by
          rw [hφ]; exact vectorRankWeight_add_single_unit hji
        rw [RankMetric.vectorRankWeight_def] at hw_wt
        let S : Submodule F E := Submodule.span F (Set.range (φ (e i₀ + e j)))
        have hw₁ : (φ (e i₀) + φ (e j)) k₁ ∈ S := by
          rw [← map_add]; exact Submodule.subset_span ⟨k₁, rfl⟩
        have hw₂ : (φ (e i₀) + φ (e j)) k₂ ∈ S := by
          rw [← map_add]; exact Submodule.subset_span ⟨k₂, rfl⟩
        have hdet_eq : algebraMap F E (a i₀ k₁) * algebraMap F E (a j k₂) -
            algebraMap F E (a i₀ k₂) * algebraMap F E (a j k₁) = algebraMap F E det := by
          simp [det]
        have huj_mem : u j ∈ S := by
          have heq : det⁻¹ • (a i₀ k₁ • (φ (e i₀) + φ (e j)) k₂ -
              a i₀ k₂ • (φ (e i₀) + φ (e j)) k₁) = u j := by
            simp only [Pi.add_apply, hφe, Algebra.smul_def, map_inv₀]
            have hE' : algebraMap F E det * u j =
                (algebraMap F E (a i₀ k₁) * (algebraMap F E (a i₀ k₂) * u i₀ +
                  algebraMap F E (a j k₂) * u j) -
                algebraMap F E (a i₀ k₂) * (algebraMap F E (a i₀ k₁) * u i₀ +
                  algebraMap F E (a j k₁) * u j)) := by rw [← hdet_eq]; ring
            rw [← hE', inv_mul_cancel_left₀ hdetE]
          rw [← heq]; exact S.smul_mem _ (S.sub_mem (S.smul_mem _ hw₂) (S.smul_mem _ hw₁))
        have hui_mem : u i₀ ∈ S := by
          have heq : det⁻¹ • (a j k₂ • (φ (e i₀) + φ (e j)) k₁ -
              a j k₁ • (φ (e i₀) + φ (e j)) k₂) = u i₀ := by
            simp only [Pi.add_apply, hφe, Algebra.smul_def, map_inv₀]
            have hE' : algebraMap F E det * u i₀ =
                (algebraMap F E (a j k₂) * (algebraMap F E (a i₀ k₁) * u i₀ +
                  algebraMap F E (a j k₁) * u j) -
                algebraMap F E (a j k₁) * (algebraMap F E (a i₀ k₂) * u i₀ +
                  algebraMap F E (a j k₂) * u j)) := by rw [← hdet_eq]; ring
            rw [← hE', inv_mul_cancel_left₀ hdetE]
          rw [← heq]; exact S.smul_mem _ (S.sub_mem (S.smul_mem _ hw₁) (S.smul_mem _ hw₂))
        have _ : Module.Finite F S := Module.Finite.span_of_finite F (Set.finite_range _)
        have hspan_eq : Submodule.span F {u i₀} = S :=
          Submodule.eq_of_le_of_finrank_eq
            (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hui_mem))
            (by rw [finrank_span_singleton (hu_ne i₀), hw_wt])
        obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp (hspan_eq ▸ huj_mem)
        exact ⟨d, by rw [← hd, Algebra.smul_def]⟩
    let d : Fin n → F := fun j ↦ Classical.choose (hcollin j)
    have hd_spec : ∀ j, u j = algebraMap F E (d j) * u i₀ :=
      fun j ↦ Classical.choose_spec (hcollin j)
    let c : Eˣ := Units.mk0 (u i₀) (hu_ne i₀)
    let Amat : Matrix (Fin n) (Fin n) F := Matrix.of fun j k ↦ a j k * d j
    have hφ_formula : ∀ x : Fin n → E,
        φ x = (c : E) • Matrix.vecMul x (Amat.map (algebraMap F E)) := by
      intro x
      have hx : x = ∑ j : Fin n, x j • e j := by
        ext k; simp [e, Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hx, map_sum]
      ext k
      simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, Matrix.vecMul,
        dotProduct, Matrix.map_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hφe j k, hd_spec j]
      change x j * (algebraMap F E (a j k) * (algebraMap F E (d j) * u i₀)) =
        u i₀ * (x j * algebraMap F E (a j k * d j))
      rw [map_mul]; ring
    have hinj : Function.Injective Amat.vecMulLinear := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have hφ0 : φ (fun j ↦ algebraMap F E (v j)) = 0 := by
        rw [hφ_formula]; ext k
        have hsum : (∑ j : Fin n, algebraMap F E (v j) * algebraMap F E (Amat j k)) =
            algebraMap F E ((v ᵥ* Amat) k) := by
          simp [Matrix.vecMul, dotProduct, map_sum, map_mul]
        change (c : E) * (∑ j : Fin n, algebraMap F E (v j) * algebraMap F E (Amat j k)) = 0
        rw [hsum, show (v ᵥ* Amat) k = 0 from congr_fun hv k, map_zero, mul_zero]
      have hx0 := φ.injective (hφ0.trans (map_zero φ).symm)
      ext j; exact (algebraMap F E).injective (by simpa using congr_fun hx0 j)
    let eA : (Fin n → F) ≃ₗ[F] (Fin n → F) :=
      LinearEquiv.ofBijective Amat.vecMulLinear ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    let Ainv : Matrix (Fin n) (Fin n) F := Matrix.of fun i j ↦ eA.symm (Pi.single i 1) j
    have heA_symm : ∀ w : Fin n → F, eA.symm w = w ᵥ* Ainv := fun w ↦ by
      have hw : w = ∑ i : Fin n, w i • Pi.single i (1 : F) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hw, map_sum]
      ext j; simp [Ainv, Matrix.vecMul, dotProduct, Finset.sum_apply]
    have hmul₁ : Amat * Ainv = 1 := by
      ext i j
      have hv : (Pi.single i (1 : F) ᵥ* Amat) ᵥ* Ainv = Pi.single i (1 : F) := by
        rw [← heA_symm]; exact eA.symm_apply_apply _
      rw [Matrix.vecMul_vecMul] at hv
      simpa [Matrix.vecMul, dotProduct, Matrix.one_apply, Pi.single_apply, eq_comm] using
        congr_fun hv j
    have hmul₂ : Ainv * Amat = 1 := by
      ext i j
      have hv : (Pi.single i (1 : F) ᵥ* Ainv) ᵥ* Amat = Pi.single i (1 : F) := by
        rw [← heA_symm]; exact eA.apply_symm_apply _
      rw [Matrix.vecMul_vecMul] at hv
      simpa [Matrix.vecMul, dotProduct, Matrix.one_apply, Pi.single_apply, eq_comm] using
        congr_fun hv j
    exact ⟨c, ⟨Amat, Ainv, hmul₁, hmul₂⟩, hφ_formula⟩

/-- Equivalence of `E`-linear vector rank metric codes `C, C' : TauCeti.LinearCode E n` over `F`
(`main.tex:418-422`): there exists `A ∈ GL(n, F)` such that `C' = {v A | v ∈ C}`. -/
def AreEquivVectorCodes (F : Type*) [Field F] {E n : Type*} [Field E] [Algebra F E]
    [Fintype n] [DecidableEq n] (C C' : TauCeti.LinearCode E n) : Prop :=
  ∃ A : Matrix.GeneralLinearGroup n F,
    (C' : Set (n → E)) =
      (fun v ↦ Matrix.vecMul v (A.1.map (algebraMap F E))) '' (C : Set (n → E))

theorem areEquivVectorCodes_def (F : Type*) [Field F] {E n : Type*} [Field E] [Algebra F E]
    [Fintype n] [DecidableEq n] (C C' : TauCeti.LinearCode E n) :
    AreEquivVectorCodes F C C' =
      ∃ A : Matrix.GeneralLinearGroup n F,
        (C' : Set (n → E)) =
          (fun v ↦ Matrix.vecMul v (A.1.map (algebraMap F E))) '' (C : Set (n → E)) := by
  rfl

@[simp, grind =]
theorem areEquivVectorCodes_iff {F E n : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype n] [DecidableEq n] {C C' : TauCeti.LinearCode E n} :
    AreEquivVectorCodes F C C' ↔
      ∃ A : Matrix.GeneralLinearGroup n F,
        (C' : Set (n → E)) =
          (fun v ↦ Matrix.vecMul v (A.1.map (algebraMap F E))) '' (C : Set (n → E)) := by
  rfl

/-- `E`-linear equivalence on `n → E` induced by right multiplication by
`A.1.map (algebraMap F E)`. -/
def vecMulGLEquiv (F E n : Type*) [Field F] [Field E] [Algebra F E]
    [Fintype n] [DecidableEq n] (A : Matrix.GeneralLinearGroup n F) :
    (n → E) ≃ₗ[E] (n → E) where
  toFun v := Matrix.vecMul v (A.1.map (algebraMap F E))
  invFun v := Matrix.vecMul v ((A⁻¹).1.map (algebraMap F E))
  left_inv v := by
    change Matrix.vecMul (Matrix.vecMul v _) _ = v
    rw [Matrix.vecMul_vecMul, ← Matrix.map_mul, Units.mul_inv,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.vecMul_one]
  right_inv v := by
    change Matrix.vecMul (Matrix.vecMul v _) _ = v
    rw [Matrix.vecMul_vecMul, ← Matrix.map_mul, Units.inv_mul,
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.vecMul_one]
  map_add' u v := Matrix.add_vecMul _ u v
  map_smul' c v := by
    change Matrix.vecMul (c • v) _ = c • Matrix.vecMul v _
    rw [Matrix.smul_vecMul]

@[simp, grind =]
theorem vecMulGLEquiv_apply {F E n : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype n] [DecidableEq n] (A : Matrix.GeneralLinearGroup n F) (v : n → E) :
    vecMulGLEquiv F E n A v = Matrix.vecMul v (A.1.map (algebraMap F E)) := by
  rfl

theorem areEquivVectorCodes_refl (F : Type*) [Field F] {E n : Type*} [Field E] [Algebra F E]
    [Fintype n] [DecidableEq n] (C : TauCeti.LinearCode E n) :
    AreEquivVectorCodes F C C := by
  rw [areEquivVectorCodes_iff]
  exact ⟨1, by ext v; simp [Matrix.map_one _ (map_zero _) (map_one _)]⟩

theorem areEquivVectorCodes_symm {F E n : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype n] [DecidableEq n] {C C' : TauCeti.LinearCode E n}
    (h : AreEquivVectorCodes F C C') :
    AreEquivVectorCodes F C' C := by
  rw [areEquivVectorCodes_iff] at h ⊢
  obtain ⟨A, hC'⟩ := h
  refine ⟨A⁻¹, ?_⟩
  rw [hC']; ext v; simp only [Set.mem_image]
  constructor
  · intro hv; exact ⟨Matrix.vecMul v (A.1.map (algebraMap F E)), ⟨v, hv, rfl⟩,
      by simp [Matrix.vecMul_vecMul, ← Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]⟩
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    have hinv : Matrix.vecMul (Matrix.vecMul w (A.1.map (algebraMap F E)))
        ((A⁻¹).1.map (algebraMap F E)) = w := by
      simp [Matrix.vecMul_vecMul, ← Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]
    rwa [hinv]

theorem areEquivVectorCodes_trans {F E n : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype n] [DecidableEq n] {C₁ C₂ C₃ : TauCeti.LinearCode E n}
    (h₁₂ : AreEquivVectorCodes F C₁ C₂) (h₂₃ : AreEquivVectorCodes F C₂ C₃) :
    AreEquivVectorCodes F C₁ C₃ := by
  rw [areEquivVectorCodes_iff] at h₁₂ h₂₃ ⊢
  obtain ⟨A₁, hC₂⟩ := h₁₂
  obtain ⟨A₂, hC₃⟩ := h₂₃
  refine ⟨A₁ * A₂, ?_⟩
  rw [hC₃, hC₂, Set.image_image]; ext v
  simp only [Set.mem_image, Matrix.GeneralLinearGroup.coe_mul, Matrix.map_mul,
    Matrix.vecMul_vecMul]

/-- Setoid of equivalence of `E`-linear vector rank metric codes over `F`. -/
def areEquivVectorCodesSetoid (F : Type*) [Field F] {E n : Type*} [Field E] [Algebra F E]
    [Fintype n] [DecidableEq n] : Setoid (TauCeti.LinearCode E n) where
  r := AreEquivVectorCodes F
  iseqv := ⟨areEquivVectorCodes_refl F, areEquivVectorCodes_symm, areEquivVectorCodes_trans⟩

/-- On `Fin n → E`, two `E`-linear vector codes are equivalent iff there exists an `F`-vector
rank isometry mapping `C` onto `C'` (`main.tex:418-422`). -/
theorem areEquivVectorCodes_iff_exists_isometry {F E : Type*} [Field F] [Field E] [Algebra F E]
    {n : ℕ} {C C' : TauCeti.LinearCode E (Fin n)} :
    AreEquivVectorCodes F C C' ↔
      ∃ φ : (Fin n → E) ≃ₗ[E] (Fin n → E),
        IsVectorRankIsometry F φ ∧ (C' : Set (Fin n → E)) = φ '' (C : Set (Fin n → E)) := by
  rw [areEquivVectorCodes_iff]
  constructor
  · rintro ⟨A, hC'⟩
    exact ⟨vecMulGLEquiv F E (Fin n) A,
      isVectorRankIsometry_smul_vecMul (1 : Eˣ) A (fun x ↦ by simp),
      by simpa [vecMulGLEquiv_apply] using hC'⟩
  · rintro ⟨φ, hφ, hC'⟩
    obtain ⟨c, A, hφ_eq⟩ := (berger_isometry_classification φ).mp hφ
    refine ⟨A, ?_⟩
    rw [hC']; ext y; simp only [Set.mem_image, SetLike.mem_coe]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(c : E) • x, C.smul_mem (c : E) hx, by rw [hφ_eq x, Matrix.smul_vecMul]⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(c⁻¹ : Eˣ).1 • x, C.smul_mem _ hx,
        by rw [hφ_eq, Matrix.smul_vecMul, smul_smul, Units.mul_inv, one_smul]⟩

theorem AreEquivVectorCodes.finrank_eq {F E n : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype n] [DecidableEq n] {C C' : TauCeti.LinearCode E n}
    (h : AreEquivVectorCodes F C C') :
    Module.finrank E C' = Module.finrank E C := by
  rw [areEquivVectorCodes_iff] at h
  obtain ⟨A, hC'⟩ := h
  have hmap : C' = C.map (vecMulGLEquiv F E n A).toLinearMap := by
    ext v; change v ∈ (C' : Set (n → E)) ↔ _
    rw [hC']; simp only [Set.mem_image, SetLike.mem_coe, Submodule.mem_map, LinearEquiv.coe_coe,
      vecMulGLEquiv_apply]
  rw [hmap, LinearEquiv.finrank_map_eq]

theorem AreEquivVectorCodes.minVectorRankDist_eq {F E n : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype n] [DecidableEq n] {C C' : TauCeti.LinearCode E n}
    (h : AreEquivVectorCodes F C C') :
    minVectorRankDist F C' = minVectorRankDist F C := by
  rw [areEquivVectorCodes_iff] at h
  obtain ⟨A, hC'⟩ := h
  rw [minVectorRankDist_def, minVectorRankDist_def]; congr 1; ext d
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y, ⟨hyC', hy0⟩, rfl⟩
    have hyC'_set : y ∈ (C' : Set (n → E)) := hyC'
    rw [hC'] at hyC'_set
    obtain ⟨x, hxC, rfl⟩ := hyC'_set
    exact ⟨x, ⟨hxC, fun h0 ↦ hy0 (by dsimp only; rw [h0, Matrix.zero_vecMul])⟩,
      (vectorRankWeight_vecMul_map_gl A x).symm⟩
  · rintro ⟨x, ⟨hxC, hx0⟩, rfl⟩
    let y := Matrix.vecMul x (A.1.map (algebraMap F E))
    have hyC' : y ∈ C' := by change y ∈ (C' : Set (n → E)); rw [hC']; exact ⟨x, hxC, rfl⟩
    have hy0 : y ≠ 0 := fun h0 ↦ hx0 (by
      have hinv : Matrix.vecMul y ((A⁻¹).1.map (algebraMap F E)) = x := by
        dsimp only [y]
        rw [Matrix.vecMul_vecMul, ← Matrix.map_mul, Units.mul_inv,
          Matrix.map_one _ (map_zero _) (map_one _), Matrix.vecMul_one]
      rw [h0, Matrix.zero_vecMul] at hinv; exact hinv.symm)
    exact ⟨y, ⟨hyC', hy0⟩, vectorRankWeight_vecMul_map_gl A x⟩

theorem AreEquivVectorCodes.isDivisibleVectorCode_iff {F E n : Type*} [Field F] [Field E]
    [Algebra F E] [Fintype n] [DecidableEq n] {e : ℕ} {C C' : TauCeti.LinearCode E n}
    (h : AreEquivVectorCodes F C C') :
    IsDivisibleVectorCode F e C ↔ IsDivisibleVectorCode F e C' := by
  suffices aux : ∀ {D D' : TauCeti.LinearCode E n},
      AreEquivVectorCodes F D D' → IsDivisibleVectorCode F e D → IsDivisibleVectorCode F e D' from
    ⟨aux h, aux (areEquivVectorCodes_symm h)⟩
  intro D D' hDD' hdiv
  rw [areEquivVectorCodes_iff] at hDD'
  obtain ⟨A, hD'⟩ := hDD'
  rw [Papers.arxiv_2211_08180.isDivisibleVectorCode_iff] at hdiv ⊢
  intro y hy
  have hy_set : y ∈ (D' : Set (n → E)) := hy
  rw [hD'] at hy_set
  obtain ⟨x, hxD, rfl⟩ := hy_set
  rw [vectorRankWeight_vecMul_map_gl A x]; exact hdiv x hxD

theorem AreEquivVectorCodes.isVectorRankCodeParams_iff {F E : Type*} [Field F] [Field E]
    [Algebra F E] {n k d : ℕ} {C C' : TauCeti.LinearCode E (Fin n)}
    (h : AreEquivVectorCodes F C C') :
    IsVectorRankCodeParams F k d C ↔ IsVectorRankCodeParams F k d C' := by
  rw [Papers.arxiv_2211_08180.isVectorRankCodeParams_iff,
    Papers.arxiv_2211_08180.isVectorRankCodeParams_iff,
    h.finrank_eq, h.minVectorRankDist_eq]

end VectorIsometries

/-! ### 2. Non-degenerate Vector Rank Metric Codes (`main.tex:425-427`) -/

section NondegenerateCodes

/-- An `E`-linear vector code `C` is **non-degenerate** over `F` (`main.tex:425-427`) iff no
nonzero `a : n → F` satisfies `∑ i, algebraMap F E (a i) * x i = 0` for all `x ∈ C`. -/
def IsNondegenerateVectorCode (F : Type*) [Field F] {E n : Type*} [Field E] [Algebra F E]
    [Fintype n] (C : TauCeti.LinearCode E n) : Prop :=
  ∀ (a : n → F), (∀ x ∈ C, ∑ i : n, algebraMap F E (a i) * x i = 0) → a = 0

theorem isNondegenerateVectorCode_def (F : Type*) [Field F] {E n : Type*} [Field E]
    [Algebra F E] [Fintype n] (C : TauCeti.LinearCode E n) :
    IsNondegenerateVectorCode F C =
      ∀ (a : n → F), (∀ x ∈ C, ∑ i : n, algebraMap F E (a i) * x i = 0) → a = 0 := by
  rfl

@[simp, grind =]
theorem isNondegenerateVectorCode_iff {F E n : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype n] {C : TauCeti.LinearCode E n} :
    IsNondegenerateVectorCode F C ↔
      ∀ (a : n → F), (∀ x ∈ C, ∑ i : n, algebraMap F E (a i) * x i = 0) → a = 0 := by
  rfl

private lemma linearIndependent_col_iff_nondegenerate {F E n ρ : Type*} [Field F] [Field E]
    [Algebra F E] [Fintype n] [Fintype ρ] {C : TauCeti.LinearCode E n}
    {G : Matrix ρ n E} (hG : C.IsGeneratorMatrix G) :
    LinearIndependent F G.col ↔ IsNondegenerateVectorCode F C := by
  rw [Fintype.linearIndependent_iff, isNondegenerateVectorCode_iff]
  have hsum_eq : ∀ a : n → F,
      (∑ i : n, a i • G.col i) = 0 ↔
        ∀ x ∈ C, ∑ i : n, algebraMap F E (a i) * x i = 0 := fun a ↦ by
    constructor
    · intro h0 x hx
      obtain ⟨c, rfl⟩ := (TauCeti.LinearCode.isGeneratorMatrix_iff_forall.mp hG).1 x hx
      have hcoord : ∀ r : ρ, (∑ i : n, algebraMap F E (a i) * G r i) = 0 := fun r ↦ by
        simpa [Finset.sum_apply, Algebra.smul_def] using congr_fun h0 r
      calc (∑ i : n, algebraMap F E (a i) * (c ᵥ* G) i)
          = ∑ i : n, algebraMap F E (a i) * ∑ r : ρ, c r * G r i := by
            simp [Matrix.vecMul, dotProduct]
        _ = ∑ r : ρ, c r * ∑ i : n, algebraMap F E (a i) * G r i := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
        _ = 0 := by simp [hcoord]
    · intro h0; ext r
      have hr := h0 (G.row r) (by
        rw [← (TauCeti.LinearCode.isGeneratorMatrix_def C G).mp hG]
        exact Matrix.row_mem_generatedBy G r)
      simpa [Finset.sum_apply, Algebra.smul_def] using hr
  exact ⟨fun hli a ha ↦ funext (hli a ((hsum_eq a).mpr ha)),
    fun hnd a ha ↦ congr_fun (hnd a ((hsum_eq a).mp ha))⟩

theorem IsNondegenerateVectorCode.linearIndependent_col {F E n ρ : Type*} [Field F] [Field E]
    [Algebra F E] [Fintype n] [Fintype ρ] {C : TauCeti.LinearCode E n}
    (hC : IsNondegenerateVectorCode F C) {G : Matrix ρ n E} (hG : C.IsGeneratorMatrix G) :
    LinearIndependent F G.col :=
  (linearIndependent_col_iff_nondegenerate hG).mpr hC

theorem isNondegenerateVectorCode_of_isGeneratorMatrix_linearIndependent
    {F E n ρ : Type*} [Field F] [Field E] [Algebra F E] [Fintype n] [Fintype ρ]
    {C : TauCeti.LinearCode E n} {G : Matrix ρ n E}
    (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.col) :
    IsNondegenerateVectorCode F C :=
  (linearIndependent_col_iff_nondegenerate hG).mp hli

theorem isNondegenerateVectorCode_iff_forall_generatorMatrix.{u} {F E n : Type*} [Field F]
    [Field E] [Algebra F E] [Fintype n] {C : TauCeti.LinearCode E n} :
    IsNondegenerateVectorCode F C ↔
      ∀ (ρ : Type u) [Fintype ρ] (G : Matrix ρ n E),
        C.IsGeneratorMatrix G → LinearIndependent F G.col := by
  refine ⟨fun hC ρ _ G hG ↦ hC.linearIndependent_col hG, fun h ↦ ?_⟩
  obtain ⟨G₀, hG₀, _⟩ := TauCeti.LinearCode.exists_isGeneratorMatrix C
  let G : Matrix (ULift.{u} (Fin (Module.finrank E C))) n E := G₀.submatrix ULift.down id
  have hG : C.IsGeneratorMatrix G := by
    rw [TauCeti.LinearCode.isGeneratorMatrix_def, Matrix.generatedBy_eq_span_rows]
    have hrange : Set.range G.row = Set.range G₀.row := by
      ext v; exact ⟨fun ⟨⟨r⟩, hr⟩ ↦ ⟨r, hr⟩, fun ⟨r, hr⟩ ↦ ⟨⟨r⟩, hr⟩⟩
    rw [hrange, ← Matrix.generatedBy_eq_span_rows]
    exact (TauCeti.LinearCode.isGeneratorMatrix_def C G₀).mp hG₀
  exact isNondegenerateVectorCode_of_isGeneratorMatrix_linearIndependent hG
    (h (ULift.{u} (Fin (Module.finrank E C))) G hG)

theorem isNondegenerateVectorCode_iff_exists_generatorMatrix {F E n : Type*} [Field F] [Field E]
    [Algebra F E] [Fintype n] {C : TauCeti.LinearCode E n} :
    IsNondegenerateVectorCode F C ↔
      ∃ G : Matrix (Fin (Module.finrank E C)) n E,
        C.IsGeneratorMatrix G ∧ LinearIndependent F G.col :=
  ⟨fun hC ↦ let ⟨G, hG, _⟩ := TauCeti.LinearCode.exists_isGeneratorMatrix C
    ⟨G, hG, hC.linearIndependent_col hG⟩,
   fun ⟨_, hG, hli⟩ ↦ isNondegenerateVectorCode_of_isGeneratorMatrix_linearIndependent hG hli⟩

theorem AreEquivVectorCodes.isNondegenerateVectorCode_iff {F E n : Type*} [Field F] [Field E]
    [Algebra F E] [Fintype n] [DecidableEq n] {C C' : TauCeti.LinearCode E n}
    (h : AreEquivVectorCodes F C C') :
    IsNondegenerateVectorCode F C ↔ IsNondegenerateVectorCode F C' := by
  suffices aux : ∀ {D D' : TauCeti.LinearCode E n}, AreEquivVectorCodes F D D' →
      IsNondegenerateVectorCode F D → IsNondegenerateVectorCode F D' from
    ⟨aux h, aux (areEquivVectorCodes_symm h)⟩
  intro D D' hDD' hnd
  rw [areEquivVectorCodes_iff] at hDD'
  rw [Papers.arxiv_2211_08180.isNondegenerateVectorCode_iff] at hnd ⊢
  obtain ⟨A, hD'⟩ := hDD'
  intro a ha
  have hAa : A.1 *ᵥ a = 0 := hnd (A.1 *ᵥ a) fun x hx ↦ by
    have hx' : Matrix.vecMul x (A.1.map (algebraMap F E)) ∈ D' := by
      change Matrix.vecMul x (A.1.map (algebraMap F E)) ∈ (D' : Set (n → E))
      rw [hD']; exact ⟨x, hx, rfl⟩
    calc (∑ j : n, algebraMap F E ((A.1 *ᵥ a) j) * x j)
        = ∑ j : n, (∑ i : n, algebraMap F E (A.1 j i) * algebraMap F E (a i)) * x j := by
          simp [Matrix.mulVec, dotProduct, map_sum, map_mul]
      _ = ∑ i : n, algebraMap F E (a i) * (Matrix.vecMul x (A.1.map (algebraMap F E))) i := by
          simp_rw [Finset.sum_mul, Matrix.vecMul, dotProduct, Matrix.map_apply, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      _ = 0 := ha _ hx'
  calc a = 1 *ᵥ a := (Matrix.one_mulVec a).symm
    _ = ((A⁻¹).1 * A.1) *ᵥ a := by rw [Units.inv_mul]
    _ = (A⁻¹).1 *ᵥ (A.1 *ᵥ a) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = 0 := by rw [hAa, Matrix.mulVec_zero]

/-- If `C` is non-degenerate over `F` and `[FiniteDimensional F E]`, then
`Fintype.card n ≤ Module.finrank E C * Module.finrank F E`. -/
theorem IsNondegenerateVectorCode.finrank_le {F E n : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype n] [FiniteDimensional F E] {C : TauCeti.LinearCode E n}
    (hC : IsNondegenerateVectorCode F C) :
    Fintype.card n ≤ Module.finrank E C * Module.finrank F E := by
  obtain ⟨G, hG, _⟩ := TauCeti.LinearCode.exists_isGeneratorMatrix C
  have hle := (hC.linearIndependent_col hG).fintype_card_le_finrank
  rwa [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at hle

end NondegenerateCodes

end Papers.arxiv_2211_08180
