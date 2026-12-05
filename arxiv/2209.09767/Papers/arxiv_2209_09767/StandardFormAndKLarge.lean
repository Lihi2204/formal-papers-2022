module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Adriaensen, Simeon Ball, "On additive
   MDS codes with linear projections", arXiv:2209.09767, https://arxiv.org/abs/2209.09767, DOI:
   https://doi.org/10.1016/j.ffa.2023.102255. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_09767.Defs
public import PaperLib.FieldTheory.Finite.DicksonAlgebra
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.InformationTheory.Coding.Duality
import TauCeti.InformationTheory.Coding.Elementary.Basic
import TauCeti.InformationTheory.Coding.GeneratorParityCheck
import TauCeti.InformationTheory.Coding.Matrix
import TauCeti.InformationTheory.Coding.Reindex

/-!
# Standard Form, Bounds on `n_q(k)`, and the Case `k ≥ 4`

Formalization of Section 5 (introduction and Section 5.1) and Theorem 1.2 of Sam Adriaensen and
Simeon Ball, *"On additive MDS codes with linear projections"* (`arXiv:2209.09767`), using
standard Lean axioms only:

1. **Standard form existence**: `exists_standardForm_of_isAdditiveMDS` and
   `isEquivalentToLinear_codeProjSet_of_map_coordMap`.
2. **Characterization of linear equivalence in standard form (`LmEqLin`)**: `lmEqLin`.
3. **Frobenius conjugation normalization (`RmkLinCoeff`)**: `conj_comp_qFrobPow` and
   `exists_conj_coeff_zero_ne_zero`.
4. **Elementary bounds on `n_q(k)` (`maxLinearMDSLength`)**: `add_one_le_maxLinearMDSLength`,
   `card_add_one_le_maxLinearMDSLength`, `maxLinearMDSLength_le_card_add_sub_one`,
   `maxLinearMDSLength_eq_add_one_of_card_le`, `maxLinearMDSLength_mono_extension`, and
   `maxLinearMDSLength_mono_subfield_finrank`.
5. **Semilinearity, `k > 3` main theorem, and `k = 4` tightness construction**: formalized in
   `Papers.arxiv-2209.09767.CaseKLarge`.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_09767

/-! ### 1. Standard Form Existence and Projection Equivalence -/

section StandardFormExistence

variable {F E ι κ : Type*} [Field F] [Field E] [Algebra F E]

private theorem hammingDist_coordMap [Fintype ι] [Fintype κ] [DecidableEq E]
    (σ : κ ≃ ι) (φ : κ → (E ≃ₗ[F] E)) (x y : ι → E) :
    hammingDist (coordMap σ φ x) (coordMap σ φ y) = hammingDist x y := by
  simp only [hammingDist]
  refine Finset.card_bij (fun i _ ↦ σ i) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ σ.injective h)
    (fun j hj ↦ ?_)
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun h ↦ (Finset.mem_filter.mp hi).2 (congrArg (φ i) h)⟩
  · refine ⟨σ.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, σ.apply_symm_apply j⟩
    have hj' := (Finset.mem_filter.mp hj).2
    simpa [coordMap_apply] using fun h ↦ hj' ((φ (σ.symm j)).injective h)

private theorem isAdditiveMDS_map_coordMap_iff [Fintype ι] [Fintype κ] [DecidableEq E]
    (C : Submodule F (ι → E)) (σ : κ ≃ ι) (φ : κ → (E ≃ₗ[F] E)) (k : ℕ) :
    IsAdditiveMDS (C.map (coordMap σ φ).toLinearMap) k ↔ IsAdditiveMDS C k := by
  rw [isAdditiveMDS_iff, isAdditiveMDS_iff, Fintype.card_congr σ]
  have hfin : Module.finrank F (C.map (coordMap σ φ).toLinearMap) = Module.finrank F C :=
    (Submodule.equivMapOfInjective (coordMap σ φ).toLinearMap (coordMap σ φ).injective C).symm
      |>.finrank_eq
  have hset : ((C.map (coordMap σ φ).toLinearMap : Submodule F (κ → E)) : Set (κ → E)) =
      (coordMap σ φ) '' (C : Set (ι → E)) := by ext y; simp
  rw [hfin, hset, Set.hammingMinDist_image (coordMap σ φ)
    fun x _ y _ _ ↦ hammingDist_coordMap σ φ x y]

private theorem isEquivalentToLinear_of_isFqEquivalent
    {C₁ : Submodule F (ι → E)} {C₂ : Submodule F (κ → E)}
    (h : IsFqEquivalent C₁ C₂) (h₂ : IsEquivalentToLinear C₂) :
    IsEquivalentToLinear C₁ := by
  obtain ⟨σ, φ, hφ⟩ := isFqEquivalent_iff.mp h
  obtain ⟨D, hD⟩ := isEquivalentToLinear_iff.mp h₂
  obtain ⟨τ, ψ, hψ⟩ := isFqEquivalent_iff.mp hD
  rw [isEquivalentToLinear_iff]
  refine ⟨TauCeti.reindex D (σ.symm.trans τ.symm),
    ((isFqEquivalent_iff.mpr ⟨σ, φ, hφ⟩).trans (isFqEquivalent_iff.mpr ⟨τ, ψ, hψ⟩)).trans ?_⟩
  rw [isFqEquivalent_iff]
  refine ⟨σ.symm.trans τ.symm, fun _ ↦ LinearEquiv.refl F E, ?_⟩
  ext x
  simp only [Submodule.mem_map, Submodule.restrictScalars_mem, TauCeti.mem_reindex]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ ⟨y, hy, fun j ↦ congrFun hyx j⟩,
    fun ⟨y, hy, hyx⟩ ↦ ⟨y, hy, funext hyx⟩⟩

/-- `IsEquivalentToLinear` is invariant under `F`-equivalence of codes (even across different
index types). -/
theorem isEquivalentToLinear_iff_of_isFqEquivalent
    {C₁ : Submodule F (ι → E)} {C₂ : Submodule F (κ → E)} (h : IsFqEquivalent C₁ C₂) :
    IsEquivalentToLinear C₁ ↔ IsEquivalentToLinear C₂ :=
  ⟨isEquivalentToLinear_of_isFqEquivalent h.symm, isEquivalentToLinear_of_isFqEquivalent h⟩

/-- If `D = C.map (coordMap σ φ)`, then `codeProjSet C A` is `F`-equivalent to
`codeProjSet D (σ ⁻¹' A)`. -/
theorem isFqEquivalent_codeProjSet_of_map_coordMap
    {C : Submodule F (ι → E)} {D : Submodule F (κ → E)}
    (σ : κ ≃ ι) (φ : κ → (E ≃ₗ[F] E))
    (hCD : C.map (coordMap σ φ).toLinearMap = D) (A : Set ι) :
    IsFqEquivalent (codeProjSet C A) (codeProjSet D (σ ⁻¹' A)) := by
  rw [isFqEquivalent_iff]
  let σ' : {j : κ // j ∉ σ ⁻¹' A} ≃ {i : ι // i ∉ A} :=
    { toFun := fun j ↦ ⟨σ j.1, j.2⟩
      invFun := fun i ↦ ⟨σ.symm i.1, by simp [i.2]⟩
      left_inv := fun j ↦ Subtype.ext (σ.symm_apply_apply j.1)
      right_inv := fun i ↦ Subtype.ext (σ.apply_symm_apply i.1) }
  refine ⟨σ', fun j ↦ φ j.1, ?_⟩
  ext y
  simp only [Submodule.mem_map, mem_codeProjSet]
  constructor
  · rintro ⟨z, ⟨x, hxC, hxA, hxz⟩, rfl⟩
    exact ⟨coordMap σ φ x, hCD ▸ Submodule.mem_map_of_mem hxC,
      fun i hi ↦ by simp only [coordMap_apply, hxA (σ i) hi, map_zero],
      fun j ↦ congrArg (φ j.1) (hxz ⟨σ j.1, j.2⟩)⟩
  · rintro ⟨w, hwD, hwA, hwy⟩
    obtain ⟨x, hxC, rfl⟩ := Submodule.mem_map.mp (hCD ▸ hwD)
    refine ⟨fun i ↦ x i.1, ⟨x, hxC, fun i hi ↦ ?_, fun _ ↦ rfl⟩, funext hwy⟩
    have h0 := hwA (σ.symm i) (by simp [hi])
    simp only [LinearEquiv.coe_coe, coordMap_apply, Equiv.apply_symm_apply] at h0
    exact (φ (σ.symm i)).injective (by simpa using h0)

/-- If `C.map (coordMap σ φ) = D`, then the projection of `C` from `A` is equivalent to a linear
code if and only if the projection of `D` from `σ ⁻¹' A` is equivalent to a linear code. -/
theorem isEquivalentToLinear_codeProjSet_of_map_coordMap
    {C : Submodule F (ι → E)} {D : Submodule F (κ → E)}
    (σ : κ ≃ ι) (φ : κ → (E ≃ₗ[F] E))
    (hCD : C.map (coordMap σ φ).toLinearMap = D) (A : Set ι) :
    IsEquivalentToLinear (codeProjSet C A) ↔ IsEquivalentToLinear (codeProjSet D (σ ⁻¹' A)) :=
  isEquivalentToLinear_iff_of_isFqEquivalent
    (isFqEquivalent_codeProjSet_of_map_coordMap σ φ hCD A)

private theorem hammingNorm_le_of_eq_zero_on {n : ℕ} [DecidableEq E]
    (y : Fin n → E) (S : Finset (Fin n)) (hS : ∀ i ∈ S, y i = 0) :
    hammingNorm y ≤ n - S.card := by
  have hsub : Finset.univ.filter (fun i : Fin n ↦ y i ≠ 0) ⊆ Sᶜ := fun i hi ↦
    Finset.mem_compl.mpr fun hm ↦ (Finset.mem_filter.mp hi).2 (hS i hm)
  calc
    hammingNorm y ≤ Sᶜ.card := Finset.card_le_card hsub
    _ = n - S.card := by simp [Finset.card_compl]

private theorem card_filter_lt_fin {k n : ℕ} (hkn : k ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ i.1 < k).card = k :=
  (Finset.card_bij (fun (i : Fin n) hi ↦ (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin k))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun j _ ↦ ⟨⟨j.1, by omega⟩, by simp, rfl⟩)).trans (by simp)

private theorem exists_graphForm_of_isAdditiveMDS
    [Finite E] [DecidableEq E] {k n : ℕ} (hkn : k + 1 ≤ n)
    (C₁ : Submodule F (Fin n → E)) (hMDS₁ : IsAdditiveMDS C₁ k) :
    ∃ f₀ : (Fin k → E) →ₗ[F] (Fin (n - k) → E),
      C₁ = standardFormCode f₀ ∧ ∀ r j, Function.Bijective (componentMap f₀ r j) := by
  have hMDS₁' := isAdditiveMDS_iff.mp hMDS₁
  have hdist₁ : (C₁ : Set (Fin n → E)).hammingMinDist = n - k + 1 := by
    simpa [Fintype.card_fin] using hMDS₁'.2
  let π : C₁ →ₗ[F] (Fin k → E) :=
    { toFun := fun c j ↦ c.1 ⟨j.1, by omega⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hπ_inj : Function.Injective π := by
    rw [injective_iff_map_eq_zero]; intro c hc; by_contra hc0
    have hnorm := hammingNorm_le_of_eq_zero_on c.1 (Finset.univ.filter fun i : Fin n ↦ i.1 < k)
      fun i hi ↦ congrFun hc ⟨i.1, (Finset.mem_filter.mp hi).2⟩
    rw [card_filter_lt_fin (by omega : k ≤ n)] at hnorm
    have hmin : n - k + 1 ≤ hammingNorm c.1 :=
      hdist₁ ▸ Set.hammingMinDist_le_hammingNorm C₁.zero_mem c.2 (fun h ↦ hc0 (Subtype.ext h))
    omega
  have hfin_eq : Module.finrank F C₁ = Module.finrank F (Fin k → E) := by
    rw [hMDS₁'.1, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
  let e : C₁ ≃ₗ[F] (Fin k → E) := LinearEquiv.ofBijective π
    ⟨hπ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp hπ_inj⟩
  let f₀ : (Fin k → E) →ₗ[F] (Fin (n - k) → E) :=
    { toFun := fun x r ↦ (e.symm x).1 ⟨k + r.1, by omega⟩
      map_add' := fun _ _ ↦ by ext r; simp
      map_smul' := fun _ _ ↦ by ext r; simp }
  have hC₁_eq : C₁ = standardFormCode f₀ := by
    ext y; rw [mem_standardFormCode]
    refine ⟨fun hy ↦ ⟨π ⟨y, hy⟩, funext fun i ↦ ?_⟩, fun ⟨x, hx⟩ ↦ ?_⟩
    · by_cases hi : i.1 < k
      · simp [standardFormGraphMap_apply_lt, hi, π]
      · rw [standardFormGraphMap_apply_ge _ _ _ hi]
        have hesymm : e.symm (π ⟨y, hy⟩) = ⟨y, hy⟩ := e.symm_apply_apply ⟨y, hy⟩
        change (e.symm (π ⟨y, hy⟩)).1 ⟨k + (i.1 - k), by omega⟩ = y i
        rw [hesymm]; exact congrArg y (Fin.ext (by dsimp; omega))
    · subst hx
      have hgr : standardFormGraphMap f₀ x = (e.symm x).1 := funext fun i ↦ by
        by_cases hi : i.1 < k
        · rw [standardFormGraphMap_apply_lt _ _ _ hi]
          exact (congrFun (e.apply_symm_apply x) ⟨i.1, hi⟩).symm
        · rw [standardFormGraphMap_apply_ge _ _ _ hi]
          exact congrArg (e.symm x).1 (Fin.ext (by dsimp; omega))
      exact hgr ▸ (e.symm x).2
  refine ⟨f₀, hC₁_eq, fun r j ↦ ?_⟩
  have hinj : Function.Injective (componentMap f₀ r j) := by
    rw [injective_iff_map_eq_zero]; intro x hx; by_contra hx0
    have hyC₁ : standardFormGraphMap f₀ (Pi.single j x) ∈ C₁ :=
      hC₁_eq.symm ▸ mem_standardFormCode.mpr ⟨Pi.single j x, rfl⟩
    have hy0 : standardFormGraphMap f₀ (Pi.single j x) ≠ 0 := fun h0 ↦ by
      have := congrFun h0 ⟨j.1, by omega⟩
      rw [standardFormGraphMap_apply_lt f₀ (Pi.single j x) ⟨j.1, by omega⟩ j.2,
        Pi.single_eq_same, Pi.zero_apply] at this
      exact hx0 this
    let S₁ : Finset (Fin n) := (Finset.univ.filter fun i : Fin n ↦ i.1 < k).erase ⟨j.1, by omega⟩
    let idx : Fin n := ⟨k + r.1, by omega⟩
    have hidx : idx ∉ S₁ := by
      simp only [S₁, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, idx]; omega
    have hScard : (insert idx S₁).card = k := by
      rw [Finset.card_insert_of_notMem hidx, Finset.card_erase_of_mem (by simp [j.2]),
        card_filter_lt_fin (by omega : k ≤ n)]
      have := j.2; omega
    have hnorm := hammingNorm_le_of_eq_zero_on (standardFormGraphMap f₀ (Pi.single j x))
      (insert idx S₁) fun i hi ↦ by
        rcases Finset.mem_insert.mp hi with rfl | hi₁
        · rw [standardFormGraphMap_apply_ge _ _ _ (by simp [idx])]
          exact (congrArg (f₀ (Pi.single j x)) (Fin.ext (by simp [idx]))).trans hx
        · simp only [S₁, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁
          rw [standardFormGraphMap_apply_lt _ _ _ hi₁.2]
          exact Pi.single_eq_of_ne (M := fun _ : Fin k ↦ E)
            (fun h ↦ hi₁.1 (Fin.ext (by simpa using congrArg Fin.val h))) x
    rw [hScard] at hnorm
    have hmin : n - k + 1 ≤ hammingNorm (standardFormGraphMap f₀ (Pi.single j x)) :=
      hdist₁ ▸ Set.hammingMinDist_le_hammingNorm C₁.zero_mem hyC₁ hy0
    omega
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

private theorem normalize_graphForm_to_standardForm
    {k n : ℕ} (hk : 1 ≤ k) (hkn : k + 1 ≤ n)
    (f₀ : (Fin k → E) →ₗ[F] (Fin (n - k) → E))
    (hbij : ∀ r j, Function.Bijective (componentMap f₀ r j)) :
    ∃ (f : (Fin k → E) →ₗ[F] (Fin (n - k) → E)) (φ : Fin n → (E ≃ₗ[F] E)),
      (standardFormCode f₀).map (coordMap (Equiv.refl (Fin n)) φ).toLinearMap =
        standardFormCode f ∧
      IsStandardFormMap hk hkn f ∧
      ∀ r j, Function.Bijective (componentMap f r j) := by
  let ψ₀ : Fin (n - k) → Fin k → (E ≃ₗ[F] E) := fun r j ↦
    LinearEquiv.ofBijective (componentMap f₀ r j) (hbij r j)
  let r₀ : Fin (n - k) := ⟨0, by omega⟩
  let j₀ : Fin k := ⟨0, hk⟩
  let α : Fin k → (E ≃ₗ[F] E) := fun j ↦ ψ₀ r₀ j
  let β : Fin (n - k) → (E ≃ₗ[F] E) := fun r ↦ ((α j₀).symm.trans (ψ₀ r j₀)).symm
  let φ : Fin n → (E ≃ₗ[F] E) := fun i ↦
    if h : i.1 < k then α ⟨i.1, h⟩ else β ⟨i.1 - k, by omega⟩
  let αInv : (Fin k → E) →ₗ[F] (Fin k → E) :=
    { toFun := fun y j ↦ (α j).symm (y j)
      map_add' := fun _ _ ↦ by ext j; exact map_add (α j).symm _ _
      map_smul' := fun _ _ ↦ by ext j; exact map_smul (α j).symm _ _ }
  let βMap : (Fin (n - k) → E) →ₗ[F] (Fin (n - k) → E) :=
    { toFun := fun z r ↦ β r (z r)
      map_add' := fun _ _ ↦ by ext r; exact map_add (β r) _ _
      map_smul' := fun _ _ ↦ by ext r; exact map_smul (β r) _ _ }
  let f : (Fin k → E) →ₗ[F] (Fin (n - k) → E) := βMap.comp (f₀.comp αInv)
  have hf_apply : ∀ (y : Fin k → E) (r : Fin (n - k)),
      f y r = β r (f₀ (fun j ↦ (α j).symm (y j)) r) := fun _ _ ↦ rfl
  have hmap_eq : (standardFormCode f₀).map (coordMap (Equiv.refl (Fin n)) φ).toLinearMap =
      standardFormCode f := by
    ext z; simp only [Submodule.mem_map, mem_standardFormCode]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      refine ⟨fun j ↦ α j (x j), funext fun i ↦ ?_⟩
      by_cases hi : i.1 < k
      · rw [standardFormGraphMap_apply_lt _ _ _ hi, LinearEquiv.coe_coe, coordMap_apply,
          Equiv.refl_apply, standardFormGraphMap_apply_lt _ _ _ hi]; simp [φ, hi]
      · rw [standardFormGraphMap_apply_ge _ _ _ hi, LinearEquiv.coe_coe, coordMap_apply,
          Equiv.refl_apply, standardFormGraphMap_apply_ge _ _ _ hi, hf_apply]
        have hφ : φ i = β ⟨i.1 - k, by omega⟩ := by simp [φ, hi]
        rw [hφ]; congr 1
        exact congrFun (congrArg f₀ (funext fun j ↦ (α j).symm_apply_apply (x j))) _
    · rintro ⟨y, rfl⟩
      refine ⟨standardFormGraphMap f₀ (fun j ↦ (α j).symm (y j)), ⟨_, rfl⟩, funext fun i ↦ ?_⟩
      by_cases hi : i.1 < k
      · rw [LinearEquiv.coe_coe, coordMap_apply, Equiv.refl_apply,
          standardFormGraphMap_apply_lt _ _ _ hi, standardFormGraphMap_apply_lt _ _ _ hi]
        simp [φ, hi]
      · rw [LinearEquiv.coe_coe, coordMap_apply, Equiv.refl_apply,
          standardFormGraphMap_apply_ge _ _ _ hi, standardFormGraphMap_apply_ge _ _ _ hi, hf_apply]
        have hφ : φ i = β ⟨i.1 - k, by omega⟩ := by simp [φ, hi]
        rw [hφ]
  have hf_std : IsStandardFormMap hk hkn f := by
    rw [isStandardFormMap_iff]
    refine ⟨fun y ↦ ?_, fun r x ↦ ?_⟩
    · have hβ0 : ∀ w : E, β r₀ w = w := fun w ↦
        ((α j₀).symm.trans (α j₀)).injective (by simp [β, α])
      rw [hf_apply, hβ0, apply_eq_sum_componentMap]
      exact Finset.sum_congr rfl fun j _ ↦ (α j).apply_symm_apply (y j)
    · rw [hf_apply]
      have hsing : (fun j ↦ (α j).symm ((Pi.single j₀ x : Fin k → E) j)) =
          Pi.single j₀ ((α j₀).symm x) := funext fun j ↦ by
        by_cases hj : j = j₀
        · subst hj; simp
        · simp [hj]
      rw [hsing]; exact ((α j₀).symm.trans (ψ₀ r j₀)).symm_apply_apply x
  refine ⟨f, φ, hmap_eq, hf_std, fun r j ↦ ?_⟩
  have heq : componentMap f r j = ((α j).symm.trans ((ψ₀ r j).trans (β r))).toLinearMap := by
    ext x; rw [componentMap_apply, hf_apply]
    have hsing : (fun j' ↦ (α j').symm ((Pi.single j x : Fin k → E) j')) =
        Pi.single j ((α j).symm x) := funext fun j' ↦ by
      by_cases hj : j' = j
      · subst hj; simp
      · simp [hj]
    rw [hsing]; rfl
  rw [heq]; exact ((α j).symm.trans ((ψ₀ r j).trans (β r))).bijective

/-- Every additive `(n, q^{hk}, n - k + 1)_{q^h}` MDS code `C` (with `1 ≤ k`, `k + 1 ≤ n`) can be
put into standard form after any chosen coordinate bijection `σ : Fin n ≃ ι`, without further
coordinate permutations, with every component map bijective. -/
theorem exists_standardForm_of_isAdditiveMDS
    [Finite E] [DecidableEq E] [Fintype ι]
    (C : Submodule F (ι → E)) {k n : ℕ} (_hn : Fintype.card ι = n) (hk : 1 ≤ k) (hkn : k + 1 ≤ n)
    (hMDS : IsAdditiveMDS C k) (σ : Fin n ≃ ι) :
    ∃ (f : (Fin k → E) →ₗ[F] (Fin (n - k) → E)) (φ : Fin n → (E ≃ₗ[F] E)),
      C.map (coordMap σ φ).toLinearMap = standardFormCode f ∧
        IsStandardFormMap hk hkn f ∧
        IsAdditiveMDS (standardFormCode f) k ∧
        ∀ r j, Function.Bijective (componentMap f r j) := by
  let C₁ : Submodule F (Fin n → E) :=
    C.map (coordMap σ (fun _ ↦ LinearEquiv.refl F E)).toLinearMap
  obtain ⟨f₀, hC₁_eq, hbij₀⟩ := exists_graphForm_of_isAdditiveMDS hkn C₁
    ((isAdditiveMDS_map_coordMap_iff C σ _ k).mpr hMDS)
  obtain ⟨f, φ, hmap, hf_std, hf_bij⟩ := normalize_graphForm_to_standardForm hk hkn f₀ hbij₀
  have hmap_eq : C.map (coordMap σ φ).toLinearMap = standardFormCode f := by
    have hcomp : (coordMap σ φ).toLinearMap =
        (coordMap (Equiv.refl (Fin n)) φ).toLinearMap.comp
          (coordMap σ (fun _ ↦ LinearEquiv.refl F E)).toLinearMap := by ext x i; simp
    rw [hcomp, Submodule.map_comp]
    change C₁.map (coordMap (Equiv.refl (Fin n)) φ).toLinearMap = standardFormCode f
    rw [hC₁_eq]
    exact hmap
  exact ⟨f, φ, hmap_eq, hf_std, hmap_eq ▸ (isAdditiveMDS_map_coordMap_iff C σ φ k).mpr hMDS, hf_bij⟩

end StandardFormExistence

/-! ### 2. Lemma 5.2 (`LmEqLin`) -/

section Lemma52

/-- **Lemma 5.2** (`LmEqLin`): An `F`-linear code `standardFormCode f` in standard form is
`F`-equivalent to an `E`-linear code if and only if there exist `g : E ≃ₗ[F] E` and constants
`a : Fin (n - k) → Fin k → E` such that `componentMap f r j x = g (a r j * g.symm x)` for all
`r`, `j`, `x`. -/
theorem lmEqLin {F E : Type*} [Field F] [Field E] [Finite E] [Algebra F E]
    {k n : ℕ} (hk : 1 ≤ k) (hkn : k + 1 ≤ n)
    (f : (Fin k → E) →ₗ[F] (Fin (n - k) → E)) (hf : IsStandardFormMap hk hkn f) :
    IsEquivalentToLinear (standardFormCode f) ↔
      ∃ (g : E ≃ₗ[F] E) (a : Fin (n - k) → Fin k → E),
        ∀ r j x, componentMap f r j x = g (a r j * g.symm x) := by
  classical
  have : Fintype E := Fintype.ofFinite E
  rw [isStandardFormMap_iff] at hf
  constructor
  · intro hlin
    obtain ⟨D₀, hEq⟩ := isEquivalentToLinear_iff.mp hlin
    obtain ⟨σ, φ, hmap⟩ := isFqEquivalent_iff.mp hEq.symm
    let D : TauCeti.LinearCode E (Fin n) := TauCeti.reindex D₀ σ
    have hDmap : (D.restrictScalars F).map (coordMap (Equiv.refl (Fin n)) φ).toLinearMap =
        standardFormCode f := by
      ext y
      simp only [Submodule.mem_map, Submodule.restrictScalars_mem, D, TauCeti.mem_reindex]
      rw [← hmap, Submodule.mem_map]
      exact ⟨fun ⟨_, ⟨w, hw, hwz⟩, hy⟩ ↦ ⟨w, hw, by ext i; simpa [hwz i] using congrFun hy i⟩,
        fun ⟨w, hw, hy⟩ ↦ ⟨fun i ↦ w (σ i), ⟨w, hw, fun _ ↦ rfl⟩,
          by ext i; simpa using congrFun hy i⟩⟩
    let π : D →ₗ[E] (Fin k → E) :=
      { toFun := fun d j ↦ d.1 ⟨j.1, by omega⟩, map_add' := fun _ _ ↦ rfl, map_smul' :=
        fun _ _ ↦ rfl }
    have hπ_inj : Function.Injective π := by
      rw [injective_iff_map_eq_zero]; intro d hd
      have hmem : coordMap (Equiv.refl (Fin n)) φ d.1 ∈ standardFormCode f :=
        hDmap ▸ Submodule.mem_map_of_mem (p := D.restrictScalars F) d.2
      obtain ⟨x, hx⟩ := mem_standardFormCode.mp hmem
      have hx0 : x = 0 := funext fun j ↦ by
        have hj := congrFun hx ⟨j.1, by omega⟩
        rw [standardFormGraphMap_apply_lt f x ⟨j.1, by omega⟩ j.2] at hj
        simp only [coordMap_apply, Equiv.refl_apply] at hj
        have hdj : d.1 ⟨j.1, by omega⟩ = 0 := congrFun hd j
        rw [hdj, map_zero] at hj
        exact hj
      subst hx0
      exact Subtype.ext (funext fun i ↦ (φ i).injective (by
        have hi := congrFun hx i
        simp only [map_zero, Pi.zero_apply, coordMap_apply, Equiv.refl_apply] at hi
        simpa using hi.symm))
    have hcard_D : Fintype.card D = Fintype.card (Fin k → E) := by
      have hinj : Function.Injective (standardFormGraphMap f) := fun _ _ h ↦ funext fun j ↦ by
        simpa [standardFormGraphMap_apply_lt] using congrFun h ⟨j.1, by omega⟩
      let e₁ := (LinearEquiv.ofInjective (standardFormGraphMap f) hinj).trans
        (LinearEquiv.ofEq _ _ (standardFormCode_def f).symm)
      let e₂ := (Submodule.equivMapOfInjective (coordMap (Equiv.refl (Fin n)) φ).toLinearMap
        (coordMap (Equiv.refl (Fin n)) φ).injective (D.restrictScalars F)).trans
        (LinearEquiv.ofEq _ _ hDmap)
      exact (Fintype.card_congr e₂.toEquiv).trans (Fintype.card_congr e₁.toEquiv).symm
    let eD : D ≃ₗ[E] (Fin k → E) := LinearEquiv.ofBijective π
      ((Fintype.bijective_iff_injective_and_card π).mpr ⟨hπ_inj, hcard_D⟩)
    let L : (Fin k → E) →ₗ[E] (Fin (n - k) → E) :=
      { toFun := fun v r ↦ (eD.symm v).1 ⟨k + r.1, by omega⟩
        map_add' := fun _ _ ↦ by ext r; simp
        map_smul' := fun _ _ ↦ by ext r; simp }
    have hL_eq : ∀ (v : Fin k → E) (r : Fin (n - k)),
        φ ⟨k + r.1, by omega⟩ (L v r) = f (fun j ↦ φ ⟨j.1, by omega⟩ (v j)) r := by
      intro v r
      have hmem : coordMap (Equiv.refl (Fin n)) φ (eD.symm v).1 ∈ standardFormCode f :=
        hDmap ▸ Submodule.mem_map_of_mem (p := D.restrictScalars F) (eD.symm v).2
      obtain ⟨x, hx⟩ := mem_standardFormCode.mp hmem
      have hxv : x = fun j ↦ φ ⟨j.1, by omega⟩ (v j) := funext fun j ↦ by
        have hj := congrFun hx ⟨j.1, by omega⟩
        rw [standardFormGraphMap_apply_lt f x ⟨j.1, by omega⟩ j.2] at hj
        have hvj : (eD.symm v).1 ⟨j.1, by omega⟩ = v j := congrFun (eD.apply_symm_apply v) j
        simpa [coordMap_apply, hvj] using hj
      have hr := congrFun hx ⟨k + r.1, by omega⟩
      have hge : ¬ (⟨k + r.1, by omega⟩ : Fin n).1 < k := by dsimp; omega
      rw [standardFormGraphMap_apply_ge f x ⟨k + r.1, by omega⟩ hge, hxv] at hr
      rw [show (⟨k + r.1 - k, by omega⟩ : Fin (n - k)) = r from Fin.ext (by dsimp; omega)] at hr
      simpa [coordMap_apply, L] using hr.symm
    let c : Fin (n - k) → Fin k → E := fun r j ↦ L (Pi.single j 1) r
    have hL_single : ∀ (j : Fin k) (t : E) (r : Fin (n - k)),
        L (Pi.single j t) r = c r j * t := fun j t r ↦ by
      have hs : (Pi.single j t : Fin k → E) = t • Pi.single j (1 : E) := funext fun j' ↦ by
        by_cases hj : j' = j <;> simp [hj]
      rw [hs, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    have hsing_phi : ∀ (j : Fin k) (t : E),
        (fun j' : Fin k ↦ φ ⟨j'.1, by omega⟩ ((Pi.single j t : Fin k → E) j')) =
          Pi.single j (φ ⟨j.1, by omega⟩ t) := fun j t ↦ funext fun j' ↦ by
      by_cases hj : j' = j
      · subst hj; simp
      · simp [hj]
    let r₀ : Fin (n - k) := ⟨0, by omega⟩
    let j₀ : Fin k := ⟨0, hk⟩
    have hz_ne : ∀ j : Fin k, c r₀ j ≠ 0 := fun j hz ↦ by
      have h := hL_eq (Pi.single j 1) r₀
      rw [hL_single, mul_one, hz, map_zero, hsing_phi, hf.1, Finset.sum_pi_single'] at h
      simp only [Finset.mem_univ, ↓reduceIte] at h
      exact one_ne_zero ((φ ⟨j.1, by omega⟩).injective (by simpa using h.symm))
    have hcr0_ne : ∀ r : Fin (n - k), c r j₀ ≠ 0 := fun r hc0 ↦ by
      have h := hL_eq (Pi.single j₀ 1) r
      rw [hL_single, mul_one, hc0, map_zero, hsing_phi, hf.2] at h
      exact one_ne_zero ((φ ⟨j₀.1, by omega⟩).injective (by simpa using h.symm))
    let g : E ≃ₗ[F] E := φ ⟨k + r₀.1, by omega⟩
    let u : Fin k → E := fun j ↦ (c r₀ j)⁻¹
    have hgj : ∀ (j : Fin k) (t : E), φ ⟨j.1, by omega⟩ (u j * t) = g t := fun j t ↦ by
      have h := hL_eq (Pi.single j (u j * t)) r₀
      rw [hL_single, ← mul_assoc, mul_inv_cancel₀ (hz_ne j), one_mul, hsing_phi, hf.1,
        Finset.sum_pi_single'] at h
      simpa using h.symm
    let w : Fin (n - k) → E := fun r ↦ c r j₀ * u j₀
    have hw_ne : ∀ r : Fin (n - k), w r ≠ 0 := fun r ↦
      mul_ne_zero (hcr0_ne r) (inv_ne_zero (hz_ne j₀))
    have hgr : ∀ (r : Fin (n - k)) (t : E), φ ⟨k + r.1, by omega⟩ (w r * t) = g t := fun r t ↦ by
      have h := hL_eq (Pi.single j₀ (u j₀ * t)) r
      rw [hL_single, ← mul_assoc, hsing_phi, hgj, hf.2] at h
      exact h
    refine ⟨g, fun r j ↦ (w r)⁻¹ * (c r j * u j), fun r j x ↦ ?_⟩
    have h := hL_eq (Pi.single j (u j * g.symm x)) r
    rw [hL_single, hsing_phi, hgj, LinearEquiv.apply_symm_apply] at h
    rw [componentMap_apply, ← h]
    have hmul : c r j * (u j * g.symm x) = w r * (((w r)⁻¹ * (c r j * u j)) * g.symm x) := by
      rw [← mul_assoc (w r), ← mul_assoc (w r), mul_inv_cancel₀ (hw_ne r), one_mul, mul_assoc]
    rw [hmul, hgr]
  · rintro ⟨g, a, ha⟩
    rw [isEquivalentToLinear_iff]
    let L : (Fin k → E) →ₗ[E] (Fin (n - k) → E) :=
      { toFun := fun y r ↦ ∑ j : Fin k, a r j * y j
        map_add' := fun _ _ ↦ by ext r; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun _ _ ↦ by
          ext r; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring }
    refine ⟨LinearMap.range (standardFormGraphMap (F := E) L),
      isFqEquivalent_iff.mpr ⟨Equiv.refl (Fin n), fun _ ↦ g.symm, ?_⟩⟩
    ext z
    simp only [Submodule.mem_map, mem_standardFormCode, Submodule.restrictScalars_mem,
      LinearMap.mem_range]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      refine ⟨fun j ↦ g.symm (x j), funext fun i ↦ ?_⟩
      by_cases hi : i.1 < k
      · simp [standardFormGraphMap_apply_lt, hi]
      · rw [standardFormGraphMap_apply_ge L _ i hi, LinearEquiv.coe_coe, coordMap_apply,
          Equiv.refl_apply, standardFormGraphMap_apply_ge f x i hi, apply_eq_sum_componentMap f x]
        simp only [ha, map_sum, LinearEquiv.symm_apply_apply, L, LinearMap.coe_mk, AddHom.coe_mk]
    · rintro ⟨y, rfl⟩
      refine ⟨standardFormGraphMap f (fun j ↦ g (y j)), ⟨_, rfl⟩, funext fun i ↦ ?_⟩
      by_cases hi : i.1 < k
      · simp [standardFormGraphMap_apply_lt, hi]
      · rw [LinearEquiv.coe_coe, coordMap_apply, Equiv.refl_apply,
          standardFormGraphMap_apply_ge f _ i hi, standardFormGraphMap_apply_ge L y i hi,
          apply_eq_sum_componentMap f]
        simp only [ha, LinearEquiv.symm_apply_apply, map_sum, L, LinearMap.coe_mk, AddHom.coe_mk]

end Lemma52

/-! ### 3. Remark 5.4 (`RmkLinCoeff`) -/

section Remark54

variable {F E : Type*} [Field F] [Finite F] [Field E] [Finite E] [Algebra F E]

private def qFrobPowAlgEquiv (r : ℕ) : E ≃ₐ[F] E :=
  { (FiniteField.qFrobPowLinearEquiv F E r) with
    map_mul' := fun x y ↦ by
      simp only [LinearEquiv.toFun_eq_coe, FiniteField.qFrobPowLinearEquiv_apply, mul_pow]
    commutes' := fun c ↦ by
      have h1 : FiniteField.qFrobPowLinearEquiv F E r 1 = 1 := by
        simp [FiniteField.qFrobPowLinearEquiv_apply]
      calc
        FiniteField.qFrobPowLinearEquiv F E r (algebraMap F E c) =
            FiniteField.qFrobPowLinearEquiv F E r (c • (1 : E)) := by rw [Algebra.smul_def, mul_one]
        _ = c • FiniteField.qFrobPowLinearEquiv F E r 1 := map_smul _ c 1
        _ = algebraMap F E c := by rw [h1, Algebra.smul_def, mul_one] }

/-- **Remark 5.4** (`RmkLinCoeff`), identity: replacing `g` by `g ∘ φ` for a `q`-Frobenius power
`φ` conjugates `a ↦ φ⁻¹(a)` in `x ↦ g (a * g⁻¹ x)`. -/
theorem conj_comp_qFrobPow (g : E ≃ₗ[F] E) (a : E) (r : ℕ) :
    let φ := FiniteField.qFrobPowLinearEquiv F E r
    ∀ x : E, g (a * g.symm x) = (φ.trans g) (φ.symm a * (φ.trans g).symm x) := by
  intro φ x
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_trans_apply]
  congr 1
  have hmul : φ (φ.symm a * φ.symm (g.symm x)) = φ (φ.symm a) * φ (φ.symm (g.symm x)) := by
    simp only [φ, FiniteField.qFrobPowLinearEquiv_apply, mul_pow]
  rw [hmul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- **Remark 5.4** (`RmkLinCoeff`), normalization: for any `g : E ≃ₗ[F] E`, there exist
`g' : E ≃ₗ[F] E` and a Frobenius automorphism `ψ : E ≃ₐ[F] E` such that the `0`-th `q`-linearized
coefficient of `g'` is nonzero and `g (a * g⁻¹ x) = g' (ψ a * g'⁻¹ x)` for all `a, x`. -/
theorem exists_conj_coeff_zero_ne_zero {h : ℕ} (hh : Module.finrank F E = h) (g : E ≃ₗ[F] E) :
    ∃ (g' : E ≃ₗ[F] E) (ψ : E ≃ₐ[F] E),
      (FiniteField.qLinearizedFinEquiv F E hh).symm g'.toLinearMap
        ⟨0, hh ▸ Module.finrank_pos⟩ ≠ 0 ∧
      ∀ a x : E, g (a * g.symm x) = g' (ψ a * g'.symm x) := by
  have hg0 : g.toLinearMap ≠ 0 := fun h0 ↦
    one_ne_zero (g.injective (by simpa using congrArg (fun f : E →ₗ[F] E ↦ f 1) h0))
  obtain ⟨r, hr⟩ := FiniteField.exists_comp_qFrobPow_coeff_zero_ne_zero hh hg0
  exact ⟨(FiniteField.qFrobPowLinearEquiv F E r).trans g, (qFrobPowAlgEquiv (F := F) (E :=
    E) r).symm,
    hr, fun a x ↦ conj_comp_qFrobPow g a r x⟩

end Remark54

/-! ### 4. Bounds on `n_q(k)` (`maxLinearMDSLength`) -/

section MaxLinearMDSLengthBounds

private theorem det_ne_zero_of_linearIndependent_col {F : Type*} [Field F] {k : ℕ}
    {M : Matrix (Fin k) (Fin k) F} (hli : LinearIndependent F M.col) : M.det ≠ 0 := by
  have hinj : Function.Injective M.mulVecLin := by
    rw [injective_iff_map_eq_zero]; intro v hv
    exact funext (Fintype.linearIndependent_iff.mp hli v (funext fun i ↦ by
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.col_apply, mul_comm] using
        congrFun hv i))
  let e := LinearEquiv.ofBijective M.mulVecLin ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let N : Matrix (Fin k) (Fin k) F := LinearMap.toMatrix' e.symm.toLinearMap
  have hNM : N * M = 1 := by
    apply Matrix.toLin'.injective; apply LinearMap.ext; intro v
    rw [Matrix.toLin'_mul, Matrix.toLin'_one, LinearMap.comp_apply, LinearMap.id_apply]
    change Matrix.toLin' N (M.mulVecLin v) = v
    rw [Matrix.toLin'_toMatrix']; exact e.symm_apply_apply v
  exact Matrix.det_ne_zero_of_left_inverse hNM

private theorem exists_isGeneratorMatrix_fin_of_isMDS {F : Type*} [Field F] [DecidableEq F]
    {n k : ℕ} {C : TauCeti.LinearCode F (Fin n)} (hMDS : TauCeti.IsMDS C)
    (hdim : Module.finrank F C = k) :
    ∃ G : Matrix (Fin k) (Fin n) F,
      C.IsGeneratorMatrix G ∧ LinearIndependent F G.row ∧
        ∀ s : Set (Fin n), s.ncard = k → LinearIndepOn F G.col s := by
  obtain ⟨G₀, hG₀, hli₀⟩ := TauCeti.LinearCode.exists_isGeneratorMatrix C
  let eDim : Fin k ≃ Fin (Module.finrank F C) := finCongr hdim.symm
  let G : Matrix (Fin k) (Fin n) F := G₀.submatrix eDim id
  have hG : C.IsGeneratorMatrix G := by
    rw [TauCeti.LinearCode.isGeneratorMatrix_def] at hG₀ ⊢; rw [← hG₀]
    ext x; simp only [Matrix.mem_generatedBy_iff]
    refine ⟨fun ⟨a, ha⟩ ↦ ⟨a ∘ eDim.symm, funext fun j ↦ ?_⟩,
      fun ⟨a, ha⟩ ↦ ⟨a ∘ eDim, funext fun j ↦ ?_⟩⟩
    · rw [← ha]; simp only [Matrix.vecMul, dotProduct, G, Matrix.submatrix_apply, id_eq]
      exact (Fintype.sum_equiv eDim _ _ fun i ↦ by simp).symm
    · rw [← ha]; simp only [Matrix.vecMul, dotProduct, G, Matrix.submatrix_apply, id_eq]
      exact Fintype.sum_equiv eDim _ _ fun i ↦ by simp
  have hli : LinearIndependent F G.row := hli₀.comp eDim eDim.injective
  have hiff := TauCeti.LinearCode.isMDS_iff_linearIndepOn_col_of_isGeneratorMatrix
    hMDS.ne_bot hG hli
  exact ⟨G, hG, hli, fun s hs ↦ hiff.mp hMDS s (hdim.symm ▸ hs)⟩

private theorem card_le_add_sub_one_of_isMDS {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n k : ℕ} (hk : 2 ≤ k) {C : TauCeti.LinearCode F (Fin n)}
    (hMDS : TauCeti.IsMDS C) (hdim : Module.finrank F C = k) :
    n ≤ Fintype.card F + k - 1 := by
  classical
  have hkn : k ≤ n := hdim ▸ (Submodule.finrank_le C).trans_eq (by simp)
  obtain ⟨G, _, _, hcol⟩ := exists_isGeneratorMatrix_fin_of_isMDS hMDS hdim
  let S₀ : Set (Fin n) := {i : Fin n | i.1 < k - 2}
  let T : Set (Fin n) := {i : Fin n | k - 2 ≤ i.1}
  have hS₀_card : S₀.ncard = k - 2 := by
    rw [Set.ncard_eq_toFinset_card',
      show S₀.toFinset = Finset.univ.filter fun i : Fin n ↦ i.1 < k - 2 by ext i; simp [S₀]]
    exact card_filter_lt_fin (by omega)
  have hT_card : Fintype.card T = n - (k - 2) := by
    rw [Fintype.card_subtype]
    exact (Finset.card_bij
      (fun (i : Fin n) hi ↦ (⟨i.1 - (k - 2), by have := i.2; omega⟩ : Fin (n - (k - 2))))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun i₁ hi₁ i₂ hi₂ h ↦ Fin.ext (by
        have h1 : k - 2 ≤ i₁.1 := (Finset.mem_filter.mp hi₁).2
        have h2 : k - 2 ≤ i₂.1 := (Finset.mem_filter.mp hi₂).2
        have hv : i₁.1 - (k - 2) = i₂.1 - (k - 2) := by simpa using congrArg Fin.val h
        omega))
      (fun j _ ↦ ⟨⟨k - 2 + j.1, by omega⟩,
        by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Nat.le_add_right _ _,
        Fin.ext (by dsimp; omega)⟩)).trans (by simp)
  have hS₀_le : ∀ i j : T, i ≠ j → LinearIndepOn F G.col (insert i.1 (insert j.1 S₀)) := by
    intro i j hij; apply hcol
    have hi : i.1 ∉ insert j.1 S₀ := by
      simp only [Set.mem_insert_iff, S₀, Set.mem_ofPred_eq, not_or]
      exact ⟨fun h ↦ hij (Subtype.ext h), by have : k - 2 ≤ i.1.1 := i.2; omega⟩
    have hj : j.1 ∉ S₀ := by simp only [S₀, Set.mem_ofPred_eq, not_lt]; exact j.2
    rw [Set.ncard_insert_of_notMem hi (Set.toFinite _),
      Set.ncard_insert_of_notMem hj (Set.toFinite _), hS₀_card]; omega
  have : Nontrivial T := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let W : Submodule F (Fin k → F) := Submodule.span F (G.col '' S₀)
  have hW_finrank : Module.finrank F W = k - 2 := by
    obtain ⟨i, j, hij⟩ := ‹Nontrivial T›
    have hlin : LinearIndependent F (fun x : S₀ ↦ G.col x.1) :=
      (hS₀_le i j hij).mono fun _ hx ↦ Or.inr (Or.inr hx)
    rw [show W = Submodule.span F (Set.range fun x : S₀ ↦ G.col x.1) by simp [W,
      Set.image_eq_range],
      finrank_span_eq_card hlin]
    have hcard : Fintype.card S₀ = S₀.ncard := by
      rw [Set.ncard_eq_toFinset_card', ← Set.toFinset_card]
    omega
  have hQ_finrank : Module.finrank F ((Fin k → F) ⧸ W) = 2 := by
    have hadd := Submodule.finrank_quotient_add_finrank W
    rw [hW_finrank, Module.finrank_fin_fun] at hadd; omega
  let eQ : ((Fin k → F) ⧸ W) ≃ₗ[F] (Fin 2 → F) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [hQ_finrank, Module.finrank_fin_fun])
  let v : T → (Fin 2 → F) := fun i ↦ eQ (W.mkQ (G.col i.1))
  have hv_ne_zero : ∀ i : T, v i ≠ 0 := fun i hv0 ↦ by
    obtain ⟨j, hij⟩ := exists_ne i
    have hmemW : G.col i.1 ∈ W :=
      (Submodule.Quotient.mk_eq_zero W).mp (eQ.injective (by simpa [v] using hv0))
    have hli_iS : LinearIndepOn F G.col (insert i.1 S₀) :=
      (hS₀_le i j hij.symm).mono fun _ hx ↦ by
        rcases Set.mem_insert_iff.mp hx with rfl | hx
        · exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hx)
    exact ((linearIndepOn_insert (by simp only [S₀, Set.mem_ofPred_eq, not_lt]; exact i.2)).mp
      hli_iS).2 hmemW
  have hv_not_smul : ∀ i j : T, i ≠ j → ∀ c : F, v i ≠ c • v j := fun i j hij c hc ↦ by
    have hq : W.mkQ (G.col i.1 - c • G.col j.1) = 0 := eQ.injective (by
      rw [map_sub, map_smul, map_sub, map_smul, map_zero]; exact sub_eq_zero.mpr hc)
    have hmemW : G.col i.1 - c • G.col j.1 ∈ W := (Submodule.Quotient.mk_eq_zero W).mp hq
    have hmemSpan : G.col i.1 ∈ Submodule.span F (G.col '' insert j.1 S₀) := by
      have hadd := Submodule.add_mem _ (Submodule.span_mono
        (Set.image_mono (Set.subset_insert _ _)) hmemW)
        (Submodule.smul_mem _ c (Submodule.subset_span ⟨j.1, Set.mem_insert _ _, rfl⟩))
      simpa using hadd
    have hi : i.1 ∉ insert j.1 S₀ := by
      simp only [Set.mem_insert_iff, S₀, Set.mem_ofPred_eq, not_or]
      exact ⟨fun h ↦ hij (Subtype.ext h), by have : k - 2 ≤ i.1.1 := i.2; omega⟩
    exact ((linearIndepOn_insert hi).mp (hS₀_le i j hij)).2 hmemSpan
  let φ : T → Option F := fun i ↦ if v i 0 = 0 then none else some (v i 1 / v i 0)
  have hφ_inj : Function.Injective φ := fun i j hij ↦ by
    by_contra hne
    by_cases hi0 : v i 0 = 0 <;> by_cases hj0 : v j 0 = 0
    · have hj1 : v j 1 ≠ 0 := fun h1 ↦ hv_ne_zero j (funext fun t ↦ by fin_cases t <;> assumption)
      refine hv_not_smul i j hne (v i 1 / v j 1) (funext fun t ↦ by fin_cases t <;> simp [*])
    · simp [φ, hi0, hj0] at hij
    · simp [φ, hi0, hj0] at hij
    · simp only [φ, hi0, hj0, ↓reduceIte, Option.some.injEq] at hij
      refine hv_not_smul i j hne (v i 0 / v j 0) (funext fun t ↦ by
        fin_cases t
        · simp [div_mul_cancel₀ _ hj0]
        · simp only [Pi.smul_apply, smul_eq_mul]
          calc v i 1 = (v i 1 / v i 0) * v i 0 := (div_mul_cancel₀ _ hi0).symm
            _ = (v j 1 / v j 0) * v i 0 := by rw [hij]
            _ = (v i 0 / v j 0) * v j 1 := by ring)
  have hle := Fintype.card_le_of_injective φ hφ_inj
  rw [hT_card, Fintype.card_option] at hle; omega

private theorem bddAbove_maxLinearMDSLength_set (F : Type*) [Field F] [Finite F] [DecidableEq F]
    {k : ℕ} (hk : 2 ≤ k) :
    BddAbove {n : ℕ | ∃ C : TauCeti.LinearCode F (Fin n),
      TauCeti.IsMDS C ∧ Module.finrank F C = k} := by
  have : Fintype F := Fintype.ofFinite F
  exact ⟨Fintype.card F + k - 1, fun _ ⟨_, hMDS, hdim⟩ ↦ card_le_add_sub_one_of_isMDS hk hMDS hdim⟩

/-- The Bush bound: for `2 ≤ k`, `maxLinearMDSLength F k ≤ Fintype.card F + k - 1`. -/
theorem maxLinearMDSLength_le_card_add_sub_one (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {k : ℕ} (hk : 2 ≤ k) :
    maxLinearMDSLength F k ≤ Fintype.card F + k - 1 :=
  maxLinearMDSLength_def F k ▸ csSup_le' fun _ ⟨_, hMDS, hdim⟩ ↦
    card_le_add_sub_one_of_isMDS hk hMDS hdim

/-- Single parity-check lower bound: for `2 ≤ k`, `k + 1 ≤ maxLinearMDSLength F k`. -/
theorem add_one_le_maxLinearMDSLength (F : Type*) [Field F] [Finite F] [DecidableEq F]
    {k : ℕ} (hk : 2 ≤ k) :
    k + 1 ≤ maxLinearMDSLength F k :=
  maxLinearMDSLength_def F k ▸ le_csSup (bddAbove_maxLinearMDSLength_set F hk)
    ⟨TauCeti.singleParityCheckCode F (Fin (k + 1)),
      TauCeti.isMDS_singleParityCheckCode (by simp; omega),
      by simp [TauCeti.finrank_singleParityCheckCode]⟩

/-- Extended Reed-Solomon lower bound: for `2 ≤ k ≤ Fintype.card F`,
`Fintype.card F + 1 ≤ maxLinearMDSLength F k`. -/
theorem card_add_one_le_maxLinearMDSLength (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {k : ℕ} (hk : 2 ≤ k) (hkq : k ≤ Fintype.card F) :
    Fintype.card F + 1 ≤ maxLinearMDSLength F k := by
  rw [maxLinearMDSLength_def]
  refine le_csSup (bddAbove_maxLinearMDSLength_set F hk) ?_
  let polyOf : (Fin k → F) → Polynomial F :=
    fun c ↦ ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
  have hcoeff : ∀ (c : Fin k → F) (j : ℕ),
      (polyOf c).coeff j = if h : j < k then c ⟨j, h⟩ else 0 := fun c j ↦ by
    change Polynomial.lcoeff F j (∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)) = _
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs with h
    · rw [Finset.sum_eq_single ⟨j, h⟩]
      · simp
      · intro i _ hi; simp [show j ≠ i.1 from fun heq ↦ hi (Fin.ext heq.symm)]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · exact Finset.sum_eq_zero fun i _ ↦ by simp [show j ≠ i.1 from fun heq ↦ h (heq ▸ i.2)]
  let ev : (Fin k → F) →ₗ[F] (Option F → F) :=
    { toFun := fun c o ↦ Option.elim o (c ⟨k - 1, by omega⟩) fun a ↦ (polyOf c).eval a
      map_add' := fun _ _ ↦ funext fun o ↦ by
        cases o with
        | none => rfl
        | some a => simp [polyOf, add_mul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ funext fun o ↦ by
        cases o with
        | none => rfl
        | some a => simp [polyOf, mul_assoc, ← Finset.mul_sum] }
  have hnorm_ev : ∀ c : Fin k → F, c ≠ 0 →
      Fintype.card (Option F) - k + 1 ≤ hammingNorm (ev c) := fun c hc ↦ by
    have hp0 : polyOf c ≠ 0 := fun h0 ↦ hc (funext fun i ↦ by
      have := congrArg (fun p : Polynomial F ↦ p.coeff i.1) h0
      rw [hcoeff, Polynomial.coeff_zero] at this; simpa [i.2] using this)
    have hroots_le : (Finset.univ.filter fun a : F ↦ (polyOf c).eval a = 0).card ≤
        (polyOf c).natDegree :=
      (Finset.card_le_card fun a ha ↦ Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots hp0).mpr (Finset.mem_filter.mp ha).2)).trans
        ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))
    have hzero_le : (Finset.univ.filter fun o : Option F ↦ ev c o = 0).card ≤ k - 1 := by
      have h1 : (Finset.univ.filter fun o : Option F ↦ ev c o = 0) =
          (if c ⟨k - 1, by omega⟩ = 0 then {none} else ∅) ∪
            (Finset.univ.filter fun a : F ↦ (polyOf c).eval a = 0).image some := by
        ext o; cases o <;> by_cases htop : c ⟨k - 1, by omega⟩ = 0 <;> simp [ev, htop]
      rw [h1, Finset.card_union_of_disjoint (by split_ifs <;> simp),
        Finset.card_image_of_injective _ (Option.some_injective F)]
      by_cases htop : c ⟨k - 1, by omega⟩ = 0
      · simp only [htop, ↓reduceIte, Finset.card_singleton]
        have hdeg : (polyOf c).natDegree ≤ k - 2 :=
          Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ by
            rw [hcoeff]; split_ifs with hjk
            · rw [show (⟨j, hjk⟩ : Fin k) = ⟨k - 1, by omega⟩ from Fin.ext (by dsimp; omega), htop]
            · rfl
        omega
      · simp only [htop, ↓reduceIte, Finset.card_empty]
        have hdeg : (polyOf c).natDegree ≤ k - 1 :=
          Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ by
            rw [hcoeff]; split_ifs with hjk <;> [omega; rfl]
        omega
    have hcomp : hammingNorm (ev c) + (Finset.univ.filter fun o : Option F ↦ ev c o = 0).card =
        Fintype.card (Option F) := by
      have hunion : (Finset.univ.filter fun o : Option F ↦ ev c o ≠ 0) ∪
          (Finset.univ.filter fun o : Option F ↦ ev c o = 0) = Finset.univ := by
        ext o; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact ne_or_eq (ev c o) 0
      calc
        hammingNorm (ev c) + (Finset.univ.filter fun o : Option F ↦ ev c o = 0).card =
            ((Finset.univ.filter fun o : Option F ↦ ev c o ≠ 0) ∪
              (Finset.univ.filter fun o : Option F ↦ ev c o = 0)).card :=
          (Finset.card_union_of_disjoint
            (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1 h2)).symm
        _ = Fintype.card (Option F) := by rw [hunion, Finset.card_univ]
    rw [Fintype.card_option] at hcomp ⊢; omega
  have hev_inj : Function.Injective ev := by
    rw [injective_iff_map_eq_zero]; intro c hc; by_contra hc0
    have hnorm := hnorm_ev c hc0; rw [hc, hammingNorm_zero, Fintype.card_option] at hnorm; omega
  let C₀ : TauCeti.LinearCode F (Option F) := LinearMap.range ev
  have hdim₀ : Module.finrank F C₀ = k := by
    simpa [C₀] using (LinearEquiv.ofInjective ev hev_inj).finrank_eq.symm
  have hC₀_ne : C₀ ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hdim₀; omega
  have hMDS₀ : TauCeti.IsMDS C₀ := by
    rw [TauCeti.isMDS_iff_of_ne_bot hC₀_ne]
    apply le_antisymm (TauCeti.finrank_add_hammingMinDist_le_card_add_one hC₀_ne)
    have hmin : Fintype.card (Option F) - k + 1 ≤
        (C₀.toAddSubgroup : Set (Option F → F)).hammingMinDist :=
      (Set.le_hammingMinDist_iff_hammingNorm
        (fun h ↦ hC₀_ne (Submodule.toAddSubgroup_injective h))).mpr fun _ ⟨c, hc⟩ hx0 ↦
          hc ▸ hnorm_ev c fun hc0 ↦ hx0 (hc ▸ by simp [hc0])
    change Fintype.card (Option F) - k + 1 ≤ (C₀ : Set (Option F → F)).hammingMinDist at hmin
    rw [hdim₀]; rw [Fintype.card_option] at hmin ⊢; omega
  let e := (Fintype.equivFinOfCardEq (Fintype.card_option (α := F))).symm
  exact ⟨TauCeti.reindex C₀ e, (TauCeti.isMDS_reindex_iff C₀ e).mpr hMDS₀,
    by rw [TauCeti.finrank_reindex, hdim₀]⟩

/-- For `Fintype.card F ≤ k`, `maxLinearMDSLength F k = k + 1`. -/
theorem maxLinearMDSLength_eq_add_one_of_card_le (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {k : ℕ} (hkq : Fintype.card F ≤ k) :
    maxLinearMDSLength F k = k + 1 := by
  have h2q : 2 ≤ Fintype.card F := Fintype.one_lt_card
  apply le_antisymm _ (add_one_le_maxLinearMDSLength F (by omega))
  rw [maxLinearMDSLength_def]
  refine csSup_le' fun n ⟨C, hMDS, hdim⟩ ↦ ?_
  by_contra hlt; push Not at hlt
  have htop : C ≠ ⊤ := fun hC ↦ by rw [hC, finrank_top, Module.finrank_fin_fun] at hdim; omega
  have hdual_dim : Module.finrank F C.euclideanDual = n - k := by
    have hadd := Submodule.finrank_add_finrank_euclideanDual C
    rw [hdim, Fintype.card_fin] at hadd; omega
  have := card_le_add_sub_one_of_isMDS (by omega : 2 ≤ n - k) (hMDS.euclideanDual htop) hdual_dim
  omega

/-- Extension-field monotonicity: `maxLinearMDSLength F k ≤ maxLinearMDSLength E k` for any
finite field extension `E / F`. -/
theorem maxLinearMDSLength_mono_extension
    (F E : Type*) [Field F] [Finite F] [DecidableEq F] [Field E] [Finite E] [DecidableEq E]
    [Algebra F E] (k : ℕ) :
    maxLinearMDSLength F k ≤ maxLinearMDSLength E k := by
  let _ := Fintype.ofFinite F
  let _ := Fintype.ofFinite E
  by_cases hk2 : 2 ≤ k
  · rw [maxLinearMDSLength_def, maxLinearMDSLength_def]
    refine csSup_le' fun n ⟨C, hMDS, hdim⟩ ↦ le_csSup (bddAbove_maxLinearMDSLength_set E hk2) ?_
    have hkn : k ≤ n := hdim ▸ (Submodule.finrank_le C).trans_eq (by simp)
    obtain ⟨G, _, _, hcolF⟩ := exists_isGeneratorMatrix_fin_of_isMDS hMDS hdim
    let GE : Matrix (Fin k) (Fin n) E := G.map (algebraMap F E)
    have hdet_ne : ∀ (s : Set (Fin n)), s.ncard = k → ∀ es : Fin k ≃ s,
        ((G.submatrix id fun j ↦ (es j).1).map (algebraMap F E)).det ≠ 0 := fun s hs es ↦ by
      let M : Matrix (Fin k) (Fin k) F := G.submatrix id fun j ↦ (es j).1
      have hMdet : M.det ≠ 0 := det_ne_zero_of_linearIndependent_col
        ((hcolF s hs).comp es es.injective)
      change (RingHom.mapMatrix (algebraMap F E) M).det ≠ 0
      rw [← RingHom.map_det]
      exact fun h0 ↦ hMdet ((algebraMap F E).injective (by simpa using h0))
    have hcolE : ∀ s : Set (Fin n), s.ncard = k → LinearIndepOn E GE.col s := fun s hs ↦ by
      classical
      have hcard_s : Fintype.card s = k := by
        rw [← hs, Set.ncard_eq_toFinset_card', ← Set.toFinset_card]
      let es : Fin k ≃ s := (Fintype.equivFinOfCardEq hcard_s).symm
      have hMEli := Matrix.linearIndependent_cols_of_det_ne_zero (hdet_ne s hs es)
      have heq : (fun x : s ↦ GE.col x.1) =
          (((G.submatrix id fun j ↦ (es j).1).map (algebraMap F E)).col) ∘ es.symm := by
        ext x i; simp [GE, Matrix.col_apply, Matrix.submatrix_apply]
      rw [LinearIndepOn, heq]
      exact hMEli.comp es.symm es.symm.injective
    have hliE : LinearIndependent E GE.row := by
      classical
      let s₀ : Set (Fin n) := {i : Fin n | i.1 < k}
      have hs₀ : s₀.ncard = k := by
        rw [Set.ncard_eq_toFinset_card',
          show s₀.toFinset = Finset.univ.filter fun i : Fin n ↦ i.1 < k by ext i; simp [s₀]]
        exact card_filter_lt_fin hkn
      let es₀ : Fin k ≃ s₀ :=
        ⟨fun j ↦ ⟨⟨j.1, by omega⟩, j.2⟩, fun x ↦ ⟨x.1.1, x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      let ME := (G.submatrix id fun j ↦ (es₀ j).1).map (algebraMap F E)
      have hMEdet : ME.det ≠ 0 := hdet_ne s₀ hs₀ es₀
      rw [Fintype.linearIndependent_iff]; intro v hv
      have hvm : Matrix.vecMul v ME = 0 := funext fun j ↦ by
        simpa [Matrix.vecMul, dotProduct, Matrix.row_apply, ME, GE] using congrFun hv (es₀ j).1
      have hv0 : v = 0 := by
        have := congrArg (fun u ↦ Matrix.vecMul u ME⁻¹) hvm
        rwa [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv ME (isUnit_iff_ne_zero.mpr hMEdet),
          Matrix.vecMul_one, Matrix.zero_vecMul] at this
      exact congrFun hv0
    have hdimE : Module.finrank E GE.generatedBy = k := by
      simpa using (TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
        (Matrix.isGeneratorMatrix_generatedBy GE) hliE).symm
    have hCE_ne : GE.generatedBy ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hdimE; omega
    exact ⟨GE.generatedBy, (TauCeti.LinearCode.isMDS_iff_linearIndepOn_col_of_isGeneratorMatrix
      hCE_ne (Matrix.isGeneratorMatrix_generatedBy GE) hliE).mpr fun s hs ↦
        hcolE s (hdimE ▸ hs), hdimE⟩
  · interval_cases k
    · have h0 : maxLinearMDSLength F 0 = 0 := by
        rw [maxLinearMDSLength_def]
        have hempty : {n : ℕ | ∃ C : TauCeti.LinearCode F (Fin n),
            TauCeti.IsMDS C ∧ Module.finrank F C = 0} = ∅ := by
          ext n; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists,
            not_and]
          exact fun C hMDS hdim ↦ hMDS.ne_bot (Submodule.finrank_eq_zero.mp hdim)
        rw [hempty, csSup_empty]; rfl
      omega
    · have h1 : maxLinearMDSLength F 1 = 0 := by
        rw [maxLinearMDSLength_def]
        apply Nat.sSup_of_not_bddAbove; rintro ⟨N, hN⟩
        have hle := hN ⟨TauCeti.repetitionCode F (Fin (N + 1)), TauCeti.isMDS_repetitionCode,
          TauCeti.finrank_repetitionCode⟩
        omega
      omega

/-- Subfield monotonicity of `maxLinearMDSLength` in the extension degree: if `2 ≤ m` and
`Module.finrank F K₁ ≤ Module.finrank F K₂` for intermediate fields
`K₁, K₂ : IntermediateField F E`, then `maxLinearMDSLength K₁ m ≤ maxLinearMDSLength K₂ m`. -/
theorem maxLinearMDSLength_mono_subfield_finrank
    {F E : Type*} [Field F] [Finite F] [Field E] [Finite E] [Algebra F E]
    (K₁ K₂ : IntermediateField F E) [DecidableEq K₁] [DecidableEq K₂]
    {m : ℕ} (hm : 2 ≤ m) (hle : Module.finrank F K₁ ≤ Module.finrank F K₂) :
    maxLinearMDSLength K₁ m ≤ maxLinearMDSLength K₂ m := by
  let _ := Fintype.ofFinite F
  let _ := Fintype.ofFinite K₁
  let _ := Fintype.ofFinite K₂
  rcases hle.eq_or_lt with heq | hlt
  · have hK : K₁ = K₂ := (IntermediateField.eq_iff_finrank_eq K₁ K₂).mpr heq
    subst hK
    have hdec : (‹DecidableEq K₁› : DecidableEq K₁) = ‹DecidableEq K₁› := Subsingleton.elim _ _
    congr!
  · have hcard₁ : Fintype.card K₁ = Fintype.card F ^ Module.finrank F K₁ :=
      Module.card_eq_pow_finrank (K := F) (V := K₁)
    have hcard₂ : Fintype.card K₂ = Fintype.card F ^ Module.finrank F K₂ :=
      Module.card_eq_pow_finrank (K := F) (V := K₂)
    have h2q : 2 ≤ Fintype.card F := Fintype.one_lt_card
    have h2card : 2 * Fintype.card K₁ ≤ Fintype.card K₂ := by
      rw [hcard₁, hcard₂]
      calc
        2 * Fintype.card F ^ Module.finrank F K₁ ≤
            Fintype.card F * Fintype.card F ^ Module.finrank F K₁ := Nat.mul_le_mul_right _ h2q
        _ = Fintype.card F ^ (Module.finrank F K₁ + 1) := by rw [pow_succ']
        _ ≤ Fintype.card F ^ Module.finrank F K₂ := Nat.pow_le_pow_right (by omega) hlt
    by_cases hmq : Fintype.card K₁ ≤ m
    · rw [maxLinearMDSLength_eq_add_one_of_card_le K₁ hmq]
      exact add_one_le_maxLinearMDSLength K₂ hm
    · push Not at hmq
      have hupper := maxLinearMDSLength_le_card_add_sub_one K₁ hm
      have hlower := card_add_one_le_maxLinearMDSLength K₂ hm (by omega)
      omega

end MaxLinearMDSLengthBounds

end Papers.arxiv_2209_09767
