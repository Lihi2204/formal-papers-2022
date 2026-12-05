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

public import PaperLib.LinearAlgebra.LinearSet.TraceDuality
public import Mathlib.InformationTheory.Hamming
public import Papers.arxiv_2211_08180.ModelsAndSystems
public import Papers.arxiv_2211_08180.VectorIsometries
public import TauCeti.InformationTheory.Coding.Matrix

import PaperLib.InformationTheory.Coding.Gabidulin
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Divisible Linear Rank Metric Codes: `q`-Systems and Randrianarisoa Correspondence

Formalizes the remainder of Subsection 3.4 (`Rank metric codes and q-systems`,
`main.tex:429-465`) of Polverino, Santonastaso, Sheekey, Zullo,
*"Divisible Linear Rank Metric Codes"*, `arXiv:2211.08180`, under standard Lean axioms:

1. **`[n, k, d]_{q^m/q}` systems (`main.tex:430-437`)**: `qSystemMinDist`,
   `qSystemMinDist_add_sSup_eq`, `exists_hyperplane_finrank_inf_eq`, `IsQSystem`,
   `AreEquivQSystems`, `areEquivQSystemsSetoid`, `AreEquivQSystems.isQSystem_iff`.
2. **Randrianarisoa theorem and code–system correspondence (`\label{th:connection}`,
   `main.tex:441-460`)**: `colSpanOfMatrix`, `randrianarisoa_weight_formula`,
   `randrianarisoa_system_correspondence`, `codeEquivClassToSystemEquivClass`,
   `systemEquivClassToCodeEquivClass`, `codeEquivClassEquivSystemEquivClass`, and
   `exists_vectorCode_of_isQSystem`.
3. **Vector repetition remark (`main.tex:462-464`)**: `vectorRankWeight_repeat` and
   `hammingNorm_repeat`.

## Main declarations

* `Papers.arxiv_2211_08180.qSystemMinDist`, `Papers.arxiv_2211_08180.IsQSystem`,
  `Papers.arxiv_2211_08180.AreEquivQSystems`
* `Papers.arxiv_2211_08180.colSpanOfMatrix`,
  `Papers.arxiv_2211_08180.randrianarisoa_weight_formula`,
  `Papers.arxiv_2211_08180.randrianarisoa_system_correspondence`
* `Papers.arxiv_2211_08180.codeEquivClassEquivSystemEquivClass`,
  `Papers.arxiv_2211_08180.exists_vectorCode_of_isQSystem`
* `Papers.arxiv_2211_08180.vectorRankWeight_repeat`,
  `Papers.arxiv_2211_08180.hammingNorm_repeat`

## Source correspondence

* `main.tex` (`arXiv:2211.08180`, Subsection 3.4, lines 429–465):
  * `[n,k,d]_{q^m/q}` systems (`main.tex:430-437`): `qSystemMinDist`, `IsQSystem`,
    `AreEquivQSystems`.
  * Theorem `\label{th:connection}` (`\label{eq:relweight}`,
    `main.tex:441-460`): `randrianarisoa_weight_formula`, `randrianarisoa_system_correspondence`,
    `codeEquivClassEquivSystemEquivClass`, `exists_vectorCode_of_isQSystem`.
  * Vector repetition remark (`main.tex:462-464`): `vectorRankWeight_repeat`,
    `hammingNorm_repeat`.
-/

public section

namespace Papers.arxiv_2211_08180

open scoped Matrix

/-! ### 1. `[n, k, d]_{q^m/q}` Systems and Equivalence (`main.tex:430-437`) -/

section QSystems

/-- The `q`-system minimum distance parameter of an `F`-subspace `U ≤ (Fin k → E)`
(`main.tex:433`):
`dim_F U - max {dim_F(U ∩ H) | H is an E-hyperplane of Fin k → E}`. -/
noncomputable def qSystemMinDist (F : Type*) [Field F] {E : Type*} [Field E] [Algebra F E]
    {k : ℕ} (U : Submodule F (Fin k → E)) : ℕ :=
  Module.finrank F U -
    sSup {m : ℕ | ∃ H : Submodule E (Fin k → E),
      Module.finrank E H + 1 = k ∧ m = Module.finrank F ↥(U ⊓ H.restrictScalars F)}

theorem qSystemMinDist_def (F : Type*) [Field F] {E : Type*} [Field E] [Algebra F E]
    {k : ℕ} (U : Submodule F (Fin k → E)) :
    qSystemMinDist F U =
      Module.finrank F U -
        sSup {m : ℕ | ∃ H : Submodule E (Fin k → E),
          Module.finrank E H + 1 = k ∧ m = Module.finrank F ↥(U ⊓ H.restrictScalars F)} := by
  rfl

private lemma hyperplane_set_nonempty_and_bddAbove {F E : Type*} [Field F] [Field E]
    [Algebra F E] {k : ℕ} (hk : 1 ≤ k) (U : Submodule F (Fin k → E)) [Module.Finite F U] :
    let S : Set ℕ :=
      {m : ℕ | ∃ H : Submodule E (Fin k → E),
        Module.finrank E H + 1 = k ∧ m = Module.finrank F ↥(U ⊓ H.restrictScalars F)}
    S.Nonempty ∧ BddAbove S := by
  intro S
  refine ⟨?_, ⟨Module.finrank F U, fun _ ⟨_, _, hm⟩ ↦ hm ▸ Submodule.finrank_mono inf_le_left⟩⟩
  let i₀ : Fin k := ⟨0, hk⟩
  let v₀ : Fin k → E := Pi.single i₀ 1
  let H₀ : Submodule E (Fin k → E) :=
    (Submodule.span E {v₀}).orthogonalBilin (LinearMap.dotProductBilinForm E k)
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ (one_ne_zero : (1 : E) ≠ 0) (by simpa [v₀] using congr_fun h0 i₀)
  have hH₀ : Module.finrank E H₀ + 1 = k := by
    have h := LinearMap.finrank_orthogonalBilin_add_finrank_eq
      (E := E) (V := Fin k → E) (ρ := RingHom.id E) Function.surjective_id
      (LinearMap.nondegenerate_dotProductBilinForm E k) (Submodule.span E {v₀})
    rwa [finrank_span_singleton hv₀_ne, Module.finrank_fin_fun] at h
  exact ⟨Module.finrank F ↥(U ⊓ H₀.restrictScalars F), H₀, hH₀, rfl⟩

theorem qSystemMinDist_add_sSup_eq {F E : Type*} [Field F] [Field E] [Algebra F E]
    {k : ℕ} (hk : 1 ≤ k) (U : Submodule F (Fin k → E)) [Module.Finite F U] :
    qSystemMinDist F U +
        sSup {m : ℕ | ∃ H : Submodule E (Fin k → E),
          Module.finrank E H + 1 = k ∧ m = Module.finrank F ↥(U ⊓ H.restrictScalars F)} =
      Module.finrank F U := by
  obtain ⟨hne, hbdd⟩ := hyperplane_set_nonempty_and_bddAbove hk U
  obtain ⟨_, _, hHeq⟩ := Nat.sSup_mem hne hbdd
  have hle : sSup {m : ℕ | ∃ H : Submodule E (Fin k → E),
      Module.finrank E H + 1 = k ∧ m = Module.finrank F ↥(U ⊓ H.restrictScalars F)} ≤
      Module.finrank F U := hHeq ▸ Submodule.finrank_mono inf_le_left
  rw [qSystemMinDist_def]
  exact Nat.sub_add_cancel hle

theorem exists_hyperplane_finrank_inf_eq {F E : Type*} [Field F] [Field E] [Algebra F E]
    {k : ℕ} (hk : 1 ≤ k) (U : Submodule F (Fin k → E)) [Module.Finite F U] :
    ∃ H : Submodule E (Fin k → E),
      Module.finrank E H + 1 = k ∧
        qSystemMinDist F U + Module.finrank F ↥(U ⊓ H.restrictScalars F) = Module.finrank F U := by
  obtain ⟨hne, hbdd⟩ := hyperplane_set_nonempty_and_bddAbove hk U
  obtain ⟨H, hHdim, hHeq⟩ := Nat.sSup_mem hne hbdd
  exact ⟨H, hHdim, by rw [← hHeq]; exact qSystemMinDist_add_sSup_eq hk U⟩

theorem qSystemMinDist_le_sub_finrank_inf {F E : Type*} [Field F] [Field E] [Algebra F E]
    {k : ℕ} (U : Submodule F (Fin k → E)) [Module.Finite F U]
    {H : Submodule E (Fin k → E)} (hH : Module.finrank E H + 1 = k) :
    qSystemMinDist F U + Module.finrank F ↥(U ⊓ H.restrictScalars F) ≤ Module.finrank F U := by
  have hk : 1 ≤ k := by omega
  obtain ⟨_, hbdd⟩ := hyperplane_set_nonempty_and_bddAbove hk U
  rw [← qSystemMinDist_add_sSup_eq hk U]
  exact Nat.add_le_add_left (le_csSup hbdd ⟨H, hH, rfl⟩) _

/-- An `F`-subspace `U ≤ (Fin k → E)` is an `[n, k, d]_{E/F}` **system** (`main.tex:430-433`)
if `dim_F U = n`, `⟨U⟩_E = Fin k → E`, and `qSystemMinDist F U = d`. -/
def IsQSystem (F : Type*) [Field F] {E : Type*} [Field E] [Algebra F E]
    (n k d : ℕ) (U : Submodule F (Fin k → E)) : Prop :=
  Module.finrank F U = n ∧ Submodule.span E (U : Set (Fin k → E)) = ⊤ ∧ qSystemMinDist F U = d

theorem isQSystem_def (F : Type*) [Field F] {E : Type*} [Field E] [Algebra F E]
    (n k d : ℕ) (U : Submodule F (Fin k → E)) :
    IsQSystem F n k d U =
      (Module.finrank F U = n ∧
        Submodule.span E (U : Set (Fin k → E)) = ⊤ ∧
        qSystemMinDist F U = d) := by
  rfl

@[simp, grind =]
theorem isQSystem_iff {F E : Type*} [Field F] [Field E] [Algebra F E]
    {n k d : ℕ} {U : Submodule F (Fin k → E)} :
    IsQSystem F n k d U ↔
      Module.finrank F U = n ∧
        Submodule.span E (U : Set (Fin k → E)) = ⊤ ∧
        qSystemMinDist F U = d := by
  rfl

/-- Two `F`-subspaces `U, U' ≤ (Fin k → E)` are equivalent systems (`main.tex:434-435`) if there
exists `φ : (Fin k → E) ≃ₗ[E] (Fin k → E)` such that `U' = φ(U)`. -/
def AreEquivQSystems (F : Type*) [Field F] {E : Type*} [Field E] [Algebra F E] {k : ℕ}
    (U U' : Submodule F (Fin k → E)) : Prop :=
  ∃ φ : (Fin k → E) ≃ₗ[E] (Fin k → E), U' = U.map (φ.restrictScalars F).toLinearMap

theorem areEquivQSystems_def (F : Type*) [Field F] {E : Type*} [Field E] [Algebra F E] {k : ℕ}
    (U U' : Submodule F (Fin k → E)) :
    AreEquivQSystems F U U' =
      ∃ φ : (Fin k → E) ≃ₗ[E] (Fin k → E),
        U' = U.map (φ.restrictScalars F).toLinearMap := by
  rfl

@[simp, grind =]
theorem areEquivQSystems_iff {F E : Type*} [Field F] [Field E] [Algebra F E] {k : ℕ}
    {U U' : Submodule F (Fin k → E)} :
    AreEquivQSystems F U U' ↔
      ∃ φ : (Fin k → E) ≃ₗ[E] (Fin k → E),
        U' = U.map (φ.restrictScalars F).toLinearMap := by
  rfl

theorem areEquivQSystems_refl (F : Type*) [Field F] {E : Type*} [Field E] [Algebra F E] {k : ℕ}
    (U : Submodule F (Fin k → E)) : AreEquivQSystems F U U := by
  rw [areEquivQSystems_iff]; exact ⟨LinearEquiv.refl E (Fin k → E), by simp⟩

theorem areEquivQSystems_symm {F E : Type*} [Field F] [Field E] [Algebra F E] {k : ℕ}
    {U U' : Submodule F (Fin k → E)} (h : AreEquivQSystems F U U') :
    AreEquivQSystems F U' U := by
  rw [areEquivQSystems_iff] at h ⊢
  obtain ⟨φ, rfl⟩ := h
  refine ⟨φ.symm, ?_⟩
  ext x; simp only [Submodule.mem_map, LinearEquiv.coe_coe, LinearEquiv.restrictScalars_apply]
  exact ⟨fun hx ↦ ⟨φ x, ⟨x, hx, rfl⟩, φ.symm_apply_apply x⟩,
    fun ⟨_, ⟨y, hy, rfl⟩, hyx⟩ ↦ by simpa [← hyx] using hy⟩

theorem areEquivQSystems_trans {F E : Type*} [Field F] [Field E] [Algebra F E] {k : ℕ}
    {U₁ U₂ U₃ : Submodule F (Fin k → E)}
    (h₁₂ : AreEquivQSystems F U₁ U₂) (h₂₃ : AreEquivQSystems F U₂ U₃) :
    AreEquivQSystems F U₁ U₃ := by
  rw [areEquivQSystems_iff] at h₁₂ h₂₃ ⊢
  obtain ⟨φ₁, rfl⟩ := h₁₂
  obtain ⟨φ₂, rfl⟩ := h₂₃
  exact ⟨φ₁.trans φ₂, by ext x; simp [Submodule.mem_map]⟩

/-- Setoid of equivalence of `q`-systems in `Fin k → E`. -/
def areEquivQSystemsSetoid (F : Type*) [Field F] {E : Type*} [Field E] [Algebra F E] {k : ℕ} :
    Setoid (Submodule F (Fin k → E)) where
  r := AreEquivQSystems F
  iseqv := ⟨areEquivQSystems_refl F, areEquivQSystems_symm, areEquivQSystems_trans⟩

theorem AreEquivQSystems.qSystemMinDist_eq {F E : Type*} [Field F] [Field E] [Algebra F E]
    {k : ℕ} {U U' : Submodule F (Fin k → E)} (h : AreEquivQSystems F U U') :
    qSystemMinDist F U' = qSystemMinDist F U := by
  rw [areEquivQSystems_iff] at h
  obtain ⟨φ, rfl⟩ := h
  rw [qSystemMinDist_def, qSystemMinDist_def, LinearEquiv.finrank_map_eq]
  congr 2; ext m; simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨H', hH', rfl⟩
    refine ⟨H'.map φ.symm.toLinearMap, by rwa [LinearEquiv.finrank_map_eq], ?_⟩
    have hinf : U.map (φ.restrictScalars F).toLinearMap ⊓ H'.restrictScalars F =
        (U ⊓ (H'.map φ.symm.toLinearMap).restrictScalars F).map
          (φ.restrictScalars F).toLinearMap := by
      ext y; simp only [Submodule.mem_inf, Submodule.mem_map, Submodule.restrictScalars_mem,
        LinearEquiv.coe_coe, LinearEquiv.restrictScalars_apply]
      exact ⟨fun ⟨⟨x, hxU, hxy⟩, hyH'⟩ ↦
          ⟨x, ⟨hxU, ⟨y, hyH', by rw [← hxy, φ.symm_apply_apply]⟩⟩, hxy⟩,
        fun ⟨x, ⟨hxU, ⟨z, hzH', hzx⟩⟩, hxy⟩ ↦ ⟨⟨x, hxU, hxy⟩,
          by rw [← hxy, ← hzx, φ.apply_symm_apply]; exact hzH'⟩⟩
    rw [hinf, LinearEquiv.finrank_map_eq]
  · rintro ⟨H, hH, rfl⟩
    refine ⟨H.map φ.toLinearMap, by rwa [LinearEquiv.finrank_map_eq], ?_⟩
    have hinf : U.map (φ.restrictScalars F).toLinearMap ⊓
          (H.map φ.toLinearMap).restrictScalars F =
        (U ⊓ H.restrictScalars F).map (φ.restrictScalars F).toLinearMap := by
      ext y; simp only [Submodule.mem_inf, Submodule.mem_map, Submodule.restrictScalars_mem,
        LinearEquiv.coe_coe, LinearEquiv.restrictScalars_apply]
      exact ⟨fun ⟨⟨x, hxU, hxy⟩, ⟨z, hzH, hzy⟩⟩ ↦
          ⟨x, ⟨hxU, φ.injective (hxy.trans hzy.symm) ▸ hzH⟩, hxy⟩,
        fun ⟨x, ⟨hxU, hxH⟩, hxy⟩ ↦ ⟨⟨x, hxU, hxy⟩, ⟨x, hxH, hxy⟩⟩⟩
    rw [hinf, LinearEquiv.finrank_map_eq]

theorem AreEquivQSystems.isQSystem_iff {F E : Type*} [Field F] [Field E] [Algebra F E]
    {n k d : ℕ} {U U' : Submodule F (Fin k → E)} (h : AreEquivQSystems F U U') :
    IsQSystem F n k d U ↔ IsQSystem F n k d U' := by
  suffices aux : ∀ {V V' : Submodule F (Fin k → E)}, AreEquivQSystems F V V' →
      IsQSystem F n k d V → IsQSystem F n k d V' from
    ⟨aux h, aux (areEquivQSystems_symm h)⟩
  intro V V' hVV' hsys
  have hdist_eq := hVV'.qSystemMinDist_eq
  rw [areEquivQSystems_iff] at hVV'
  rw [Papers.arxiv_2211_08180.isQSystem_iff] at hsys
  obtain ⟨φ, rfl⟩ := hVV'
  obtain ⟨hdim, hspan, hdist⟩ := hsys
  rw [Papers.arxiv_2211_08180.isQSystem_iff]
  refine ⟨by rwa [LinearEquiv.finrank_map_eq], ?_, ?_⟩
  · have himg : ((V.map (φ.restrictScalars F).toLinearMap : Submodule F (Fin k → E)) :
        Set (Fin k → E)) = φ.toLinearMap '' (V : Set (Fin k → E)) := by
      ext x; simp
    rw [himg, ← Submodule.map_span φ.toLinearMap, hspan, Submodule.map_top, LinearEquiv.range]
  · rw [hdist_eq, hdist]

end QSystems

/-! ### 2. Randrianarisoa Theorem and Code–System Correspondence (`main.tex:441-460`) -/

section Randrianarisoa

/-- The `F`-subspace of `Fin k → E` spanned by the columns of `G : Matrix (Fin k) (Fin n) E`
(`main.tex:443`). -/
def colSpanOfMatrix (F : Type*) [Field F] {E : Type*} [Field E] [Algebra F E] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) E) : Submodule F (Fin k → E) :=
  Submodule.span F (Set.range G.col)

theorem colSpanOfMatrix_def (F : Type*) [Field F] {E : Type*} [Field E] [Algebra F E] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) E) :
    colSpanOfMatrix F G = Submodule.span F (Set.range G.col) := by
  rfl

theorem col_mem_colSpanOfMatrix (F : Type*) [Field F] {E : Type*} [Field E] [Algebra F E]
    {k n : ℕ} (G : Matrix (Fin k) (Fin n) E) (i : Fin n) :
    G.col i ∈ colSpanOfMatrix F G := by
  rw [colSpanOfMatrix_def]; exact Submodule.subset_span ⟨i, rfl⟩

theorem finite_colSpanOfMatrix (F : Type*) [Field F] {E : Type*} [Field E] [Algebra F E]
    {k n : ℕ} (G : Matrix (Fin k) (Fin n) E) :
    Module.Finite F (colSpanOfMatrix F G) := by
  rw [colSpanOfMatrix_def]; exact Module.Finite.span_of_finite F (Set.finite_range G.col)

theorem finrank_colSpanOfMatrix_eq (F : Type*) [Field F] {E : Type*} [Field E] [Algebra F E]
    {k n : ℕ} (G : Matrix (Fin k) (Fin n) E) (hli : LinearIndependent F G.col) :
    Module.finrank F (colSpanOfMatrix F G) = n := by
  rw [colSpanOfMatrix_def, Module.finrank_eq_card_basis (Module.Basis.span hli), Fintype.card_fin]

private lemma vecMulLinear_injective_of_isGeneratorMatrix {E : Type*} [Field E] {k n : ℕ}
    {C : TauCeti.LinearCode E (Fin n)} {G : Matrix (Fin k) (Fin n) E}
    (hG : C.IsGeneratorMatrix G) (hdim : Module.finrank E C = k) :
    Function.Injective G.vecMulLinear := by
  have hrange : LinearMap.range G.vecMulLinear = C := by
    rw [← Matrix.generatedBy_def]; exact (TauCeti.LinearCode.isGeneratorMatrix_def C G).mp hG
  have hrk := LinearMap.finrank_range_add_finrank_ker G.vecMulLinear
  rw [hrange, hdim, Module.finrank_fin_fun] at hrk
  have hker0 : Module.finrank E (LinearMap.ker G.vecMulLinear) = 0 := by omega
  rw [Submodule.finrank_eq_zero] at hker0
  exact LinearMap.ker_eq_bot.mp hker0

theorem span_colSpanOfMatrix_eq_top {F E : Type*} [Field F] [Field E] [Algebra F E] {k n : ℕ}
    {C : TauCeti.LinearCode E (Fin n)} {G : Matrix (Fin k) (Fin n) E}
    (hG : C.IsGeneratorMatrix G) (hdim : Module.finrank E C = k) :
    Submodule.span E (colSpanOfMatrix F G : Set (Fin k → E)) = ⊤ := by
  let R : Submodule E (Fin k → E) := Submodule.span E (colSpanOfMatrix F G : Set (Fin k → E))
  have hinj := vecMulLinear_injective_of_isGeneratorMatrix hG hdim
  have horth : R.orthogonalBilin (LinearMap.dotProductBilinForm E k) = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro x hx
    rw [Submodule.mem_orthogonalBilin] at hx
    apply hinj; ext i
    have hxgi := hx (G.col i) (Submodule.subset_span (col_mem_colSpanOfMatrix F G i))
    rw [LinearMap.dotProductBilinForm_apply, dotProduct_comm] at hxgi
    simpa [Matrix.vecMul, dotProduct] using hxgi
  have hdim_sum := LinearMap.finrank_orthogonalBilin_add_finrank_eq
    (E := E) (V := Fin k → E) (ρ := RingHom.id E) Function.surjective_id
    (LinearMap.nondegenerate_dotProductBilinForm E k) R
  rw [horth, finrank_bot, zero_add, Module.finrank_fin_fun] at hdim_sum
  exact Submodule.eq_top_of_finrank_eq (by rw [hdim_sum, Module.finrank_fin_fun])

/-- **Randrianarisoa Weight Formula** (`\label{eq:relweight}`, `main.tex:445-446`): for
`G : Matrix (Fin k) (Fin n) E` with `F`-linearly independent columns,
`w_q(x ᵥ* G) + dim_F(colSpanOfMatrix F G ∩ x^⊥) = n` for every `x : Fin k → E`. -/
theorem randrianarisoa_weight_formula {F E : Type*} [Field F] [Field E] [Algebra F E]
    {k n : ℕ} {G : Matrix (Fin k) (Fin n) E} (hli : LinearIndependent F G.col)
    (x : Fin k → E) :
    RankMetric.vectorRankWeight F (Matrix.vecMul x G) +
        Module.finrank F ↥(colSpanOfMatrix F G ⊓
          ((Submodule.span E {x}).orthogonalBilin
            (LinearMap.dotProductBilinForm E k)).restrictScalars F) = n := by
  let U : Submodule F (Fin k → E) := colSpanOfMatrix F G
  have _ : Module.Finite F U := finite_colSpanOfMatrix F G
  let Hx : Submodule E (Fin k → E) :=
    (Submodule.span E {x}).orthogonalBilin (LinearMap.dotProductBilinForm E k)
  let φ : U →ₗ[F] E :=
    { toFun := fun y ↦ dotProduct x y.1
      map_add' := fun y₁ y₂ ↦ dotProduct_add x y₁.1 y₂.1
      map_smul' := fun c y ↦ by
        have hsmul : c • y.1 = algebraMap F E c • y.1 := funext fun i ↦ Algebra.smul_def c (y.1 i)
        rw [show (c • y).1 = c • y.1 from rfl, hsmul, dotProduct_smul, smul_eq_mul]
        simp [Algebra.smul_def] }
  have hrange : LinearMap.range φ = Submodule.span F (Set.range (Matrix.vecMul x G)) := by
    apply le_antisymm
    · rintro _ ⟨⟨y, hy⟩, rfl⟩
      change dotProduct x y ∈ Submodule.span F (Set.range (Matrix.vecMul x G))
      change y ∈ colSpanOfMatrix F G at hy
      rw [colSpanOfMatrix_def] at hy
      induction hy using Submodule.span_induction with
      | mem z hz => obtain ⟨i, rfl⟩ := hz; exact Submodule.subset_span ⟨i, rfl⟩
      | zero => simp
      | add z₁ z₂ _ _ h₁ h₂ =>
        rw [dotProduct_add]; exact Submodule.add_mem _ h₁ h₂
      | smul c z _ hz =>
        have hsmul : c • z = algebraMap F E c • z := funext fun i ↦ Algebra.smul_def c (z i)
        rw [hsmul, dotProduct_smul, smul_eq_mul, ← Algebra.smul_def]
        exact Submodule.smul_mem _ c hz
    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
      exact ⟨⟨G.col i, col_mem_colSpanOfMatrix F G i⟩, rfl⟩
  have hker_iso : LinearMap.ker φ ≃ₗ[F] ↥(U ⊓ Hx.restrictScalars F) :=
    { toFun := fun ⟨y, hy⟩ ↦ ⟨y.1, y.2, by
        change y.1 ∈ Hx; rw [Submodule.mem_orthogonalBilin]
        intro z hz; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
        rw [LinearMap.dotProductBilinForm_apply, smul_dotProduct, smul_eq_mul,
          show dotProduct x y.1 = 0 from hy, mul_zero]⟩
      invFun := fun ⟨y, hyU, hyH⟩ ↦ ⟨⟨y, hyU⟩, by
        have hyHx : y ∈ Hx := hyH
        change dotProduct x y = 0
        simpa [LinearMap.dotProductBilinForm_apply] using
          Submodule.mem_orthogonalBilin.mp hyHx x (Submodule.subset_span rfl)⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hrk := LinearMap.finrank_range_add_finrank_ker φ
  rw [hrange, ← RankMetric.vectorRankWeight_def, hker_iso.finrank_eq,
    finrank_colSpanOfMatrix_eq F G hli] at hrk
  exact hrk

theorem randrianarisoa_weight_formula_sub {F E : Type*} [Field F] [Field E] [Algebra F E]
    {k n : ℕ} {G : Matrix (Fin k) (Fin n) E} (hli : LinearIndependent F G.col)
    (x : Fin k → E) :
    RankMetric.vectorRankWeight F (Matrix.vecMul x G) =
      n - Module.finrank F ↥(colSpanOfMatrix F G ⊓
        ((Submodule.span E {x}).orthogonalBilin
          (LinearMap.dotProductBilinForm E k)).restrictScalars F) := by
  have h := randrianarisoa_weight_formula hli x; omega

private lemma exists_ne_zero_orthogonalBilin_eq {E : Type*} [Field E] {k : ℕ}
    {H : Submodule E (Fin k → E)} (hH : Module.finrank E H + 1 = k) :
    ∃ x : Fin k → E, x ≠ 0 ∧
      (Submodule.span E {x}).orthogonalBilin (LinearMap.dotProductBilinForm E k) = H := by
  let B := LinearMap.dotProductBilinForm E k
  let H_perp := H.orthogonalBilin B
  have hsum1 := LinearMap.finrank_orthogonalBilin_add_finrank_eq
    (E := E) (V := Fin k → E) (ρ := RingHom.id E) Function.surjective_id
    (LinearMap.nondegenerate_dotProductBilinForm E k) H
  change Module.finrank E H_perp + Module.finrank E H = Module.finrank E (Fin k → E) at hsum1
  rw [Module.finrank_fin_fun] at hsum1
  have hdim1 : Module.finrank E H_perp = 1 := by omega
  have hne_bot : H_perp ≠ ⊥ := fun h0 ↦ by rw [h0, finrank_bot] at hdim1; omega
  obtain ⟨x, hx_mem, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  have hspan_eq : Submodule.span E {x} = H_perp :=
    Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx_mem))
      (by rw [finrank_span_singleton hx_ne, hdim1])
  have hdouble : H_perp.orthogonalBilin B = H := by
    have hle : H ≤ H_perp.orthogonalBilin B := fun h hhH ↦
      Submodule.mem_orthogonalBilin.mpr fun y hy ↦ by
        rw [(LinearMap.isSymm_dotProductBilinForm E k).eq_iff]
        exact Submodule.mem_orthogonalBilin.mp hy h hhH
    have hsum2 := LinearMap.finrank_orthogonalBilin_add_finrank_eq
      (E := E) (V := Fin k → E) (ρ := RingHom.id E) Function.surjective_id
      (LinearMap.nondegenerate_dotProductBilinForm E k) H_perp
    change Module.finrank E (H_perp.orthogonalBilin B) + Module.finrank E H_perp =
      Module.finrank E (Fin k → E) at hsum2
    rw [Module.finrank_fin_fun, hdim1] at hsum2
    exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm
  exact ⟨x, hx_ne, by rw [hspan_eq]; exact hdouble⟩

private lemma qSystemMinDist_colSpanOfMatrix_eq_minVectorRankDist {F E : Type*} [Field F]
    [Field E] [Algebra F E] {n k : ℕ} (hk : 1 ≤ k)
    {C : TauCeti.LinearCode E (Fin n)} {G : Matrix (Fin k) (Fin n) E}
    (hG : C.IsGeneratorMatrix G) (hdim : Module.finrank E C = k)
    (hli : LinearIndependent F G.col) :
    qSystemMinDist F (colSpanOfMatrix F G) = minVectorRankDist F C := by
  have _ : Module.Finite F (colSpanOfMatrix F G) := finite_colSpanOfMatrix F G
  have hinj := vecMulLinear_injective_of_isGeneratorMatrix hG hdim
  have hCne : C ≠ ⊥ := fun h0 ↦ by rw [h0, finrank_bot] at hdim; omega
  obtain ⟨c₀, hc₀C, hc₀_ne, hc₀_wt⟩ :=
    exists_mem_ne_zero_vectorRankWeight_eq_minVectorRankDist F hCne
  obtain ⟨x₀, hx₀_eq⟩ := (TauCeti.LinearCode.isGeneratorMatrix_iff_forall.mp hG).1 c₀ hc₀C
  have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ hc₀_ne (by rw [← hx₀_eq, h0, Matrix.zero_vecMul])
  have hwt₀ := randrianarisoa_weight_formula hli x₀
  rw [hx₀_eq, hc₀_wt] at hwt₀
  have hH₀_dim : Module.finrank E ((Submodule.span E {x₀}).orthogonalBilin
      (LinearMap.dotProductBilinForm E k)) + 1 = k := by
    have hsum := LinearMap.finrank_orthogonalBilin_add_finrank_eq
      (E := E) (V := Fin k → E) (ρ := RingHom.id E) Function.surjective_id
      (LinearMap.nondegenerate_dotProductBilinForm E k) (Submodule.span E {x₀})
    rwa [finrank_span_singleton hx₀_ne, Module.finrank_fin_fun] at hsum
  have hle_dist := qSystemMinDist_le_sub_finrank_inf (colSpanOfMatrix F G) hH₀_dim
  rw [finrank_colSpanOfMatrix_eq F G hli] at hle_dist
  obtain ⟨H₁, hH₁_dim, hH₁_eq⟩ := exists_hyperplane_finrank_inf_eq hk (colSpanOfMatrix F G)
  rw [finrank_colSpanOfMatrix_eq F G hli] at hH₁_eq
  obtain ⟨x₁, hx₁_ne, rfl⟩ := exists_ne_zero_orthogonalBilin_eq hH₁_dim
  have hc₁_ne : Matrix.vecMul x₁ G ≠ 0 := fun h0 ↦ hx₁_ne
    (hinj (by ext i; simpa [Matrix.vecMulLinear_apply] using congr_fun h0 i))
  have hc₁_ge := minVectorRankDist_le_of_mem F
    ((TauCeti.LinearCode.isGeneratorMatrix_iff_forall.mp hG).2 x₁) hc₁_ne
  have hwt₁ := randrianarisoa_weight_formula hli x₁
  omega

/-- **Theorem (Randrianarisoa / Code–System Correspondence)** (`\label{th:connection}`,
`main.tex:441-451`): if `1 ≤ k`, `C` is a non-degenerate
`[n, k, d]_{E/F}` vector rank metric code, and `G : Matrix (Fin k) (Fin n) E` is a generator
matrix of `C`, then `colSpanOfMatrix F G` is an `[n, k, d]_{E/F}` system. -/
theorem randrianarisoa_system_correspondence {F E : Type*} [Field F] [Field E] [Algebra F E]
    {n k d : ℕ} (hk : 1 ≤ k) {C : TauCeti.LinearCode E (Fin n)}
    (hParams : IsVectorRankCodeParams F k d C) (hnd : IsNondegenerateVectorCode F C)
    {G : Matrix (Fin k) (Fin n) E} (hG : C.IsGeneratorMatrix G) :
    IsQSystem F n k d (colSpanOfMatrix F G) := by
  have hli : LinearIndependent F G.col := hnd.linearIndependent_col hG
  have hP := isVectorRankCodeParams_iff.mp hParams
  rw [isQSystem_iff]
  refine ⟨finrank_colSpanOfMatrix_eq F G hli, span_colSpanOfMatrix_eq_top hG hP.1, ?_⟩
  rw [qSystemMinDist_colSpanOfMatrix_eq_minVectorRankDist hk hG hP.1 hli, hP.2]

private noncomputable def glOfRowEquiv {E : Type*} [Field E] {k : ℕ}
    (ψ : (Fin k → E) ≃ₗ[E] (Fin k → E)) :
    {P : Matrix.GeneralLinearGroup (Fin k) E // ∀ x : Fin k → E, x ᵥ* P.1 = ψ x} :=
  let Pmat : Matrix (Fin k) (Fin k) E := Matrix.of fun r s ↦ ψ (Pi.single r 1) s
  let Qmat : Matrix (Fin k) (Fin k) E := Matrix.of fun r s ↦ ψ.symm (Pi.single r 1) s
  have hP : ∀ x : Fin k → E, x ᵥ* Pmat = ψ x := fun x ↦ by
    have hx : x = ∑ r : Fin k, x r • Pi.single r (1 : E) := by
      ext s; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hx, map_sum]
    ext s; simp [Pmat, Matrix.vecMul, dotProduct, Finset.sum_apply]
  have hQ : ∀ x : Fin k → E, x ᵥ* Qmat = ψ.symm x := fun x ↦ by
    have hx : x = ∑ r : Fin k, x r • Pi.single r (1 : E) := by
      ext s; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hx, map_sum]
    ext s; simp [Qmat, Matrix.vecMul, dotProduct, Finset.sum_apply]
  have hPQ : Pmat * Qmat = 1 := by
    ext r s
    have h := congr_fun (by rw [← Matrix.vecMul_vecMul, hP, hQ, ψ.symm_apply_apply] :
      (Pi.single r (1 : E) ᵥ* (Pmat * Qmat)) = Pi.single r 1) s
    simpa [Matrix.vecMul, dotProduct, Matrix.one_apply, Pi.single_apply, eq_comm] using h
  have hQP : Qmat * Pmat = 1 := by
    ext r s
    have h := congr_fun (by rw [← Matrix.vecMul_vecMul, hQ, hP, ψ.apply_symm_apply] :
      (Pi.single r (1 : E) ᵥ* (Qmat * Pmat)) = Pi.single r 1) s
    simpa [Matrix.vecMul, dotProduct, Matrix.one_apply, Pi.single_apply, eq_comm] using h
  ⟨⟨Pmat, Qmat, hPQ, hQP⟩, hP⟩

private lemma exists_gl_left_mul_eq_of_isGeneratorMatrix {E : Type*} [Field E] {k n : ℕ}
    {C : TauCeti.LinearCode E (Fin n)} {G₁ G₂ : Matrix (Fin k) (Fin n) E}
    (hG₁ : C.IsGeneratorMatrix G₁) (hG₂ : C.IsGeneratorMatrix G₂)
    (hdim : Module.finrank E C = k) :
    ∃ P : Matrix.GeneralLinearGroup (Fin k) E, P.1 * G₁ = G₂ := by
  have mk_li : ∀ {G : Matrix (Fin k) (Fin n) E}, C.IsGeneratorMatrix G →
      LinearIndependent E G.row := fun hG ↦ by
    rw [Fintype.linearIndependent_iff]; intro c hc
    refine congr_fun (vecMulLinear_injective_of_isGeneratorMatrix hG hdim (by
      ext i; simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, smul_eq_mul] using congr_fun hc i))
  have hli₁ := mk_li hG₁
  have hli₂ := mk_li hG₂
  let ψ : (Fin k → E) ≃ₗ[E] (Fin k → E) :=
    (hG₂.encodingEquiv hli₂).trans (hG₁.encodingEquiv hli₁).symm
  obtain ⟨P, hP⟩ := glOfRowEquiv ψ
  refine ⟨P, ?_⟩
  ext r j
  have hψ : ψ (Pi.single r 1) ᵥ* G₁ = Pi.single r (1 : E) ᵥ* G₂ := by
    rw [← hG₁.coe_encodingEquiv_apply hli₁]
    change ((hG₁.encodingEquiv hli₁ ((hG₁.encodingEquiv hli₁).symm
      (hG₂.encodingEquiv hli₂ (Pi.single r 1))) : Fin n → E)) = _
    rw [LinearEquiv.apply_symm_apply]; exact hG₂.coe_encodingEquiv_apply hli₂ (Pi.single r 1)
  have hrj := congr_fun hψ j
  rw [← hP, Matrix.vecMul_vecMul] at hrj
  simpa [Matrix.vecMul, dotProduct, Pi.single_apply] using hrj

private lemma exists_gl_right_mul_eq_of_colSpan_eq {F E : Type*} [Field F] [Field E]
    [Algebra F E] {k n : ℕ} {U : Submodule F (Fin k → E)} {G₁ G₂ : Matrix (Fin k) (Fin n) E}
    (hli₁ : LinearIndependent F G₁.col) (hli₂ : LinearIndependent F G₂.col)
    (hU₁ : colSpanOfMatrix F G₁ = U) (hU₂ : colSpanOfMatrix F G₂ = U) :
    ∃ A : Matrix.GeneralLinearGroup (Fin n) F, G₁ * A.1.map (algebraMap F E) = G₂ := by
  let b₁ : Module.Basis (Fin n) F U :=
    (Module.Basis.span hli₁).map (LinearEquiv.ofEq _ _ (colSpanOfMatrix_def F G₁ ▸ hU₁))
  let b₂ : Module.Basis (Fin n) F U :=
    (Module.Basis.span hli₂).map (LinearEquiv.ofEq _ _ (colSpanOfMatrix_def F G₂ ▸ hU₂))
  have hb₁_coe : ∀ i : Fin n, (b₁ i : Fin k → E) = G₁.col i := fun i ↦ by
    simp [b₁, Module.Basis.span_apply]
  have hb₂_coe : ∀ j : Fin n, (b₂ j : Fin k → E) = G₂.col j := fun j ↦ by
    simp [b₂, Module.Basis.span_apply]
  let Amat : Matrix (Fin n) (Fin n) F := Matrix.of fun i j ↦ b₁.repr (b₂ j) i
  let Bmat : Matrix (Fin n) (Fin n) F := Matrix.of fun i j ↦ b₂.repr (b₁ j) i
  have hAB : Amat * Bmat = 1 := by
    ext i k'
    have hsum : (∑ j : Fin n, b₁.repr (b₂ j) i * b₂.repr (b₁ k') j) =
        b₁.repr (∑ j : Fin n, b₂.repr (b₁ k') j • b₂ j) i := by
      rw [map_sum]; simp [Finset.sum_apply, mul_comm]
    change (∑ j : Fin n, b₁.repr (b₂ j) i * b₂.repr (b₁ k') j) = (1 : Matrix (Fin n) (Fin n) F) i k'
    rw [hsum, b₂.sum_repr (b₁ k'), b₁.repr_self, Matrix.one_apply]
    simp [Finsupp.single_apply, eq_comm]
  have hBA : Bmat * Amat = 1 := by
    ext i k'
    have hsum : (∑ j : Fin n, b₂.repr (b₁ j) i * b₁.repr (b₂ k') j) =
        b₂.repr (∑ j : Fin n, b₁.repr (b₂ k') j • b₁ j) i := by
      rw [map_sum]; simp [Finset.sum_apply, mul_comm]
    change (∑ j : Fin n, b₂.repr (b₁ j) i * b₁.repr (b₂ k') j) = (1 : Matrix (Fin n) (Fin n) F) i k'
    rw [hsum, b₁.sum_repr (b₂ k'), b₂.repr_self, Matrix.one_apply]
    simp [Finsupp.single_apply, eq_comm]
  refine ⟨⟨Amat, Bmat, hAB, hBA⟩, ?_⟩
  ext r j
  have hcol := congr_fun (congr_arg Subtype.val (b₁.sum_repr (b₂ j))) r
  simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply,
    hb₁_coe, hb₂_coe, Algebra.smul_def] at hcol
  simpa [Matrix.mul_apply, Amat, mul_comm] using hcol

private lemma isGeneratorMatrix_mul_gl_right {F E : Type*} [Field F] [Field E] [Algebra F E]
    {k n : ℕ} {C C' : TauCeti.LinearCode E (Fin n)} {G : Matrix (Fin k) (Fin n) E}
    (hG : C.IsGeneratorMatrix G) {A : Matrix.GeneralLinearGroup (Fin n) F}
    (hC' : (C' : Set (Fin n → E)) =
      (fun v ↦ Matrix.vecMul v (A.1.map (algebraMap F E))) '' (C : Set (Fin n → E))) :
    C'.IsGeneratorMatrix (G * A.1.map (algebraMap F E)) := by
  rw [TauCeti.LinearCode.isGeneratorMatrix_iff_forall]
  have hG_iff := TauCeti.LinearCode.isGeneratorMatrix_iff_forall.mp hG
  refine ⟨fun y hy ↦ ?_, fun x ↦ ?_⟩
  · have hy_set : y ∈ (C' : Set (Fin n → E)) := hy
    rw [hC'] at hy_set
    obtain ⟨v, hvC, rfl⟩ := hy_set
    obtain ⟨x, rfl⟩ := hG_iff.1 v hvC
    exact ⟨x, (Matrix.vecMul_vecMul _ _ _).symm⟩
  · change Matrix.vecMul x (G * A.1.map (algebraMap F E)) ∈ (C' : Set (Fin n → E))
    rw [hC', ← Matrix.vecMul_vecMul]; exact ⟨Matrix.vecMul x G, hG_iff.2 x, rfl⟩

private lemma colSpanOfMatrix_mul_gl_right {F E : Type*} [Field F] [Field E] [Algebra F E]
    {k n : ℕ} (G : Matrix (Fin k) (Fin n) E) (A : Matrix.GeneralLinearGroup (Fin n) F) :
    colSpanOfMatrix F (G * A.1.map (algebraMap F E)) = colSpanOfMatrix F G := by
  have hle : ∀ (M : Matrix (Fin k) (Fin n) E) (B : Matrix (Fin n) (Fin n) F),
      colSpanOfMatrix F (M * B.map (algebraMap F E)) ≤ colSpanOfMatrix F M := fun M B ↦ by
    rw [colSpanOfMatrix_def, Submodule.span_le]; rintro _ ⟨j, rfl⟩
    have hcol : (M * B.map (algebraMap F E)).col j = ∑ i : Fin n, B i j • M.col i := by
      ext r; simp [Matrix.mul_apply, Finset.sum_apply, Algebra.smul_def, mul_comm]
    rw [hcol]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (col_mem_colSpanOfMatrix F M i)
  have h2 := hle (G * A.1.map (algebraMap F E)) (A⁻¹).1
  rw [Matrix.mul_assoc, ← Matrix.map_mul, Units.mul_inv,
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one] at h2
  exact le_antisymm (hle G A.1) h2

private lemma isGeneratorMatrix_gl_left_mul {E : Type*} [Field E] {k n : ℕ}
    (P : Matrix.GeneralLinearGroup (Fin k) E) (G : Matrix (Fin k) (Fin n) E) :
    G.generatedBy.IsGeneratorMatrix (P.1 * G) := by
  rw [TauCeti.LinearCode.isGeneratorMatrix_iff_forall]
  refine ⟨fun y hy ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := Matrix.mem_generatedBy_iff.mp hy
    refine ⟨Matrix.vecMul x (P⁻¹).1, ?_⟩
    rw [Matrix.vecMul_vecMul, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  · rw [← Matrix.vecMul_vecMul]; exact Matrix.mem_generatedBy_iff.mpr ⟨Matrix.vecMul x P.1, rfl⟩

/-- Subtype of non-degenerate `[n, k, d]_{E/F}` vector rank metric codes. -/
abbrev NondegenerateVectorCode (F E : Type*) [Field F] [Field E] [Algebra F E]
    (n k d : ℕ) : Type _ :=
  {C : TauCeti.LinearCode E (Fin n) //
    IsVectorRankCodeParams F k d C ∧ IsNondegenerateVectorCode F C}

/-- Setoid of equivalence on `NondegenerateVectorCode F E n k d`. -/
def nondegenerateVectorCodeSetoid (F E : Type*) [Field F] [Field E] [Algebra F E]
    (n k d : ℕ) : Setoid (NondegenerateVectorCode F E n k d) where
  r C C' := AreEquivVectorCodes F C.1 C'.1
  iseqv :=
    ⟨fun C ↦ areEquivVectorCodes_refl F C.1,
     fun h ↦ areEquivVectorCodes_symm h,
     fun h₁ h₂ ↦ areEquivVectorCodes_trans h₁ h₂⟩

/-- Subtype of `[n, k, d]_{E/F}` systems in `Fin k → E`. -/
abbrev QSystem (F E : Type*) [Field F] [Field E] [Algebra F E] (n k d : ℕ) : Type _ :=
  {U : Submodule F (Fin k → E) // IsQSystem F n k d U}

/-- Setoid of equivalence on `QSystem F E n k d`. -/
def qSystemSetoid (F E : Type*) [Field F] [Field E] [Algebra F E]
    (n k d : ℕ) : Setoid (QSystem F E n k d) where
  r U U' := AreEquivQSystems F U.1 U'.1
  iseqv :=
    ⟨fun U ↦ areEquivQSystems_refl F U.1,
     fun h ↦ areEquivQSystems_symm h,
     fun h₁ h₂ ↦ areEquivQSystems_trans h₁ h₂⟩

private noncomputable def generatorMatrixOfFinrankEq {E : Type*} [Field E] {n k : ℕ}
    (C : TauCeti.LinearCode E (Fin n)) (hdim : Module.finrank E C = k) :
    {G : Matrix (Fin k) (Fin n) E // C.IsGeneratorMatrix G} :=
  let G₀ := Classical.choose (TauCeti.LinearCode.exists_isGeneratorMatrix C)
  let hG₀ := (Classical.choose_spec (TauCeti.LinearCode.exists_isGeneratorMatrix C)).1
  let G : Matrix (Fin k) (Fin n) E := G₀.submatrix (finCongr hdim).symm id
  ⟨G, by
    rw [TauCeti.LinearCode.isGeneratorMatrix_def, Matrix.generatedBy_eq_span_rows]
    have hrange : Set.range G.row = Set.range G₀.row := by
      ext v; constructor
      · rintro ⟨r, rfl⟩; exact ⟨(finCongr hdim).symm r, rfl⟩
      · rintro ⟨r, rfl⟩; refine ⟨finCongr hdim r, by ext j; simp [G]⟩
    rw [hrange, ← Matrix.generatedBy_eq_span_rows]
    exact (TauCeti.LinearCode.isGeneratorMatrix_def C G₀).mp hG₀⟩

private lemma areEquivQSystems_colSpan_of_areEquivVectorCodes {F E : Type*} [Field F] [Field E]
    [Algebra F E] {n k d : ℕ} {C C' : NondegenerateVectorCode F E n k d}
    (heq : AreEquivVectorCodes F C.1 C'.1)
    {G G' : Matrix (Fin k) (Fin n) E} (hG : C.1.IsGeneratorMatrix G)
    (hG' : C'.1.IsGeneratorMatrix G') :
    AreEquivQSystems F (colSpanOfMatrix F G) (colSpanOfMatrix F G') := by
  rw [areEquivVectorCodes_iff] at heq
  obtain ⟨A, hC'⟩ := heq
  let G₁ : Matrix (Fin k) (Fin n) E := G * A.1.map (algebraMap F E)
  have hG₁ : C'.1.IsGeneratorMatrix G₁ := isGeneratorMatrix_mul_gl_right hG hC'
  obtain ⟨P, hPG₁⟩ := exists_gl_left_mul_eq_of_isGeneratorMatrix
    hG₁ hG' (isVectorRankCodeParams_iff.mp C'.2.1).1
  let φ : (Fin k → E) ≃ₗ[E] (Fin k → E) :=
    { toFun := fun y ↦ P.1 *ᵥ y
      invFun := fun y ↦ (P⁻¹).1 *ᵥ y
      left_inv := fun y ↦ by
        dsimp only; rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
      right_inv := fun y ↦ by
        dsimp only; rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
      map_add' := fun y₁ y₂ ↦ Matrix.mulVec_add P.1 y₁ y₂
      map_smul' := fun c y ↦ Matrix.mulVec_smul P.1 c y }
  rw [areEquivQSystems_iff]
  refine ⟨φ, ?_⟩
  rw [← colSpanOfMatrix_mul_gl_right G A]
  change colSpanOfMatrix F G' = (colSpanOfMatrix F G₁).map (φ.restrictScalars F).toLinearMap
  rw [colSpanOfMatrix_def, colSpanOfMatrix_def, Submodule.map_span]
  congr 1; ext y
  simp only [Set.mem_range, Set.mem_image, LinearEquiv.coe_coe, LinearEquiv.restrictScalars_apply,
    φ]
  constructor
  · rintro ⟨j, rfl⟩
    refine ⟨G₁.col j, ⟨j, rfl⟩, ?_⟩
    ext r; change (P.1 *ᵥ G₁.col j) r = G' r j; rw [← hPG₁]; rfl
  · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
    refine ⟨j, ?_⟩
    ext r; symm; change (P.1 *ᵥ G₁.col j) r = G' r j; rw [← hPG₁]; rfl

/-- Forward map `Ψ : ℭ[n,k,d]_{E/F} → 𝔘[n,k,d]_{E/F}` (`main.tex:455-460`). -/
noncomputable def codeEquivClassToSystemEquivClass (F E : Type*) [Field F] [Field E]
    [Algebra F E] {n k d : ℕ} (hk : 1 ≤ k) :
    Quotient (nondegenerateVectorCodeSetoid F E n k d) →
      Quotient (qSystemSetoid F E n k d) :=
  Quotient.lift
    (fun C ↦
      let G := generatorMatrixOfFinrankEq C.1 (isVectorRankCodeParams_iff.mp C.2.1).1
      Quotient.mk (qSystemSetoid F E n k d)
        ⟨colSpanOfMatrix F G.1, randrianarisoa_system_correspondence hk C.2.1 C.2.2 G.2⟩)
    (fun C C' heq ↦ Quotient.sound
      (areEquivQSystems_colSpan_of_areEquivVectorCodes heq
        (generatorMatrixOfFinrankEq C.1 (isVectorRankCodeParams_iff.mp C.2.1).1).2
        (generatorMatrixOfFinrankEq C'.1 (isVectorRankCodeParams_iff.mp C'.2.1).1).2))

private noncomputable def matrixOfQSystem {F E : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] {n k d : ℕ} (U : QSystem F E n k d) :
    Matrix (Fin k) (Fin n) E :=
  let b : Module.Basis (Fin n) F U.1 := Module.finBasisOfFinrankEq F U.1 (isQSystem_iff.mp U.2).1
  Matrix.of fun r j ↦ (b j : Fin k → E) r

private lemma matrixOfQSystem_spec {F E : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] {n k d : ℕ} (hk : 1 ≤ k) (U : QSystem F E n k d) :
    let G := matrixOfQSystem U
    let C := G.generatedBy
    LinearIndependent F G.col ∧ colSpanOfMatrix F G = U.1 ∧
      IsVectorRankCodeParams F k d C ∧ IsNondegenerateVectorCode F C := by
  let b : Module.Basis (Fin n) F U.1 := Module.finBasisOfFinrankEq F U.1 (isQSystem_iff.mp U.2).1
  let G : Matrix (Fin k) (Fin n) E := matrixOfQSystem U
  let C : TauCeti.LinearCode E (Fin n) := G.generatedBy
  have hli : LinearIndependent F G.col :=
    b.linearIndependent.map' U.1.subtype (Submodule.ker_subtype U.1)
  have hcolSpan : colSpanOfMatrix F G = U.1 := by
    rw [colSpanOfMatrix_def]
    change Submodule.span F (Set.range (U.1.subtype ∘ b)) = U.1
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top,
      Submodule.range_subtype]
  have hG : C.IsGeneratorMatrix G := Matrix.isGeneratorMatrix_generatedBy G
  have hnd : IsNondegenerateVectorCode F C :=
    isNondegenerateVectorCode_of_isGeneratorMatrix_linearIndependent hG hli
  have hinj : Function.Injective G.vecMulLinear := by
    rw [injective_iff_map_eq_zero]; intro x hx
    have hdot_U : ∀ y ∈ U.1, dotProduct x y = 0 := fun y hy ↦ by
      rw [← hcolSpan, colSpanOfMatrix_def] at hy
      induction hy using Submodule.span_induction with
      | mem _ hz => obtain ⟨j, rfl⟩ := hz; exact congr_fun hx j
      | zero => simp
      | add _ _ _ _ h₁ h₂ => rw [dotProduct_add, h₁, h₂, add_zero]
      | smul c z _ hz =>
        have hsmul : c • z = algebraMap F E c • z := funext fun i ↦ Algebra.smul_def c (z i)
        rw [hsmul, dotProduct_smul, smul_eq_mul, hz, mul_zero]
    have hdot_top : ∀ y ∈ (⊤ : Submodule E (Fin k → E)), dotProduct x y = 0 := by
      rw [← (isQSystem_iff.mp U.2).2.1]
      intro y hy
      induction hy using Submodule.span_induction with
      | mem z hz => exact hdot_U z hz
      | zero => simp
      | add _ _ _ _ h₁ h₂ => rw [dotProduct_add, h₁, h₂, add_zero]
      | smul c z _ hz => rw [dotProduct_smul, smul_eq_mul, hz, mul_zero]
    ext r; simpa using hdot_top (Pi.single r 1) Submodule.mem_top
  have hdimC : Module.finrank E C = k := by
    have hrange : LinearMap.range G.vecMulLinear = C := by rw [← Matrix.generatedBy_def]
    rw [← hrange, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
  have hdist : minVectorRankDist F C = d := by
    rw [← qSystemMinDist_colSpanOfMatrix_eq_minVectorRankDist hk hG hdimC hli, hcolSpan,
      (isQSystem_iff.mp U.2).2.2]
  exact ⟨hli, hcolSpan, isVectorRankCodeParams_iff.mpr ⟨hdimC, hdist⟩, hnd⟩

/-- Given an `[n, k, d]_{E/F}` system `U` (`1 ≤ k`, `[FiniteDimensional F E]`), there exists a
non-degenerate `[n, k, d]_{E/F}` vector rank metric code `C` associated with `U` whose every
codeword weight equals `n - dim_F(U ∩ x^⊥)` for some `x : Fin k → E` (`main.tex:445-460`,
used in Corollary 5.2). -/
theorem exists_vectorCode_of_isQSystem {F E : Type*} [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] {n k d : ℕ} (hk : 1 ≤ k) {U : Submodule F (Fin k → E)}
    (hU : IsQSystem F n k d U) :
    ∃ C : TauCeti.LinearCode E (Fin n),
      IsVectorRankCodeParams F k d C ∧
      IsNondegenerateVectorCode F C ∧
      ∀ v ∈ C, ∃ x : Fin k → E,
        RankMetric.vectorRankWeight F v =
          n - Module.finrank F ↥(U ⊓
            ((Submodule.span E {x}).orthogonalBilin
              (LinearMap.dotProductBilinForm E k)).restrictScalars F) := by
  let Uq : QSystem F E n k d := ⟨U, hU⟩
  let G := matrixOfQSystem Uq
  have hspec := matrixOfQSystem_spec hk Uq
  refine ⟨G.generatedBy, hspec.2.2.1, hspec.2.2.2, fun v hv ↦ ?_⟩
  obtain ⟨x, rfl⟩ := Matrix.mem_generatedBy_iff.mp hv
  refine ⟨x, ?_⟩
  have hwt := randrianarisoa_weight_formula_sub hspec.1 x
  rwa [hspec.2.1] at hwt

private lemma areEquivVectorCodes_generatedBy_of_areEquivQSystems {F E : Type*} [Field F]
    [Field E] [Algebra F E] [FiniteDimensional F E] {n k d : ℕ} (hk : 1 ≤ k)
    {U U' : QSystem F E n k d} (heq : AreEquivQSystems F U.1 U'.1) :
    AreEquivVectorCodes F (matrixOfQSystem U).generatedBy (matrixOfQSystem U').generatedBy := by
  rw [areEquivQSystems_iff] at heq
  obtain ⟨φ, hUU'⟩ := heq
  let G := matrixOfQSystem U
  let G' := matrixOfQSystem U'
  have hspec := matrixOfQSystem_spec hk U
  have hspec' := matrixOfQSystem_spec hk U'
  let Pmat : Matrix (Fin k) (Fin k) E := Matrix.of fun r s ↦ φ (Pi.single s 1) r
  let Qmat : Matrix (Fin k) (Fin k) E := Matrix.of fun r s ↦ φ.symm (Pi.single s 1) r
  have hP : ∀ y : Fin k → E, Pmat *ᵥ y = φ y := fun y ↦ by
    have hy : y = ∑ s : Fin k, y s • Pi.single s (1 : E) := by
      ext r; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hy, map_sum]
    ext r; simp [Pmat, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  have hQ : ∀ y : Fin k → E, Qmat *ᵥ y = φ.symm y := fun y ↦ by
    have hy : y = ∑ s : Fin k, y s • Pi.single s (1 : E) := by
      ext r; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hy, map_sum]
    ext r; simp [Qmat, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  have hPQ : Pmat * Qmat = 1 := by
    ext r s
    have h := congr_fun (by rw [← Matrix.mulVec_mulVec, hQ, hP, φ.apply_symm_apply] :
      (Pmat * Qmat) *ᵥ Pi.single s (1 : E) = Pi.single s 1) r
    simpa [Matrix.mulVec, dotProduct, Matrix.one_apply, Pi.single_apply, eq_comm] using h
  have hQP : Qmat * Pmat = 1 := by
    ext r s
    have h := congr_fun (by rw [← Matrix.mulVec_mulVec, hP, hQ, φ.symm_apply_apply] :
      (Qmat * Pmat) *ᵥ Pi.single s (1 : E) = Pi.single s 1) r
    simpa [Matrix.mulVec, dotProduct, Matrix.one_apply, Pi.single_apply, eq_comm] using h
  let P : Matrix.GeneralLinearGroup (Fin k) E := ⟨Pmat, Qmat, hPQ, hQP⟩
  let G₁ : Matrix (Fin k) (Fin n) E := P.1 * G
  have hG₁_col : ∀ j : Fin n, G₁.col j = φ (G.col j) := fun j ↦ by
    ext r; change (Pmat *ᵥ G.col j) r = φ (G.col j) r; rw [hP]
  have hli₁ : LinearIndependent F G₁.col := by
    rw [show G₁.col = fun j ↦ φ.restrictScalars F (G.col j) from funext hG₁_col]
    exact hspec.1.map' (φ.restrictScalars F).toLinearMap (LinearEquiv.ker _)
  have hU₁ : colSpanOfMatrix F G₁ = U'.1 := by
    rw [colSpanOfMatrix_def, hUU', ← hspec.2.1, colSpanOfMatrix_def, Submodule.map_span]
    congr 1; ext y
    simp only [Set.mem_image, Set.mem_range, LinearEquiv.coe_coe, hG₁_col]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨G.col j, ⟨j, rfl⟩, hj⟩, fun ⟨_, ⟨j, rfl⟩, hj⟩ ↦ ⟨j, hj⟩⟩
  obtain ⟨A, hG₁A⟩ := exists_gl_right_mul_eq_of_colSpan_eq hli₁ hspec'.1 hU₁ hspec'.2.1
  have hgen₁ : G₁.generatedBy = G.generatedBy :=
    (TauCeti.LinearCode.isGeneratorMatrix_def G.generatedBy G₁).mp
      (isGeneratorMatrix_gl_left_mul P G)
  rw [areEquivVectorCodes_iff]
  refine ⟨A, ?_⟩
  rw [← hG₁A]; ext v
  simp only [SetLike.mem_coe, Matrix.mem_generatedBy_iff, Set.mem_image]
  constructor
  · rintro ⟨x, rfl⟩
    have hx : x ᵥ* G₁ ∈ G.generatedBy := by
      rw [← hgen₁]; exact Matrix.mem_generatedBy_iff.mpr ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := Matrix.mem_generatedBy_iff.mp hx
    exact ⟨x ᵥ* G₁, ⟨y, hy⟩, by rw [Matrix.vecMul_vecMul]⟩
  · rintro ⟨w, ⟨y, rfl⟩, rfl⟩
    have hw : y ᵥ* G ∈ G₁.generatedBy := by
      rw [hgen₁]; exact Matrix.mem_generatedBy_iff.mpr ⟨y, rfl⟩
    obtain ⟨x, hx⟩ := Matrix.mem_generatedBy_iff.mp hw
    exact ⟨x, by rw [← Matrix.vecMul_vecMul, hx]⟩

/-- Backward map `Φ : 𝔘[n,k,d]_{E/F} → ℭ[n,k,d]_{E/F}` (`main.tex:456-460`). -/
noncomputable def systemEquivClassToCodeEquivClass (F E : Type*) [Field F] [Field E]
    [Algebra F E] [FiniteDimensional F E] {n k d : ℕ} (hk : 1 ≤ k) :
    Quotient (qSystemSetoid F E n k d) →
      Quotient (nondegenerateVectorCodeSetoid F E n k d) :=
  Quotient.lift
    (fun U ↦
      let hspec := matrixOfQSystem_spec hk U
      Quotient.mk (nondegenerateVectorCodeSetoid F E n k d)
        ⟨(matrixOfQSystem U).generatedBy, hspec.2.2.1, hspec.2.2.2⟩)
    (fun _ _ heq ↦ Quotient.sound (areEquivVectorCodes_generatedBy_of_areEquivQSystems hk heq))

/-- One-to-one correspondence between equivalence classes of non-degenerate `[n, k, d]_{E/F}`
vector rank metric codes and equivalence classes of `[n, k, d]_{E/F}` systems for `1 ≤ k`
(`main.tex:453-460`). -/
noncomputable def codeEquivClassEquivSystemEquivClass (F E : Type*) [Field F] [Field E]
    [Algebra F E] [FiniteDimensional F E] (n k d : ℕ) (hk : 1 ≤ k) :
    Quotient (nondegenerateVectorCodeSetoid F E n k d) ≃
      Quotient (qSystemSetoid F E n k d) where
  toFun := codeEquivClassToSystemEquivClass F E hk
  invFun := systemEquivClassToCodeEquivClass F E hk
  left_inv qC := by
    induction qC using Quotient.inductionOn with
    | h C =>
      apply Quotient.sound
      let G := generatorMatrixOfFinrankEq C.1 (isVectorRankCodeParams_iff.mp C.2.1).1
      let U : QSystem F E n k d :=
        ⟨colSpanOfMatrix F G.1, randrianarisoa_system_correspondence hk C.2.1 C.2.2 G.2⟩
      have hspec' := matrixOfQSystem_spec hk U
      have hli : LinearIndependent F G.1.col := C.2.2.linearIndependent_col G.2
      obtain ⟨A, hGA⟩ := exists_gl_right_mul_eq_of_colSpan_eq hli hspec'.1 rfl hspec'.2.1
      apply areEquivVectorCodes_symm
      change AreEquivVectorCodes F C.1 (matrixOfQSystem U).generatedBy
      rw [areEquivVectorCodes_iff]
      refine ⟨A, ?_⟩
      change ((matrixOfQSystem U).generatedBy : Set (Fin n → E)) = _
      rw [← hGA]
      have hG_iff := TauCeti.LinearCode.isGeneratorMatrix_iff_forall.mp G.2
      ext v; simp only [SetLike.mem_coe, Matrix.mem_generatedBy_iff, Set.mem_image]
      exact ⟨fun ⟨x, hx⟩ ↦
          ⟨Matrix.vecMul x G.1, hG_iff.2 x, hx ▸ Matrix.vecMul_vecMul _ _ _⟩,
        fun ⟨w, hw, hwv⟩ ↦ let ⟨x, hx⟩ := hG_iff.1 w hw
          ⟨x, hwv ▸ hx ▸ (Matrix.vecMul_vecMul _ _ _).symm⟩⟩
  right_inv qU := by
    induction qU using Quotient.inductionOn with
    | h U =>
      apply Quotient.sound
      let G := matrixOfQSystem U
      have hspec := matrixOfQSystem_spec hk U
      let C : NondegenerateVectorCode F E n k d := ⟨G.generatedBy, hspec.2.2.1, hspec.2.2.2⟩
      let G' := generatorMatrixOfFinrankEq C.1 (isVectorRankCodeParams_iff.mp C.2.1).1
      have hG : C.1.IsGeneratorMatrix G := Matrix.isGeneratorMatrix_generatedBy G
      change AreEquivQSystems F (colSpanOfMatrix F G'.1) U.1
      rw [← hspec.2.1]
      exact areEquivQSystems_colSpan_of_areEquivVectorCodes
        (areEquivVectorCodes_refl F C.1) G'.2 hG

@[simp]
theorem codeEquivClassEquivSystemEquivClass_apply (F E : Type*) [Field F] [Field E]
    [Algebra F E] [FiniteDimensional F E] (n k d : ℕ) (hk : 1 ≤ k)
    (qC : Quotient (nondegenerateVectorCodeSetoid F E n k d)) :
    codeEquivClassEquivSystemEquivClass F E n k d hk qC =
      codeEquivClassToSystemEquivClass F E hk qC := by
  rfl

@[simp]
theorem codeEquivClassEquivSystemEquivClass_symm_apply (F E : Type*) [Field F] [Field E]
    [Algebra F E] [FiniteDimensional F E] (n k d : ℕ) (hk : 1 ≤ k)
    (qU : Quotient (qSystemSetoid F E n k d)) :
    (codeEquivClassEquivSystemEquivClass F E n k d hk).symm qU =
      systemEquivClassToCodeEquivClass F E hk qU := by
  rfl

end Randrianarisoa

/-! ### 3. Vector Repetition Remark (`main.tex:462-464`) -/

section VectorRepetition

/-- **Vector Repetition Remark** (`main.tex:462-464`): repeating a vector `v : Fin n → E`
`e ≥ 1` times preserves its `F`-rank weight: `w_q(v ⊕ ⋯ ⊕ v) = w_q(v)`. -/
theorem vectorRankWeight_repeat {F E : Type*} [Field F] [Field E] [Algebra F E]
    {e n : ℕ} (he : 1 ≤ e) (v : Fin n → E) :
    RankMetric.vectorRankWeight F (fun p : Fin e × Fin n ↦ v p.2) =
      RankMetric.vectorRankWeight F v := by
  rw [RankMetric.vectorRankWeight_def, RankMetric.vectorRankWeight_def]
  have hspan : Submodule.span F (Set.range (fun p : Fin e × Fin n ↦ v p.2)) =
      Submodule.span F (Set.range v) := by
    congr 1; ext y
    exact ⟨fun ⟨p, hp⟩ ↦ ⟨p.2, hp⟩, fun ⟨j, hj⟩ ↦ ⟨⟨⟨0, he⟩, j⟩, hj⟩⟩
  rw [hspan]

/-- **Vector Repetition Remark (Hamming weight contrast)** (`main.tex:463-464`): repeating
`v : Fin n → E` `e` times multiplies its Hamming weight by `e`:
`w_H(v ⊕ ⋯ ⊕ v) = e * w_H(v)`. -/
theorem hammingNorm_repeat {E : Type*} [Zero E] [DecidableEq E] {e n : ℕ} (v : Fin n → E) :
    hammingNorm (fun p : Fin e × Fin n ↦ v p.2) = e * hammingNorm v := by
  simp only [hammingNorm]
  have hprod : (Finset.univ.filter fun p : Fin e × Fin n ↦ v p.2 ≠ 0) =
      (Finset.univ : Finset (Fin e)) ×ˢ (Finset.univ.filter fun j : Fin n ↦ v j ≠ 0) := by
    ext ⟨i, j⟩; simp
  rw [hprod, Finset.card_product, Finset.card_fin]

end VectorRepetition

end Papers.arxiv_2211_08180
