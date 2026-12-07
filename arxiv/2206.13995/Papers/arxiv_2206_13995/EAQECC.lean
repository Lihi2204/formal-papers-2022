module

public import Papers.arxiv_2206_13995.GeneratorMatrices
public import PaperLib.InformationTheory.Coding.ReedSolomon

import Mathlib.Data.ZMod.Basic

/-!
# Entanglement-Assisted Quantum MDS Codes from Hermitian Hulls

This module formalizes the unconditional Section 3 results of Hao Chen, "New MDS
Entanglement-Assisted Quantum Codes from MDS Hermitian Self-Orthogonal Codes"
(`arXiv:2206.13995v5`):

1. **Hermitian dual distance and MDS invariance** (`hammingMinDist_hermitianDual`,
   `isMDS_hermitianDual_iff`): the Hermitian dual `C.hermitianDual q hq` is the coordinatewise
   `q`-Frobenius image of the Euclidean dual `C.euclideanDual`, so it has identical minimum Hamming
   distance `d⊥` and is MDS if and only if `C` is MDS (for `C ≠ ⊥, ⊤`).
2. **Corollary 3.1** (`corollary_3_1`, `corollary_3_1_mds`): transforming any Hermitian
   self-orthogonal `[n, k, d]_{q^2}` code (`q ≥ 3`) with dual distance `d⊥` into an
   `[[n, n - k - h, d⊥, k - h]]_q` EAQEC code for every `0 ≤ h ≤ k`, which is quantum MDS
   whenever `C` is MDS (`C ≠ ⊤`).
3. **Corollary 3.7** (`corollary_3_7`): transforming any generalized Reed–Solomon `[n, k]_{q^2}`
   code (`q ≥ 3`, `1 ≤ k`, `2 * k ≤ n`) with Hermitian hull dimension `h` into an MDS EAQEC
   `[[n, n - k - l, k + 1, k - l]]_q` code for every `0 ≤ l ≤ h`.
4. **Corollary 3.8** (`corollary_3_8`): unconditional existence of an MDS EAQEC
   `[[n, k_Q, d_Q, c]]_q` code (`q ≥ 3`) with nonzero entanglement consumption `c > 0` and
   `d_Q ≤ (n + 2) / 2` for every code length `2 ≤ n ≤ q ^ 2 + 1` (combining `[n, 1, n]_{q^2}`
   Reed–Solomon codes for `2 ≤ n ≤ q ^ 2` with the `[q^2 + 1, 1, q^2 + 1]_{q^2}` repetition code
   at `n = q ^ 2 + 1`).

## Source correspondence

* `main.tex`:
  * Section 1 (line 36) & Section 3 (lines 198, 232, 237):
    * Corollary 3.1 (line 198) -> `corollary_3_1`, `corollary_3_1_mds`.
    * Corollary 3.7 (line 232) -> `corollary_3_7`.
    * Corollary 3.8 (line 237) -> `corollary_3_8`.

## Formalization notes

* Corollary 3.8 (`main.tex`, line 237) is stated for all `n ≤ q ^ 2 + 1`; at `n = 1` no MDS EAQEC
  code with `c > 0` exists because the quantum Singleton bound forces `k_Q ≥ c + 1 ≥ 2` while
  `k_Q ≤ n = 1` (see `Papers/arxiv-2206.13995/Errata.lean` and `Papers/arxiv-2206.13995/README.md`).
-/

namespace Papers.arxiv_2206_13995

public section

noncomputable section

section HermitianDualMDS

variable {F ι : Type*} [Field F] [Finite F] [Fintype ι]

/-- Membership in `C.hermitianDual q hq` is equivalent to membership of the coordinatewise
`q`-Frobenius image in `Submodule.euclideanDual C`. -/
private lemma mem_hermitianDual_iff_frob_mem_euclideanDual {q : ℕ} (hq : Nat.card F = q ^ 2)
    (C : Submodule F (ι → F)) (y : ι → F) :
    y ∈ C.hermitianDual q hq ↔
      (fun i ↦ FiniteField.qFrobeniusEquiv F q hq (y i)) ∈ Submodule.euclideanDual C := by
  rw [Submodule.mem_hermitianDual, Submodule.mem_euclideanDual']
  constructor
  · intro hy x hx
    have h := hy x hx
    rw [CodingTheory.hermitianInner_def] at h
    rw [dotProduct]
    refine Eq.trans ?_ h
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [FiniteField.qFrobeniusEquiv_apply, mul_comm]
  · intro hy x hx
    have h := hy x hx
    rw [dotProduct] at h
    rw [CodingTheory.hermitianInner_def]
    refine Eq.trans ?_ h
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [FiniteField.qFrobeniusEquiv_apply, mul_comm]

/-- The Hermitian dual `C.hermitianDual q hq` has the same minimum Hamming distance as the
Euclidean dual `Submodule.euclideanDual C`. -/
theorem hammingMinDist_hermitianDual [DecidableEq F] {q : ℕ} (hq : Nat.card F = q ^ 2)
    (C : Submodule F (ι → F)) :
    ((C.hermitianDual q hq : Set (ι → F))).hammingMinDist =
      ((Submodule.euclideanDual C : Set (ι → F))).hammingMinDist := by
  let σ := FiniteField.qFrobeniusEquiv F q hq
  let φ : (ι → F) → (ι → F) := fun y i ↦ σ (y i)
  have hφ_inj : Function.Injective φ := by
    intro y₁ y₂ h
    ext i
    exact σ.injective (congrFun h i)
  have hφ_zero : φ 0 = 0 := funext fun _ ↦ map_zero σ
  have hφ_wt : ∀ y : ι → F, hammingNorm (φ y) = hammingNorm y := by
    intro y
    rw [hammingNorm, hammingNorm]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, φ, map_eq_zero]
  have himg : φ '' ((C.hermitianDual q hq : Set (ι → F))) =
      (Submodule.euclideanDual C : Set (ι → F)) := by
    ext z
    simp only [Set.mem_image, SetLike.mem_coe]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (mem_hermitianDual_iff_frob_mem_euclideanDual hq C y).mp hy
    · intro hz
      refine ⟨fun i ↦ σ.symm (z i), ?_, funext fun i ↦ σ.apply_symm_apply (z i)⟩
      rw [mem_hermitianDual_iff_frob_mem_euclideanDual]
      have heq : (fun i ↦ σ (σ.symm (z i))) = z := funext fun i ↦ σ.apply_symm_apply (z i)
      rwa [heq]
  by_cases hH : C.hermitianDual q hq = ⊥
  · have hE : Submodule.euclideanDual C = ⊥ := by
      rw [← SetLike.coe_set_eq, ← himg, hH]
      ext z
      simp [hφ_zero]
    rw [hH, hE]
  · have hH_add : (C.hermitianDual q hq).toAddSubgroup ≠ ⊥ :=
      fun h ↦ hH (Submodule.toAddSubgroup_injective h)
    have hE_ne : Submodule.euclideanDual C ≠ ⊥ := by
      intro hE
      apply hH
      rw [eq_bot_iff]
      intro y hy
      have hmem : φ y ∈ (Submodule.euclideanDual C : Set (ι → F)) :=
        himg ▸ ⟨y, hy, rfl⟩
      rw [hE, SetLike.mem_coe, Submodule.mem_bot] at hmem
      exact hφ_inj (hmem.trans hφ_zero.symm)
    have hE_add : (Submodule.euclideanDual C).toAddSubgroup ≠ ⊥ :=
      fun h ↦ hE_ne (Submodule.toAddSubgroup_injective h)
    have himg' : (φ '' ((C.hermitianDual q hq : Set (ι → F)))) =
        ((Submodule.euclideanDual C).toAddSubgroup : Set (ι → F)) := himg
    change ((C.hermitianDual q hq).toAddSubgroup : Set (ι → F)).hammingMinDist =
      ((Submodule.euclideanDual C).toAddSubgroup : Set (ι → F)).hammingMinDist
    apply le_antisymm
    · rw [Set.le_hammingMinDist_iff_hammingNorm hE_add]
      intro z hzE hz0
      have hmem_img : z ∈ φ '' (C.hermitianDual q hq : Set (ι → F)) := by
        rw [himg']
        exact hzE
      obtain ⟨y, hyH, rfl⟩ := hmem_img
      have hy0 : y ≠ 0 := fun h ↦ hz0 (by rw [h, hφ_zero])
      rw [hφ_wt]
      exact Set.hammingMinDist_le_hammingNorm (C.hermitianDual q hq).zero_mem hyH hy0
    · rw [Set.le_hammingMinDist_iff_hammingNorm hH_add]
      intro y hyH hy0
      have hmem_E : φ y ∈ ((Submodule.euclideanDual C).toAddSubgroup : Set (ι → F)) :=
        himg' ▸ ⟨y, hyH, rfl⟩
      have hne : φ y ≠ 0 := fun h ↦ hy0 (hφ_inj (h.trans hφ_zero.symm))
      rw [← hφ_wt y]
      exact Set.hammingMinDist_le_hammingNorm (Submodule.euclideanDual C).zero_mem hmem_E hne

/-- For a nontrivial proper code `C` (`C ≠ ⊥` and `C ≠ ⊤`), `C.hermitianDual q hq` is MDS if and
only if `C` is MDS. -/
theorem isMDS_hermitianDual_iff [DecidableEq F] {q : ℕ} (hq : Nat.card F = q ^ 2)
    {C : Submodule F (ι → F)} (hbot : C ≠ ⊥) (htop : C ≠ ⊤) :
    TauCeti.IsMDS (C.hermitianDual q hq) ↔ TauCeti.IsMDS C := by
  have hdual_bot : C.hermitianDual q hq ≠ ⊥ := by
    intro h0
    have hfin := Submodule.finrank_add_finrank_hermitianDual hq C
    rw [h0, finrank_bot, add_zero] at hfin
    exact htop (Submodule.eq_top_of_finrank_eq
      (hfin.trans (Module.finrank_fintype_fun_eq_card F).symm))
  have heuc_bot : Submodule.euclideanDual C ≠ ⊥ := by
    intro h0
    have hfin := Submodule.finrank_add_finrank_euclideanDual C
    rw [h0, finrank_bot, add_zero] at hfin
    exact htop (Submodule.eq_top_of_finrank_eq
      (hfin.trans (Module.finrank_fintype_fun_eq_card F).symm))
  have hfin_eq : Module.finrank F (C.hermitianDual q hq) =
      Module.finrank F (Submodule.euclideanDual C) := by
    have h1 := Submodule.finrank_add_finrank_hermitianDual hq C
    have h2 := Submodule.finrank_add_finrank_euclideanDual C
    omega
  rw [TauCeti.isMDS_iff_of_ne_bot hdual_bot, hfin_eq, hammingMinDist_hermitianDual,
    ← TauCeti.isMDS_iff_of_ne_bot heuc_bot,
    ← TauCeti.isMDS_iff_isMDS_euclideanDual hbot htop]

end HermitianDualMDS

/-! ### Section 3: MDS EAQEC code constructions -/

section EAQECCConstructions

variable {F ι : Type*} [Field F] [Finite F] [Fintype ι] [DecidableEq F]

/-- **Corollary 3.1**: let `q ≥ 3` be a prime power (`Nat.card F = q ^ 2`) and `0 ≤ h ≤ k`. From any
Hermitian self-orthogonal `[n, k, d]_{q^2}` linear code `C ≤ (ι → F)` with dual distance
`d⊥ = ((C.hermitianDual q hq : Set (ι → F))).hammingMinDist`, there exists a stabilizer submodule
`S` over `fixedSubfield q hq` (`Nat.card (fixedSubfield q hq) = q`) with EAQEC parameters
`[[n, n - k - h, d⊥, k - h]]_q`. -/
theorem corollary_3_1 {q : ℕ} (hq : Nat.card F = q ^ 2) (hq3 : 3 ≤ q)
    {C : Submodule F (ι → F)} (hso : C.IsHermitianSelfOrthogonal q hq)
    {h : ℕ} (hh : h ≤ Module.finrank F C) :
    ∃ S : Submodule (fixedSubfield q hq)
        ((ι → fixedSubfield q hq) × (ι → fixedSubfield q hq)),
      TauCeti.eaqeccLogicalDim S = Fintype.card ι - Module.finrank F C - h ∧
        TauCeti.eaqeccMinDist S = ((C.hermitianDual q hq : Set (ι → F))).hammingMinDist ∧
        TauCeti.eaqeccEbits S = Module.finrank F C - h := by
  have hhull : h ≤ hermitianHullDim q hq C := by
    rw [(isHermitianSelfOrthogonal_iff_hermitianHullDim_eq_finrank hq C).mp hso]
    exact hh
  obtain ⟨D, _, _, hlog, hdist, hebits⟩ := corollary_2_2_eaqecc hq hq3 C hhull
  exact ⟨hermitianEAQECC hq (D.hermitianDual q hq), hlog, hdist, hebits⟩

/-- **Corollary 3.1 (quantum MDS refinement)**: when the Hermitian self-orthogonal code `C` in
`corollary_3_1` is additionally classical MDS (`TauCeti.IsMDS C`, `C ≠ ⊤`), the resulting
`[[n, n - k - h, d⊥, k - h]]_q` EAQEC code is entanglement-assisted quantum MDS
(`TauCeti.IsEAQECCMDS S`). -/
theorem corollary_3_1_mds {q : ℕ} (hq : Nat.card F = q ^ 2) (hq3 : 3 ≤ q)
    {C : Submodule F (ι → F)} (hso : C.IsHermitianSelfOrthogonal q hq)
    (hmds : TauCeti.IsMDS C) (htop : C ≠ ⊤)
    {h : ℕ} (hh : h ≤ Module.finrank F C) :
    ∃ S : Submodule (fixedSubfield q hq)
        ((ι → fixedSubfield q hq) × (ι → fixedSubfield q hq)),
      TauCeti.IsEAQECCMDS S ∧
        TauCeti.eaqeccLogicalDim S = Fintype.card ι - Module.finrank F C - h ∧
        TauCeti.eaqeccMinDist S = ((C.hermitianDual q hq : Set (ι → F))).hammingMinDist ∧
        TauCeti.eaqeccEbits S = Module.finrank F C - h := by
  classical
  have hhull : h ≤ hermitianHullDim q hq C := by
    rw [(isHermitianSelfOrthogonal_iff_hermitianHullDim_eq_finrank hq C).mp hso]
    exact hh
  obtain ⟨D, hequiv, _, hlog, hdist, hebits⟩ := corollary_2_2_eaqecc hq hq3 C hhull
  have hD_mds : TauCeti.IsMDS D := (hequiv.isMDS_iff).mp hmds
  have hD_bot : D ≠ ⊥ := ((TauCeti.isMDS_def D).mp hD_mds).1
  have hD_top : D ≠ ⊤ := by
    intro hDtop
    apply htop
    have hfin := hequiv.finrank_eq
    rw [hDtop, finrank_top, Module.finrank_fintype_fun_eq_card] at hfin
    exact Submodule.eq_top_of_finrank_eq
      (hfin.trans (Module.finrank_fintype_fun_eq_card F).symm)
  have hdual_mds : TauCeti.IsMDS (D.hermitianDual q hq) :=
    (isMDS_hermitianDual_iff hq hD_bot hD_top).mpr hD_mds
  exact ⟨hermitianEAQECC hq (D.hermitianDual q hq),
    isEAQECCMDS_hermitianEAQECC_of_isMDS hq hdual_mds, hlog, hdist, hebits⟩

/-- **Corollary 3.7**: let `q ≥ 3` be a prime power (`Nat.card F = q ^ 2`) and let
`C := TauCeti.grsCode α v k` (`hα : Function.Injective α`, `1 ≤ k`, `2 * k ≤ n`) be a generalized
Reed–Solomon code over `F` with Hermitian hull dimension `h = hermitianHullDim q hq C` (so its
dual distance is `d⊥ = k + 1 ≤ (n + 2) / 2`). Then for every `0 ≤ l ≤ h`, there exists an MDS
EAQEC `[[n, n - k - l, k + 1, k - l]]_q` code `S` over `fixedSubfield q hq`. -/
theorem corollary_3_7 {q : ℕ} (hq : Nat.card F = q ^ 2) (hq3 : 3 ≤ q)
    {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : 2 * k ≤ Fintype.card ι)
    {l : ℕ} (hl : l ≤ hermitianHullDim q hq (TauCeti.grsCode α v k)) :
    ∃ S : Submodule (fixedSubfield q hq)
        ((ι → fixedSubfield q hq) × (ι → fixedSubfield q hq)),
      TauCeti.IsEAQECCMDS S ∧
        TauCeti.eaqeccLogicalDim S = Fintype.card ι - k - l ∧
        TauCeti.eaqeccMinDist S = k + 1 ∧
        TauCeti.eaqeccEbits S = k - l := by
  classical
  let C := TauCeti.grsCode α v k
  have hk_le : k ≤ Fintype.card ι := by omega
  have hfin_C : Module.finrank F C = k := TauCeti.finrank_grsCode hα v hk_le
  have hmds_C : TauCeti.IsMDS C := TauCeti.isMDS_grsCode hα v hk1 hk_le
  have htop_C : C ≠ ⊤ := by
    intro htop
    have hfin := congrArg (fun M : Submodule F (ι → F) ↦ Module.finrank F M) htop
    rw [hfin_C, finrank_top, Module.finrank_fintype_fun_eq_card] at hfin
    omega
  have hdual_dist : ((C.hermitianDual q hq : Set (ι → F))).hammingMinDist = k + 1 := by
    rw [hammingMinDist_hermitianDual, TauCeti.euclideanDual_grsCode hα v hk_le,
      TauCeti.hammingMinDist_grsCode hα _ (by omega) (by omega)]
    omega
  obtain ⟨D, hequiv, _, hlog, hdist, hebits⟩ := corollary_2_2_eaqecc hq hq3 C hl
  have hD_mds : TauCeti.IsMDS D := (hequiv.isMDS_iff).mp hmds_C
  have hD_bot : D ≠ ⊥ := ((TauCeti.isMDS_def D).mp hD_mds).1
  have hD_top : D ≠ ⊤ := by
    intro hDtop
    apply htop_C
    have hfin := hequiv.finrank_eq
    rw [hDtop, finrank_top, Module.finrank_fintype_fun_eq_card] at hfin
    exact Submodule.eq_top_of_finrank_eq
      (hfin.trans (Module.finrank_fintype_fun_eq_card F).symm)
  have hdual_mds : TauCeti.IsMDS (D.hermitianDual q hq) :=
    (isMDS_hermitianDual_iff hq hD_bot hD_top).mpr hD_mds
  refine ⟨hermitianEAQECC hq (D.hermitianDual q hq),
    isEAQECCMDS_hermitianEAQECC_of_isMDS hq hdual_mds, ?_, ?_, ?_⟩
  · rwa [hfin_C] at hlog
  · rwa [hdual_dist] at hdist
  · rwa [hfin_C] at hebits

/-- Helper: the 1-dimensional repetition code of length `q ^ 2 + 1` over `F` (`Nat.card F = q ^ 2`,
`3 ≤ q`) is MDS and has `0`-dimensional Hermitian hull. -/
private lemma repetitionCode_isMDS_and_hermitianHullDim_zero {q : ℕ} (hq : Nat.card F = q ^ 2)
    (hq3 : 3 ≤ q) :
    let C : Submodule F (Fin (q ^ 2 + 1) → F) := Submodule.span F {fun _ ↦ (1 : F)}
    TauCeti.IsMDS C ∧ C ≠ ⊥ ∧ C ≠ ⊤ ∧ hermitianHullDim q hq C = 0 := by
  let ones : Fin (q ^ 2 + 1) → F := fun _ ↦ (1 : F)
  let C : Submodule F (Fin (q ^ 2 + 1) → F) := Submodule.span F {ones}
  have hones_ne : ones ≠ 0 := by
    intro h0
    exact one_ne_zero (congrFun h0 ⟨0, by omega⟩)
  have hbot : C ≠ ⊥ := by
    intro h0
    have hmem : ones ∈ (⊥ : Submodule F (Fin (q ^ 2 + 1) → F)) :=
      h0 ▸ Submodule.subset_span (Set.mem_singleton ones)
    rw [Submodule.mem_bot] at hmem
    exact hones_ne hmem
  have hfin : Module.finrank F C = 1 := finrank_span_singleton hones_ne
  have htop : C ≠ ⊤ := by
    intro h1
    have hf := congrArg (fun M : Submodule F (Fin (q ^ 2 + 1) → F) ↦ Module.finrank F M) h1
    rw [hfin, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hf
    nlinarith
  have hwt : ∀ x ∈ C, x ≠ 0 → hammingNorm x = q ^ 2 + 1 := by
    intro x hx hx0
    rw [Submodule.mem_span_singleton] at hx
    obtain ⟨a, rfl⟩ := hx
    have ha0 : a ≠ 0 := fun ha ↦ hx0 (by simp [ha])
    rw [hammingNorm]
    have hfilt : (Finset.univ.filter fun i : Fin (q ^ 2 + 1) ↦ (a • ones) i ≠ 0) =
        Finset.univ := by
      ext i
      simp [ones, ha0]
    rw [hfilt, Finset.card_fin]
  have hdist : (C : Set (Fin (q ^ 2 + 1) → F)).hammingMinDist = q ^ 2 + 1 := by
    have hC_add : C.toAddSubgroup ≠ ⊥ := fun h ↦ hbot (Submodule.toAddSubgroup_injective h)
    apply le_antisymm
    · have hle := Set.hammingMinDist_le_hammingNorm C.zero_mem
        (Submodule.subset_span (Set.mem_singleton ones)) hones_ne
      rwa [hwt ones (Submodule.subset_span (Set.mem_singleton ones)) hones_ne] at hle
    · change q ^ 2 + 1 ≤ (C.toAddSubgroup : Set (Fin (q ^ 2 + 1) → F)).hammingMinDist
      rw [Set.le_hammingMinDist_iff_hammingNorm hC_add]
      intro x hx hx0
      exact le_of_eq (hwt x hx hx0).symm
  have hmds : TauCeti.IsMDS C := by
    rw [TauCeti.isMDS_iff_of_ne_bot hbot, hfin, hdist, Fintype.card_fin]
    omega
  have hnot_dual : ones ∉ C.hermitianDual q hq := by
    intro hmem
    have hinner := (Submodule.mem_hermitianDual' hq).mp hmem ones
      (Submodule.subset_span (Set.mem_singleton ones))
    rw [CodingTheory.hermitianInner_def] at hinner
    have hsum : ∑ i : Fin (q ^ 2 + 1), ones i ^ q * ones i = (1 : F) := by
      simp only [ones, one_pow, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      have hcard0 : (Nat.card F : F) = 0 := by
        let : Fintype F := Fintype.ofFinite F
        rw [Nat.card_eq_fintype_card]
        exact Nat.cast_card_eq_zero F
      rw [hq] at hcard0
      rw [hcard0, zero_add]
    rw [hsum] at hinner
    exact one_ne_zero hinner
  have hhull_bot : hermitianHull q hq C = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [mem_hermitianHull] at hx
    obtain ⟨hxC, hxD⟩ := hx
    rw [Submodule.mem_span_singleton] at hxC
    obtain ⟨a, rfl⟩ := hxC
    rw [Submodule.mem_bot]
    by_cases ha0 : a = 0
    · simp [ha0]
    · exfalso
      apply hnot_dual
      have hsmul := (C.hermitianDual q hq).smul_mem a⁻¹ hxD
      rwa [inv_smul_smul₀ ha0] at hsmul
  have hhull_dim : hermitianHullDim q hq C = 0 := by
    rw [hermitianHullDim_def, hhull_bot, finrank_bot]
  exact ⟨hmds, hbot, htop, hhull_dim⟩

/-- **Corollary 3.8**: let `q ≥ 3` be a prime power (`Nat.card F = q ^ 2`). For every code length
`n` with `2 ≤ n` and `n ≤ q ^ 2 + 1`, there exists an entanglement-assisted quantum MDS code `S`
over `fixedSubfield q hq` (`TauCeti.IsEAQECCMDS S`) of length `n` with nonzero entanglement
consumption (`0 < TauCeti.eaqeccEbits S`) and minimum distance
`TauCeti.eaqeccMinDist S ≤ (n + 2) / 2`. -/
theorem corollary_3_8 {q : ℕ} (hq : Nat.card F = q ^ 2) (hq3 : 3 ≤ q)
    {n : ℕ} (hn2 : 2 ≤ n) (hn : n ≤ q ^ 2 + 1) :
    ∃ S : Submodule (fixedSubfield q hq)
        ((Fin n → fixedSubfield q hq) × (Fin n → fixedSubfield q hq)),
      TauCeti.IsEAQECCMDS S ∧ 0 < TauCeti.eaqeccEbits S ∧
        TauCeti.eaqeccMinDist S ≤ (n + 2) / 2 := by
  classical
  by_cases hn_le : n ≤ q ^ 2
  · let : Fintype F := Fintype.ofFinite F
    have hcard : Fintype.card (Fin n) ≤ Fintype.card F := by
      rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hq]
      exact hn_le
    obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le (α := Fin n) (β := F) hcard
    obtain ⟨S, hmds, _, hdist, hebits⟩ := corollary_3_7 hq hq3 emb.injective 1
      (k := 1) le_rfl (by rw [Fintype.card_fin]; omega) (Nat.zero_le _)
    refine ⟨S, hmds, ?_, ?_⟩
    · omega
    · omega
  · have hneq : n = q ^ 2 + 1 := by omega
    subst hneq
    obtain ⟨hmds, hbot, htop, hhull_dim⟩ := repetitionCode_isMDS_and_hermitianHullDim_zero hq hq3
    let C : Submodule F (Fin (q ^ 2 + 1) → F) := Submodule.span F {fun _ ↦ (1 : F)}
    have hdual_mds : TauCeti.IsMDS (C.hermitianDual q hq) :=
      (isMDS_hermitianDual_iff hq hbot htop).mpr hmds
    let S := hermitianEAQECC hq (C.hermitianDual q hq)
    have hfin_C : Module.finrank F C = 1 := by
      refine finrank_span_singleton fun h0 ↦ one_ne_zero (congrFun h0 ⟨0, by omega⟩)
    have hfin_dual : Module.finrank F (C.hermitianDual q hq) = q ^ 2 := by
      have h1 := Submodule.finrank_add_finrank_hermitianDual hq C
      rw [hfin_C, Fintype.card_fin] at h1
      omega
    have hdist_dual : ((C.hermitianDual q hq : Set (Fin (q ^ 2 + 1) → F))).hammingMinDist = 2 := by
      have hmds_dual_iff := (TauCeti.isMDS_iff_of_ne_bot
        ((TauCeti.isMDS_def (C.hermitianDual q hq)).mp hdual_mds).1).mp hdual_mds
      rw [hfin_dual, Fintype.card_fin] at hmds_dual_iff
      omega
    refine ⟨S, isEAQECCMDS_hermitianEAQECC_of_isMDS hq hdual_mds, ?_, ?_⟩
    · rw [eaqeccEbits_hermitianEAQECC, Fintype.card_fin, hfin_dual, hermitianHullDim_hermitianDual,
        hhull_dim]
      omega
    · rw [eaqeccMinDist_hermitianEAQECC, hdist_dual]
      have hq9 : 9 ≤ q ^ 2 := by nlinarith
      omega

end EAQECCConstructions

end

end

end Papers.arxiv_2206_13995
