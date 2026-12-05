module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Makoto Araya, Masaaki Harada, Koji
   Momihara, "Hadamard matrices related to a certain series of ternary self-dual codes",
   arXiv:2205.15498v1, https://arxiv.org/abs/2205.15498, DOI:
   https://doi.org/10.1007/s10623-022-01127-y. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_15498.FourNegacirculantWitnesses
public import Papers.arxiv_2205_15498.HadamardCharacterization

import TauCeti.InformationTheory.Coding.RowOperations

/-!
# Four-Negacirculant Equivalences and Order-29 Automorphisms at Length 60

Formalizes Section 5 of `arXiv:2205.15498v1` under standard Lean axioms:

1. **Self-duality and no weight 1 or 2 codewords**: `codeC₁, codeC₂, codeC₃` are Euclidean
   self-dual ternary codes of dimension `30` with minimum distance `≥ 3`.
2. **Full-rank row-operation equivalence**: `isMonomialEquivalent_of_mul_monomialEquiv_rows`
   derives `TauCeti.IsMonomialEquivalent C₁ C₂` from
   `T * (monomialEquiv u e (G₁.row (r i))) = G₂`.
3. **Proposition 8 (Section 5)**: `extendedQRCode (ZMod 59) ≅ codeC₁`,
   `plessSymmetryCode (ZMod 29) ≅ codeC₂`, `nvCode60 ≅ codeC₃`, and
   `exists_fourNegacirculant_equiv_each_length60`, plus `3 ≤ hammingNorm c` bounds on `QR₆₀`,
   `P₆₀`, and `NV₆₀`.
4. **Order-29 automorphisms (Remark 10)**: algebraic order-29 permutation and monomial
   automorphisms `aut29QR60`, `aut29P60`, `aut29NV60` via `x ↦ 4 * x` on `ZMod 59` and
   `x ↦ x + 1` on `ZMod 29`.
-/

public section

namespace Papers.arxiv_2205_15498

open scoped Matrix OnePoint

local instance instFactPrime59Equiv : Fact (Nat.Prime 59) := ⟨by decide⟩
local instance instFactPrime29Equiv : Fact (Nat.Prime 29) := ⟨by decide⟩

/-! ### 1. Self-Duality and Minimum Distance ≥ 3 for `C₁, C₂, C₃` -/

/-- The four-negacirculant ternary code `C₁` of length `60` is Euclidean self-dual. -/
theorem isSelfDual_codeC₁ : codeC₁.IsSelfDual :=
  CodingTheory.isSelfDual_fourNegacirculantCode rfl rfl negacirculant_gram_eq_neg_one_C₁

/-- The four-negacirculant ternary code `C₂` of length `60` is Euclidean self-dual. -/
theorem isSelfDual_codeC₂ : codeC₂.IsSelfDual :=
  CodingTheory.isSelfDual_fourNegacirculantCode rfl rfl negacirculant_gram_eq_neg_one_C₂

/-- The four-negacirculant ternary code `C₃` of length `60` is Euclidean self-dual. -/
theorem isSelfDual_codeC₃ : codeC₃.IsSelfDual :=
  CodingTheory.isSelfDual_fourNegacirculantCode rfl rfl negacirculant_gram_eq_neg_one_C₃

/-- The dimension of `codeC₁` over `ZMod 3` is `30`. -/
theorem finrank_codeC₁ : Module.finrank (ZMod 3) codeC₁ = 30 :=
  CodingTheory.finrank_fourNegacirculantCode (Matrix.negacirculant rA₁) (Matrix.negacirculant rB₁)

/-- The dimension of `codeC₂` over `ZMod 3` is `30`. -/
theorem finrank_codeC₂ : Module.finrank (ZMod 3) codeC₂ = 30 :=
  CodingTheory.finrank_fourNegacirculantCode (Matrix.negacirculant rA₂) (Matrix.negacirculant rB₂)

/-- The dimension of `codeC₃` over `ZMod 3` is `30`. -/
theorem finrank_codeC₃ : Module.finrank (ZMod 3) codeC₃ = 30 :=
  CodingTheory.finrank_fourNegacirculantCode (Matrix.negacirculant rA₃) (Matrix.negacirculant rB₃)

/-- `CodingTheory.extendedQRCode (ZMod 59)` is Euclidean self-dual. -/
theorem isSelfDual_extendedQRCode59 : (CodingTheory.extendedQRCode (ZMod 59)).IsSelfDual :=
  CodingTheory.isSelfDual_extendedQRCode (by simp [ZMod.card])

/-- `CodingTheory.plessSymmetryCode (ZMod 29)` is Euclidean self-dual. -/
theorem isSelfDual_plessSymmetryCode29 : (CodingTheory.plessSymmetryCode (ZMod 29)).IsSelfDual :=
  CodingTheory.isSelfDual_plessSymmetryCode (by simp [ZMod.card])

/-- `nvCode60` is Euclidean self-dual. -/
theorem isSelfDual_nvCode60 : nvCode60.IsSelfDual :=
  isSelfDual_nvCode (by decide) (Or.inl rfl)

/-- The dimension of `CodingTheory.extendedQRCode (ZMod 59)` over `ZMod 3` is `30`. -/
theorem finrank_extendedQRCode59 :
    Module.finrank (ZMod 3) (CodingTheory.extendedQRCode (ZMod 59)) = 30 := by
  simpa [ZMod.card] using CodingTheory.finrank_extendedQRCode (F := ZMod 59) (by simp [ZMod.card])

/-- The dimension of `CodingTheory.plessSymmetryCode (ZMod 29)` over `ZMod 3` is `30`. -/
theorem finrank_plessSymmetryCode29 :
    Module.finrank (ZMod 3) (CodingTheory.plessSymmetryCode (ZMod 29)) = 30 := by
  simp [ZMod.card]

/-- The dimension of `nvCode60` over `ZMod 3` is `30`. -/
theorem finrank_nvCode60 : Module.finrank (ZMod 3) nvCode60 = 30 :=
  finrank_nvCode (p := 29) (by decide) (Or.inl rfl)

private lemma three_le_hammingNorm_of_isSelfDual_generatedBy {ρ ι : Type*} [Fintype ι] [Fintype ρ]
    {C : TauCeti.LinearCode (ZMod 3) ι} {G : Matrix ρ ι (ZMod 3)}
    (hC : C = G.generatedBy) (hsd : C.IsSelfDual)
    (hnz : ∀ j, G.col j ≠ 0)
    (hnoprop : ∀ {j₁ j₂ : ι} {c : ZMod 3}, G.col j₁ = c • G.col j₂ → j₁ = j₂)
    {x : ι → ZMod 3} (hx : x ∈ C) (hx0 : x ≠ 0) : 3 ≤ hammingNorm x := by
  classical
  have hxchk : x ∈ G.checkedBy := by
    rwa [Matrix.checkedBy_eq_euclideanDual_generatedBy, ← hC, hsd.euclideanDual_eq]
  have hmul : G *ᵥ x = 0 := Matrix.mem_checkedBy_iff.mp hxchk
  let s : Finset ι := Finset.univ.filter (fun j ↦ x j ≠ 0)
  have hmem_s (j : ι) : j ∈ s ↔ x j ≠ 0 := by simp [s]
  have h0 : s.card ≠ 0 := fun hs0 ↦ hx0 (funext fun j ↦ by_contra fun hj ↦ by
    have hm := (hmem_s j).mpr hj
    rw [Finset.card_eq_zero.mp hs0] at hm
    simp at hm)
  have h1 : s.card ≠ 1 := fun hs1 ↦ by
    obtain ⟨j₀, hs⟩ := Finset.card_eq_one.mp hs1
    have hj₀ : x j₀ ≠ 0 := (hmem_s j₀).mp (hs ▸ Finset.mem_singleton_self j₀)
    have hother : ∀ j, j ≠ j₀ → x j = 0 := fun j hj ↦ by_contra fun hxj ↦
      hj (by simpa [hs] using (hmem_s j).mpr hxj)
    apply hnz j₀; ext i
    have hi := congrFun hmul i
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j₀
      (fun j _ hj ↦ by rw [hother j hj, mul_zero]) (fun h ↦ (h (Finset.mem_univ j₀)).elim)] at hi
    exact (mul_eq_zero.mp hi).resolve_right hj₀
  have h2 : s.card ≠ 2 := fun hs2 ↦ by
    obtain ⟨j₁, j₂, hj, hs⟩ := Finset.card_eq_two.mp hs2
    have hj₁ : x j₁ ≠ 0 := (hmem_s j₁).mp (hs ▸ Finset.mem_insert_self j₁ {j₂})
    have hother (i : ρ) : ∀ j ∉ s, G i j * x j = 0 := fun j hjs ↦ by
      have : x j = 0 := by_contra fun hxj ↦ hjs ((hmem_s j).mpr hxj)
      rw [this, mul_zero]
    apply hj; refine hnoprop (c := -x j₂ / x j₁) ?_; ext i
    have hi := congrFun hmul i
    rw [Matrix.mulVec, dotProduct, ← Finset.sum_subset (Finset.subset_univ s)
      (fun j _ hjs ↦ hother i j hjs), hs, Finset.sum_pair hj, Pi.zero_apply] at hi
    simp only [Matrix.col_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hj₁]
    linear_combination hi
  change 3 ≤ s.card; omega

/-- No codeword in `codeC₁` has Hamming weight `1` or `2`. -/
theorem codeC₁_minDist_ge_three : ∀ c ∈ codeC₁, c ≠ 0 → 3 ≤ hammingNorm c := fun _ hc hc0 ↦
  three_le_hammingNorm_of_isSelfDual_generatedBy codeC₁_def isSelfDual_codeC₁ col_ne_zero_C₁
    (fun h ↦ no_col_proportional_C₁ h) hc hc0

/-- No codeword in `codeC₂` has Hamming weight `1` or `2`. -/
theorem codeC₂_minDist_ge_three : ∀ c ∈ codeC₂, c ≠ 0 → 3 ≤ hammingNorm c := fun _ hc hc0 ↦
  three_le_hammingNorm_of_isSelfDual_generatedBy codeC₂_def isSelfDual_codeC₂ col_ne_zero_C₂
    (fun h ↦ no_col_proportional_C₂ h) hc hc0

/-- No codeword in `codeC₃` has Hamming weight `1` or `2`. -/
theorem codeC₃_minDist_ge_three : ∀ c ∈ codeC₃, c ≠ 0 → 3 ≤ hammingNorm c := fun _ hc hc0 ↦
  three_le_hammingNorm_of_isSelfDual_generatedBy codeC₃_def isSelfDual_codeC₃ col_ne_zero_C₃
    (fun h ↦ no_col_proportional_C₃ h) hc hc0

private lemma toAddSubgroup_ne_bot_of_finrank_pos {ι : Type*}
    {C : TauCeti.LinearCode (ZMod 3) ι} (hfin : 0 < Module.finrank (ZMod 3) C) :
    C.toAddSubgroup ≠ ⊥ := by
  intro hbot
  have hC : C = ⊥ := SetLike.ext fun v ↦ SetLike.ext_iff.mp hbot v
  rw [hC, finrank_bot] at hfin
  exact (Nat.lt_irrefl 0) hfin

/-- The Hamming minimum distance of `codeC₁` is at least `3`. -/
theorem three_le_hammingMinDist_codeC₁ : 3 ≤ (codeC₁ : Set (Fin 60 → ZMod 3)).hammingMinDist :=
  (Set.le_hammingMinDist_iff_hammingNorm
    (toAddSubgroup_ne_bot_of_finrank_pos (by rw [finrank_codeC₁]; omega))).mpr
    codeC₁_minDist_ge_three

/-- The Hamming minimum distance of `codeC₂` is at least `3`. -/
theorem three_le_hammingMinDist_codeC₂ : 3 ≤ (codeC₂ : Set (Fin 60 → ZMod 3)).hammingMinDist :=
  (Set.le_hammingMinDist_iff_hammingNorm
    (toAddSubgroup_ne_bot_of_finrank_pos (by rw [finrank_codeC₂]; omega))).mpr
    codeC₂_minDist_ge_three

/-- The Hamming minimum distance of `codeC₃` is at least `3`. -/
theorem three_le_hammingMinDist_codeC₃ : 3 ≤ (codeC₃ : Set (Fin 60 → ZMod 3)).hammingMinDist :=
  (Set.le_hammingMinDist_iff_hammingNorm
    (toAddSubgroup_ne_bot_of_finrank_pos (by rw [finrank_codeC₃]; omega))).mpr
    codeC₃_minDist_ge_three

/-! ### 2. Full-Rank Row-Operation Monomial Equivalence Criterion -/

/-- Given a submatrix of rows `r : ρ' → ρ` of a generator matrix `G₁` with `G₁.generatedBy ≤ C₁`
and an invertible `ρ' × ρ'` matrix `T` satisfying `T * (monomialEquiv u e (G₁.row (r i))) = G₂`
where `G₂.generatedBy = C₂` and `finrank F C₁ = finrank F C₂`, deduce
`TauCeti.IsMonomialEquivalent C₁ C₂`. -/
theorem isMonomialEquivalent_of_mul_monomialEquiv_rows
    {F ι κ ρ ρ' : Type*} [Field F] [Finite ι] [Fintype ρ] [Fintype ρ'] [DecidableEq ρ']
    {C₁ : TauCeti.LinearCode F ι} {C₂ : TauCeti.LinearCode F κ}
    {G₁ : Matrix ρ ι F} {G₂ : Matrix ρ' κ F} {T : Matrix ρ' ρ' F}
    {u : ι → Fˣ} {e : ι ≃ κ} {r : ρ' → ρ}
    (hC₁ : G₁.generatedBy ≤ C₁) (hC₂ : G₂.generatedBy = C₂) (hT : IsUnit T)
    (hmul : T * Matrix.of (fun i ↦ TauCeti.monomialEquiv u e (G₁.row (r i))) = G₂)
    (hdim : Module.finrank F C₁ = Module.finrank F C₂) :
    TauCeti.IsMonomialEquivalent C₁ C₂ := by
  let M₁ : Matrix ρ' ι F := G₁.submatrix r id
  let M₁' : Matrix ρ' κ F := Matrix.of (fun i ↦ TauCeti.monomialEquiv u e (G₁.row (r i)))
  have hM₁_le : M₁.generatedBy ≤ C₁ := (Matrix.generatedBy_submatrix_rows_le G₁ r).trans hC₁
  have hM₁'_gen :
      M₁'.generatedBy = M₁.generatedBy.map (TauCeti.monomialEquiv u e).toLinearMap := by
    rw [Matrix.generatedBy_eq_span_rows, Matrix.generatedBy_eq_span_rows, Submodule.map_span]
    congr 1; ext v
    simp only [Set.mem_range, Set.mem_image, LinearEquiv.coe_coe]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨M₁.row i, ⟨i, rfl⟩, hi⟩,
      fun ⟨_, ⟨i, hi⟩, hv⟩ ↦ ⟨i, (congrArg (TauCeti.monomialEquiv u e) hi).trans hv⟩⟩
  have hgen2 : M₁'.generatedBy = C₂ := by
    rw [← hC₂, ← hmul, Matrix.generatedBy_mul_eq_of_isUnit T M₁' hT]
  have hM₁_eq : M₁.generatedBy = C₁ := Submodule.eq_of_le_of_finrank_eq hM₁_le <| by
    rw [hdim, ← hgen2, hM₁'_gen]
    exact ((TauCeti.monomialEquiv u e).finrank_map_eq _).symm
  rw [TauCeti.isMonomialEquivalent_iff]
  exact ⟨u, e, by rw [← hM₁_eq, ← hM₁'_gen, hgen2]⟩

/-! ### 3. Proposition 8 (`QR₆₀ ≅ C₁`, `P₆₀ ≅ C₂`, `NV₆₀ ≅ C₃`) and Weight Bounds -/

/-- `QR₆₀ = extendedQRCode (ZMod 59)` is monomially equivalent to `codeC₁`. -/
theorem isMonomialEquivalent_extendedQRCode59_codeC₁ :
    TauCeti.IsMonomialEquivalent (CodingTheory.extendedQRCode (ZMod 59)) codeC₁ :=
  isMonomialEquivalent_of_mul_monomialEquiv_rows
    (C₁ := CodingTheory.extendedQRCode (ZMod 59)) (C₂ := codeC₁)
    (G₁ := CodingTheory.extendedQRMatrix (ZMod 59)) (G₂ := genMatrixC₁)
    (T := matT₁) (u := unitQRToC₁) (e := equivQRToC₁) (r := rowsQR)
    le_rfl codeC₁_def.symm isUnit_matT₁ matT₁_mul_monomialEquiv_QR
    (finrank_extendedQRCode59.trans finrank_codeC₁.symm)

/-- `P₆₀ = plessSymmetryCode (ZMod 29)` is monomially equivalent to `codeC₂`. -/
theorem isMonomialEquivalent_plessSymmetryCode29_codeC₂ :
    TauCeti.IsMonomialEquivalent (CodingTheory.plessSymmetryCode (ZMod 29)) codeC₂ :=
  isMonomialEquivalent_of_mul_monomialEquiv_rows
    (C₁ := CodingTheory.plessSymmetryCode (ZMod 29)) (C₂ := codeC₂)
    (G₁ := CodingTheory.plessSymmetryMatrix (ZMod 29)) (G₂ := genMatrixC₂)
    (T := matT₂) (u := unitPToC₂) (e := equivPToC₂) (r := rowsP)
    le_rfl codeC₂_def.symm isUnit_matT₂ matT₂_mul_monomialEquiv_P
    (finrank_plessSymmetryCode29.trans finrank_codeC₂.symm)

/-- `NV₆₀ = nvCode 29 1` is monomially equivalent to `codeC₃`. -/
theorem isMonomialEquivalent_nvCode60_codeC₃ :
    TauCeti.IsMonomialEquivalent nvCode60 codeC₃ :=
  isMonomialEquivalent_of_mul_monomialEquiv_rows
    (C₁ := nvCode60) (C₂ := codeC₃) (G₁ := nvGenMatrix 29 1) (G₂ := genMatrixC₃)
    (T := matT₃) (u := unitNVToC₃) (e := equivNVToC₃) (r := rowsNV)
    le_rfl codeC₃_def.symm isUnit_matT₃ matT₃_mul_monomialEquiv_NV
    (finrank_nvCode60.trans finrank_codeC₃.symm)

/-- **Proposition 8 (Section 5)**: each of `QR₆₀`, `P₆₀`, and `NV₆₀` is monomially
equivalent to a four-negacirculant ternary code of length `60`. -/
theorem exists_fourNegacirculant_equiv_each_length60 :
    (∃ rA rB : Fin 15 → ZMod 3,
      TauCeti.IsMonomialEquivalent (CodingTheory.extendedQRCode (ZMod 59))
        (CodingTheory.fourNegacirculantCode
          (Matrix.negacirculant rA) (Matrix.negacirculant rB))) ∧
    (∃ rA rB : Fin 15 → ZMod 3,
      TauCeti.IsMonomialEquivalent (CodingTheory.plessSymmetryCode (ZMod 29))
        (CodingTheory.fourNegacirculantCode
          (Matrix.negacirculant rA) (Matrix.negacirculant rB))) ∧
    (∃ rA rB : Fin 15 → ZMod 3,
      TauCeti.IsMonomialEquivalent nvCode60
        (CodingTheory.fourNegacirculantCode
          (Matrix.negacirculant rA) (Matrix.negacirculant rB))) :=
  ⟨⟨rA₁, rB₁, isMonomialEquivalent_extendedQRCode59_codeC₁⟩,
   ⟨rA₂, rB₂, isMonomialEquivalent_plessSymmetryCode29_codeC₂⟩,
   ⟨rA₃, rB₃, isMonomialEquivalent_nvCode60_codeC₃⟩⟩

private lemma minDist_ge_three_of_isMonomialEquivalent {ι κ : Type*} [Fintype ι] [Fintype κ]
    {C : TauCeti.LinearCode (ZMod 3) ι} {D : TauCeti.LinearCode (ZMod 3) κ}
    (h : TauCeti.IsMonomialEquivalent C D) (hD : ∀ d ∈ D, d ≠ 0 → 3 ≤ hammingNorm d) :
    ∀ c ∈ C, c ≠ 0 → 3 ≤ hammingNorm c := by
  intro c hc hc0
  obtain ⟨d, hd, hnorm⟩ := h.symm.exists_mem_hammingNorm_eq hc
  have hd0 : d ≠ 0 := fun h0 ↦
    hc0 (hammingNorm_eq_zero.mp (by rw [← hnorm, h0, hammingNorm_zero]))
  rw [← hnorm]; exact hD d hd hd0

/-- No codeword in `CodingTheory.extendedQRCode (ZMod 59)` has Hamming weight `1` or `2`. -/
theorem extendedQRCode59_minDist_ge_three :
    ∀ c ∈ CodingTheory.extendedQRCode (ZMod 59), c ≠ 0 → 3 ≤ hammingNorm c :=
  minDist_ge_three_of_isMonomialEquivalent
    isMonomialEquivalent_extendedQRCode59_codeC₁ codeC₁_minDist_ge_three

/-- No codeword in `CodingTheory.plessSymmetryCode (ZMod 29)` has Hamming weight `1` or `2`. -/
theorem plessSymmetryCode29_minDist_ge_three :
    ∀ c ∈ CodingTheory.plessSymmetryCode (ZMod 29), c ≠ 0 → 3 ≤ hammingNorm c :=
  minDist_ge_three_of_isMonomialEquivalent
    isMonomialEquivalent_plessSymmetryCode29_codeC₂ codeC₂_minDist_ge_three

/-- No codeword in `nvCode60` has Hamming weight `1` or `2`. -/
theorem nvCode60_minDist_ge_three : ∀ c ∈ nvCode60, c ≠ 0 → 3 ≤ hammingNorm c :=
  minDist_ge_three_of_isMonomialEquivalent
    isMonomialEquivalent_nvCode60_codeC₃ codeC₃_minDist_ge_three

/-- The Hamming minimum distance of `CodingTheory.extendedQRCode (ZMod 59)` is at least `3`. -/
theorem three_le_hammingMinDist_extendedQRCode59 :
    3 ≤ (CodingTheory.extendedQRCode (ZMod 59) :
      Set (OnePoint (ZMod 59) → ZMod 3)).hammingMinDist :=
  isMonomialEquivalent_extendedQRCode59_codeC₁.hammingMinDist_eq.symm ▸
    three_le_hammingMinDist_codeC₁

/-- The Hamming minimum distance of `CodingTheory.plessSymmetryCode (ZMod 29)` is at least `3`. -/
theorem three_le_hammingMinDist_plessSymmetryCode29 :
    3 ≤ (CodingTheory.plessSymmetryCode (ZMod 29) :
      Set (OnePoint (ZMod 29) ⊕ OnePoint (ZMod 29) → ZMod 3)).hammingMinDist :=
  isMonomialEquivalent_plessSymmetryCode29_codeC₂.hammingMinDist_eq.symm ▸
    three_le_hammingMinDist_codeC₂

/-- The Hamming minimum distance of `nvCode60` is at least `3`. -/
theorem three_le_hammingMinDist_nvCode60 :
    3 ≤ (nvCode60 : Set (Bool × OnePoint (ZMod 29) → ZMod 3)).hammingMinDist :=
  isMonomialEquivalent_nvCode60_codeC₃.hammingMinDist_eq.symm ▸
    three_le_hammingMinDist_codeC₃

/-! ### 4. Order-29 Permutation and Monomial Automorphisms (Remark 10) -/

/-- Order-29 coordinate permutation on `OnePoint (ZMod 59)` fixing `∞` and acting by `x ↦ 4 * x`
on `ZMod 59`. -/
@[expose] def perm29QR60 : Equiv.Perm (OnePoint (ZMod 59)) where
  toFun := OnePoint.map (4 * ·)
  invFun := OnePoint.map (15 * ·)
  left_inv z := by
    cases z using OnePoint.rec <;>
      simp [OnePoint.map_some, ← mul_assoc, show (15 : ZMod 59) * 4 = 1 by decide]
  right_inv z := by
    cases z using OnePoint.rec <;>
      simp [OnePoint.map_some, ← mul_assoc, show (4 : ZMod 59) * 15 = 1 by decide]

@[simp, grind =] theorem perm29QR60_infty : perm29QR60 ∞ = ∞ := rfl
@[simp, grind =] theorem perm29QR60_coe (x : ZMod 59) :
    perm29QR60 (x : OnePoint (ZMod 59)) = ((4 * x : ZMod 59) : OnePoint (ZMod 59)) := rfl
@[simp, grind =] theorem perm29QR60_symm_infty : perm29QR60.symm ∞ = ∞ := rfl
@[simp, grind =] theorem perm29QR60_symm_coe (x : ZMod 59) :
    perm29QR60.symm (x : OnePoint (ZMod 59)) = ((15 * x : ZMod 59) : OnePoint (ZMod 59)) := rfl

/-- `perm29QR60` satisfies `perm29QR60 ^ 29 = 1`. -/
theorem perm29QR60_pow_29 : perm29QR60 ^ 29 = 1 := by
  have hinfty (k : ℕ) : (perm29QR60 ^ k) ∞ = ∞ := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, perm29QR60_infty]
  have hcoe (k : ℕ) (x : ZMod 59) :
      (perm29QR60 ^ k) (x : OnePoint (ZMod 59)) =
        ((4 ^ k * x : ZMod 59) : OnePoint (ZMod 59)) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, perm29QR60_coe, pow_succ', mul_assoc]
  ext z; cases z using OnePoint.rec
  · exact hinfty 29
  · rw [hcoe, show (4 : ZMod 59) ^ 29 = 1 by decide, one_mul]; rfl

/-- `perm29QR60` has order `29`. -/
theorem orderOf_perm29QR60 : orderOf perm29QR60 = 29 :=
  orderOf_eq_prime perm29QR60_pow_29 fun h ↦ by
    have h1 := congrArg (fun e : Equiv.Perm (OnePoint (ZMod 59)) ↦
      e ((1 : ZMod 59) : OnePoint (ZMod 59))) h
    simp only [Equiv.Perm.one_apply, perm29QR60_coe, mul_one,
      OnePoint.coe_injective.eq_iff] at h1
    exact (by decide : (4 : ZMod 59) ≠ 1) h1

/-- Coordinate permutation on `OnePoint (ZMod n)` fixing `∞` and shifting `x ↦ x + 1`. -/
@[expose] def onePointAddOnePerm (n : ℕ) : Equiv.Perm (OnePoint (ZMod n)) where
  toFun := OnePoint.map (· + 1)
  invFun := OnePoint.map (· - 1)
  left_inv z := by cases z using OnePoint.rec <;> simp [OnePoint.map_some]
  right_inv z := by cases z using OnePoint.rec <;> simp [OnePoint.map_some]

@[simp, grind =] theorem onePointAddOnePerm_infty (n : ℕ) : onePointAddOnePerm n ∞ = ∞ := rfl
@[simp, grind =] theorem onePointAddOnePerm_coe (n : ℕ) (x : ZMod n) :
    onePointAddOnePerm n (x : OnePoint (ZMod n)) = ((x + 1 : ZMod n) : OnePoint (ZMod n)) := rfl
@[simp, grind =] theorem onePointAddOnePerm_symm_infty (n : ℕ) :
    (onePointAddOnePerm n).symm ∞ = ∞ := rfl
@[simp, grind =] theorem onePointAddOnePerm_symm_coe (n : ℕ) (x : ZMod n) :
    (onePointAddOnePerm n).symm (x : OnePoint (ZMod n)) =
      ((x - 1 : ZMod n) : OnePoint (ZMod n)) := rfl

private lemma onePointAddOnePerm_pow_self (n : ℕ) : onePointAddOnePerm n ^ n = 1 := by
  have hinfty (k : ℕ) : (onePointAddOnePerm n ^ k) ∞ = ∞ := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, onePointAddOnePerm_infty]
  have hcoe (k : ℕ) (x : ZMod n) :
      (onePointAddOnePerm n ^ k) (x : OnePoint (ZMod n)) =
        ((x + k : ZMod n) : OnePoint (ZMod n)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, onePointAddOnePerm_coe, Nat.cast_succ, add_assoc]
  ext z; cases z using OnePoint.rec
  · exact hinfty n
  · rw [hcoe, ZMod.natCast_self, add_zero]; rfl

/-- Order-29 permutation on `OnePoint (ZMod 29) ⊕ OnePoint (ZMod 29)` fixing both `∞`s and
shifting finite coordinates by `+ 1`. -/
@[expose] def perm29P60 : Equiv.Perm (OnePoint (ZMod 29) ⊕ OnePoint (ZMod 29)) :=
  Equiv.sumCongr (onePointAddOnePerm 29) (onePointAddOnePerm 29)

@[simp, grind =] theorem perm29P60_inl (z : OnePoint (ZMod 29)) :
    perm29P60 (Sum.inl z) = Sum.inl (onePointAddOnePerm 29 z) := rfl
@[simp, grind =] theorem perm29P60_inr (z : OnePoint (ZMod 29)) :
    perm29P60 (Sum.inr z) = Sum.inr (onePointAddOnePerm 29 z) := rfl
@[simp, grind =] theorem perm29P60_symm_inl (z : OnePoint (ZMod 29)) :
    perm29P60.symm (Sum.inl z) = Sum.inl ((onePointAddOnePerm 29).symm z) := rfl
@[simp, grind =] theorem perm29P60_symm_inr (z : OnePoint (ZMod 29)) :
    perm29P60.symm (Sum.inr z) = Sum.inr ((onePointAddOnePerm 29).symm z) := rfl

/-- `perm29P60` satisfies `perm29P60 ^ 29 = 1`. -/
theorem perm29P60_pow_29 : perm29P60 ^ 29 = 1 := by
  have hpow (k : ℕ) : perm29P60 ^ k =
      Equiv.sumCongr (onePointAddOnePerm 29 ^ k) (onePointAddOnePerm 29 ^ k) := by
    induction k with
    | zero => apply Equiv.ext; rintro (z | z) <;> rfl
    | succ k ih => rw [pow_succ, ih, pow_succ]; apply Equiv.ext; rintro (z | z) <;> rfl
  rw [hpow, onePointAddOnePerm_pow_self]; apply Equiv.ext; rintro (z | z) <;> rfl

/-- `perm29P60` has order `29`. -/
theorem orderOf_perm29P60 : orderOf perm29P60 = 29 :=
  orderOf_eq_prime perm29P60_pow_29 fun h ↦ by
    have h1 := congrArg (fun e : Equiv.Perm (OnePoint (ZMod 29) ⊕ OnePoint (ZMod 29)) ↦
      e (Sum.inl ((0 : ZMod 29) : OnePoint (ZMod 29)))) h
    simp only [Equiv.Perm.one_apply, perm29P60_inl, onePointAddOnePerm_coe, zero_add,
      Sum.inl.injEq, OnePoint.coe_injective.eq_iff] at h1
    exact (by decide : (1 : ZMod 29) ≠ 0) h1

/-- Order-29 permutation on `Bool × OnePoint (ZMod 29)` fixing `(b, ∞)` and shifting
`(b, x) ↦ (b, x + 1)`. -/
@[expose] def perm29NV60 : Equiv.Perm (Bool × OnePoint (ZMod 29)) :=
  Equiv.prodCongr (Equiv.refl Bool) (onePointAddOnePerm 29)

@[simp, grind =] theorem perm29NV60_apply (b : Bool) (z : OnePoint (ZMod 29)) :
    perm29NV60 (b, z) = (b, onePointAddOnePerm 29 z) := rfl
@[simp, grind =] theorem perm29NV60_symm_apply (b : Bool) (z : OnePoint (ZMod 29)) :
    perm29NV60.symm (b, z) = (b, (onePointAddOnePerm 29).symm z) := rfl

/-- `perm29NV60` satisfies `perm29NV60 ^ 29 = 1`. -/
theorem perm29NV60_pow_29 : perm29NV60 ^ 29 = 1 := by
  have hpow (k : ℕ) : perm29NV60 ^ k =
      Equiv.prodCongr (Equiv.refl Bool) (onePointAddOnePerm 29 ^ k) := by
    induction k with
    | zero => apply Equiv.ext; rintro ⟨b, z⟩; rfl
    | succ k ih => rw [pow_succ, ih, pow_succ]; apply Equiv.ext; rintro ⟨b, z⟩; rfl
  rw [hpow, onePointAddOnePerm_pow_self]; apply Equiv.ext; rintro ⟨b, z⟩; rfl

/-- `perm29NV60` has order `29`. -/
theorem orderOf_perm29NV60 : orderOf perm29NV60 = 29 :=
  orderOf_eq_prime perm29NV60_pow_29 fun h ↦ by
    have h1 := congrArg (fun e : Equiv.Perm (Bool × OnePoint (ZMod 29)) ↦
      e (false, ((0 : ZMod 29) : OnePoint (ZMod 29)))) h
    simp only [Equiv.Perm.one_apply, perm29NV60_apply, onePointAddOnePerm_coe, zero_add,
      Prod.mk.injEq, OnePoint.coe_injective.eq_iff] at h1
    exact (by decide : (1 : ZMod 29) ≠ 0) h1.2

private lemma funCongrLeft_mem_permutationAut_of_submatrix_eq
    {F ι ρ : Type*} [Field F] [Fintype ρ] (G : Matrix ρ ι F)
    (σρ : Equiv.Perm ρ) (σι : Equiv.Perm ι) (hG : ∀ r c, G (σρ r) (σι c) = G r c) :
    LinearEquiv.funCongrLeft F F σι.symm ∈ TauCeti.permutationAut G.generatedBy := by
  refine TauCeti.mem_permutationAut.mpr ⟨TauCeti.funCongrLeft_mem_permutationGroup σι, ?_⟩
  have hrow (r : ρ) : (LinearEquiv.funCongrLeft F F σι.symm) (G.row r) = G.row (σρ r) := by
    ext c; simp only [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply, Matrix.row_apply]
    simpa using (hG r (σι.symm c)).symm
  rw [Matrix.generatedBy_eq_span_rows, Submodule.map_span]; congr 1; ext v
  simp only [Set.mem_image, Set.mem_range, LinearEquiv.coe_coe]
  exact ⟨fun ⟨_, ⟨r, rfl⟩, hv⟩ ↦ ⟨σρ r, hv ▸ (hrow r).symm⟩,
    fun ⟨r, hv⟩ ↦ ⟨G.row (σρ.symm r), ⟨σρ.symm r, rfl⟩, by rw [hrow, σρ.apply_symm_apply, hv]⟩⟩

private lemma funCongrLeft_symm_pow {R ι : Type*} [Semiring R] (σ : Equiv.Perm ι) (k : ℕ) :
    (LinearEquiv.funCongrLeft R R σ.symm) ^ k = LinearEquiv.funCongrLeft R R (σ ^ k).symm := by
  induction k with
  | zero => ext x i; simp [Equiv.Perm.one_def]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]; ext x i
    rw [mul_apply_eq_comp]
    simp only [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]
    rfl

private lemma orderOf_permutationAut_of_eq {ι : Type*} (C : TauCeti.LinearCode (ZMod 3) ι)
    (a : TauCeti.permutationAut C) (σ : Equiv.Perm ι)
    (hcoe : (a : (ι → ZMod 3) ≃ₗ[ZMod 3] (ι → ZMod 3)) =
      LinearEquiv.funCongrLeft (ZMod 3) _ σ.symm)
    (h29 : σ ^ 29 = 1) (i₀ : ι) (hi₀ : σ i₀ ≠ i₀) : orderOf a = 29 := by
  classical
  refine orderOf_eq_prime (Subtype.ext ?_) fun h1 ↦ ?_
  · rw [Subgroup.coe_pow, Subgroup.coe_one, hcoe, funCongrLeft_symm_pow, h29]
    ext x i; simp [Equiv.Perm.one_def]
  · have hc := congrArg (fun g : TauCeti.permutationAut C ↦
      ((g : (ι → ZMod 3) ≃ₗ[ZMod 3] (ι → ZMod 3)) (Pi.single i₀ (1 : ZMod 3))) (σ i₀)) h1
    simp only [Subgroup.coe_one, hcoe, FunLike.coe_one_eq_id, id_eq,
      LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply, Equiv.symm_apply_apply] at hc
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hi₀] at hc
    exact one_ne_zero hc

private lemma orderOf_monomialAut_of_coe_eq {ι : Type*} {C : TauCeti.LinearCode (ZMod 3) ι}
    (m : TauCeti.monomialAut C) (a : TauCeti.permutationAut C)
    (h : (m : (ι → ZMod 3) ≃ₗ[ZMod 3] (ι → ZMod 3)) =
      (a : (ι → ZMod 3) ≃ₗ[ZMod 3] (ι → ZMod 3)))
    (ha : orderOf a = 29) : orderOf m = 29 := by
  rw [← Subgroup.orderOf_coe, h, Subgroup.orderOf_coe, ha]

private lemma extendedQRMatrix_perm29QR60 (p q : OnePoint (ZMod 59)) :
    CodingTheory.extendedQRMatrix (ZMod 59) (perm29QR60 p) (perm29QR60 q) =
      CodingTheory.extendedQRMatrix (ZMod 59) p q := by
  have h4 : quadraticChar (ZMod 59) (4 : ZMod 59) = 1 :=
    (quadraticChar_one_iff_isSquare (by decide : (4 : ZMod 59) ≠ 0)).mpr ⟨2, by norm_num⟩
  cases p using OnePoint.rec <;> cases q using OnePoint.rec
  · rfl
  · rfl
  · rfl
  · rename_i x y
    simp only [perm29QR60_coe, CodingTheory.extendedQRMatrix_coe_coe]
    by_cases hxy : x = y
    · simp [hxy]
    · have h4xy : (4 : ZMod 59) * x ≠ 4 * y := fun h ↦ hxy (mul_left_cancel₀ (by decide) h)
      simp [hxy, h4xy, show (4 : ZMod 59) * y - 4 * x = 4 * (y - x) by ring, map_mul, h4]

private lemma plessSymmetryMatrix_perm29P60 (p : OnePoint (ZMod 29))
    (c : OnePoint (ZMod 29) ⊕ OnePoint (ZMod 29)) :
    CodingTheory.plessSymmetryMatrix (ZMod 29) (onePointAddOnePerm 29 p) (perm29P60 c) =
      CodingTheory.plessSymmetryMatrix (ZMod 29) p c := by
  rcases c with q | q
  · simp [CodingTheory.plessSymmetryMatrix_apply_inl, (onePointAddOnePerm 29).injective.eq_iff]
  · simp only [perm29P60_inr, CodingTheory.plessSymmetryMatrix_apply_inr]
    cases p using OnePoint.rec <;> cases q using OnePoint.rec
    · rfl
    · rfl
    · rfl
    · rename_i x y; simp [show (y + 1 : ZMod 29) - (x + 1) = y - x by ring]

private lemma nvGenMatrix_perm29NV60 (r c : Bool × OnePoint (ZMod 29)) :
    nvGenMatrix 29 1 (perm29NV60 r) (perm29NV60 c) = nvGenMatrix 29 1 r c := by
  have hX (u v : OnePoint (ZMod 29)) :
      nvMatrixX 29 (onePointAddOnePerm 29 u) (onePointAddOnePerm 29 v) = nvMatrixX 29 u v := by
    cases u using OnePoint.rec <;> cases v using OnePoint.rec <;> simp
  have hY (u v : OnePoint (ZMod 29)) :
      nvMatrixY 29 (onePointAddOnePerm 29 u) (onePointAddOnePerm 29 v) = nvMatrixY 29 u v := by
    cases u using OnePoint.rec <;> cases v using OnePoint.rec <;> simp
  simp only [nvGenMatrix_apply, nvGenMatrixInt_of_mod_24_eq_five (by decide : 29 % 24 = 5),
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, one_mul]
  have hid : (1 : Matrix (Bool × OnePoint (ZMod 29)) _ ℤ) (perm29NV60 r) (perm29NV60 c) =
      (1 : Matrix (Bool × OnePoint (ZMod 29)) _ ℤ) r c := by
    by_cases hrc : r = c
    · subst hrc; simp
    · simp [Matrix.one_apply_ne hrc, Matrix.one_apply_ne fun h ↦ hrc (perm29NV60.injective h)]
  have hBw : nvBlockW 29 (perm29NV60 r) (perm29NV60 c) = nvBlockW 29 r c := by
    rcases r with ⟨_ | _, u⟩ <;> rcases c with ⟨_ | _, v⟩ <;>
      rw [perm29NV60_apply, perm29NV60_apply]
    · exact hX u v
    · exact hY u v
    · simp only [nvBlockW_true_false, Matrix.transpose_apply]; rw [hY v u]
    · simp only [nvBlockW_true_true, Matrix.transpose_apply]; rw [hX v u]
  rw [hid, hBw]

/-- Explicit order-29 permutation automorphism of `CodingTheory.extendedQRCode (ZMod 59)` induced
by `x ↦ 4 * x` (Remark 10). -/
def aut29QR60 : TauCeti.permutationAut (CodingTheory.extendedQRCode (ZMod 59)) :=
  ⟨LinearEquiv.funCongrLeft (ZMod 3) (ZMod 3) perm29QR60.symm, by
    rw [CodingTheory.extendedQRCode_def]
    exact funCongrLeft_mem_permutationAut_of_submatrix_eq
      (CodingTheory.extendedQRMatrix (ZMod 59)) perm29QR60 perm29QR60
      extendedQRMatrix_perm29QR60⟩

theorem coe_aut29QR60 :
    (aut29QR60 : (OnePoint (ZMod 59) → ZMod 3) ≃ₗ[ZMod 3] (OnePoint (ZMod 59) → ZMod 3)) =
      LinearEquiv.funCongrLeft (ZMod 3) (ZMod 3) perm29QR60.symm := by
  unfold aut29QR60; rfl

@[simp] theorem aut29QR60_apply (x : OnePoint (ZMod 59) → ZMod 3) (j : OnePoint (ZMod 59)) :
    (aut29QR60 : (OnePoint (ZMod 59) → ZMod 3) ≃ₗ[ZMod 3] (OnePoint (ZMod 59) → ZMod 3)) x j =
      x (perm29QR60.symm j) := by rw [coe_aut29QR60]; rfl

/-- `aut29QR60` has order `29` in `TauCeti.permutationAut (extendedQRCode (ZMod 59))`. -/
theorem orderOf_aut29QR60 : orderOf aut29QR60 = 29 :=
  orderOf_permutationAut_of_eq (CodingTheory.extendedQRCode (ZMod 59)) aut29QR60 perm29QR60
    coe_aut29QR60 perm29QR60_pow_29 ((1 : ZMod 59) : OnePoint (ZMod 59)) (by decide)

/-- Explicit order-29 monomial automorphism of `CodingTheory.extendedQRCode (ZMod 59)`. -/
def monomialAut29QR60 : TauCeti.monomialAut (CodingTheory.extendedQRCode (ZMod 59)) :=
  ⟨aut29QR60, TauCeti.permutationAut_le_monomialAut aut29QR60.2⟩

theorem coe_monomialAut29QR60 :
    (monomialAut29QR60 :
        (OnePoint (ZMod 59) → ZMod 3) ≃ₗ[ZMod 3] (OnePoint (ZMod 59) → ZMod 3)) =
      LinearEquiv.funCongrLeft (ZMod 3) (ZMod 3) perm29QR60.symm := by
  unfold monomialAut29QR60; exact coe_aut29QR60

@[simp] theorem monomialAut29QR60_apply (x : OnePoint (ZMod 59) → ZMod 3)
    (j : OnePoint (ZMod 59)) :
    (monomialAut29QR60 :
        (OnePoint (ZMod 59) → ZMod 3) ≃ₗ[ZMod 3] (OnePoint (ZMod 59) → ZMod 3)) x j =
      x (perm29QR60.symm j) := by rw [coe_monomialAut29QR60]; rfl

/-- `monomialAut29QR60` has order `29` in `TauCeti.monomialAut (extendedQRCode (ZMod 59))`. -/
theorem orderOf_monomialAut29QR60 : orderOf monomialAut29QR60 = 29 :=
  orderOf_monomialAut_of_coe_eq monomialAut29QR60 aut29QR60
    (coe_monomialAut29QR60.trans coe_aut29QR60.symm) orderOf_aut29QR60

/-- Explicit order-29 permutation automorphism of `CodingTheory.plessSymmetryCode (ZMod 29)`
induced by `x ↦ x + 1` (Remark 10). -/
def aut29P60 : TauCeti.permutationAut (CodingTheory.plessSymmetryCode (ZMod 29)) :=
  ⟨LinearEquiv.funCongrLeft (ZMod 3) (ZMod 3) perm29P60.symm, by
    rw [CodingTheory.plessSymmetryCode_def]
    exact funCongrLeft_mem_permutationAut_of_submatrix_eq
      (CodingTheory.plessSymmetryMatrix (ZMod 29)) (onePointAddOnePerm 29) perm29P60
      plessSymmetryMatrix_perm29P60⟩

theorem coe_aut29P60 :
    (aut29P60 : (OnePoint (ZMod 29) ⊕ OnePoint (ZMod 29) → ZMod 3) ≃ₗ[ZMod 3]
        (OnePoint (ZMod 29) ⊕ OnePoint (ZMod 29) → ZMod 3)) =
      LinearEquiv.funCongrLeft (ZMod 3) (ZMod 3) perm29P60.symm := by
  unfold aut29P60; rfl

@[simp] theorem aut29P60_apply (x : OnePoint (ZMod 29) ⊕ OnePoint (ZMod 29) → ZMod 3)
    (j : OnePoint (ZMod 29) ⊕ OnePoint (ZMod 29)) :
    (aut29P60 : (OnePoint (ZMod 29) ⊕ OnePoint (ZMod 29) → ZMod 3) ≃ₗ[ZMod 3]
        (OnePoint (ZMod 29) ⊕ OnePoint (ZMod 29) → ZMod 3)) x j =
      x (perm29P60.symm j) := by rw [coe_aut29P60]; rfl

/-- `aut29P60` has order `29` in `TauCeti.permutationAut (plessSymmetryCode (ZMod 29))`. -/
theorem orderOf_aut29P60 : orderOf aut29P60 = 29 :=
  orderOf_permutationAut_of_eq (CodingTheory.plessSymmetryCode (ZMod 29)) aut29P60 perm29P60
    coe_aut29P60 perm29P60_pow_29 (Sum.inl ((0 : ZMod 29) : OnePoint (ZMod 29))) (by decide)

/-- Explicit order-29 monomial automorphism of `CodingTheory.plessSymmetryCode (ZMod 29)`. -/
def monomialAut29P60 : TauCeti.monomialAut (CodingTheory.plessSymmetryCode (ZMod 29)) :=
  ⟨aut29P60, TauCeti.permutationAut_le_monomialAut aut29P60.2⟩

theorem coe_monomialAut29P60 :
    (monomialAut29P60 : (OnePoint (ZMod 29) ⊕ OnePoint (ZMod 29) → ZMod 3) ≃ₗ[ZMod 3]
        (OnePoint (ZMod 29) ⊕ OnePoint (ZMod 29) → ZMod 3)) =
      LinearEquiv.funCongrLeft (ZMod 3) (ZMod 3) perm29P60.symm := by
  unfold monomialAut29P60; exact coe_aut29P60

@[simp] theorem monomialAut29P60_apply
    (x : OnePoint (ZMod 29) ⊕ OnePoint (ZMod 29) → ZMod 3)
    (j : OnePoint (ZMod 29) ⊕ OnePoint (ZMod 29)) :
    (monomialAut29P60 : (OnePoint (ZMod 29) ⊕ OnePoint (ZMod 29) → ZMod 3) ≃ₗ[ZMod 3]
        (OnePoint (ZMod 29) ⊕ OnePoint (ZMod 29) → ZMod 3)) x j =
      x (perm29P60.symm j) := by rw [coe_monomialAut29P60]; rfl

/-- `monomialAut29P60` has order `29` in `TauCeti.monomialAut (plessSymmetryCode (ZMod 29))`. -/
theorem orderOf_monomialAut29P60 : orderOf monomialAut29P60 = 29 :=
  orderOf_monomialAut_of_coe_eq monomialAut29P60 aut29P60
    (coe_monomialAut29P60.trans coe_aut29P60.symm) orderOf_aut29P60

/-- Explicit order-29 permutation automorphism of `nvCode60` induced by `x ↦ x + 1`
(Remark 10). -/
def aut29NV60 : TauCeti.permutationAut nvCode60 :=
  ⟨LinearEquiv.funCongrLeft (ZMod 3) (ZMod 3) perm29NV60.symm, by
    rw [nvCode60_def, nvCode_def]
    exact funCongrLeft_mem_permutationAut_of_submatrix_eq
      (nvGenMatrix 29 1) perm29NV60 perm29NV60 nvGenMatrix_perm29NV60⟩

theorem coe_aut29NV60 :
    (aut29NV60 : (Bool × OnePoint (ZMod 29) → ZMod 3) ≃ₗ[ZMod 3]
        (Bool × OnePoint (ZMod 29) → ZMod 3)) =
      LinearEquiv.funCongrLeft (ZMod 3) (ZMod 3) perm29NV60.symm := by
  unfold aut29NV60; rfl

@[simp] theorem aut29NV60_apply (x : Bool × OnePoint (ZMod 29) → ZMod 3)
    (j : Bool × OnePoint (ZMod 29)) :
    (aut29NV60 : (Bool × OnePoint (ZMod 29) → ZMod 3) ≃ₗ[ZMod 3]
        (Bool × OnePoint (ZMod 29) → ZMod 3)) x j = x (perm29NV60.symm j) := by
  rw [coe_aut29NV60]; rfl

/-- `aut29NV60` has order `29` in `TauCeti.permutationAut nvCode60`. -/
theorem orderOf_aut29NV60 : orderOf aut29NV60 = 29 :=
  orderOf_permutationAut_of_eq nvCode60 aut29NV60 perm29NV60
    coe_aut29NV60 perm29NV60_pow_29 (false, ((0 : ZMod 29) : OnePoint (ZMod 29))) (by decide)

/-- Explicit order-29 monomial automorphism of `nvCode60`. -/
def monomialAut29NV60 : TauCeti.monomialAut nvCode60 :=
  ⟨aut29NV60, TauCeti.permutationAut_le_monomialAut aut29NV60.2⟩

theorem coe_monomialAut29NV60 :
    (monomialAut29NV60 : (Bool × OnePoint (ZMod 29) → ZMod 3) ≃ₗ[ZMod 3]
        (Bool × OnePoint (ZMod 29) → ZMod 3)) =
      LinearEquiv.funCongrLeft (ZMod 3) (ZMod 3) perm29NV60.symm := by
  unfold monomialAut29NV60; exact coe_aut29NV60

@[simp] theorem monomialAut29NV60_apply (x : Bool × OnePoint (ZMod 29) → ZMod 3)
    (j : Bool × OnePoint (ZMod 29)) :
    (monomialAut29NV60 : (Bool × OnePoint (ZMod 29) → ZMod 3) ≃ₗ[ZMod 3]
        (Bool × OnePoint (ZMod 29) → ZMod 3)) x j = x (perm29NV60.symm j) := by
  rw [coe_monomialAut29NV60]; rfl

/-- `monomialAut29NV60` has order `29` in `TauCeti.monomialAut nvCode60`. -/
theorem orderOf_monomialAut29NV60 : orderOf monomialAut29NV60 = 29 :=
  orderOf_monomialAut_of_coe_eq monomialAut29NV60 aut29NV60
    (coe_monomialAut29NV60.trans coe_aut29NV60.symm) orderOf_aut29NV60

end Papers.arxiv_2205_15498
