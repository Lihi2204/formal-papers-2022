module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Brandenburg, "A simple proof of the
   fundamental theorem of Galois theory", arXiv:2211.07508, https://arxiv.org/abs/2211.07508.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_07508.FundamentalTheorem

import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Normal.Basic

/-!
# Characterizations of Finite Galois Extensions and Concrete Witness (`arXiv:2211.07508`, Section 7)

Formalizes the concluding remark of Section 7 of Martin Brandenburg, *A simple proof of the
fundamental theorem of Galois theory* (`arXiv:2211.07508`), proving that both the order formula
`#(L ≃ₐ[K] L) = [L : K]` and bijectivity of the Galois correspondence characterize finite Galois
extensions, together with a non-degenerate intended-domain witness on the degree-6 non-abelian
Galois extension `SplittingField (X ^ 3 - C (2 : ℚ))` over `ℚ`.

## Main declarations

- `Papers.«arxiv-2211.07508».isGalois_iff_natCard_galoisGroup_eq_finrank`: a finite field
  extension `L / K` is Galois if and only if `Nat.card (L ≃ₐ[K] L) = Module.finrank K L`.
- `Papers.«arxiv-2211.07508».isGalois_iff_fixedField_top_eq_bot`: a finite field extension `L / K`
  is Galois if and only if `IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[K] L)) = ⊥`.
- `Papers.«arxiv-2211.07508».isGalois_iff_galoisCorrespondence_bijective`: a finite field
  extension `L / K` is Galois if and only if `E ↦ E.fixingSubgroup` and
  `H ↦ IntermediateField.fixedField H` are mutually inverse.
- `Papers.«arxiv-2211.07508».splittingField_X_cube_sub_two_galois_witness`: concrete witness on
  `SplittingField (X ^ 3 - C (2 : ℚ))` over `ℚ` verifying `[L : ℚ] = 6`, `#(L ≃ₐ[ℚ] L) = 6`, and
  existence of a cubic intermediate field with non-normal index-3 fixing subgroup.

## Source correspondence

- `proof-galois-theorem.tex` (`arXiv:2211.07508v2`):
  - Remark at the end of Section 7: `isGalois_iff_natCard_galoisGroup_eq_finrank`,
    `isGalois_iff_fixedField_top_eq_bot`, `isGalois_iff_galoisCorrespondence_bijective`.
-/

public section

namespace Papers.arxiv_2211_07508

open Polynomial Module
open scoped IntermediateField

section Characterizations

variable (K L : Type*) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]

/-- A finite field extension `L / K` is Galois if and only if
`Nat.card (L ≃ₐ[K] L) = Module.finrank K L`. -/
theorem isGalois_iff_natCard_galoisGroup_eq_finrank :
    IsGalois K L ↔ Nat.card (L ≃ₐ[K] L) = Module.finrank K L := by
  constructor
  · intro hG
    exact natCard_galoisGroup_eq_finrank K L
  · intro hcard
    have _ : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
    obtain ⟨σ⟩ := nonempty_algHom_algebraicClosure K L
    let emb : (L ≃ₐ[K] L) → (L →ₐ[K] AlgebraicClosure K) := fun φ ↦ σ.comp φ.toAlgHom
    have hemb_inj : Function.Injective emb :=
      fun φ₁ φ₂ h ↦ AlgEquiv.ext fun x ↦ σ.injective (AlgHom.congr_fun h x)
    have _ : Finite (L →ₐ[K] AlgebraicClosure K) :=
      finite_algHom_of_finiteDimensional K L (AlgebraicClosure K)
    have _ : Finite (L ≃ₐ[K] L) := Finite.of_injective emb hemb_inj
    have hle₁ : Nat.card (L ≃ₐ[K] L) ≤ Nat.card (L →ₐ[K] AlgebraicClosure K) :=
      Nat.card_le_card_of_injective emb hemb_inj
    have hle₂ : Nat.card (L →ₐ[K] AlgebraicClosure K) ≤ Module.finrank K L :=
      natCard_algHom_le_finrank K L (AlgebraicClosure K)
    have hhom_eq : Nat.card (L →ₐ[K] AlgebraicClosure K) = Module.finrank K L := by omega
    have hsep : Algebra.IsSeparable K L :=
      (algebra_isSeparable_iff_natCard_algHom_eq_finrank K L).mpr hhom_eq
    have hemb_bij : Function.Bijective emb := by
      let _ := Fintype.ofFinite (L ≃ₐ[K] L)
      let _ := Fintype.ofFinite (L →ₐ[K] AlgebraicClosure K)
      refine (Fintype.bijective_iff_injective_and_card emb).mpr ⟨hemb_inj, ?_⟩
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard, hhom_eq]
    have hN : IsTransitiveNormal K L := (isTransitiveNormal_iff_bijective_comp σ).mpr hemb_bij
    exact isGaloisExt_iff_isGalois.mp
      ((isGaloisExt_def K L).mpr ⟨hN, isSimpleRootSeparable_iff_algebra_isSeparable.mpr hsep⟩)

/-- A finite field extension `L / K` is Galois if and only if the fixed field of `Aut_K(L)` equals
`⊥` (i.e. `K`). -/
theorem isGalois_iff_fixedField_top_eq_bot :
    IsGalois K L ↔ IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[K] L)) = ⊥ := by
  constructor
  · intro hG
    exact fixedField_top_eq_bot ((isGaloisExt_def K L).mp (isGaloisExt_iff_isGalois.mpr hG)).1
  · intro hbot
    classical
    have _ : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
    have _ : Finite (L ≃ₐ[K] L) := by
      have _ : Finite (L →ₐ[K] L) := finite_algHom_of_finiteDimensional K L L
      exact Finite.of_equiv _ algEquivEquivAlgHom.symm
    let _ : Fintype (L ≃ₐ[K] L) := Fintype.ofFinite (L ≃ₐ[K] L)
    have hN_and_sep : ∀ a : L, ((minpoly K a).map (algebraMap K L)).Splits ∧ IsSeparable K a := by
      intro a
      let orb : Finset L := Finset.univ.image (fun σ : L ≃ₐ[K] L ↦ σ a)
      let p : L[X] := ∏ b ∈ orb, (X - C b)
      have hp_inv : ∀ τ : L ≃ₐ[K] L, p.map τ.toRingHom = p := by
        intro τ
        dsimp only [p]
        rw [Polynomial.map_prod]
        simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
        refine Finset.prod_bij (fun b _ ↦ τ b) ?_ ?_ ?_ ?_
        · intro b hb
          rcases Finset.mem_image.mp hb with ⟨σ, -, rfl⟩
          exact Finset.mem_image.mpr ⟨τ * σ, Finset.mem_univ _, rfl⟩
        · intro b₁ _ b₂ _ h
          exact τ.injective h
        · intro b hb
          rcases Finset.mem_image.mp hb with ⟨σ, -, rfl⟩
          refine ⟨(τ⁻¹ * σ) a, Finset.mem_image.mpr ⟨τ⁻¹ * σ, Finset.mem_univ _, rfl⟩, ?_⟩
          change τ (τ.symm (σ a)) = σ a
          exact τ.apply_symm_apply (σ a)
        · intro _ _
          rfl
      have hp_coeff_bot : ∀ n : ℕ, p.coeff n ∈ (⊥ : IntermediateField K L) := by
        intro n
        rw [← hbot, IntermediateField.mem_fixedField_iff]
        intro τ _
        have h := congrArg (fun q : L[X] ↦ q.coeff n) (hp_inv τ)
        simpa [Polynomial.coeff_map] using h
      have hex_coeff : ∀ n : ℕ, ∃ c : K, algebraMap K L c = p.coeff n := fun n ↦
        IntermediateField.mem_bot.mp (hp_coeff_bot n)
      choose c hc using hex_coeff
      let q : K[X] := ∑ n ∈ p.support, Polynomial.monomial n (c n)
      have hq_map : q.map (algebraMap K L) = p := by
        ext n
        rw [Polynomial.coeff_map]
        have hq_coeff : q.coeff n = ∑ k ∈ p.support, (Polynomial.monomial k (c k)).coeff n := by
          change (Polynomial.lcoeff K n) (∑ k ∈ p.support, Polynomial.monomial k (c k)) = _
          rw [map_sum]
          rfl
        rw [hq_coeff]
        simp only [Polynomial.coeff_monomial]
        by_cases hn : n ∈ p.support
        · rw [Finset.sum_eq_single n]
          · simp [hc n]
          · intro b _ hbn; simp [hbn]
          · intro h; exact (h hn).elim
        · rw [Finset.sum_eq_zero (fun b hb ↦ by
            have hbn : b ≠ n := fun h ↦ hn (h ▸ hb)
            simp [hbn]), map_zero]
          exact (Polynomial.notMem_support_iff.mp hn).symm
      have hqa : aeval a q = 0 := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hq_map]
        dsimp only [p]
        rw [Polynomial.eval_prod]
        refine Finset.prod_eq_zero (Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩) ?_
        simp
      have hdvd : minpoly K a ∣ q := minpoly.dvd K a hqa
      have hp_splits : p.Splits :=
        Polynomial.Splits.prod fun b _ ↦ Polynomial.Splits.X_sub_C b
      have hp_sep : p.Separable :=
        Polynomial.separable_prod_X_sub_C_iff'.mpr fun _ _ _ _ h ↦ h
      have hq_sep : q.Separable := (Polynomial.separable_map (algebraMap K L)).mp (hq_map ▸ hp_sep)
      have hp_ne : p ≠ 0 := hp_sep.ne_zero
      have hmin_splits : ((minpoly K a).map (algebraMap K L)).Splits :=
        hp_splits.of_dvd hp_ne (hq_map ▸ Polynomial.map_dvd (algebraMap K L) hdvd)
      have hmin_sep : IsSeparable K a := hq_sep.of_dvd hdvd
      exact ⟨hmin_splits, hmin_sep⟩
    exact isGalois_iff.mpr
      ⟨⟨fun a ↦ (hN_and_sep a).2⟩, normal_iff.mpr fun a ↦
        ⟨Algebra.IsIntegral.isIntegral a, (hN_and_sep a).1⟩⟩

/-- A finite field extension `L / K` is Galois if and only if `E ↦ E.fixingSubgroup` and
`H ↦ IntermediateField.fixedField H` are mutually inverse bijections. -/
theorem isGalois_iff_galoisCorrespondence_bijective :
    IsGalois K L ↔
      (∀ E : IntermediateField K L, IntermediateField.fixedField E.fixingSubgroup = E) ∧
      (∀ H : Subgroup (L ≃ₐ[K] L), (IntermediateField.fixedField H).fixingSubgroup = H) := by
  constructor
  · intro hG
    exact ⟨fixedField_fixingSubgroup_of_isGalois, fixingSubgroup_fixedField_of_isGalois⟩
  · rintro ⟨hleft, -⟩
    rw [isGalois_iff_fixedField_top_eq_bot]
    simpa [IntermediateField.fixingSubgroup_bot] using hleft ⊥

end Characterizations

section Witness

/-- Non-degenerate intended-domain witness on `L = SplittingField (X ^ 3 - C (2 : ℚ))` over `ℚ`:
`L / ℚ` is a finite Galois extension of degree `6` with Galois group of order `6`, and admits a
non-normal cubic intermediate field `E = ℚ⟮r⟯` whose fixing subgroup has index `3` and is not normal
in `L ≃ₐ[ℚ] L`. -/
theorem splittingField_X_cube_sub_two_galois_witness :
    let p : ℚ[X] := X ^ 3 - C 2
    let L := p.SplittingField
    FiniteDimensional ℚ L ∧ IsGalois ℚ L ∧
      Module.finrank ℚ L = 6 ∧ Nat.card (L ≃ₐ[ℚ] L) = 6 ∧
      ∃ E : IntermediateField ℚ L,
        Module.finrank ℚ E = 3 ∧ E.fixingSubgroup.index = 3 ∧ ¬ E.fixingSubgroup.Normal := by
  let p : ℚ[X] := X ^ 3 - C 2
  let L := p.SplittingField
  have hp_irred : Irreducible p := X_cube_sub_two_irreducible_rat
  have hp_monic : p.Monic := Polynomial.monic_X_pow_sub_C 2 (by decide)
  have hp_ne : p ≠ 0 := hp_irred.ne_zero
  have hp_deg : p.natDegree = 3 := by
    rw [Polynomial.natDegree_sub_C, Polynomial.natDegree_X_pow]
  have hp_sep : p.Separable := hp_irred.separable
  have hfd : FiniteDimensional ℚ L := Polynomial.IsSplittingField.finiteDimensional L p
  have hN : Normal ℚ L := Polynomial.SplittingField.instNormal p
  have hG : IsGalois ℚ L := isGalois_iff.mpr ⟨inferInstance, hN⟩
  have hsplit : (p.map (algebraMap ℚ L)).Splits := Polynomial.SplittingField.splits p
  have hcard_roots : Fintype.card (p.rootSet L) = 3 := by
    classical
    rw [Polynomial.card_rootSet_eq_natDegree hp_sep hsplit, hp_deg]
  have htwo : 1 < Fintype.card (p.rootSet L) := by omega
  obtain ⟨r₁, r₂, hr_ne⟩ := Fintype.exists_pair_of_one_lt_card htwo
  have hr₁_ne_r₂ : (r₁ : L) ≠ r₂ := fun h ↦ hr_ne (Subtype.ext h)
  have hr₁_root : aeval (r₁ : L) p = 0 := (Polynomial.mem_rootSet_of_ne hp_ne).mp r₁.2
  have hr₂_root : aeval (r₂ : L) p = 0 := (Polynomial.mem_rootSet_of_ne hp_ne).mp r₂.2
  have hr₁_mp : minpoly ℚ (r₁ : L) = p :=
    (minpoly.eq_of_irreducible_of_monic hp_irred hr₁_root hp_monic).symm
  let E : IntermediateField ℚ L := ℚ⟮(r₁ : L)⟯
  have hE_deg : Module.finrank ℚ E = 3 := by
    have h1 := IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral (R := ℚ) (r₁ : L))
    rw [hr₁_mp, hp_deg] at h1
    exact h1
  obtain ⟨hadj_top, hreal, hempty, -⟩ := splittingField_X_cube_sub_two_no_real_algHom
  have hE_ne_top : E ≠ ⊤ := by
    intro htop
    have ha_alg : IsAlgebraic ℚ (r₁ : L) :=
      (Algebra.IsIntegral.isIntegral (R := ℚ) (r₁ : L)).isAlgebraic
    obtain ⟨φ⟩ := exists_algHom_of_adjoinSimple_hasRoot ha_alg htop (hreal r₁.1 r₁.2)
    exact hempty.false φ
  have hE_not_normal : ¬ Normal ℚ E := by
    intro hNE
    have hsplit_E : ((minpoly ℚ (IntermediateField.AdjoinSimple.gen ℚ (r₁ : L))).map
        (algebraMap ℚ E)).Splits := hNE.splits _
    have hmp_gen : minpoly ℚ (IntermediateField.AdjoinSimple.gen ℚ (r₁ : L)) = p := by
      rw [IntermediateField.minpoly_gen, hr₁_mp]
    rw [hmp_gen] at hsplit_E
    have hcard_E : Fintype.card (p.rootSet E) = 3 := by
      classical
      rw [Polynomial.card_rootSet_eq_natDegree hp_sep hsplit_E, hp_deg]
    have hsub : p.rootSet L ⊆ (E : Set L) := by
      classical
      let f : p.rootSet E → p.rootSet L := fun x ↦ ⟨x.1.1, by
        have hx := (Polynomial.mem_rootSet_of_ne hp_ne).mp x.2
        refine (Polynomial.mem_rootSet_of_ne hp_ne).mpr ?_
        have h1 : aeval (E.val x.1) p = E.val (aeval x.1 p) :=
          Polynomial.aeval_algHom_apply E.val x.1 p
        rw [hx, map_zero] at h1
        exact h1⟩
      have hf_inj : Function.Injective f := fun _ _ h ↦
        Subtype.ext (Subtype.ext (congrArg (fun z : p.rootSet L ↦ z.1) h))
      have hf_surj : Function.Surjective f :=
        ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by rw [hcard_E, hcard_roots]⟩).2
      intro x hx
      obtain ⟨y, hy⟩ := hf_surj ⟨x, hx⟩
      have hxy : (y.1 : L) = x := congrArg (fun z : p.rootSet L ↦ z.1) hy
      exact hxy ▸ y.1.2
    have htop_le : (⊤ : IntermediateField ℚ L) ≤ E := by
      rw [← hadj_top]
      exact IntermediateField.adjoin_le_iff.mpr hsub
    exact hE_ne_top (top_le_iff.mp htop_le)
  have hE_not_norm_sub : ¬ E.fixingSubgroup.Normal := fun hHN ↦
    hE_not_normal ((normal_intermediateField_iff_fixingSubgroup_normal E).mpr hHN)
  have hr₂_not_E : (r₂ : L) ∉ E := by
    intro hr₂E
    have hthird_mem : -(r₁ : L) - (r₂ : L) ∈ E := by
      exact E.sub_mem (E.neg_mem (IntermediateField.mem_adjoin_simple_self ℚ r₁.1)) hr₂E
    have hsub : p.rootSet L ⊆ (E : Set L) := by
      intro x hx
      have hx3 : x ^ 3 = 2 := by
        have h := (Polynomial.mem_rootSet_of_ne hp_ne).mp hx
        simpa [p, sub_eq_zero] using h
      have hr1_3 : (r₁ : L) ^ 3 = 2 := by
        simpa [p, sub_eq_zero] using hr₁_root
      have hr2_3 : (r₂ : L) ^ 3 = 2 := by
        simpa [p, sub_eq_zero] using hr₂_root
      have hfac : (x - r₁.1) * (x - r₂.1) * (x + r₁.1 + r₂.1) = 0 := by
        have h1 : (r₂.1 - r₁.1) * (r₂.1 ^ 2 + r₂.1 * r₁.1 + r₁.1 ^ 2) = 0 := by
          have : r₂.1 ^ 3 - r₁.1 ^ 3 = 0 := by rw [hr2_3, hr1_3, sub_self]
          linear_combination this
        have hsum : r₂.1 ^ 2 + r₂.1 * r₁.1 + r₁.1 ^ 2 = 0 :=
          (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hr₁_ne_r₂.symm)
        have h2 : (x - r₁.1) * (x - r₂.1) * (x + r₁.1 + r₂.1) =
            (x ^ 3 - r₁.1 ^ 3) - (x - r₁.1) * (r₂.1 ^ 2 + r₂.1 * r₁.1 + r₁.1 ^ 2) := by ring
        rw [h2, hx3, hr1_3, hsum]
        ring
      rcases mul_eq_zero.mp hfac with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1 | h2
        · rw [sub_eq_zero.mp h1]
          exact IntermediateField.mem_adjoin_simple_self ℚ r₁.1
        · rw [sub_eq_zero.mp h2]
          exact hr₂E
      · have hx_eq : x = -(r₁ : L) - (r₂ : L) := by linear_combination h3
        exact hx_eq ▸ hthird_mem
    have htop_le : (⊤ : IntermediateField ℚ L) ≤ E := by
      rw [← hadj_top]
      exact IntermediateField.adjoin_le_iff.mpr hsub
    exact hE_ne_top (top_le_iff.mp htop_le)
  have hE_r₂_top : (E⟮(r₂ : L)⟯.restrictScalars ℚ) = ⊤ := by
    refine top_le_iff.mp ?_
    rw [← hadj_top]
    refine IntermediateField.adjoin_le_iff.mpr fun x hx ↦ ?_
    have hr1_mem : (r₁ : L) ∈ E⟮(r₂ : L)⟯ :=
      IntermediateField.algebraMap_mem E⟮(r₂ : L)⟯
        ⟨r₁.1, IntermediateField.mem_adjoin_simple_self ℚ r₁.1⟩
    have hr2_mem : (r₂ : L) ∈ E⟮(r₂ : L)⟯ := IntermediateField.mem_adjoin_simple_self E r₂.1
    have hx3 : x ^ 3 = 2 := by
      have h := (Polynomial.mem_rootSet_of_ne hp_ne).mp hx
      simpa [p, sub_eq_zero] using h
    have hr1_3 : (r₁ : L) ^ 3 = 2 := by simpa [p, sub_eq_zero] using hr₁_root
    have hr2_3 : (r₂ : L) ^ 3 = 2 := by simpa [p, sub_eq_zero] using hr₂_root
    have h1 : (r₂.1 - r₁.1) * (r₂.1 ^ 2 + r₂.1 * r₁.1 + r₁.1 ^ 2) = 0 := by
      have : r₂.1 ^ 3 - r₁.1 ^ 3 = 0 := by rw [hr2_3, hr1_3, sub_self]
      linear_combination this
    have hsum : r₂.1 ^ 2 + r₂.1 * r₁.1 + r₁.1 ^ 2 = 0 :=
      (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hr₁_ne_r₂.symm)
    have hfac : (x - r₁.1) * (x - r₂.1) * (x + r₁.1 + r₂.1) = 0 := by
      have h2 : (x - r₁.1) * (x - r₂.1) * (x + r₁.1 + r₂.1) =
          (x ^ 3 - r₁.1 ^ 3) - (x - r₁.1) * (r₂.1 ^ 2 + r₂.1 * r₁.1 + r₁.1 ^ 2) := by ring
      rw [h2, hx3, hr1_3, hsum]
      ring
    rcases mul_eq_zero.mp hfac with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1' | h2'
      · rw [sub_eq_zero.mp h1']; exact hr1_mem
      · rw [sub_eq_zero.mp h2']; exact hr2_mem
    · have hx_eq : x = -(r₁ : L) - (r₂ : L) := by linear_combination h3
      rw [hx_eq]
      exact E⟮(r₂ : L)⟯.sub_mem (E⟮(r₂ : L)⟯.neg_mem hr1_mem) hr2_mem
  have hEL_deg : Module.finrank E L = 2 := by
    have hEr₂_deg : Module.finrank E E⟮(r₂ : L)⟯ = 2 := by
      have hr₂_int : IsIntegral E (r₂ : L) :=
        (Algebra.IsIntegral.isIntegral (R := ℚ) (r₂ : L)).tower_top
      rw [IntermediateField.adjoin.finrank hr₂_int]
      have hdeg_gt1 : 1 < (minpoly E (r₂ : L)).natDegree := by
        have hpos : 0 < (minpoly E (r₂ : L)).natDegree :=
          minpoly.natDegree_pos hr₂_int
        have hne1 : (minpoly E (r₂ : L)).natDegree ≠ 1 := by
          intro h1
          have hfin1 : Module.finrank E E⟮(r₂ : L)⟯ = 1 := by
            rw [IntermediateField.adjoin.finrank hr₂_int, h1]
          have hbot := IntermediateField.finrank_eq_one_iff.mp hfin1
          have hmem : (r₂ : L) ∈ (⊥ : IntermediateField E L) :=
            hbot ▸ IntermediateField.mem_adjoin_simple_self E r₂.1
          obtain ⟨e, he⟩ := IntermediateField.mem_bot.mp hmem
          exact hr₂_not_E (he ▸ e.2)
        omega
      let r1E : E := ⟨r₁.1, IntermediateField.mem_adjoin_simple_self ℚ r₁.1⟩
      let q : E[X] := X ^ 2 + C r1E * X + C (r1E ^ 2)
      have hq_monic : q.Monic := by
        have hdeg_lt : (C r1E * X + C (r1E ^ 2)).degree < (X ^ 2 : E[X]).degree := by
          have h1 : (C r1E * X : E[X]).degree ≤ 1 := by
            calc
              (C r1E * X : E[X]).degree ≤ (C r1E).degree + X.degree := Polynomial.degree_mul_le _ _
              _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le (by simp)
              _ = 1 := by norm_num
          have h2 : (C (r1E ^ 2) : E[X]).degree ≤ 0 := Polynomial.degree_C_le
          have h3 : (C r1E * X + C (r1E ^ 2) : E[X]).degree ≤ 1 :=
            (Polynomial.degree_add_le _ _).trans (max_le h1 (h2.trans (by decide)))
          exact lt_of_le_of_lt h3 (by simp)
        simpa [q, add_assoc] using (Polynomial.monic_X_pow 2).add_of_left hdeg_lt
      have hq_deg : q.natDegree = 2 := by
        have hdeg_lt : (C r1E * X + C (r1E ^ 2)).natDegree < (X ^ 2 : E[X]).natDegree := by
          have h1 : (C r1E * X : E[X]).natDegree ≤ 1 := by
            calc
              (C r1E * X : E[X]).natDegree ≤ (C r1E).natDegree + X.natDegree :=
                Polynomial.natDegree_mul_le
              _ = 1 := by simp
          have h2 : (C (r1E ^ 2) : E[X]).natDegree = 0 := Polynomial.natDegree_C _
          have h3 : (C r1E * X + C (r1E ^ 2) : E[X]).natDegree ≤ 1 :=
            (Polynomial.natDegree_add_le _ _).trans (by omega)
          rw [Polynomial.natDegree_X_pow]
          omega
        simpa [q, add_assoc] using
          (Polynomial.natDegree_add_eq_left_of_natDegree_lt hdeg_lt).trans
            (Polynomial.natDegree_X_pow 2)
      have hq_eval : aeval (r₂ : L) q = 0 := by
        have hr1_3 : (r₁ : L) ^ 3 = 2 := by simpa [p, sub_eq_zero] using hr₁_root
        have hr2_3 : (r₂ : L) ^ 3 = 2 := by simpa [p, sub_eq_zero] using hr₂_root
        have h1 : (r₂.1 - r₁.1) * (r₂.1 ^ 2 + r₁.1 * r₂.1 + r₁.1 ^ 2) = 0 := by
          have : r₂.1 ^ 3 - r₁.1 ^ 3 = 0 := by rw [hr2_3, hr1_3, sub_self]
          linear_combination this
        have hsum : r₂.1 ^ 2 + r₁.1 * r₂.1 + r₁.1 ^ 2 = 0 :=
          (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hr₁_ne_r₂.symm)
        simpa [q, r1E] using hsum
      have hdvd : minpoly E (r₂ : L) ∣ q := minpoly.dvd E (r₂ : L) hq_eval
      have hdeg_le : (minpoly E (r₂ : L)).natDegree ≤ 2 :=
        hq_deg ▸ Polynomial.natDegree_le_of_dvd hdvd hq_monic.ne_zero
      omega
    have htop_E : E⟮(r₂ : L)⟯ = ⊤ := eq_top_iff.mpr fun x _ ↦
      show x ∈ E⟮(r₂ : L)⟯.restrictScalars ℚ from hE_r₂_top ▸ IntermediateField.mem_top
    have heq := LinearEquiv.finrank_eq
      ((IntermediateField.equivOfEq htop_E).trans IntermediateField.topEquiv).toLinearEquiv
    exact heq.symm.trans hEr₂_deg
  have hL_deg : Module.finrank ℚ L = 6 := by
    have hmul := Module.finrank_mul_finrank ℚ E L
    rw [hE_deg, hEL_deg] at hmul
    exact hmul.symm
  have hord : Nat.card (L ≃ₐ[ℚ] L) = 6 := by
    rw [natCard_galoisGroup_eq_finrank ℚ L, hL_deg]
  have hidx : E.fixingSubgroup.index = 3 := by
    rw [← finrank_eq_index_fixingSubgroup E, hE_deg]
  exact ⟨hfd, hG, hL_deg, hord, E, hE_deg, hidx, hE_not_norm_sub⟩

end Witness

end Papers.arxiv_2211_07508
