module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Hu, Dieter van Melkebeek, Andrew
   Morgan, "Polynomial Identity Testing via Evaluation of Rational Functions", arXiv:2211.01062,
   https://arxiv.org/abs/2211.01062, DOI: https://doi.org/10.4086/toc.2024.v020a001. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_01062.SimplicialEVC

import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Simplicial Characterization of RFE Vanishing Ideals

This module formalizes `vanideal_char_multilinear` (`thm.vanideal-char.multilinear`),
`vanideal_char_base` (`thm.vanideal-char.base`), and `vanideal_char_base_lift`
(`thm.vanideal-char.base-lift`) from Section 8 (`s.simplicial-repr.tex`).
-/

public section

open scoped Polynomial BigOperators Matrix

namespace Papers.arxiv_2211_01062

open Finset MvPolynomial

section SimplicialChar

variable {F : Type*} [Field F] {n : ℕ}

private theorem finsupp_degree_eq_weight {σ : Type*} (m : σ →₀ ℕ) :
    m.degree = Finsupp.weight 1 m := by
  simp [Finsupp.degree_apply, Finsupp.weight_apply, Finsupp.sum]

private theorem finsupp_degree_add {σ : Type*} (m₁ m₂ : σ →₀ ℕ) :
    (m₁ + m₂).degree = m₁.degree + m₂.degree := by
  simp [finsupp_degree_eq_weight, map_add]

private theorem orientedSimplex_comp_finCongr {m₁ m₂ : ℕ} (h : m₁ = m₂)
    (idx : Fin m₂ → Fin n) :
    (orientedSimplex F idx : ExteriorAlgebra F (Fin n → F)) =
      (orientedSimplex F (idx ∘ finCongr h) : ExteriorAlgebra F (Fin n → F)) := by
  rw [orientedSimplex_coe, orientedSimplex_coe]
  congr 1
  refine List.ext_get (by simp [h]) fun k h1 h2 => ?_
  simp only [List.get_eq_getElem, List.getElem_ofFn, Function.comp_apply]
  rfl

private theorem iterPolyBoundary_simplicialEncode_mem (a : Fin n → F) {l Δ : ℕ}
    (p : MvPolynomial (Fin n) F) (ws : Fin Δ → F[X]) :
    iterPolyBoundary F a (List.ofFn ws)
      (simplicialEncode a (l + Δ) p : ExteriorAlgebra F (Fin n → F)) ∈ ⋀[F]^l (Fin n → F) := by
  simp only [simplicialEncode_apply, Submodule.coe_sum,
    SetLike.val_smul, map_sum, map_smul]
  refine Submodule.sum_mem _ fun S _ => Submodule.smul_mem _ _ ?_
  rw [simplexBasis_apply, orientedSimplex_comp_finCongr (Nat.add_comm Δ l),
    iterPolyBoundary_orientedSimplex]
  refine Submodule.sum_mem _ fun K _ => ?_
  split_ifs
  · exact Submodule.smul_mem _ _ (orientedSimplex F _).2
  · exact Submodule.zero_mem _

/-- Key coordinate identity relating the `L`-coordinate of `∂_{w_0 ∧ ⋯ ∧ w_{Δ-1}}(ρ⁻¹(p))` to the
determinant of `(w_u(a_t))` over `Δ`-element subsets `T ⊆ Lᶜ`. -/
private theorem coeff_iterPolyBoundary_simplicialEncode {a : Fin n → F} (ha : Function.Injective a)
    {l Δ : ℕ} (p : MvPolynomial (Fin n) F) (ws : Fin Δ → F[X])
    (L : Set.powersetCard (Fin n) l) :
    let η := simplicialEncode a (l + Δ) p
    let bdry : SimplexSpace F n l :=
      ⟨iterPolyBoundary F a (List.ofFn ws) (η : ExteriorAlgebra F (Fin n → F)),
        iterPolyBoundary_simplicialEncode_mem a p ws⟩
    (simplexBasis F n l).repr bdry L =
      (vdet a (fun r => Set.powersetCard.ofFinEmbEquiv.symm L r))⁻¹ *
        ∑ T ∈ L.1ᶜ.powersetCard Δ,
          if hT : T.card = Δ then
            p.coeff (monoOfFinset (T ∪ L.1)) *
              ((Matrix.of fun u v : Fin Δ => (ws u).eval (a (T.orderEmbOfFin hT v))).det /
                (vdet a (T.orderEmbOfFin hT) *
                  ∏ t ∈ T, ∏ j ∈ L.1, (a t - a j)))
          else 0 := by
  classical
  intro η bdry
  let b := simplexBasis F n l
  -- Expand `η` over `S : Set.powersetCard (Fin n) (l + Δ)`.
  have hbdry_exp : bdry =
      ∑ S : Set.powersetCard (Fin n) (l + Δ),
        (p.coeff (monoOfFinset S.1) /
          vdet a (fun r => Set.powersetCard.ofFinEmbEquiv.symm S r)) •
          ∑ K ∈ (Finset.univ : Finset (Fin (Δ + l))).powersetCard Δ,
            if hK : K.card = Δ then
              let hKc : Kᶜ.card = l := by
                have := Finset.card_compl K; rw [Fintype.card_fin, hK] at this; omega
              let fS : Fin (Δ + l) → Fin n :=
                (fun r => Set.powersetCard.ofFinEmbEquiv.symm S r) ∘ finCongr (Nat.add_comm Δ l)
              ((Equiv.Perm.sign (finSubsetShuffle K hK) : F) *
                (Matrix.of fun u v : Fin Δ => (ws u).eval (a (fS (K.orderEmbOfFin hK v)))).det) •
                orientedSimplex F (fS ∘ Kᶜ.orderEmbOfFin hKc)
            else 0 := by
    apply Subtype.ext
    simp only [bdry, η, simplicialEncode_apply, Submodule.coe_sum,
      SetLike.val_smul, map_sum, map_smul]
    refine Finset.sum_congr rfl fun S _ => ?_
    congr 1
    rw [simplexBasis_apply, orientedSimplex_comp_finCongr (Nat.add_comm Δ l),
      iterPolyBoundary_orientedSimplex]
    refine Finset.sum_congr rfl fun K _ => ?_
    split_ifs <;> simp [SetLike.val_smul]
  rw [hbdry_exp, map_sum, finsupp_finset_sum_apply]
  have hpush : ∀ S : Set.powersetCard (Fin n) (l + Δ),
      b.repr ((p.coeff (monoOfFinset S.1) /
        vdet a (fun r => Set.powersetCard.ofFinEmbEquiv.symm S r)) •
        ∑ K ∈ (Finset.univ : Finset (Fin (Δ + l))).powersetCard Δ,
          if hK : K.card = Δ then
            let hKc : Kᶜ.card = l := by
              have := Finset.card_compl K; rw [Fintype.card_fin, hK] at this; omega
            let fS : Fin (Δ + l) → Fin n :=
              (fun r => Set.powersetCard.ofFinEmbEquiv.symm S r) ∘ finCongr (Nat.add_comm Δ l)
            ((Equiv.Perm.sign (finSubsetShuffle K hK) : F) *
              (Matrix.of fun u v : Fin Δ => (ws u).eval (a (fS (K.orderEmbOfFin hK v)))).det) •
              orientedSimplex F (fS ∘ Kᶜ.orderEmbOfFin hKc)
          else 0) L =
      (p.coeff (monoOfFinset S.1) /
        vdet a (fun r => Set.powersetCard.ofFinEmbEquiv.symm S r)) *
      ∑ K ∈ (Finset.univ : Finset (Fin (Δ + l))).powersetCard Δ,
        if hK : K.card = Δ then
          let hKc : Kᶜ.card = l := by
            have := Finset.card_compl K; rw [Fintype.card_fin, hK] at this; omega
          let fS : Fin (Δ + l) → Fin n :=
            (fun r => Set.powersetCard.ofFinEmbEquiv.symm S r) ∘ finCongr (Nat.add_comm Δ l)
          ((Equiv.Perm.sign (finSubsetShuffle K hK) : F) *
            (Matrix.of fun u v : Fin Δ => (ws u).eval (a (fS (K.orderEmbOfFin hK v)))).det) *
            b.repr (orientedSimplex F (fS ∘ Kᶜ.orderEmbOfFin hKc)) L
        else 0 := fun S => by
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, map_sum, finsupp_finset_sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun K _ => ?_
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun S _ => hpush S]
  -- For each `S` and `K` (`|K| = Δ`), `b.repr (orientedSimplex F (fS ∘ f_{Kᶜ})) L` is `1` iff
  -- `Kᶜ` maps onto `L.1` (since `fS ∘ f_{Kᶜ}` is strictly monotone!) and `0` otherwise!
  have hrepr_term : ∀ (S : Set.powersetCard (Fin n) (l + Δ))
      (K : Finset (Fin (Δ + l))) (hK : K.card = Δ) (hKc : Kᶜ.card = l),
      let fS : Fin (Δ + l) → Fin n :=
        (fun r => Set.powersetCard.ofFinEmbEquiv.symm S r) ∘ finCongr (Nat.add_comm Δ l)
      b.repr (orientedSimplex F (fS ∘ Kᶜ.orderEmbOfFin hKc)) L =
        if Kᶜ.image fS = L.1 then 1 else 0 := fun S K hK hKc => by
    intro fS
    have hcongr_mono : StrictMono (finCongr (Nat.add_comm Δ l)) := fun _ _ h => h
    have hmono : StrictMono (fS ∘ Kᶜ.orderEmbOfFin hKc) :=
      ((Set.powersetCard.ofFinEmbEquiv.symm S).strictMono.comp hcongr_mono).comp
        (Kᶜ.orderEmbOfFin hKc).strictMono
    let L' : Set.powersetCard (Fin n) l :=
      ⟨Kᶜ.image fS, by
        change (Kᶜ.image fS).card = l
        rw [Finset.card_image_of_injective _
          ((Set.powersetCard.ofFinEmbEquiv.symm S).injective.comp
            (finCongr (Nat.add_comm Δ l)).injective), hKc]⟩
    have hf_eq : fS ∘ Kᶜ.orderEmbOfFin hKc =
        (fun r => Set.powersetCard.ofFinEmbEquiv.symm L' r) := by
      apply (StrictMono.range_inj_of_wellFoundedLT hmono
        (Set.powersetCard.ofFinEmbEquiv.symm L').strictMono).mp
      ext x
      rw [Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem]
      change x ∈ Set.range (fS ∘ Kᶜ.orderEmbOfFin hKc) ↔ x ∈ Kᶜ.image fS
      simp only [Set.mem_range, Function.comp_apply, Finset.mem_image]
      constructor
      · rintro ⟨v, rfl⟩; exact ⟨Kᶜ.orderEmbOfFin hKc v, Kᶜ.orderEmbOfFin_mem hKc v, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        have hy' : y ∈ ((Kᶜ : Finset _) : Set _) := Finset.mem_coe.mpr hy
        rw [← Finset.range_orderEmbOfFin Kᶜ hKc] at hy'
        obtain ⟨v, rfl⟩ := hy'
        exact ⟨v, rfl⟩
    rw [hf_eq, ← simplexBasis_apply F L', Module.Basis.repr_self, Finsupp.single_apply]
    by_cases heq : Kᶜ.image fS = L.1
    · rw [ite_eq_left (Subtype.ext heq), ite_eq_left heq]
    · rw [ite_eq_right (fun h => heq (congrArg Subtype.val h)), ite_eq_right heq]
  -- Simplify each `S` sum: nonzero only when `L.1 ⊆ S.1`, in which case a unique `K` (image `T =
  -- S.1 \ L.1`) survives!
  rw [Finset.mul_sum]
  -- Reindex `T ∈ L.1ᶜ.powersetCard Δ` ↔ `S = T ∪ L.1`!
  have hS_contrib : ∀ S : Set.powersetCard (Fin n) (l + Δ),
      (p.coeff (monoOfFinset S.1) /
        vdet a (fun r => Set.powersetCard.ofFinEmbEquiv.symm S r)) *
      (∑ K ∈ (Finset.univ : Finset (Fin (Δ + l))).powersetCard Δ,
        if hK : K.card = Δ then
          let hKc : Kᶜ.card = l := by
            have := Finset.card_compl K; rw [Fintype.card_fin, hK] at this; omega
          let fS : Fin (Δ + l) → Fin n :=
            (fun r => Set.powersetCard.ofFinEmbEquiv.symm S r) ∘ finCongr (Nat.add_comm Δ l)
          ((Equiv.Perm.sign (finSubsetShuffle K hK) : F) *
            (Matrix.of fun u v : Fin Δ => (ws u).eval (a (fS (K.orderEmbOfFin hK v)))).det) *
            b.repr (orientedSimplex F (fS ∘ Kᶜ.orderEmbOfFin hKc)) L
        else 0) =
      if hsub : L.1 ⊆ S.1 then
        let T := S.1 \ L.1
        have hT : T.card = Δ := by
          rw [Finset.card_sdiff_of_subset hsub, S.2,
            L.2]; omega
        (vdet a (fun r => Set.powersetCard.ofFinEmbEquiv.symm L r))⁻¹ *
          (p.coeff (monoOfFinset S.1) *
            ((Matrix.of fun u v : Fin Δ => (ws u).eval (a (T.orderEmbOfFin hT v))).det /
              (vdet a (T.orderEmbOfFin hT) * ∏ t ∈ T, ∏ j ∈ L.1, (a t - a j))))
      else 0 := fun S => by
    let fS : Fin (Δ + l) → Fin n :=
      (fun r => Set.powersetCard.ofFinEmbEquiv.symm S r) ∘ finCongr (Nat.add_comm Δ l)
    have hfS_inj : Function.Injective fS :=
      (Set.powersetCard.ofFinEmbEquiv.symm S).injective.comp (finCongr _).injective
    have hfS_mono : StrictMono fS :=
      (Set.powersetCard.ofFinEmbEquiv.symm S).strictMono.comp (fun _ _ h => h)
    have hfS_range : Finset.univ.image fS = S.1 := by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      have hmem := Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem S x
      simp only [Set.mem_range] at hmem
      change (∃ r, fS r = x) ↔ x ∈ S
      rw [← hmem]
      exact ⟨fun ⟨r, hr⟩ => ⟨finCongr (Nat.add_comm Δ l) r, hr⟩,
        fun ⟨r, hr⟩ => ⟨(finCongr (Nat.add_comm Δ l)).symm r, by simpa [fS] using hr⟩⟩
    by_cases hsub : L.1 ⊆ S.1
    · rw [dite_eq_left hsub]
      let T : Finset (Fin n) := S.1 \ L.1
      have hT : T.card = Δ := by
        rw [Finset.card_sdiff_of_subset hsub, S.2,
          L.2]; omega
      let K0 : Finset (Fin (Δ + l)) := Finset.univ.filter fun r => fS r ∈ T
      have hK0_img : K0.image fS = T := by
        ext x; simp only [K0, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨r, hr, rfl⟩; exact hr
        · intro hxT
          have hxS : x ∈ S.1 := (Finset.mem_sdiff.mp hxT).1
          rw [← hfS_range] at hxS
          obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hxS
          exact ⟨r, hxT, rfl⟩
      have hK0c_img : K0ᶜ.image fS = L.1 := by
        ext x; simp only [K0, Finset.mem_image, Finset.mem_compl, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨r, hr, rfl⟩
          have hrS : fS r ∈ S.1 := hfS_range ▸ Finset.mem_image_of_mem fS (Finset.mem_univ r)
          by_contra hxL
          exact hr (Finset.mem_sdiff.mpr ⟨hrS, hxL⟩)
        · intro hxL
          have hxS : x ∈ S.1 := hsub hxL
          rw [← hfS_range] at hxS
          obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hxS
          exact ⟨r, fun h => (Finset.mem_sdiff.mp h).2 hxL, rfl⟩
      have hK0_card : K0.card = Δ := by
        rw [← Finset.card_image_of_injective K0 hfS_inj, hK0_img, hT]
      have hK0c_card : K0ᶜ.card = l := by
        have := Finset.card_compl K0; rw [Fintype.card_fin, hK0_card] at this; omega
      rw [Finset.sum_eq_single K0]
      · rw [dite_eq_left hK0_card]
        dsimp only
        rw [hrepr_term S K0 hK0_card hK0c_card, ite_eq_left hK0c_img, mul_one]
        -- Relate `fS ∘ K0.orderEmbOfFin = T.orderEmbOfFin` and `fS ∘ K0ᶜ.orderEmbOfFin = L`!
        have hfK0 : fS ∘ K0.orderEmbOfFin hK0_card = T.orderEmbOfFin hT := by
          apply (StrictMono.range_inj_of_wellFoundedLT
            (hfS_mono.comp (K0.orderEmbOfFin hK0_card).strictMono)
            (T.orderEmbOfFin hT).strictMono).mp
          ext x
          simp only [Set.mem_range, Function.comp_apply, Finset.range_orderEmbOfFin, Finset.mem_coe]
          rw [← hK0_img, Finset.mem_image]
          constructor
          · rintro ⟨v, rfl⟩; exact ⟨K0.orderEmbOfFin hK0_card v, K0.orderEmbOfFin_mem hK0_card v,
            rfl⟩
          · rintro ⟨y, hy, rfl⟩
            have hy' : y ∈ (K0 : Set _) := Finset.mem_coe.mpr hy
            rw [← Finset.range_orderEmbOfFin K0 hK0_card] at hy'
            obtain ⟨v, rfl⟩ := hy'; exact ⟨v, rfl⟩
        have hfK0c : fS ∘ K0ᶜ.orderEmbOfFin hK0c_card =
            (fun r => Set.powersetCard.ofFinEmbEquiv.symm L r) := by
          apply (StrictMono.range_inj_of_wellFoundedLT
            (hfS_mono.comp (K0ᶜ.orderEmbOfFin hK0c_card).strictMono)
            (Set.powersetCard.ofFinEmbEquiv.symm L).strictMono).mp
          ext x
          rw [Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem]
          change x ∈ Set.range (fS ∘ K0ᶜ.orderEmbOfFin hK0c_card) ↔ x ∈ L.1
          simp only [Set.mem_range, Function.comp_apply]
          rw [← hK0c_img, Finset.mem_image]
          constructor
          · rintro ⟨v, rfl⟩; exact ⟨K0ᶜ.orderEmbOfFin hK0c_card v,
            K0ᶜ.orderEmbOfFin_mem hK0c_card v, rfl⟩
          · rintro ⟨y, hy, rfl⟩
            have hy' : y ∈ ((K0ᶜ : Finset _) : Set _) := Finset.mem_coe.mpr hy
            rw [← Finset.range_orderEmbOfFin K0ᶜ hK0c_card] at hy'
            obtain ⟨v, rfl⟩ := hy'; exact ⟨v, rfl⟩
        -- Vandermonde identity: `sign(σ_K0) * vdet fS = vdet (T ++ L) = vdet T * vdet L * ∏ t ∈ T,
        -- ∏ j ∈ L, (a t - a j)`!
        have hvdet_S : vdet a (fun r => Set.powersetCard.ofFinEmbEquiv.symm S r) = vdet a fS :=
          (vdet_comp_finCongr a (fun r => Set.powersetCard.ofFinEmbEquiv.symm S r)
            (Nat.add_comm Δ l)).symm
        have hvdet_fac :
            (Equiv.Perm.sign (finSubsetShuffle K0 hK0_card) : F) * vdet a fS =
              vdet a (T.orderEmbOfFin hT) *
              vdet a (fun r => Set.powersetCard.ofFinEmbEquiv.symm L r) *
              ∏ t ∈ T, ∏ j ∈ L.1, (a t - a j) := by
          have hcomp_app : fS ∘ finSubsetShuffle K0 hK0_card =
              Fin.append (T.orderEmbOfFin hT) (fun r => Set.powersetCard.ofFinEmbEquiv.symm L r)
                := by
            funext x
            refine Fin.addCases (fun u => ?_) (fun v => ?_) x
            · simp only [Function.comp_apply, finSubsetShuffle_castAdd, Fin.append_left]
              exact congrFun hfK0 u
            · simp only [Function.comp_apply, finSubsetShuffle_natAdd K0 hK0_card hK0c_card,
                Fin.append_right]
              exact congrFun hfK0c v
          rw [← vdet_comp_perm a fS (finSubsetShuffle K0 hK0_card), hcomp_app, vdet_append]
          congr 1
          refine Finset.prod_bij (fun u _ => T.orderEmbOfFin hT u)
            (fun u _ => T.orderEmbOfFin_mem hT u)
            (fun _ _ _ _ h => (T.orderEmbOfFin hT).injective h)
            (fun t ht => by
              have ht' : t ∈ (T : Set _) := Finset.mem_coe.mpr ht
              rw [← Finset.range_orderEmbOfFin T hT] at ht'
              obtain ⟨u, hu⟩ := ht'; exact ⟨u, Finset.mem_univ u, hu⟩)
            fun u _ => ?_
          refine Finset.prod_bij (fun v _ => Set.powersetCard.ofFinEmbEquiv.symm L v)
            (fun v _ => Finset.mem_coe.mp
              ((Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem L _).mp ⟨v, rfl⟩))
            (fun _ _ _ _ h => (Set.powersetCard.ofFinEmbEquiv.symm L).injective h)
            (fun j hj => by
              obtain ⟨v, hv⟩ :=
                (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem L j).mpr
                  (Finset.mem_coe.mpr hj)
              exact ⟨v, Finset.mem_univ v, hv⟩)
            fun _ _ => rfl
        have hne_S : vdet a fS ≠ 0 := vdet_ne_zero ha hfS_inj
        have hne_L : vdet a (fun r => Set.powersetCard.ofFinEmbEquiv.symm L r) ≠ 0 :=
          vdet_ne_zero ha (Set.powersetCard.ofFinEmbEquiv.symm L).injective
        have hne_T : vdet a (T.orderEmbOfFin hT) ≠ 0 :=
          vdet_ne_zero ha (T.orderEmbOfFin hT).injective
        have hne_cross : (∏ t ∈ T, ∏ j ∈ L.1, (a t - a j)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun t ht => Finset.prod_ne_zero_iff.mpr fun j hj =>
            sub_ne_zero.mpr fun heq => (Finset.mem_sdiff.mp ht).2 (ha heq ▸ hj)
        have hsq : ((Equiv.Perm.sign (finSubsetShuffle K0 hK0_card) : ℤ) : F) *
            ((Equiv.Perm.sign (finSubsetShuffle K0 hK0_card) : ℤ) : F) = 1 := by
          have h1 : (Equiv.Perm.sign (finSubsetShuffle K0 hK0_card) : ℤ) *
              (Equiv.Perm.sign (finSubsetShuffle K0 hK0_card) : ℤ) = 1 := by
            rw [← Units.val_mul, Int.units_mul_self]; rfl
          have h2 := congrArg (Int.cast (R := F)) h1
          simpa only [Int.cast_mul, Int.cast_one] using h2
        have hmat_eq :
            (Matrix.of fun u v : Fin Δ => (ws u).eval (a (fS (K0.orderEmbOfFin hK0_card v)))) =
            Matrix.of fun u v : Fin Δ => (ws u).eval (a (T.orderEmbOfFin hT v)) := by
          ext u v; exact congrArg (fun x => (ws u).eval (a x)) (congrFun hfK0 v)
        have hfac' : (vdet a (T.orderEmbOfFin hT) *
            vdet a (fun r => Set.powersetCard.ofFinEmbEquiv.symm L r) *
            ∏ t ∈ T, ∏ j ∈ L.1, (a t - a j)) *
            (Equiv.Perm.sign (finSubsetShuffle K0 hK0_card) : F) = vdet a fS := by
          rw [← hvdet_fac]
          calc ((Equiv.Perm.sign (finSubsetShuffle K0 hK0_card) : F) * vdet a fS) *
                (Equiv.Perm.sign (finSubsetShuffle K0 hK0_card) : F)
              = (((Equiv.Perm.sign (finSubsetShuffle K0 hK0_card) : ℤ) : F) *
                  ((Equiv.Perm.sign (finSubsetShuffle K0 hK0_card) : ℤ) : F)) * vdet a fS := by
                ring
            _ = vdet a fS := by rw [hsq, one_mul]
        have hdiv : (Equiv.Perm.sign (finSubsetShuffle K0 hK0_card) : F) / vdet a fS =
            (vdet a (fun r => Set.powersetCard.ofFinEmbEquiv.symm L r))⁻¹ *
              (vdet a (T.orderEmbOfFin hT) * ∏ t ∈ T, ∏ j ∈ L.1, (a t - a j))⁻¹ := by
          rw [div_eq_iff hne_S, ← hfac']
          field_simp [hne_L, hne_T, hne_cross]
        rw [hvdet_S, hmat_eq]
        change (p.coeff (monoOfFinset S.1) / vdet a fS) *
            ((Equiv.Perm.sign (finSubsetShuffle K0 hK0_card) : F) *
              (Matrix.of fun u v : Fin Δ => (ws u).eval (a (T.orderEmbOfFin hT v))).det) =
          (vdet a (fun r => Set.powersetCard.ofFinEmbEquiv.symm L r))⁻¹ *
            (p.coeff (monoOfFinset S.1) *
              ((Matrix.of fun u v : Fin Δ => (ws u).eval (a (T.orderEmbOfFin hT v))).det /
                (vdet a (T.orderEmbOfFin hT) * ∏ t ∈ T, ∏ j ∈ L.1, (a t - a j))))
        calc (p.coeff (monoOfFinset S.1) / vdet a fS) *
              ((Equiv.Perm.sign (finSubsetShuffle K0 hK0_card) : F) *
                (Matrix.of fun u v : Fin Δ => (ws u).eval (a (T.orderEmbOfFin hT v))).det)
            = p.coeff (monoOfFinset S.1) *
                (Matrix.of fun u v : Fin Δ => (ws u).eval (a (T.orderEmbOfFin hT v))).det *
                ((Equiv.Perm.sign (finSubsetShuffle K0 hK0_card) : F) / vdet a fS) := by
              rw [div_eq_mul_inv, div_eq_mul_inv]; ring
          _ = p.coeff (monoOfFinset S.1) *
                (Matrix.of fun u v : Fin Δ => (ws u).eval (a (T.orderEmbOfFin hT v))).det *
                ((vdet a (fun r => Set.powersetCard.ofFinEmbEquiv.symm L r))⁻¹ *
                  (vdet a (T.orderEmbOfFin hT) * ∏ t ∈ T, ∏ j ∈ L.1, (a t - a j))⁻¹) := by
              rw [hdiv]
          _ = (vdet a (fun r => Set.powersetCard.ofFinEmbEquiv.symm L r))⁻¹ *
                (p.coeff (monoOfFinset S.1) *
                  ((Matrix.of fun u v : Fin Δ => (ws u).eval (a (T.orderEmbOfFin hT v))).det /
                    (vdet a (T.orderEmbOfFin hT) * ∏ t ∈ T, ∏ j ∈ L.1, (a t - a j)))) := by
              rw [div_eq_mul_inv]; ring
      · intro K hKmem hne
        have hK : K.card = Δ := (Finset.mem_powersetCard.mp hKmem).2
        have hKc : Kᶜ.card = l := by
          have := Finset.card_compl K; rw [Fintype.card_fin, hK] at this; omega
        rw [dite_eq_left hK]
        dsimp only
        rw [hrepr_term S K hK hKc, ite_eq_right, mul_zero]
        intro himg
        apply hne
        exact compl_injective (Finset.image_injective hfS_inj (himg.trans hK0c_img.symm))
      · intro hnot
        exact absurd (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hK0_card⟩) hnot
    · rw [dite_eq_right hsub]
      suffices h0 : (∑ K ∈ (Finset.univ : Finset (Fin (Δ + l))).powersetCard Δ,
        if hK : K.card = Δ then
          let hKc : Kᶜ.card = l := by
            have := Finset.card_compl K; rw [Fintype.card_fin, hK] at this; omega
          ((Equiv.Perm.sign (finSubsetShuffle K hK) : F) *
            (Matrix.of fun u v : Fin Δ => (ws u).eval (a (fS (K.orderEmbOfFin hK v)))).det) *
            b.repr (orientedSimplex F (fS ∘ Kᶜ.orderEmbOfFin hKc)) L
        else 0) = 0 by rw [h0, mul_zero]
      refine Finset.sum_eq_zero fun K hKmem => ?_
      have hK : K.card = Δ := (Finset.mem_powersetCard.mp hKmem).2
      have hKc : Kᶜ.card = l := by
        have := Finset.card_compl K; rw [Fintype.card_fin, hK] at this; omega
      rw [dite_eq_left hK]
      dsimp only
      rw [hrepr_term S K hK hKc, ite_eq_right, mul_zero]
      intro himg
      apply hsub
      rw [← himg, ← hfS_range]
      exact Finset.image_subset_image (Finset.subset_univ _)
  simp_rw [hS_contrib]
  rw [← Finset.sum_subset
    (s₁ := Finset.univ.filter fun S : Set.powersetCard (Fin n) (l + Δ) => L.1 ⊆ S.1)
    (Finset.filter_subset _ _)]
  · refine Finset.sum_bij (fun S _ => S.1 \ L.1) ?_ ?_ ?_ ?_
    · intro S hS
      have hsub : L.1 ⊆ S.1 := (Finset.mem_filter.mp hS).2
      rw [Finset.mem_powersetCard]
      refine ⟨fun x hx => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2, ?_⟩
      rw [Finset.card_sdiff_of_subset hsub, S.2, L.2]; omega
    · intro S₁ h₁ S₂ h₂ h
      have hsub₁ : L.1 ⊆ S₁.1 := (Finset.mem_filter.mp h₁).2
      have hsub₂ : L.1 ⊆ S₂.1 := (Finset.mem_filter.mp h₂).2
      exact Subtype.ext (by rw [← Finset.sdiff_union_of_subset hsub₁,
        ← Finset.sdiff_union_of_subset hsub₂, h])
    · intro T hTmem
      obtain ⟨hTsub, hTcard⟩ := Finset.mem_powersetCard.mp hTmem
      have hdisj : Disjoint T L.1 := Finset.disjoint_left.mpr fun x hxT =>
        Finset.mem_compl.mp (hTsub hxT)
      let S : Set.powersetCard (Fin n) (l + Δ) :=
        ⟨T ∪ L.1, by
          change (T ∪ L.1).card = l + Δ
          rw [Finset.card_union_of_disjoint hdisj, hTcard, L.2]; omega⟩
      refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_right⟩, ?_⟩
      exact Finset.union_sdiff_cancel_right hdisj
    · intro S hS
      have hsub : L.1 ⊆ S.1 := (Finset.mem_filter.mp hS).2
      have hT : (S.1 \ L.1).card = Δ := by
        rw [Finset.card_sdiff_of_subset hsub, S.2, L.2]; omega
      rw [dite_eq_left hsub, dite_eq_left hT, Finset.sdiff_union_of_subset hsub]
  · intro S _ hnot
    have hnsub : ¬ L.1 ⊆ S.1 := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    rw [dite_eq_right hnsub]

/-- **Core test-point identity**: choosing `ws_K u (α) = α^{Δ - 1 - u} ∏_{j ∈ K} (α - a_j)`
gives `coeff_L (∂_{ws_K}(ρ⁻¹(p))) = (vdet L)⁻¹ * (∂^L p|_{K←0})(rfeTestPoint a K L)`. -/
private theorem coeff_iterPolyBoundary_testWeights {a : Fin n → F} (ha : Function.Injective a)
    {l Δ : ℕ} {p : MvPolynomial (Fin n) F} (hp_mul : IsMultilinear p) (hp_hom : p.IsHomogeneous (l +
      Δ))
    (K : Finset (Fin n)) (L : Set.powersetCard (Fin n) l) (hKL : Disjoint K L.1) :
    let ws : Fin Δ → F[X] := fun u =>
      Polynomial.X ^ (Δ - 1 - u.1) * ∏ j ∈ K, (Polynomial.X - Polynomial.C (a j))
    let η := simplicialEncode a (l + Δ) p
    let bdry : SimplexSpace F n l :=
      ⟨iterPolyBoundary F a (List.ofFn ws) (η : ExteriorAlgebra F (Fin n → F)), by
        simp only [η, simplicialEncode_apply, Submodule.coe_sum,
          SetLike.val_smul, map_sum, map_smul]
        refine Submodule.sum_mem _ fun S _ => Submodule.smul_mem _ _ ?_
        rw [simplexBasis_apply, orientedSimplex_comp_finCongr (Nat.add_comm Δ l),
          iterPolyBoundary_orientedSimplex]
        refine Submodule.sum_mem _ fun K' _ => ?_
        split_ifs
        · exact Submodule.smul_mem _ _ (orientedSimplex F _).2
        · exact Submodule.zero_mem _⟩
    (simplexBasis F n l).repr bdry L =
      (vdet a (fun r => Set.powersetCard.ofFinEmbEquiv.symm L r))⁻¹ *
        eval (rfeTestPoint a K L.1) (partialZero L.1 K p) := by
  classical
  intro ws η bdry
  rw [coeff_iterPolyBoundary_simplicialEncode ha p ws L]
  congr 1
  -- Evaluate the determinant in each `T`-term:
  have hdet_ws : ∀ (T : Finset (Fin n)) (hT : T.card = Δ),
      (Matrix.of fun u v : Fin Δ => (ws u).eval (a (T.orderEmbOfFin hT v))).det =
        vdet a (T.orderEmbOfFin hT) * ∏ t ∈ T, ∏ j ∈ K, (a t - a j) := fun T hT => by
    let colScale : Fin Δ → F := fun v => ∏ j ∈ K, (a (T.orderEmbOfFin hT v) - a j)
    have hmat : (Matrix.of fun u v : Fin Δ => (ws u).eval (a (T.orderEmbOfFin hT v))) =
        (descVandermonde (a ∘ T.orderEmbOfFin hT))ᵀ * Matrix.diagonal colScale := by
      ext u v
      simp only [Matrix.of_apply, ws, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_C, Matrix.mul_diagonal,
        Matrix.transpose_apply, descVandermonde_apply, Function.comp_apply, Fin.val_rev, colScale]
      simp [Nat.sub_sub, add_comm]
    rw [hmat, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]
    congr 1
    refine Finset.prod_bij (fun v _ => T.orderEmbOfFin hT v)
      (fun v _ => T.orderEmbOfFin_mem hT v)
      (fun _ _ _ _ h => (T.orderEmbOfFin hT).injective h)
      (fun t ht => by
        have ht' : t ∈ (T : Set _) := Finset.mem_coe.mpr ht
        rw [← Finset.range_orderEmbOfFin T hT] at ht'
        obtain ⟨v, hv⟩ := ht'; exact ⟨v, Finset.mem_univ v, hv⟩)
      fun _ _ => rfl
  -- Compute `eval (rfeTestPoint a K L.1) (partialZero L.1 K p)`!
  have hpart_eval :
      eval (rfeTestPoint a K L.1) (partialZero L.1 K p) =
        ∑ T ∈ L.1ᶜ.powersetCard Δ,
          if hT : T.card = Δ then
            p.coeff (monoOfFinset (T ∪ L.1)) *
              ((∏ t ∈ T, ∏ j ∈ K, (a t - a j)) / (∏ t ∈ T, ∏ j ∈ L.1, (a t - a j)))
          else 0 := by
    rw [partialZero_eq_patternCoeff hKL hp_mul, MvPolynomial.eval_eq']
    -- Every monomial `m ∈ (patternCoeff _ p).support` has the form `monoOfFinset T` for `T ⊆ (K ∪
    -- L.1)ᶜ`, `|T| = Δ`!
    have hpat_supp : ∀ m ∈ (patternCoeff (J :=
      K ∪ L.1) (fun j => if j.1 ∈ L.1 then 1 else 0) p).support,
        m = monoOfFinset m.support ∧ m.support ⊆ (K ∪ L.1)ᶜ ∧ m.support.card = Δ ∧
        (patternCoeff (J := K ∪ L.1) (fun j => if j.1 ∈ L.1 then 1 else 0) p).coeff m =
          p.coeff (monoOfFinset (m.support ∪ L.1)) := by
      intro m hm
      rw [MvPolynomial.mem_support_iff, coeff_patternCoeff] at hm
      split_ifs at hm with hzero
      · have hsum_L : (∑ j : ↥(K ∪ L.1), Finsupp.single j.1 (if j.1 ∈ L.1 then 1 else 0)) =
            monoOfFinset L.1 := by
          ext x; rw [finsupp_finset_sum_apply, monoOfFinset_apply]
          by_cases hxL : x ∈ L.1
          · rw [ite_eq_left hxL, Finset.sum_eq_single ⟨x, Finset.mem_union_right K hxL⟩]
            · simp [hxL]
            · intro j _ hj
              have hne : j.1 ≠ x := fun h => hj (Subtype.ext h)
              simp [hne]
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
          · rw [ite_eq_right hxL]
            refine Finset.sum_eq_zero fun j _ => ?_
            by_cases hjL : j.1 ∈ L.1
            · have hne : j.1 ≠ x := fun h => hxL (h ▸ hjL)
              simp [hjL, hne]
            · simp [hjL]
        rw [hsum_L] at hm
        have hsupp : m + monoOfFinset L.1 ∈ p.support := MvPolynomial.mem_support_iff.mpr hm
        have hmul_sum := isMultilinear_iff_support.mp hp_mul _ hsupp
        have hdeg_sum : (m + monoOfFinset L.1).degree = l + Δ := by
          rw [finsupp_degree_eq_weight]; exact hp_hom hm
        have hm_eq : m = monoOfFinset m.support := by
          ext i; rw [monoOfFinset_apply]
          have := hmul_sum i; rw [Finsupp.add_apply] at this
          by_cases h : m i = 0
          · simp [h, Finsupp.mem_support_iff]
          · rw [ite_eq_left (Finsupp.mem_support_iff.mpr h)]; omega
        have hsub : m.support ⊆ (K ∪ L.1)ᶜ := fun i hi =>
          Finset.mem_compl.mpr fun hmem => (Finsupp.mem_support_iff.mp hi) (hzero i hmem)
        have hdisj : Disjoint m.support L.1 := Finset.disjoint_left.mpr fun i hi hiL =>
          (Finset.mem_compl.mp (hsub hi)) (Finset.mem_union_right K hiL)
        have hcard : m.support.card = Δ := by
          rw [finsupp_degree_add, monoOfFinset_degree,
            L.2] at hdeg_sum
          have hmdeg : m.degree = m.support.card := by
            conv_lhs => rw [hm_eq]; exact monoOfFinset_degree _
          omega
        refine ⟨hm_eq, hsub, hcard, ?_⟩
        rw [coeff_patternCoeff, ite_eq_left hzero, hsum_L, monoOfFinset_union_of_disjoint hdisj,
          ← hm_eq]
      · exact absurd rfl hm
    -- Restrict the RHS sum over `T ∈ L.1ᶜ.powersetCard Δ` to `T ⊆ (K ∪ L.1)ᶜ`.
    symm
    rw [← Finset.sum_subset (s₁ := (K ∪ L.1)ᶜ.powersetCard Δ)
      (Finset.powersetCard_mono (Finset.compl_subset_compl.mpr Finset.subset_union_right))]
    · rw [← Finset.sum_subset (s₁ := (patternCoeff (J := K ∪ L.1)
          (fun j => if j.1 ∈ L.1 then 1 else 0) p).support.image Finsupp.support)
        (by
          intro T hT
          obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hT
          have hp' := hpat_supp m hm
          exact Finset.mem_powersetCard.mpr ⟨hp'.2.1, hp'.2.2.1⟩)]
      · refine Finset.sum_bij (fun T hT => monoOfFinset T) ?_ ?_ ?_ ?_
        · intro T hT
          obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hT
          rw [← (hpat_supp m hm).1]; exact hm
        · intro T₁ _ T₂ _ h
          rw [← monoOfFinset_support T₁, ← monoOfFinset_support T₂, h]
        · intro m hm
          exact ⟨m.support, Finset.mem_image_of_mem _ hm, (hpat_supp m hm).1.symm⟩
        · intro T hT
          obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hT
          have hp' := hpat_supp m hm
          rw [dite_eq_left hp'.2.2.1, ← hp'.1, hp'.2.2.2]
          congr 1
          rw [hp'.1]
          have hprod_univ :
              (∏ i : Fin n, rfeTestPoint a K L.1 i ^ (monoOfFinset m.support) i) =
                ∏ t ∈ m.support, rfeTestPoint a K L.1 t := by
            rw [← Finset.prod_subset (Finset.subset_univ m.support)]
            · refine Finset.prod_congr rfl fun t ht => by simp [ht]
            · intro i _ hi; simp [hi]
          rw [hprod_univ, ← Finset.prod_div_distrib]
          refine Finset.prod_congr (monoOfFinset_support m.support) fun t _ => ?_
          rw [rfeTestPoint_apply, Finset.sdiff_eq_self_of_disjoint hKL,
            Finset.sdiff_eq_self_of_disjoint hKL.symm]
      · intro T hT hnot
        have hTcard : T.card = Δ := (Finset.mem_powersetCard.mp hT).2
        have hTsub : T ⊆ (K ∪ L.1)ᶜ := (Finset.mem_powersetCard.mp hT).1
        rw [dite_eq_left hTcard]
        have hcoeff0 : p.coeff (monoOfFinset (T ∪ L.1)) = 0 := by
          by_contra hne
          apply hnot
          refine Finset.mem_image.mpr ⟨monoOfFinset T, ?_, monoOfFinset_support T⟩
          rw [MvPolynomial.mem_support_iff, coeff_patternCoeff, ite_eq_left]
          · have hsum_L : (∑ j : ↥(K ∪ L.1), Finsupp.single j.1 (if j.1 ∈ L.1 then 1 else 0)) =
                monoOfFinset L.1 := by
              ext x; rw [finsupp_finset_sum_apply, monoOfFinset_apply]
              by_cases hxL : x ∈ L.1
              · rw [ite_eq_left hxL, Finset.sum_eq_single ⟨x, Finset.mem_union_right K hxL⟩]
                · simp [hxL]
                · intro j _ hj
                  have hne : j.1 ≠ x := fun h => hj (Subtype.ext h)
                  simp [hne]
                · intro hnot'; exact absurd (Finset.mem_univ _) hnot'
              · rw [ite_eq_right hxL]
                refine Finset.sum_eq_zero fun j _ => ?_
                by_cases hjL : j.1 ∈ L.1
                · have hne : j.1 ≠ x := fun h => hxL (h ▸ hjL)
                  simp [hjL, hne]
                · simp [hjL]
            have hdisj : Disjoint T L.1 := Finset.disjoint_left.mpr fun x hxT hxL =>
              (Finset.mem_compl.mp (hTsub hxT)) (Finset.mem_union_right K hxL)
            rw [hsum_L, ← monoOfFinset_union_of_disjoint hdisj]
            exact hne
          · intro j hj
            rw [monoOfFinset_apply, ite_eq_right (fun h => (Finset.mem_compl.mp (hTsub h)) hj)]
        rw [hcoeff0, zero_mul]
    · intro T hT hnot
      have hTcard : T.card = Δ := (Finset.mem_powersetCard.mp hT).2
      have hTsubL : T ⊆ L.1ᶜ := (Finset.mem_powersetCard.mp hT).1
      rw [dite_eq_left hTcard]
      have hexK : ∃ t ∈ T, t ∈ K := by
        by_contra hnone; push Not at hnone
        apply hnot
        refine Finset.mem_powersetCard.mpr ⟨fun t ht => ?_, hTcard⟩
        rw [Finset.mem_compl, Finset.mem_union, not_or]
        exact ⟨hnone t ht, Finset.mem_compl.mp (hTsubL ht)⟩
      obtain ⟨t0, ht0T, ht0K⟩ := hexK
      have hprod0 : (∏ t ∈ T, ∏ j ∈ K, (a t - a j)) = 0 :=
        Finset.prod_eq_zero ht0T (Finset.prod_eq_zero ht0K (sub_self (a t0)))
      rw [hprod0, zero_div, mul_zero]
  rw [hpart_eval]
  refine Finset.sum_congr rfl fun T _ => ?_
  split_ifs with hT
  · rw [hdet_ws T hT]
    have hne : vdet a (T.orderEmbOfFin hT) ≠ 0 :=
      vdet_ne_zero ha (T.orderEmbOfFin hT).injective
    congr 1
    rw [mul_div_mul_left _ _ hne]
  · rfl

/-- **Theorem `thm.vanideal-char.multilinear` (symbolic form over any field `F`)**:
for `Δ ≥ 1`, injective `a : Fin n → F`, and any multilinear homogeneous polynomial `p` of degree
`l + Δ`, `p ∈ rfeSymbolicIdeal a k l` if and only if
`∂_{w_0 ∧ ⋯ ∧ w_{Δ-1}}(ρ⁻¹(p)) = 0` for all `w_0, …, w_{Δ-1} ∈ F[α]` of degree at most
`k + Δ - 1`. -/
theorem vanideal_char_multilinear_symbolic {a : Fin n → F} (ha : Function.Injective a)
    {k l Δ : ℕ} (hΔ : 1 ≤ Δ) {p : MvPolynomial (Fin n) F}
    (hp_mul : IsMultilinear p) (hp_hom : p.IsHomogeneous (l + Δ)) :
    p ∈ rfeSymbolicIdeal a k l ↔
      ∀ ws : Fin Δ → F[X], (∀ u, (ws u).natDegree ≤ k + Δ - 1) →
        iterPolyBoundary F a (List.ofFn ws)
          (simplicialEncode a (l + Δ) p : ExteriorAlgebra F (Fin n → F)) = 0 := by
  classical
  constructor
  · intro hp_ideal ws hws_deg
    by_cases hp0 : p = 0
    · rw [hp0, map_zero, Submodule.coe_zero, map_zero]
    have hp_test := (membership_test_homog_symbolic ha hp0 hp_mul hp_hom).mp hp_ideal
    have hbound : k + l + Δ + 1 ≤ n := by omega
    -- It suffices to show `(simplexBasis F n l).repr bdry L = 0` for every `L : Set.powersetCard
    -- (Fin n) l`.
    let bdry : SimplexSpace F n l :=
      ⟨iterPolyBoundary F a (List.ofFn ws)
        (simplicialEncode a (l + Δ) p : ExteriorAlgebra F (Fin n → F)), by
        simp only [simplicialEncode_apply, Submodule.coe_sum,
          SetLike.val_smul, map_sum, map_smul]
        refine Submodule.sum_mem _ fun S _ => Submodule.smul_mem _ _ ?_
        rw [simplexBasis_apply, orientedSimplex_comp_finCongr (Nat.add_comm Δ l),
          iterPolyBoundary_orientedSimplex]
        refine Submodule.sum_mem _ fun K' _ => ?_
        split_ifs
        · exact Submodule.smul_mem _ _ (orientedSimplex F _).2
        · exact Submodule.zero_mem _⟩
    suffices hbdry0 : bdry = 0 from congrArg Subtype.val hbdry0
    apply (simplexBasis F n l).repr.injective
    ext L
    rw [map_zero, Finsupp.zero_apply]
    -- Choose a subset `M ⊆ L.1ᶜ` of size `k + Δ` (possible since `|L.1ᶜ| = n - l ≥ k + Δ + 1`).
    have hLc_card : k + Δ ≤ L.1ᶜ.card := by
      have := Finset.card_compl L.1
      rw [Fintype.card_fin, L.2] at this; omega
    obtain ⟨M, hMsub, hMcard⟩ := Finset.exists_subset_card_eq hLc_card
    -- Define the Lagrange basis polynomials `ℓ m = ∏_{j ∈ M.erase m} (X - C (a j))` for `m ∈ M`!
    -- Every `ws u` of degree `≤ k + Δ - 1 < M.card` is a linear combination of `{ℓ m : m ∈ M}`!
    have hlag_expand : ∀ u : Fin Δ,
        ws u = ∑ m ∈ M,
          Polynomial.C ((ws u).eval (a m) / ∏ j ∈ M.erase m, (a m - a j)) *
            ∏ j ∈ M.erase m, (Polynomial.X - Polynomial.C (a j)) := fun u => by
      have hdeg_lt : (ws u).degree < M.card := by
        rw [hMcard]
        by_cases h0 : ws u = 0
        · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
        · rw [Polynomial.degree_eq_natDegree h0]
          have := hws_deg u
          exact_mod_cast (by omega : (ws u).natDegree < k + Δ)
      have hlag := Lagrange.eq_interpolate (s := M) (v := a) ha.injOn hdeg_lt
      conv_lhs => rw [hlag]
      simp only [Lagrange.interpolate_apply, Polynomial.C_eq_algebraMap]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hbasis_eq : Lagrange.basis M a m =
          Polynomial.C (∏ j ∈ M.erase m, (a m - a j))⁻¹ *
            ∏ j ∈ M.erase m, (Polynomial.X - Polynomial.C (a j)) := by
        simp only [Lagrange.basis, Lagrange.basisDivisor]
        rw [Finset.prod_mul_distrib, ← map_prod Polynomial.C, ← Finset.prod_inv_distrib]
      rw [hbasis_eq]
      simp only [div_eq_mul_inv, Polynomial.C_eq_algebraMap, map_mul, mul_assoc]
    -- Expand the multilinearity of `Φ(ws) = (simplexBasis F n l).repr bdry L` via
    -- `coeff_iterPolyBoundary_simplicialEncode`!
    -- Specifically, `det (ws u (a t))` is a linear combination over `f : Fin Δ → ↥M` of `det (ℓ_{f
    -- u} (a t))`!
    rw [coeff_iterPolyBoundary_simplicialEncode ha p ws L]
    suffices hsum0 :
        ∀ (f : Fin Δ → ↥M),
          (∑ T ∈ L.1ᶜ.powersetCard Δ,
            if hT : T.card = Δ then
              p.coeff (monoOfFinset (T ∪ L.1)) *
                ((Matrix.of fun u v : Fin Δ =>
                  (∏ j ∈ M.erase (f u).1, (Polynomial.X - Polynomial.C (a j))).eval
                    (a (T.orderEmbOfFin hT v))).det /
                  (vdet a (T.orderEmbOfFin hT) * ∏ t ∈ T, ∏ j ∈ L.1, (a t - a j)))
            else 0) = 0 by
      -- Expand each row `u` of `Matrix.of (ws u (a t))` as `∑ m : ↥M, c u m • row_m`!
      let c : Fin Δ → ↥M → F := fun u m => (ws u).eval (a m.1) / ∏ j ∈ M.erase m.1, (a m.1 - a j)
      have hdet_exp : ∀ (T : Finset (Fin n)) (hT : T.card = Δ),
          (Matrix.of fun u v : Fin Δ => (ws u).eval (a (T.orderEmbOfFin hT v))).det =
            ∑ f : Fin Δ → ↥M, (∏ u : Fin Δ, c u (f u)) *
              (Matrix.of fun u v : Fin Δ =>
                (∏ j ∈ M.erase (f u).1, (Polynomial.X - Polynomial.C (a j))).eval
                  (a (T.orderEmbOfFin hT v))).det := fun T hT => by
        let rowMat : Fin Δ → (↥M → (Fin Δ → F)) := fun _ m v =>
          (∏ j ∈ M.erase m.1, (Polynomial.X - Polynomial.C (a j))).eval (a (T.orderEmbOfFin hT v))
        have hmat_eq : (Matrix.of fun u v : Fin Δ => (ws u).eval (a (T.orderEmbOfFin hT v))) =
            Matrix.of fun u => ∑ m : ↥M, c u m • rowMat u m := by
          ext u v
          simp only [Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, rowMat]
          rw [hlag_expand u, Polynomial.eval_finsetSum, ← Finset.sum_coe_sort M]
          refine Finset.sum_congr rfl fun m _ => by
            simp only [c, Polynomial.eval_mul, Polynomial.eval_C]
        rw [hmat_eq]
        -- Expand `Matrix.det` multilinearly over rows via `AlternatingMap.map_sum` on
        -- `Matrix.detRowAlternating`!
        have h1 := (Matrix.detRowAlternating (R := F) (n := Fin Δ)).toMultilinearMap.map_sum_finset
          (fun u m => c u m • rowMat u m) (fun _ => Finset.univ)
        rw [Fintype.piFinset_univ] at h1
        simp only [MultilinearMap.map_smul_univ, RingHom.id_apply, smul_eq_mul] at h1
        exact h1
      suffices hinner :
          ∑ T ∈ L.1ᶜ.powersetCard Δ,
            (if hT : T.card = Δ then
              p.coeff (monoOfFinset (T ∪ L.1)) *
                ((Matrix.of fun u v : Fin Δ => (ws u).eval (a (T.orderEmbOfFin hT v))).det /
                  (vdet a (T.orderEmbOfFin hT) * ∏ t ∈ T, ∏ j ∈ L.1, (a t - a j)))
            else 0) = 0 by rw [hinner, mul_zero]
      have hterm_exp : ∀ T ∈ L.1ᶜ.powersetCard Δ,
          (if hT : T.card = Δ then
            p.coeff (monoOfFinset (T ∪ L.1)) *
              ((Matrix.of fun u v : Fin Δ => (ws u).eval (a (T.orderEmbOfFin hT v))).det /
                (vdet a (T.orderEmbOfFin hT) * ∏ t ∈ T, ∏ j ∈ L.1, (a t - a j)))
          else 0) =
          ∑ f : Fin Δ → ↥M, (∏ u : Fin Δ, c u (f u)) *
            (if hT : T.card = Δ then
              p.coeff (monoOfFinset (T ∪ L.1)) *
                ((Matrix.of fun u v : Fin Δ =>
                  (∏ j ∈ M.erase (f u).1, (Polynomial.X - Polynomial.C (a j))).eval
                    (a (T.orderEmbOfFin hT v))).det /
                  (vdet a (T.orderEmbOfFin hT) * ∏ t ∈ T, ∏ j ∈ L.1, (a t - a j)))
            else 0) := fun T hTmem => by
        have hT : T.card = Δ := (Finset.mem_powersetCard.mp hTmem).2
        rw [dite_eq_left hT, hdet_exp T hT, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun f _ => by rw [dite_eq_left hT, div_eq_mul_inv]; ring
      rw [Finset.sum_congr rfl hterm_exp, Finset.sum_comm]
      exact Finset.sum_eq_zero fun f _ => by rw [← Finset.mul_sum, hsum0 f, mul_zero]
    -- Now prove `hsum0 f` for any `f : Fin Δ → ↥M`!
    intro f
    by_cases hfinj : Function.Injective f
    · -- Let `T0 = image (Subtype.val ∘ f)`, `K = M \ T0` (`|K| = k`, disjoint from `L.1`)!
      let T0 : Finset (Fin n) := Finset.univ.image (fun u => (f u).1)
      have hT0_sub : T0 ⊆ M := fun x hx => by
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx; exact (f u).2
      have hT0_card : T0.card = Δ := by
        dsimp only [T0]
        rw [Finset.card_image_of_injective (f := fun u => (f u).1) _
          (Subtype.val_injective.comp hfinj), Finset.card_univ, Fintype.card_fin]
      let K : Finset (Fin n) := M \ T0
      have hK_card : K.card = k := by
        rw [Finset.card_sdiff_of_subset hT0_sub, hMcard, hT0_card]; omega
      have hKL : Disjoint K L.1 := Finset.disjoint_left.mpr fun x hxK =>
        Finset.mem_compl.mp (hMsub (Finset.mem_sdiff.mp hxK).1)
      -- Each `∏ j ∈ M.erase (f u).1, (X - a j) = (∏ j ∈ T0.erase (f u).1, (X - a j)) * (∏ j ∈ K, (X
      -- - a j))`!
      -- The `Δ` polynomials `q u := ∏ j ∈ T0.erase (f u).1, (X - a j)` have degree `< Δ`, so their
      -- matrix of coefficients `B : Matrix (Fin Δ) (Fin Δ) F` satisfies
      -- `det (ℓ_{f u} (a t)) = B.det * det (ws_K u (a t))`!
      let q : Fin Δ → F[X] := fun u => ∏ j ∈ T0.erase (f u).1, (Polynomial.X - Polynomial.C (a j))
      let B : Matrix (Fin Δ) (Fin Δ) F := Matrix.of fun u r => (q u).coeff (Δ - 1 - r.1)
      let wsK : Fin Δ → F[X] := fun u =>
        Polynomial.X ^ (Δ - 1 - u.1) * ∏ j ∈ K, (Polynomial.X - Polynomial.C (a j))
      have hdet_factor : ∀ (T : Finset (Fin n)) (hT : T.card = Δ),
          (Matrix.of fun u v : Fin Δ =>
            (∏ j ∈ M.erase (f u).1, (Polynomial.X - Polynomial.C (a j))).eval
              (a (T.orderEmbOfFin hT v))).det =
          B.det * (Matrix.of fun u v : Fin Δ => (wsK u).eval (a (T.orderEmbOfFin hT v))).det := by
        intro T hT
        rw [← Matrix.det_mul]
        congr 1
        ext u v
        simp only [Matrix.of_apply, Matrix.mul_apply, B, wsK, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_prod, Polynomial.eval_sub,
          Polynomial.eval_C]
        have hsplit_M : M.erase (f u).1 = T0.erase (f u).1 ∪ K := by
          ext x
          simp only [K, Finset.mem_erase, Finset.mem_union, Finset.mem_sdiff]
          by_cases hxT0 : x ∈ T0
          · constructor
            · rintro ⟨hne, _⟩; exact Or.inl ⟨hne, hxT0⟩
            · rintro (⟨hne, _⟩ | ⟨_, hnot⟩)
              · exact ⟨hne, hT0_sub hxT0⟩
              · exact absurd hxT0 hnot
          · constructor
            · rintro ⟨_, hxM⟩; exact Or.inr ⟨hxM, hxT0⟩
            · rintro (⟨_, hx⟩ | ⟨hxM, _⟩)
              · exact absurd hx hxT0
              · exact ⟨fun h => hxT0 (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ u)), hxM⟩
        have hdisj_er : Disjoint (T0.erase (f u).1) K :=
          Finset.disjoint_left.mpr fun x hx1 hx2 =>
            (Finset.mem_sdiff.mp hx2).2 (Finset.mem_erase.mp hx1).2
        rw [hsplit_M, Finset.prod_union hdisj_er]
        have hq_deg : (q u).natDegree ≤ Δ - 1 := by
          refine (Polynomial.natDegree_prod_le _ _).trans ?_
          simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
          rw [Finset.card_erase_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ u)), hT0_card]
        have hq_eval' :
            (∏ j ∈ T0.erase (f u).1, (a (T.orderEmbOfFin hT v) - a j)) =
              (q u).eval (a (T.orderEmbOfFin hT v)) := by
          simp [q, Polynomial.eval_prod]
        have hq_eval : (q u).eval (a (T.orderEmbOfFin hT v)) =
            ∑ r : Fin Δ, (q u).coeff (Δ - 1 - r.1) * a (T.orderEmbOfFin hT v) ^ (Δ - 1 - r.1) := by
          rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt hq_deg (by omega : Δ - 1 < Δ)),
            ← Fin.sum_univ_eq_sum_range]
          refine Equiv.sum_comp (Fin.revPerm (n := Δ))
            (fun r : Fin Δ => (q u).coeff r.1 * a (T.orderEmbOfFin hT v) ^ r.1) |>.symm.trans ?_
          refine Finset.sum_congr rfl fun r _ => by simp [Fin.rev, Nat.sub_sub, add_comm]
        rw [hq_eval', hq_eval, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => by ring
      -- Factor `B.det` out and invoke `coeff_iterPolyBoundary_testWeights` + `hp_test.2`!
      have hfactor_sum :
          (∑ T ∈ L.1ᶜ.powersetCard Δ,
            if hT : T.card = Δ then
              p.coeff (monoOfFinset (T ∪ L.1)) *
                ((Matrix.of fun u v : Fin Δ =>
                  (∏ j ∈ M.erase (f u).1, (Polynomial.X - Polynomial.C (a j))).eval
                    (a (T.orderEmbOfFin hT v))).det /
                  (vdet a (T.orderEmbOfFin hT) * ∏ t ∈ T, ∏ j ∈ L.1, (a t - a j)))
            else 0) =
          B.det * (vdet a (fun r => Set.powersetCard.ofFinEmbEquiv.symm L r)) *
            ((simplexBasis F n l).repr
              ⟨iterPolyBoundary F a (List.ofFn wsK)
                (simplicialEncode a (l + Δ) p : ExteriorAlgebra F (Fin n → F)), by
                simp only [simplicialEncode_apply, Submodule.coe_sum,
                  SetLike.val_smul, map_sum, map_smul]
                refine Submodule.sum_mem _ fun S _ => Submodule.smul_mem _ _ ?_
                rw [simplexBasis_apply, orientedSimplex_comp_finCongr (Nat.add_comm Δ l),
                  iterPolyBoundary_orientedSimplex]
                refine Submodule.sum_mem _ fun K' _ => ?_
                split_ifs
                · exact Submodule.smul_mem _ _ (orientedSimplex F _).2
                · exact Submodule.zero_mem _⟩ L) := by
        rw [coeff_iterPolyBoundary_simplicialEncode ha p wsK L]
        have hneL : vdet a (fun r => Set.powersetCard.ofFinEmbEquiv.symm L r) ≠ 0 :=
          vdet_ne_zero ha (Set.powersetCard.ofFinEmbEquiv.symm L).injective
        rw [mul_assoc, ← mul_assoc _ _⁻¹, mul_inv_cancel₀ hneL, one_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun T _ => ?_
        split_ifs with hT
        · rw [hdet_factor T hT]; ring
        · simp
      rw [hfactor_sum, coeff_iterPolyBoundary_testWeights ha hp_mul hp_hom K L hKL,
        hp_test.2 K L.1 hKL hK_card L.2, mul_zero, mul_zero]
    · -- `f` is not injective: two rows of the matrix are equal, so `det = 0`!
      unfold Function.Injective at hfinj
      push Not at hfinj
      obtain ⟨u₁, u₂, heq, hne⟩ := hfinj
      refine Finset.sum_eq_zero fun T _ => ?_
      split_ifs with hT
      · have hdet0 : (Matrix.of fun u v : Fin Δ =>
            (∏ j ∈ M.erase (f u).1, (Polynomial.X - Polynomial.C (a j))).eval
              (a (T.orderEmbOfFin hT v))).det = 0 :=
          Matrix.det_zero_of_row_eq hne (funext fun v => by simp [heq])
        rw [hdet0, zero_div, mul_zero]
      · rfl
  · -- Converse (`←`): vanishing boundary for all `deg ≤ k + Δ - 1` `ws` implies ideal membership.
    intro hbdry0
    by_cases hp0 : p = 0
    · exact hp0.symm ▸ Submodule.zero_mem _
    -- Step 1: Prove `k + l + Δ + 1 ≤ n` (otherwise pick `S ∈ p.support`, `L ⊆ S`, `K = Lᶜ \ (S \
    -- L)` of size `≤ k`).
    have hbound : k + l + Δ + 1 ≤ n := by
      by_contra hlt
      obtain ⟨m0, hm0⟩ := MvPolynomial.support_nonempty.mpr hp0
      have hm0_eq : m0 = monoOfFinset m0.support := monoOfFinset_eq_of_isMultilinear hp_mul hm0
      have hm0_card : m0.support.card = l + Δ := by
        have hdeg : m0.degree = l + Δ := by
          rw [finsupp_degree_eq_weight]; exact hp_hom (MvPolynomial.mem_support_iff.mp hm0)
        rw [hm0_eq, monoOfFinset_degree] at hdeg; exact hdeg
      obtain ⟨L0, hL0sub, hL0card⟩ :=
        Finset.exists_subset_card_eq (by omega : l ≤ m0.support.card)
      let T0 : Finset (Fin n) := m0.support \ L0
      have hT0card : T0.card = Δ := by
        rw [Finset.card_sdiff_of_subset hL0sub, hm0_card, hL0card]; omega
      let K0 : Finset (Fin n) := L0ᶜ \ T0
      have hT0sub : T0 ⊆ L0ᶜ := fun x hx => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2
      have hK0card : K0.card ≤ k := by
        rw [Finset.card_sdiff_of_subset hT0sub, Finset.card_compl, Fintype.card_fin, hL0card,
          hT0card]
        omega
      have hKL0 : Disjoint K0 L0 := Finset.disjoint_left.mpr fun x hxK =>
        Finset.mem_compl.mp (Finset.mem_sdiff.mp hxK).1
      let L : Set.powersetCard (Fin n) l := ⟨L0, hL0card⟩
      let ws : Fin Δ → F[X] := fun u =>
        Polynomial.X ^ (Δ - 1 - u.1) * ∏ j ∈ K0, (Polynomial.X - Polynomial.C (a j))
      have hws_deg : ∀ u : Fin Δ, (ws u).natDegree ≤ k + Δ - 1 := fun u => by
        refine (Polynomial.natDegree_mul_le).trans ?_
        have h1 : (Polynomial.X ^ (Δ - 1 - u.1) : F[X]).natDegree ≤ Δ - 1 := by
          rw [Polynomial.natDegree_X_pow]; omega
        have h2 : (∏ j ∈ K0, (Polynomial.X - Polynomial.C (a j))).natDegree ≤ K0.card := by
          refine (Polynomial.natDegree_prod_le _ _).trans ?_
          simp
        omega
      have hzero_val := hbdry0 ws hws_deg
      have hcoord0 := coeff_iterPolyBoundary_testWeights ha hp_mul hp_hom K0 L hKL0
      have hbdry_sub0 : (⟨iterPolyBoundary F a (List.ofFn ws)
          (simplicialEncode a (l + Δ) p : ExteriorAlgebra F (Fin n → F)),
          iterPolyBoundary_simplicialEncode_mem a p ws⟩ :
          SimplexSpace F n l) = 0 := Subtype.ext hzero_val
      dsimp only at hcoord0
      rw [hbdry_sub0, map_zero, Finsupp.zero_apply] at hcoord0
      have hneL : (vdet a (fun r => Set.powersetCard.ofFinEmbEquiv.symm L r))⁻¹ ≠ 0 :=
        inv_ne_zero (vdet_ne_zero ha (Set.powersetCard.ofFinEmbEquiv.symm L).injective)
      have hev0 : eval (rfeTestPoint a K0 L0) (partialZero L0 K0 p) = 0 :=
        (mul_eq_zero.mp hcoord0.symm).resolve_left hneL
      -- Yet `partialZero L0 K0 p` has ONLY the single monomial `T0` (since `(K0 ∪ L0)ᶜ = T0`)!
      have hKL0_compl : (K0 ∪ L0)ᶜ = T0 := by
        ext x; simp only [K0, Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff, not_or]
        by_cases hxL : x ∈ L0
        · have hxT : x ∉ T0 := fun h => (Finset.mem_sdiff.mp h).2 hxL
          simp [hxL, hxT]
        · by_cases hxT : x ∈ T0 <;> simp [hxL, hxT]
      have hpart_single : partialZero L0 K0 p = C (p.coeff m0) * ∏ t ∈ T0, X t := by
        rw [partialZero_eq_patternCoeff hKL0 hp_mul]
        have hprod_T0 :
            (∏ t ∈ T0, (X t : MvPolynomial (Fin n) F)) = monomial (monoOfFinset T0) 1 := by
          rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod, monoOfFinset_support]
          refine Finset.prod_congr rfl fun t ht => by simp [ht]
        rw [hprod_T0, C_mul_monomial, mul_one]
        ext m
        rw [coeff_patternCoeff, MvPolynomial.coeff_monomial]
        have hsum_L0 : (∑ j : ↥(K0 ∪ L0), Finsupp.single j.1 (if j.1 ∈ L0 then 1 else 0)) =
            monoOfFinset L0 := by
          ext x; rw [finsupp_finset_sum_apply, monoOfFinset_apply]
          by_cases hxL : x ∈ L0
          · rw [ite_eq_left hxL, Finset.sum_eq_single ⟨x, Finset.mem_union_right K0 hxL⟩]
            · simp [hxL]
            · intro j _ hj
              have hne : j.1 ≠ x := fun h => hj (Subtype.ext h)
              simp [hne]
            · intro hnot; exact absurd (Finset.mem_univ _) hnot
          · rw [ite_eq_right hxL]
            refine Finset.sum_eq_zero fun j _ => ?_
            by_cases hjL : j.1 ∈ L0
            · have hne : j.1 ≠ x := fun h => hxL (h ▸ hjL)
              simp [hjL, hne]
            · simp [hjL]
        rw [hsum_L0]
        by_cases hmT0 : monoOfFinset T0 = m
        · subst hmT0
          rw [ite_eq_left, ite_eq_left rfl]
          · have hdisj : Disjoint T0 L0 :=
              Finset.disjoint_left.mpr fun x hx => (Finset.mem_sdiff.mp hx).2
            rw [← monoOfFinset_union_of_disjoint hdisj, Finset.sdiff_union_of_subset hL0sub,
              ← hm0_eq]
          · intro j hj
            rw [monoOfFinset_apply, ite_eq_right]
            intro hjT0
            have : j ∈ (K0 ∪ L0)ᶜ := hKL0_compl.symm ▸ hjT0
            exact (Finset.mem_compl.mp this) hj
        · rw [ite_eq_right hmT0]
          split_ifs with hzero
          · by_contra hne
            have hsupp : m + monoOfFinset L0 ∈ p.support := MvPolynomial.mem_support_iff.mpr hne
            have hdeg : (m + monoOfFinset L0).degree = l + Δ := by
              rw [finsupp_degree_eq_weight]; exact hp_hom hne
            have hm_mul := isMultilinear_iff_support.mp hp_mul _ hsupp
            have hm_eq : m = monoOfFinset m.support := by
              ext i; rw [monoOfFinset_apply]
              have := hm_mul i; rw [Finsupp.add_apply] at this
              by_cases h : m i = 0
              · simp [h, Finsupp.mem_support_iff]
              · rw [ite_eq_left (Finsupp.mem_support_iff.mpr h)]; omega
            have hm_sub : m.support ⊆ T0 := by
              rw [← hKL0_compl]; intro i hi
              exact Finset.mem_compl.mpr fun hmem => (Finsupp.mem_support_iff.mp hi) (hzero i hmem)
            have hm_card : m.support.card = Δ := by
              rw [finsupp_degree_add, monoOfFinset_degree, hL0card] at hdeg
              have hmdeg : m.degree = m.support.card := by
                conv_lhs => rw [hm_eq]; exact monoOfFinset_degree _
              omega
            have hsupp_eq : m.support = T0 := Finset.eq_of_subset_of_card_le hm_sub (by omega)
            exact hmT0 (hsupp_eq ▸ hm_eq.symm)
          · rfl
      rw [hpart_single, map_mul, eval_C, map_prod] at hev0
      have hprod_ne : (∏ t ∈ T0, eval (rfeTestPoint a K0 L0) (X t)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun t ht => by
          rw [eval_X]
          exact rfeTestPoint_ne_zero ha K0 L0 (Finset.mem_compl.mp (hKL0_compl.symm ▸ ht))
      exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hm0) hprod_ne hev0
    -- Step 2: Apply `membership_test_homog_symbolic`!
    rw [membership_test_homog_symbolic ha hp0 hp_mul hp_hom]
    refine ⟨⟨by omega, by omega⟩, fun K L0 hKL hK hL0 => ?_⟩
    let L : Set.powersetCard (Fin n) l := ⟨L0, hL0⟩
    let ws : Fin Δ → F[X] := fun u =>
      Polynomial.X ^ (Δ - 1 - u.1) * ∏ j ∈ K, (Polynomial.X - Polynomial.C (a j))
    have hws_deg : ∀ u : Fin Δ, (ws u).natDegree ≤ k + Δ - 1 := fun u => by
      refine (Polynomial.natDegree_mul_le).trans ?_
      have h1 : (Polynomial.X ^ (Δ - 1 - u.1) : F[X]).natDegree ≤ Δ - 1 := by
        rw [Polynomial.natDegree_X_pow]; omega
      have h2 : (∏ j ∈ K, (Polynomial.X - Polynomial.C (a j))).natDegree ≤ K.card := by
        refine (Polynomial.natDegree_prod_le _ _).trans ?_
        simp
      omega
    have hzero_val := hbdry0 ws hws_deg
    have hcoord0 := coeff_iterPolyBoundary_testWeights ha hp_mul hp_hom K L hKL
    have hbdry_sub0 : (⟨iterPolyBoundary F a (List.ofFn ws)
        (simplicialEncode a (l + Δ) p : ExteriorAlgebra F (Fin n → F)),
        iterPolyBoundary_simplicialEncode_mem a p ws⟩ :
        SimplexSpace F n l) = 0 := Subtype.ext hzero_val
    dsimp only at hcoord0
    rw [hbdry_sub0, map_zero, Finsupp.zero_apply] at hcoord0
    have hneL : (vdet a (fun r => Set.powersetCard.ofFinEmbEquiv.symm L r))⁻¹ ≠ 0 :=
      inv_ne_zero (vdet_ne_zero ha (Set.powersetCard.ofFinEmbEquiv.symm L).injective)
    exact (mul_eq_zero.mp hcoord0.symm).resolve_left hneL

/-- **Theorem `thm.vanideal-char.multilinear` (pointwise form over infinite fields)**. -/
theorem vanideal_char_multilinear [Infinite F] {a : Fin n → F} (ha : Function.Injective a)
    {k l Δ : ℕ} (hΔ : 1 ≤ Δ) {p : MvPolynomial (Fin n) F}
    (hp_mul : IsMultilinear p) (hp_hom : p.IsHomogeneous (l + Δ)) :
    p ∈ rfeVanishingIdeal a k l ↔
      ∀ ws : Fin Δ → F[X], (∀ u, (ws u).natDegree ≤ k + Δ - 1) →
        iterPolyBoundary F a (List.ofFn ws)
          (simplicialEncode a (l + Δ) p : ExteriorAlgebra F (Fin n → F)) = 0 := by
  rw [rfeVanishingIdeal_eq_rfeSymbolicIdeal]
  exact vanideal_char_multilinear_symbolic ha hΔ hp_mul hp_hom

/-- **Theorem `thm.vanideal-char.base` (symbolic form over any field `F`)**:
for injective `a : Fin n → F` and any multilinear homogeneous polynomial `p` of degree `l + 1`,
`p ∈ rfeSymbolicIdeal a k l` if and only if `∂_w(ρ⁻¹(p)) = 0` for all `w ∈ F[α]` of degree at most
`k`. -/
theorem vanideal_char_base_symbolic {a : Fin n → F} (ha : Function.Injective a) {k l : ℕ}
    {p : MvPolynomial (Fin n) F} (hp_mul : IsMultilinear p) (hp_hom : p.IsHomogeneous (l + 1)) :
    p ∈ rfeSymbolicIdeal a k l ↔
      ∀ w : F[X], w.natDegree ≤ k →
        polyBoundary F a w (simplicialEncode a (l + 1) p : ExteriorAlgebra F (Fin n → F)) = 0 := by
  rw [vanideal_char_multilinear_symbolic ha (Δ := 1) le_rfl hp_mul hp_hom]
  constructor
  · intro h w hw
    simpa [List.ofFn_succ] using h (fun _ => w) (fun _ => by simpa using hw)
  · intro h ws hws
    simpa [List.ofFn_succ] using h (ws 0) (by simpa using hws 0)

/-- **Theorem `thm.vanideal-char.base` (pointwise form over infinite fields)**. -/
theorem vanideal_char_base [Infinite F] {a : Fin n → F} (ha : Function.Injective a) {k l : ℕ}
    {p : MvPolynomial (Fin n) F} (hp_mul : IsMultilinear p) (hp_hom : p.IsHomogeneous (l + 1)) :
    p ∈ rfeVanishingIdeal a k l ↔
      ∀ w : F[X], w.natDegree ≤ k →
        polyBoundary F a w (simplicialEncode a (l + 1) p : ExteriorAlgebra F (Fin n → F)) = 0 := by
  rw [rfeVanishingIdeal_eq_rfeSymbolicIdeal]
  exact vanideal_char_base_symbolic ha hp_mul hp_hom

/-- **Theorem `thm.vanideal-char.base-lift` (symbolic form over any field `F`)**:
for injective `a : Fin n → F` and ANY polynomial `p ∈ MvPolynomial (Fin n) F`,
`p ∈ rfeSymbolicIdeal a k l` if and only if there exists
`η ∈ SimplexSpace (MvPolynomial (Fin n) F) n (l + 1)` with `extSimplicialDecode a (l + 1) η = p`
and `∂_w(η) = 0` for every `w ∈ F[α]` of degree at most `k`. -/
theorem vanideal_char_base_lift_symbolic {a : Fin n → F} (ha : Function.Injective a) {k l : ℕ}
    (p : MvPolynomial (Fin n) F) :
    p ∈ rfeSymbolicIdeal a k l ↔
      ∃ η : SimplexSpace (MvPolynomial (Fin n) F) n (l + 1),
        extSimplicialDecode a (l + 1) η = p ∧
        ∀ w : F[X], w.natDegree ≤ k →
          polyBoundary (MvPolynomial (Fin n) F) a w
            (η : ExteriorAlgebra (MvPolynomial (Fin n) F) (Fin n →
              MvPolynomial (Fin n) F)) = 0 := by
  classical
  let R := MvPolynomial (Fin n) F
  let bR := simplexBasis R n (l + 1)
  let bF := simplexBasis F n (l + 1)
  constructor
  · intro hp
    rw [rfeSymbolicIdeal_eq_span_evc ha] at hp
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
    · rintro _ ⟨idx, rfl⟩
      let ws : Fin (k + 1) → F[X] := fun u => Polynomial.X ^ (k - u.1)
      let idx' : Fin ((k + 1) + (l + 1)) → Fin n := idx ∘ finCongr (by omega)
      let η0 : SimplexSpace R n (l + 1) :=
        ⟨iterPolyBoundary R a (List.ofFn ws)
            (orientedSimplex R idx' : ExteriorAlgebra R (Fin n → R)), by
          rw [iterPolyBoundary_orientedSimplex]
          refine Submodule.sum_mem _ fun K _ => ?_
          split_ifs
          · exact Submodule.smul_mem _ _ (orientedSimplex R _).2
          · exact Submodule.zero_mem _⟩
      let η : SimplexSpace R n (l + 1) := (C ((-1 : F) ^ ((k + 1) * (l + 1))) : R) • η0
      refine ⟨η, ?_, ?_⟩
      · -- Show `extSimplicialDecode a (l + 1) η = evc a k l idx` via `simplicial_evc`!
        have hF := simplicial_evc a k l idx
        rw [hF, map_smul]
        simp only [MvPolynomial.smul_eq_C_mul]
        congr 1
        -- Both `extSimplicialDecode` on `η0` and `simplicialDecode` on the `F`-counterpart expand
        -- identically via `iterPolyBoundary_orientedSimplex`!
        have hη0_eq : η0 =
            ∑ K ∈ (Finset.univ : Finset (Fin ((k + 1) + (l + 1)))).powersetCard (k + 1),
              if hK : K.card = k + 1 then
                let hKc : Kᶜ.card = l + 1 := by
                  have := Finset.card_compl K; rw [Fintype.card_fin, hK] at this; omega
                (C ((Equiv.Perm.sign (finSubsetShuffle K hK) : F) *
                  (Matrix.of fun u v : Fin (k +
                    1) => (ws u).eval (a (idx' (K.orderEmbOfFin hK v)))).det) : R) •
                  orientedSimplex R (idx' ∘ Kᶜ.orderEmbOfFin hKc)
              else 0 := by
          apply Subtype.ext
          change iterPolyBoundary R a (List.ofFn ws)
            (orientedSimplex R idx' : ExteriorAlgebra R (Fin n → R)) = _
          rw [iterPolyBoundary_orientedSimplex, Submodule.coe_sum]
          refine Finset.sum_congr rfl fun K _ => ?_
          split_ifs with hK
          · simp only [SetLike.val_smul]
            congr 2
            rw [map_mul, ← MvPolynomial.algebraMap_eq, map_intCast, RingHom.map_det]
            rfl
          · rfl
        have hηF_mem : iterPolyBoundary F a (List.ofFn ws)
            (orientedSimplex F idx' : ExteriorAlgebra F (Fin n → F)) ∈
              ⋀[F]^(l + 1) (Fin n → F) := by
          rw [iterPolyBoundary_orientedSimplex]
          refine Submodule.sum_mem _ fun K _ => ?_
          split_ifs
          · exact Submodule.smul_mem _ _ (orientedSimplex F _).2
          · exact Submodule.zero_mem _
        have hηF_eq :
            (⟨iterPolyBoundary F a (List.ofFn ws)
                (orientedSimplex F idx' : ExteriorAlgebra F (Fin n → F)), hηF_mem⟩ :
              SimplexSpace F n (l + 1)) =
            ∑ K ∈ (Finset.univ : Finset (Fin ((k + 1) + (l + 1)))).powersetCard (k + 1),
              if hK : K.card = k + 1 then
                let hKc : Kᶜ.card = l + 1 := by
                  have := Finset.card_compl K; rw [Fintype.card_fin, hK] at this; omega
                ((Equiv.Perm.sign (finSubsetShuffle K hK) : F) *
                  (Matrix.of fun u v : Fin (k +
                    1) => (ws u).eval (a (idx' (K.orderEmbOfFin hK v)))).det) •
                  orientedSimplex F (idx' ∘ Kᶜ.orderEmbOfFin hKc)
              else 0 := by
          apply Subtype.ext
          change iterPolyBoundary F a (List.ofFn ws)
            (orientedSimplex F idx' : ExteriorAlgebra F (Fin n → F)) = _
          rw [iterPolyBoundary_orientedSimplex, Submodule.coe_sum]
          refine Finset.sum_congr rfl fun K _ => ?_
          split_ifs <;> rfl
        change extSimplicialDecode a (l + 1) η0 =
          simplicialDecode a (l + 1)
            ⟨iterPolyBoundary F a (List.ofFn ws)
              (orientedSimplex F idx' : ExteriorAlgebra F (Fin n → F)), hηF_mem⟩
        rw [hη0_eq, hηF_eq, map_sum, map_sum]
        refine Finset.sum_congr rfl fun K _ => ?_
        split_ifs
        · rw [map_smul, map_smul, extSimplicialDecode_orientedSimplex,
            simplicialDecode_orientedSimplex, smul_eq_mul, MvPolynomial.smul_eq_C_mul]
        · simp
      · -- Show `polyBoundary R a w η = 0` for all `w` of degree `≤ k`: expand `w = ∑ c_r X^r`.
        intro w hw
        have hw_sum : w = ∑ u : Fin (k + 1), (w.coeff (k - u.1)) • ws u := by
          conv_lhs =>
            rw [Polynomial.as_sum_range_C_mul_X_pow' w (lt_of_le_of_lt hw (Nat.lt_succ_self k)),
              ← Fin.sum_univ_eq_sum_range]
          refine Equiv.sum_comp (Fin.revPerm (n := k + 1))
            (fun u : Fin (k +
              1) => Polynomial.C (w.coeff u.1) * Polynomial.X ^ u.1) |>.symm.trans ?_
          refine Finset.sum_congr rfl fun u _ => by
            simp only [ws, Fin.revPerm_apply, Fin.val_rev, Polynomial.smul_eq_C_mul,
              Nat.add_sub_add_right]
        have hbdry_sum : ∀ (S : Finset (Fin (k + 1))) (x : ExteriorAlgebra R (Fin n → R)),
            polyBoundary R a (∑ u ∈ S, (w.coeff (k - u.1)) • ws u) x =
              ∑ u ∈ S, C (w.coeff (k - u.1)) • polyBoundary R a (ws u) x := fun S x => by
          induction S using Finset.induction_on with
          | empty => simp
          | insert u s hu ih =>
            rw [Finset.sum_insert hu, polyBoundary_add_weight, polyBoundary_smul_weight, ih,
              Finset.sum_insert hu]
            rfl
        rw [hw_sum, hbdry_sum]
        refine Finset.sum_eq_zero fun u _ => ?_
        simp only [η, SetLike.val_smul, map_smul, η0]
        rw [polyBoundary_iterPolyBoundary_eq_zero_of_mem R a (List.mem_ofFn.mpr ⟨u, rfl⟩),
          smul_zero, smul_zero]
    · exact ⟨0, map_zero _, fun _ _ => by simp⟩
    · rintro _ _ _ _ ⟨η₁, hdec₁, hbdry₁⟩ ⟨η₂, hdec₂, hbdry₂⟩
      exact ⟨η₁ + η₂, by rw [map_add, hdec₁, hdec₂],
        fun w hw => by rw [Submodule.coe_add, map_add, hbdry₁ w hw, hbdry₂ w hw, add_zero]⟩
    · rintro q _ _ ⟨η, hdec, hbdry⟩
      exact ⟨q • η, by rw [map_smul, hdec, smul_eq_mul],
        fun w hw => by rw [SetLike.val_smul, map_smul, hbdry w hw, smul_zero]⟩
  · rintro ⟨η, hdec, hbdry⟩
    -- Decompose `η = ∑ s, (bR.repr η s) • bR s` by monomials `m` of the polynomial coefficients!
    let M : Finset (Fin n →₀ ℕ) :=
      Finset.univ.biUnion fun s : Set.powersetCard (Fin n) (l + 1) => (bR.repr η s).support
    let η_m : (Fin n →₀ ℕ) → SimplexSpace F n (l + 1) := fun m =>
      ∑ s : Set.powersetCard (Fin n) (l + 1), ((bR.repr η s).coeff m) • bF s
    have hηm_dec : ∀ m : Fin n →₀ ℕ,
        simplicialDecode a (l + 1) (η_m m) =
          ∑ s : Set.powersetCard (Fin n) (l + 1),
            C ((bR.repr η s).coeff m) *
              (C (vdet a (fun r => Set.powersetCard.ofFinEmbEquiv.symm s r)) *
                ∏ r : Fin (l + 1), X (Set.powersetCard.ofFinEmbEquiv.symm s r)) := fun m => by
      simp only [η_m, map_sum, map_smul, bF, simplicialDecode_basis,
        MvPolynomial.smul_eq_C_mul]
    have hηm_dec_mon : ∀ m : Fin n →₀ ℕ,
        simplicialDecode a (l + 1) (η_m m) =
          ∑ s : Set.powersetCard (Fin n) (l + 1),
            monomial (monoOfFinset s.1)
              ((bR.repr η s).coeff m *
                vdet a (fun r => Set.powersetCard.ofFinEmbEquiv.symm s r)) := fun m => by
      rw [hηm_dec m]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [prod_X_ofFinEmbEquiv, ← mul_assoc, ← map_mul, C_mul_monomial, mul_one]
    -- Check `p = ∑ m ∈ M, monomial m 1 * simplicialDecode a (l + 1) (η_m m)`!
    have hp_decomp : p = ∑ m ∈ M, monomial m (1 : F) * simplicialDecode a (l + 1) (η_m m) := by
      rw [← hdec, ← bR.sum_repr η, map_sum]
      have hterm : ∀ s : Set.powersetCard (Fin n) (l + 1),
          extSimplicialDecode a (l + 1) (bR.repr η s • bR s) =
            bR.repr η s *
              (C (vdet a (fun r => Set.powersetCard.ofFinEmbEquiv.symm s r)) *
                ∏ r : Fin (l + 1), X (Set.powersetCard.ofFinEmbEquiv.symm s r)) := fun s => by
        dsimp only [bR]
        rw [map_smul, smul_eq_mul, extSimplicialDecode_basis]
      simp_rw [hterm, hηm_dec, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      have hfactor :
          (∑ x ∈ M, monomial x (1 : F) * (C ((bR.repr η s).coeff x) *
            (C (vdet a (fun r => Set.powersetCard.ofFinEmbEquiv.symm s r)) *
              ∏ r : Fin (l + 1), X (Set.powersetCard.ofFinEmbEquiv.symm s r)))) =
          (∑ x ∈ M, monomial x (1 : F) * C ((bR.repr η s).coeff x)) *
            (C (vdet a (fun r => Set.powersetCard.ofFinEmbEquiv.symm s r)) *
              ∏ r : Fin (l + 1), X (Set.powersetCard.ofFinEmbEquiv.symm s r)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => by ring
      rw [hfactor]
      congr 1
      have hsub : (bR.repr η s).support ⊆ M := fun m hm =>
        Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s, hm⟩
      conv_lhs => rw [(bR.repr η s).as_sum]
      rw [Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun m _ => by
          rw [mul_comm (monomial m (1 : F)), C_mul_monomial, mul_one]
      · intro m _ hm
        rw [MvPolynomial.notMem_support_iff.mp hm, monomial_zero]
    rw [hp_decomp]
    refine Submodule.sum_mem _ fun m _ => ?_
    refine Ideal.mul_mem_left _ _ ?_
    -- Show `simplicialDecode a (l + 1) (η_m m) ∈ rfeSymbolicIdeal a k l` via
    -- `vanideal_char_base_symbolic`!
    have hdec_mul : IsMultilinear (simplicialDecode a (l + 1) (η_m m)) := by
      rw [isMultilinear_iff_support, hηm_dec_mon m]
      intro e he i
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at he
      obtain ⟨s, _, hsne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
      rw [MvPolynomial.coeff_monomial] at hsne
      split_ifs at hsne with hse
      · subst hse; simp [monoOfFinset_apply]; split_ifs <;> omega
      · exact absurd rfl hsne
    have hdec_hom : (simplicialDecode a (l + 1) (η_m m)).IsHomogeneous (l + 1) := by
      rw [hηm_dec_mon m]
      refine Submodule.sum_mem (MvPolynomial.homogeneousSubmodule (Fin n) F (l + 1)) fun s _ => ?_
      intro e he
      rw [MvPolynomial.coeff_monomial] at he
      split_ifs at he with hse
      · subst hse
        rw [← finsupp_degree_eq_weight, monoOfFinset_degree, s.2]
      · exact absurd rfl he
    rw [vanideal_char_base_symbolic ha hdec_mul hdec_hom, simplicialEncode_simplicialDecode ha]
    intro w hw
    -- Extract the `m`-coefficient of `polyBoundary R a w η = 0` in the basis `simplexBasis R n l`!
    let bRl := simplexBasis R n l
    let bFl := simplexBasis F n l
    have hbdry_in_F : ∀ x : SimplexSpace F n (l + 1),
        polyBoundary F a w (x : ExteriorAlgebra F (Fin n → F)) ∈ ⋀[F]^l (Fin n → F) := by
      intro x
      rw [← (simplexBasis F n (l + 1)).sum_repr x, Submodule.coe_sum, map_sum]
      refine Submodule.sum_mem _ fun s _ => ?_
      rw [SetLike.val_smul, map_smul, simplexBasis_apply, polyBoundary_orientedSimplex]
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (orientedSimplex F _).2)
    have hbdry_in_R : ∀ x : SimplexSpace R n (l + 1),
        polyBoundary R a w (x : ExteriorAlgebra R (Fin n → R)) ∈ ⋀[R]^l (Fin n → R) := by
      intro x
      rw [← (simplexBasis R n (l + 1)).sum_repr x, Submodule.coe_sum, map_sum]
      refine Submodule.sum_mem _ fun s _ => ?_
      rw [SetLike.val_smul, map_smul, simplexBasis_apply, polyBoundary_orientedSimplex]
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (orientedSimplex R _).2)
    let yF : SimplexSpace F n l := ⟨polyBoundary F a w (η_m m : ExteriorAlgebra F (Fin n → F)),
      hbdry_in_F (η_m m)⟩
    let yR : SimplexSpace R n l := ⟨polyBoundary R a w (η : ExteriorAlgebra R (Fin n → R)),
      hbdry_in_R η⟩
    suffices hyF0 : yF = 0 from congrArg Subtype.val hyF0
    apply bFl.repr.injective
    ext s'
    rw [map_zero, Finsupp.zero_apply]
    have hyR0 : bRl.repr yR s' = 0 := by
      have : yR = 0 := Subtype.ext (hbdry w hw)
      rw [this, map_zero, Finsupp.zero_apply]
    -- Show `(bRl.repr yR s').coeff m = bFl.repr yF s'`!
    have hbasis_rel : ∀ s : Set.powersetCard (Fin n) (l + 1),
        bRl.repr ⟨polyBoundary R a w (bR s : ExteriorAlgebra R (Fin n → R)),
          hbdry_in_R (bR s)⟩ s' =
        C (bFl.repr ⟨polyBoundary F a w (bF s : ExteriorAlgebra F (Fin n →
          F)), hbdry_in_F (bF s)⟩ s') := by
      intro s
      have hR_eq :
          (⟨polyBoundary R a w (bR s : ExteriorAlgebra R (Fin n → R)), hbdry_in_R (bR s)⟩ :
            SimplexSpace R n l) =
        ∑ j : Fin (l + 1),
          (C ((-1 : F) ^ (j : ℕ) * w.eval (a (Set.powersetCard.ofFinEmbEquiv.symm s j))) : R) •
            orientedSimplex R ((fun r => Set.powersetCard.ofFinEmbEquiv.symm s r) ∘ j.succAbove)
              := by
        apply Subtype.ext
        dsimp only
        rw [simplexBasis_apply, polyBoundary_orientedSimplex, Submodule.coe_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [SetLike.val_smul, map_mul, map_pow, map_neg, map_one]; rfl
      have hF_eq :
          (⟨polyBoundary F a w (bF s : ExteriorAlgebra F (Fin n → F)), hbdry_in_F (bF s)⟩ :
            SimplexSpace F n l) =
        ∑ j : Fin (l + 1),
          ((-1 : F) ^ (j : ℕ) * w.eval (a (Set.powersetCard.ofFinEmbEquiv.symm s j))) •
            orientedSimplex F ((fun r => Set.powersetCard.ofFinEmbEquiv.symm s r) ∘ j.succAbove)
              := by
        apply Subtype.ext
        dsimp only
        rw [simplexBasis_apply, polyBoundary_orientedSimplex, Submodule.coe_sum]
        rfl
      rw [hR_eq, hF_eq, map_sum, map_sum, finsupp_finset_sum_apply, finsupp_finset_sum_apply,
        map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul]
      congr 1
      -- Each `orientedSimplex _ (f_s ∘ j.succAbove)` is strictly monotone, so it's a basis element!
      let L' : Set.powersetCard (Fin n) l :=
        ⟨(Finset.univ.image fun r : Fin l =>
            Set.powersetCard.ofFinEmbEquiv.symm s (j.succAbove r)), by
          change (Finset.univ.image fun r : Fin l =>
            Set.powersetCard.ofFinEmbEquiv.symm s (j.succAbove r)).card = l
          rw [Finset.card_image_of_injective
            (f := fun r : Fin l => Set.powersetCard.ofFinEmbEquiv.symm s (j.succAbove r)) _
            ((Set.powersetCard.ofFinEmbEquiv.symm s).injective.comp
              (fun _ _ h => j.succAboveEmb.injective h)),
            Finset.card_univ, Fintype.card_fin]⟩
      have hf_eq : (fun r : Fin l => Set.powersetCard.ofFinEmbEquiv.symm s (j.succAbove r)) =
          (fun r => Set.powersetCard.ofFinEmbEquiv.symm L' r) := by
        apply (StrictMono.range_inj_of_wellFoundedLT
          ((Set.powersetCard.ofFinEmbEquiv.symm s).strictMono.comp
            (fun _ _ h => Fin.succAbove_lt_succAbove_iff.mpr h))
          (Set.powersetCard.ofFinEmbEquiv.symm L').strictMono).mp
        ext x
        rw [Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem]
        change (x ∈ Set.range fun r : Fin l =>
            Set.powersetCard.ofFinEmbEquiv.symm s (j.succAbove r)) ↔ x ∈ L'.1
        simp [L']
      have h1 :
          orientedSimplex R ((fun r => Set.powersetCard.ofFinEmbEquiv.symm s r) ∘ j.succAbove) =
          bRl L' := by rw [simplexBasis_apply]; exact congrArg (orientedSimplex R) hf_eq
      have h2 :
          orientedSimplex F ((fun r => Set.powersetCard.ofFinEmbEquiv.symm s r) ∘ j.succAbove) =
          bFl L' := by rw [simplexBasis_apply]; exact congrArg (orientedSimplex F) hf_eq
      rw [h1, h2, Module.Basis.repr_self, Module.Basis.repr_self, Finsupp.single_apply,
        Finsupp.single_apply]
      split_ifs <;> simp
    have hyR_exp : bRl.repr yR s' =
        ∑ s : Set.powersetCard (Fin n) (l + 1),
          bR.repr η s *
            C (bFl.repr ⟨polyBoundary F a w (bF s : ExteriorAlgebra F (Fin n → F)),
              hbdry_in_F (bF s)⟩ s') := by
      have hη_sum : yR = ∑ s : Set.powersetCard (Fin n) (l + 1),
          bR.repr η s •
            ⟨polyBoundary R a w (bR s : ExteriorAlgebra R (Fin n → R)), hbdry_in_R (bR s)⟩ := by
        apply Subtype.ext
        change polyBoundary R a w (η : ExteriorAlgebra R (Fin n → R)) = _
        conv_lhs => rw [← bR.sum_repr η]
        simp only [Submodule.coe_sum, SetLike.val_smul, map_sum, map_smul]
      rw [hη_sum, map_sum, finsupp_finset_sum_apply]
      refine Finset.sum_congr rfl fun s _ => by
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul, hbasis_rel s]
    have hyF_exp : bFl.repr yF s' =
        ∑ s : Set.powersetCard (Fin n) (l + 1),
          (bR.repr η s).coeff m *
            bFl.repr ⟨polyBoundary F a w (bF s : ExteriorAlgebra F (Fin n → F)),
              hbdry_in_F (bF s)⟩ s' := by
      have hηm_sum : yF = ∑ s : Set.powersetCard (Fin n) (l + 1),
          (bR.repr η s).coeff m •
            ⟨polyBoundary F a w (bF s : ExteriorAlgebra F (Fin n → F)), hbdry_in_F (bF s)⟩ := by
        apply Subtype.ext
        simp only [yF, η_m, Submodule.coe_sum, SetLike.val_smul, map_sum, map_smul]
      rw [hηm_sum, map_sum, finsupp_finset_sum_apply]
      refine Finset.sum_congr rfl fun s _ => by
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
    have hm_coeff := congrArg (fun q => q.coeff m) (hyR_exp.symm.trans hyR0)
    rw [mvCoeff_zero, MvPolynomial.coeff_sum] at hm_coeff
    rw [hyF_exp, ← hm_coeff]
    refine Finset.sum_congr rfl fun s _ => by
      rw [mul_comm ((bR.repr η) s), MvPolynomial.coeff_C_mul, mul_comm]

/-- **Theorem `thm.vanideal-char.base-lift` (pointwise form over infinite fields)**. -/
theorem vanideal_char_base_lift [Infinite F] {a : Fin n → F} (ha : Function.Injective a) {k l : ℕ}
    (p : MvPolynomial (Fin n) F) :
    p ∈ rfeVanishingIdeal a k l ↔
      ∃ η : SimplexSpace (MvPolynomial (Fin n) F) n (l + 1),
        extSimplicialDecode a (l + 1) η = p ∧
        ∀ w : F[X], w.natDegree ≤ k →
          polyBoundary (MvPolynomial (Fin n) F) a w
            (η : ExteriorAlgebra (MvPolynomial (Fin n) F) (Fin n →
              MvPolynomial (Fin n) F)) = 0 := by
  rw [rfeVanishingIdeal_eq_rfeSymbolicIdeal]
  exact vanideal_char_base_lift_symbolic ha p

end SimplicialChar

end Papers.arxiv_2211_01062
