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

public import Papers.arxiv_2211_01062.SimplicialDefs

import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Simplicial Representation of Elementary Vanishing Components

This module formalizes Lemma 8.1 (`lem.simplicial-vangen` in `s.simplicial-repr.tex`),
expressing `evc a k l idx` as an iterated polynomial-weighted boundary of an oriented simplex.
-/

public section

open scoped Polynomial BigOperators

namespace Papers.arxiv_2211_01062

open Finset MvPolynomial

section SimplicialEVC

variable {F : Type*} [Field F] {n : ℕ}

/-- **Lemma `lem.simplicial-vangen`**:
for any `k, l : ℕ` and `idx : Fin (k + l + 2) → Fin n`,
`evc a k l idx = (-1)^((k + 1) * (l + 1)) • ρ(∂_{α^k ∧ ⋯ ∧ α^0}(idx_1 ∧ ⋯ ∧ idx_{k+l+2}))`. -/
theorem simplicial_evc (a : Fin n → F) (k l : ℕ) (idx : Fin (k + l + 2) → Fin n) :
    let ws : Fin (k + 1) → F[X] := fun u => Polynomial.X ^ (k - u.1)
    let η : SimplexSpace F n (l + 1) :=
      ⟨iterPolyBoundary F a (List.ofFn ws)
          (orientedSimplex F (idx ∘ finCongr (by omega : (k + 1) + (l + 1) = k + l + 2)) :
            ExteriorAlgebra F (Fin n → F)),
        by
          rw [iterPolyBoundary_orientedSimplex]
          refine Submodule.sum_mem _ fun K _ => ?_
          split_ifs
          · exact Submodule.smul_mem _ _ (orientedSimplex F _).2
          · exact Submodule.zero_mem _⟩
    evc a k l idx = ((-1 : F) ^ ((k + 1) * (l + 1))) • simplicialDecode a (l + 1) η := by
  classical
  intro ws η
  -- Expand both sides coefficient-by-coefficient on every `K ⊆ Fin ((k + 1) + (l + 1))` of size `k
  -- + 1`!
  let idx' : Fin ((k + 1) + (l + 1)) → Fin n := idx ∘ finCongr (by omega)
  have hη_eq : η =
      ∑ K ∈ (Finset.univ : Finset (Fin ((k + 1) + (l + 1)))).powersetCard (k + 1),
        if hK : K.card = k + 1 then
          let hKc : Kᶜ.card = l + 1 := by
            have := Finset.card_compl K; rw [Fintype.card_fin, hK] at this; omega
          ((Equiv.Perm.sign (finSubsetShuffle K hK) : F) *
            vdet a (idx' ∘ K.orderEmbOfFin hK)) •
            orientedSimplex F (idx' ∘ Kᶜ.orderEmbOfFin hKc)
        else 0 := by
    apply Subtype.ext
    change iterPolyBoundary F a (List.ofFn ws) (orientedSimplex F idx' : ExteriorAlgebra F (Fin n →
      F)) = _
    rw [iterPolyBoundary_orientedSimplex, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun K _ => ?_
    split_ifs with hK
    · simp only [SetLike.val_smul]
      congr 2
      rw [vdet_eq_det, ← Matrix.det_transpose]
      congr 1
      ext u v
      simp [ws, descVandermonde_apply]
    · rfl
  -- Apply `simplicialDecode a (l + 1)` to `η`:
  have hdec : simplicialDecode a (l + 1) η =
      ∑ K ∈ (Finset.univ : Finset (Fin ((k + 1) + (l + 1)))).powersetCard (k + 1),
        if hK : K.card = k + 1 then
          let hKc : Kᶜ.card = l + 1 := by
            have := Finset.card_compl K; rw [Fintype.card_fin, hK] at this; omega
          C ((Equiv.Perm.sign (finSubsetShuffle K hK) : F) *
              vdet a (idx' ∘ K.orderEmbOfFin hK) * vdet a (idx' ∘ Kᶜ.orderEmbOfFin hKc)) *
            ∏ v : Fin (l + 1), X (idx' (Kᶜ.orderEmbOfFin hKc v))
        else 0 := by
    rw [hη_eq, map_sum]
    refine Finset.sum_congr rfl fun K _ => ?_
    split_ifs with hK
    · dsimp only
      rw [map_smul, simplicialDecode_orientedSimplex, MvPolynomial.smul_eq_C_mul, ← mul_assoc,
        ← map_mul, mul_assoc]
      rfl
    · simp
  -- Compare with `evc a k l idx = det (evcMatrix a k l idx)`!
  -- If `idx` is not injective, both sides are `0`!
  by_cases hinj : Function.Injective idx
  · rw [hdec, MvPolynomial.smul_eq_C_mul, Finset.mul_sum]
    -- Expand `evc a k l idx` by monomials: compare on every `m : Fin n →₀ ℕ`.
    -- `evc_coeff_subset` (or direct Laplace expansion via `Matrix.det_apply`) gives the exact
    -- coefficient!
    -- Even cleaner: compare `evc a k l idx` and RHS on every monomial `m : Fin n →₀ ℕ`!
    have hinj' : Function.Injective idx' := hinj.comp (finCongr _).injective
    -- First show `evc a k l idx` is supported on `∏_{v ∈ Kᶜ} X (idx' v)` with coefficient
    -- `(-1)^((k+1)*(l+1)) * sign(σ_K) * vdet(idx' ∘ f_K) * vdet(idx' ∘ f_{Kᶜ})`!
    have hevc_expand : evc a k l idx =
        ∑ K ∈ (Finset.univ : Finset (Fin ((k + 1) + (l + 1)))).powersetCard (k + 1),
          if hK : K.card = k + 1 then
            let hKc : Kᶜ.card = l + 1 := by
              have := Finset.card_compl K; rw [Fintype.card_fin, hK] at this; omega
            C ((-1 : F) ^ ((k + 1) * (l + 1)) * (Equiv.Perm.sign (finSubsetShuffle K hK) : F) *
                vdet a (idx' ∘ K.orderEmbOfFin hK) * vdet a (idx' ∘ Kᶜ.orderEmbOfFin hKc)) *
              ∏ v : Fin (l + 1), X (idx' (Kᶜ.orderEmbOfFin hKc v))
          else 0 := by
      -- Swap the first `l + 1` columns and last `k + 1` columns of `evcMatrix a k l idx`,
      -- then expand the determinant via `Matrix.det_apply` grouping by the `(k + 1)` rows
      -- hitting the last `(k + 1)` columns (here first `k + 1` columns after swap)!
      -- Even shorter: use `evc_perm` + `evc_coeff_first` from `Generators.lean`!
      ext m
      rw [MvPolynomial.coeff_sum]
      by_cases hm : ∃ K ∈ (Finset.univ : Finset (Fin ((k + 1) + (l + 1)))).powersetCard (k + 1),
          m = ∑ v ∈ Kᶜ, Finsupp.single (idx' v) 1
      · obtain ⟨K0, hK0mem, rfl⟩ := hm
        have hK0 : K0.card = k + 1 := (Finset.mem_powersetCard.mp hK0mem).2
        have hK0c : K0ᶜ.card = l + 1 := by
          have := Finset.card_compl K0; rw [Fintype.card_fin, hK0] at this; omega
        -- Only `K = K0` contributes to the RHS sum because `idx'` is injective!
        have hprod_mon : ∀ (K : Finset (Fin ((k + 1) + (l + 1)))) (hKc : Kᶜ.card = l + 1),
            (∏ v : Fin (l + 1), (X (idx' (Kᶜ.orderEmbOfFin hKc v)) : MvPolynomial (Fin n) F)) =
              monomial (∑ v ∈ Kᶜ, Finsupp.single (idx' v) 1) 1 := fun K hKc => by
          rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
          have hsupp : (∑ v ∈ Kᶜ, Finsupp.single (idx' v) 1).support = Kᶜ.image idx' := by
            ext x
            rw [Finsupp.mem_support_iff, finsupp_finset_sum_apply, Finset.mem_image]
            constructor
            · intro hne
              by_contra hnot
              apply hne
              refine Finset.sum_eq_zero fun v hv => ?_
              have hne' : idx' v ≠ x := fun h => hnot ⟨v, hv, h⟩
              simp [hne']
            · rintro ⟨v, hv, rfl⟩
              rw [Finset.sum_eq_single v]
              · simp
              · intro w _ hw
                have hne' : idx' w ≠ idx' v := fun h => hw (hinj' h)
                simp [hne']
              · intro hnot; exact absurd hv hnot
          rw [hsupp]
          refine Finset.prod_bij (fun v _ => idx' (Kᶜ.orderEmbOfFin hKc v)) ?_ ?_ ?_ ?_
          · intro v _; exact Finset.mem_image_of_mem idx' (Kᶜ.orderEmbOfFin_mem hKc v)
          · intro _ _ _ _ h; exact (Kᶜ.orderEmbOfFin hKc).injective (hinj' h)
          · intro x hx
            obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
            have hy' : y ∈ ((Kᶜ : Finset _) : Set _) := Finset.mem_coe.mpr hy
            rw [← Finset.range_orderEmbOfFin Kᶜ hKc] at hy'
            obtain ⟨v, hv⟩ := hy'
            exact ⟨v, Finset.mem_univ v, hv ▸ rfl⟩
          · intro v _
            have hval :
                (∑ w ∈ Kᶜ, Finsupp.single (idx' w) 1) (idx' (Kᶜ.orderEmbOfFin hKc v)) = 1 := by
              rw [finsupp_finset_sum_apply, Finset.sum_eq_single (Kᶜ.orderEmbOfFin hKc v)]
              · simp
              · intro w _ hw
                have hne' : idx' w ≠ idx' (Kᶜ.orderEmbOfFin hKc v) := fun h => hw (hinj' h)
                simp [hne']
              · intro hnot; exact absurd (Kᶜ.orderEmbOfFin_mem hKc v) hnot
            rw [hval, pow_one]
        rw [Finset.sum_eq_single K0]
        · rw [dite_eq_left hK0]
          dsimp only
          rw [hprod_mon K0 hK0c, C_mul_monomial, mul_one, MvPolynomial.coeff_monomial,
            ite_eq_left rfl]
          -- Compute `(evc a k l idx).coeff (∑ v ∈ K0ᶜ, single (idx' v) 1)` via `evc_perm` +
          -- `evc_coeff_first`!
          -- Build permutation `τ : Equiv.Perm (Fin (k + l + 2))` sending `0..l` to `K0ᶜ` and
          -- `l+1..k+l+1` to `K0`!
          let eSwap : Fin ((l + 1) + (k + 1)) ≃ Fin ((k + 1) + (l + 1)) :=
            finSumFinEquiv.symm.trans ((Equiv.sumComm _ _).trans finSumFinEquiv)
          let eCast : Fin (k + l + 2) ≃ Fin ((k + 1) + (l + 1)) := finCongr (by omega)
          let eCastL : Fin (k + l + 2) ≃ Fin ((l + 1) + (k + 1)) := finCongr (by omega)
          let τ : Equiv.Perm (Fin (k + l + 2)) :=
            eCastL.trans (eSwap.trans ((finSubsetShuffle K0 hK0).trans eCast.symm))
          have hperm := evc_perm a k l idx τ
          have hcoeff := congrArg (fun q => q.coeff (∑ v ∈ K0ᶜ, Finsupp.single (idx' v) 1)) hperm
          let eCF : Fin (l + 1) ⊕ Fin (k + 1) ≃ Fin (k + l + 2) :=
            finSumFinEquiv.trans (finCongr (by omega))
          have hfirst_eq : (∑ v ∈ K0ᶜ, Finsupp.single (idx' v) 1) =
              ∑ r : Fin (l + 1), Finsupp.single ((idx ∘ τ) (eCF (Sum.inl r))) 1 := by
            rw [← Finset.sum_coe_sort K0ᶜ]
            let eK0c : Fin (l + 1) ≃ ↥K0ᶜ := (K0ᶜ.orderIsoOfFin hK0c).toEquiv
            refine Finset.sum_equiv eK0c.symm (fun _ => by simp) fun v _ => ?_
            congr 1
            let r : Fin (l + 1) := eK0c.symm v
            have hr : K0ᶜ.orderEmbOfFin hK0c r = v.1 :=
              congrArg Subtype.val (eK0c.apply_symm_apply v)
            change idx' v.1 = idx (τ (eCF (Sum.inl r)))
            have hτr : eCast (τ (eCF (Sum.inl r))) = K0ᶜ.orderEmbOfFin hK0c r := by
              have h1 : finSumFinEquiv.symm (eCastL (eCF (Sum.inl r))) = Sum.inl r := by
                apply finSumFinEquiv.injective; apply Fin.ext; simp [eCastL, eCF]
              simp only [τ, eCast, eSwap, Equiv.trans_apply, Equiv.apply_symm_apply]
              rw [h1, Equiv.sumComm_apply, Sum.swap_inl, finSumFinEquiv_apply_right,
                finSubsetShuffle_natAdd K0 hK0 hK0c]
            have hidx_eq : idx (τ (eCF (Sum.inl r))) = idx' (eCast (τ (eCF (Sum.inl r)))) := by
              simp [idx', eCast]
            rw [hidx_eq, hτr, hr]
          rw [hfirst_eq] at hcoeff
          have hcf := evc_coeff_first a k l (hinj.comp τ.injective)
          rw [hcf] at hcoeff
          -- Compute `sign τ = (-1)^((k + 1) * (l + 1)) * sign (finSubsetShuffle K0 hK0)`!
          have hsign_swap :
              (Equiv.Perm.sign (eCast.symm.trans (eCastL.trans eSwap) :
                Equiv.Perm (Fin ((k + 1) + (l + 1)))) : F) =
              (-1 : F) ^ ((k + 1) * (l + 1)) := by
            -- The block swap moving `k + 1` elements past `l + 1` elements has `(k + 1) * (l + 1)`
            -- inversions!
            let blockSwap : Equiv.Perm (Fin ((k + 1) + (l + 1))) :=
              eCast.symm.trans (eCastL.trans eSwap)
            -- Count inversions directly via `Equiv.Perm.sign_of_card_inversions` or induction on
            -- `k`!
            -- Actually: `blockSwap` is the `(k + 1)`-th power of the `(k + l + 2)`-cycle!
            -- Let `c : Equiv.Perm (Fin (m + 1))` send `x ↦ x + 1 mod (m + 1)` (`sign c = (-1)^m`)!
            -- Wait: even simpler: prove for ALL `p q : ℕ`, the block swap `Fin (p + q) ≃ Fin (p +
            -- q)`
            -- sending `i < q ↦ p + i` and `q + j ↦ j` has sign `(-1)^(p * q)` by induction on `q`!
            have hblock_sign : ∀ (p q : ℕ),
                let sw : Equiv.Perm (Fin (p + q)) :=
                  (finCongr (Nat.add_comm p q)).trans
                    (finSumFinEquiv.symm.trans
                      ((Equiv.sumComm (Fin q) (Fin p)).trans finSumFinEquiv))
                (Equiv.Perm.sign sw : ℤ) = (-1 : ℤ) ^ (p * q) := by
              intro p q
              induction q with
              | zero =>
                intro sw
                have h1 : sw = 1 := by
                  ext x
                  simp only [sw, Equiv.trans_apply, Equiv.Perm.one_apply]
                  have : finSumFinEquiv.symm (finCongr (Nat.add_comm p 0) x) =
                      Sum.inr ⟨x.1, by omega⟩ := by
                    apply finSumFinEquiv.injective; apply Fin.ext; simp
                  rw [this, Equiv.sumComm_apply, Sum.swap_inr, finSumFinEquiv_apply_left]
                  rfl
                rw [h1]; simp
              | succ q ih =>
                intro sw
                -- `sw` on `Fin (p + (q + 1))` sends `0 ↦ p`, `1..q ↦ p+1..p+q`, `q+1..q+p ↦
                -- 0..p-1`!
                -- Factor `sw = (cons p p.succAbove) * lift(sw_q)`!!
                let sw_q : Equiv.Perm (Fin (p + q)) :=
                  (finCongr (Nat.add_comm p q)).trans
                    (finSumFinEquiv.symm.trans
                      ((Equiv.sumComm (Fin q) (Fin p)).trans finSumFinEquiv))
                let j0 : Fin (p + q + 1) := ⟨p, by omega⟩
                let cyc : Equiv.Perm (Fin (p + q + 1)) :=
                  Equiv.ofBijective (Fin.cons j0 j0.succAbove)
                    (Finite.injective_iff_bijective.mp (by
                      intro x₁ x₂
                      refine Fin.cases ?_ (fun a => ?_) x₁
                      · refine Fin.cases (fun _ => rfl) (fun b h => ?_) x₂
                        simp only [Fin.cons_zero, Fin.cons_succ] at h
                        exact absurd h.symm (Fin.succAbove_ne j0 b)
                      · refine Fin.cases (fun h => ?_) (fun b h => ?_) x₂
                        · simp only [Fin.cons_zero, Fin.cons_succ] at h
                          exact absurd h (Fin.succAbove_ne j0 a)
                        · simp only [Fin.cons_succ] at h
                          exact congrArg Fin.succ (j0.succAboveEmb.injective h)))
                let lift_sw : Equiv.Perm (Fin (p + q + 1)) :=
                  Equiv.Perm.viaFintypeEmbedding sw_q (Fin.succEmb (p + q))
                have hfac : sw = cyc * lift_sw := by
                  apply Equiv.ext; intro x
                  simp only [Equiv.Perm.mul_apply]
                  refine Fin.cases ?_ (fun y => ?_) x
                  · have h0not : (0 : Fin (p + q + 1)) ∉ Set.range (Fin.succEmb (p + q)) := by
                      rintro ⟨_, h⟩; exact Fin.succ_ne_zero _ h
                    rw [Equiv.Perm.viaFintypeEmbedding_apply_notMem_range sw_q (Fin.succEmb (p + q))
                      h0not]
                    simp only [cyc, Equiv.ofBijective_apply, Fin.cons_zero, sw, Equiv.trans_apply]
                    have hsum : finSumFinEquiv.symm (finCongr (Nat.add_comm p (q + 1)) 0) =
                        Sum.inl (0 : Fin (q + 1)) := by
                      apply finSumFinEquiv.injective; apply Fin.ext; simp
                    rw [hsum, Equiv.sumComm_apply, Sum.swap_inl, finSumFinEquiv_apply_right]
                    exact Fin.ext (by simp [j0])
                  · change sw (Fin.succEmb (p + q) y) = cyc (lift_sw (Fin.succEmb (p + q) y))
                    rw [Equiv.Perm.viaFintypeEmbedding_apply_image]
                    change sw y.succ = cyc (sw_q y).succ
                    simp only [cyc, Equiv.ofBijective_apply, Fin.cons_succ]
                    have hy_lt : y.1 < p + q := y.2
                    by_cases hy : y.1 < q
                    · have hsw_y : sw_q y = ⟨p + y.1, by omega⟩ := by
                        simp only [sw_q, Equiv.trans_apply]
                        have hsum : finSumFinEquiv.symm (finCongr (Nat.add_comm p q) y) =
                            Sum.inl ⟨y.1, hy⟩ := by
                          apply finSumFinEquiv.injective; apply Fin.ext; simp
                        rw [hsum, Equiv.sumComm_apply, Sum.swap_inl, finSumFinEquiv_apply_right]
                        rfl
                      have hsw_succ : sw y.succ = ⟨p + y.1 + 1, by omega⟩ := by
                        simp only [sw, Equiv.trans_apply]
                        have hsum : finSumFinEquiv.symm (finCongr (Nat.add_comm p (q + 1)) y.succ) =
                            Sum.inl ⟨y.1 + 1, by omega⟩ := by
                          apply finSumFinEquiv.injective; apply Fin.ext; simp
                        rw [hsum, Equiv.sumComm_apply, Sum.swap_inl, finSumFinEquiv_apply_right]
                        apply Fin.ext; simp; omega
                      rw [hsw_y, hsw_succ, Fin.succAbove_of_le_castSucc]
                      · apply Fin.ext; simp
                      · exact Fin.le_def.mpr (by dsimp [j0]; omega)
                    · have hsw_y : sw_q y = ⟨y.1 - q, by omega⟩ := by
                        simp only [sw_q, Equiv.trans_apply]
                        have hsum : finSumFinEquiv.symm (finCongr (Nat.add_comm p q) y) =
                            Sum.inr ⟨y.1 - q, by omega⟩ := by
                          apply finSumFinEquiv.injective; apply Fin.ext; simp; omega
                        rw [hsum, Equiv.sumComm_apply, Sum.swap_inr, finSumFinEquiv_apply_left]
                        rfl
                      have hsw_succ : sw y.succ = ⟨y.1 - q, by omega⟩ := by
                        simp only [sw, Equiv.trans_apply]
                        have hsum : finSumFinEquiv.symm (finCongr (Nat.add_comm p (q + 1)) y.succ) =
                            Sum.inr ⟨y.1 - q, by omega⟩ := by
                          apply finSumFinEquiv.injective; apply Fin.ext; simp; omega
                        rw [hsum, Equiv.sumComm_apply, Sum.swap_inr, finSumFinEquiv_apply_left]
                        rfl
                      rw [hsw_y, hsw_succ, Fin.succAbove_of_castSucc_lt]
                      · rfl
                      · exact Fin.lt_def.mpr (by dsimp [j0]; omega)
                rw [hfac, map_mul, Units.val_mul, sign_cons_succAbove,
                  Equiv.Perm.viaFintypeEmbedding_sign, ih]
                simp only [j0, mul_add, mul_one, pow_add]
                ring
            have hsw_eq : blockSwap =
                (finCongr (Nat.add_comm (k + 1) (l + 1))).trans
                  (finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin (l + 1)) (Fin (k + 1))).trans
                    finSumFinEquiv)) := by
              ext x; simp [blockSwap, eCast, eCastL, eSwap]
            change (Equiv.Perm.sign blockSwap : F) = _
            rw [hsw_eq]
            have h1 := hblock_sign (k + 1) (l + 1)
            dsimp only at h1
            have h2 := congrArg (Int.cast (R := F)) h1
            simpa only [Int.cast_pow, Int.cast_neg, Int.cast_one] using h2
          have hsign_τ : (Equiv.Perm.sign τ : F) =
              (-1 : F) ^ ((k + 1) * (l + 1)) * (Equiv.Perm.sign (finSubsetShuffle K0 hK0) : F) := by
            have hconj : τ = eCast.symm.permCongr
                ((finSubsetShuffle K0 hK0) * (eCast.symm.trans (eCastL.trans eSwap))) := by
              ext x; simp [τ, Equiv.permCongr_apply]
            rw [hconj, Equiv.Perm.sign_permCongr, map_mul, Units.val_mul, Int.cast_mul,
              hsign_swap, mul_comm]
          have hdet_left :
              (descVandermonde fun r : Fin (l + 1) => a ((idx ∘ τ) (eCF (Sum.inl r)))).det =
              vdet a (idx' ∘ K0ᶜ.orderEmbOfFin hK0c) := by
            congr 2; ext r
            change a (idx (τ (eCF (Sum.inl r)))) = a (idx' (K0ᶜ.orderEmbOfFin hK0c r))
            have hτr : eCast (τ (eCF (Sum.inl r))) = K0ᶜ.orderEmbOfFin hK0c r := by
              have h1 : finSumFinEquiv.symm (eCastL (eCF (Sum.inl r))) = Sum.inl r := by
                apply finSumFinEquiv.injective; apply Fin.ext; simp [eCastL, eCF]
              simp only [τ, eCast, eSwap, Equiv.trans_apply, Equiv.apply_symm_apply]
              rw [h1, Equiv.sumComm_apply, Sum.swap_inl, finSumFinEquiv_apply_right,
                finSubsetShuffle_natAdd K0 hK0 hK0c]
            have hidx_eq : idx (τ (eCF (Sum.inl r))) = idx' (eCast (τ (eCF (Sum.inl r)))) := by
              simp [idx', eCast]
            rw [hidx_eq, hτr]
          have hdet_right :
              (descVandermonde fun s : Fin (k + 1) => a ((idx ∘ τ) (eCF (Sum.inr s)))).det =
              vdet a (idx' ∘ K0.orderEmbOfFin hK0) := by
            congr 2; ext s
            change a (idx (τ (eCF (Sum.inr s)))) = a (idx' (K0.orderEmbOfFin hK0 s))
            have hτs : eCast (τ (eCF (Sum.inr s))) = K0.orderEmbOfFin hK0 s := by
              have h1 : finSumFinEquiv.symm (eCastL (eCF (Sum.inr s))) = Sum.inr s := by
                apply finSumFinEquiv.injective; apply Fin.ext; simp [eCastL, eCF]
              simp only [τ, eCast, eSwap, Equiv.trans_apply, Equiv.apply_symm_apply]
              rw [h1, Equiv.sumComm_apply, Sum.swap_inr, finSumFinEquiv_apply_left,
                finSubsetShuffle_castAdd K0 hK0]
            have hidx_eq : idx (τ (eCF (Sum.inr s))) = idx' (eCast (τ (eCF (Sum.inr s)))) := by
              simp [idx', eCast]
            rw [hidx_eq, hτs]
          rw [MvPolynomial.coeff_smul, Units.smul_def, zsmul_eq_mul, hdet_left,
            hdet_right] at hcoeff
          rw [← hfirst_eq] at hcoeff
          -- Multiply `hcoeff` by `sign τ` (which squares to `1`)!
          have hsq : ((Equiv.Perm.sign τ : ℤ) : F) * ((Equiv.Perm.sign τ : ℤ) : F) = 1 := by
            have h1 : (Equiv.Perm.sign τ : ℤ) * (Equiv.Perm.sign τ : ℤ) = 1 := by
              rw [← Units.val_mul, Int.units_mul_self]; rfl
            have h2 := congrArg (Int.cast (R := F)) h1
            simpa only [Int.cast_mul, Int.cast_one] using h2
          have hsol : (evc a k l idx).coeff (∑ v ∈ K0ᶜ, Finsupp.single (idx' v) 1) =
              ((Equiv.Perm.sign τ : ℤ) : F) *
                (vdet a (idx' ∘ K0ᶜ.orderEmbOfFin hK0c) * vdet a (idx' ∘ K0.orderEmbOfFin hK0))
                  := by
            calc (evc a k l idx).coeff _
                = 1 * (evc a k l idx).coeff _ := (one_mul _).symm
              _ = (((Equiv.Perm.sign τ : ℤ) : F) * ((Equiv.Perm.sign τ : ℤ) : F)) *
                    (evc a k l idx).coeff _ := by rw [hsq]
              _ = ((Equiv.Perm.sign τ : ℤ) : F) *
                    (((Equiv.Perm.sign τ : ℤ) : F) * (evc a k l idx).coeff _) := by ring
              _ = _ := by rw [← hcoeff]
          rw [hsol, hsign_τ]
          ring
        · intro K hKmem hne
          have hK : K.card = k + 1 := (Finset.mem_powersetCard.mp hKmem).2
          have hKc : Kᶜ.card = l + 1 := by
            have := Finset.card_compl K; rw [Fintype.card_fin, hK] at this; omega
          rw [dite_eq_left hK]
          dsimp only
          rw [hprod_mon K hKc, C_mul_monomial, mul_one, MvPolynomial.coeff_monomial,
            ite_eq_right]
          intro heq
          apply hne
          have hsupp_eq : Kᶜ.image idx' = K0ᶜ.image idx' := by
            have h1 : ∀ S : Finset (Fin ((k + 1) + (l + 1))),
                (∑ v ∈ S, Finsupp.single (idx' v) 1).support = S.image idx' := fun S => by
              ext x; rw [Finsupp.mem_support_iff, finsupp_finset_sum_apply, Finset.mem_image]
              constructor
              · intro hne'; by_contra hnot; apply hne'
                refine Finset.sum_eq_zero fun v hv => ?_
                have hne'' : idx' v ≠ x := fun h => hnot ⟨v, hv, h⟩
                simp [hne'']
              · rintro ⟨v, hv, rfl⟩
                rw [Finset.sum_eq_single v]
                · simp
                · intro w _ hw
                  have hne'' : idx' w ≠ idx' v := fun h => hw (hinj' h)
                  simp [hne'']
                · intro hnot; exact absurd hv hnot
            rw [← h1 Kᶜ, ← h1 K0ᶜ, heq]
          have hcompl_eq : Kᶜ = K0ᶜ := Finset.image_injective hinj' hsupp_eq
          exact compl_injective hcompl_eq
        · intro hnot; exact absurd hK0mem hnot
      · -- `m` is NOT of the form `∑ v ∈ Kᶜ, single (idx' v) 1`: both sides are `0`!
        have hlhs0 : (evc a k l idx).coeff m = 0 := by
          by_contra hne
          have hprops := evc_support_props a k l idx m (MvPolynomial.mem_support_iff.mpr hne)
          -- `m` is multilinear of degree `l + 1` supported on `range idx`!
          let Lset : Finset (Fin ((k + 1) + (l + 1))) :=
            Finset.univ.filter fun v => m (idx' v) = 1
          have hLcard : Lset.card = l + 1 := by
            have himg : Lset.image idx' = m.support := by
              ext x
              simp only [Lset, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
                Finsupp.mem_support_iff]
              constructor
              · rintro ⟨v, hv, rfl⟩; omega
              · intro hmx
                have hle1 := hprops.1 x
                have hx1 : m x = 1 := by omega
                obtain ⟨r, _, hr⟩ :=
                  Finset.mem_image.mp (hprops.2.2 x (Finsupp.mem_support_iff.mpr hmx))
                exact ⟨(finCongr (by omega)).symm r, by simpa [idx'] using hr ▸ hx1,
                  by simpa [idx'] using hr⟩
            have hdeg_card : m.support.card = l + 1 := by
              have h1 := hprops.2.1
              rw [Finsupp.degree_apply] at h1
              calc m.support.card = ∑ _x ∈ m.support, 1 := by simp
                _ = ∑ x ∈ m.support, m x := Finset.sum_congr rfl fun x hx => by
                    have hle1 := hprops.1 x
                    have hpos := Finsupp.mem_support_iff.mp hx
                    omega
                _ = l + 1 := h1
            rw [← Finset.card_image_of_injective Lset hinj', himg, hdeg_card]
          apply hm
          refine ⟨Lsetᶜ, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
          · have := Finset.card_compl Lset; rw [Fintype.card_fin, hLcard] at this; omega
          · rw [compl_compl]
            ext x
            rw [finsupp_finset_sum_apply]
            by_cases hmx : m x = 0
            · rw [hmx]; symm
              refine Finset.sum_eq_zero fun v hv => ?_
              have hv1 : m (idx' v) = 1 := (Finset.mem_filter.mp hv).2
              have hne' : idx' v ≠ x := fun h => by rw [h] at hv1; omega
              simp [hne']
            · have hle1 := hprops.1 x
              have hx1 : m x = 1 := by omega
              obtain ⟨r, _, hr⟩ :=
                Finset.mem_image.mp (hprops.2.2 x (Finsupp.mem_support_iff.mpr hmx))
              let v0 : Fin ((k + 1) + (l + 1)) := (finCongr (by omega)).symm r
              have hv0_eq : idx' v0 = x := by simpa [idx', v0] using hr
              have hv0_mem : v0 ∈ Lset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0_eq ▸ hx1⟩
              rw [hx1, Finset.sum_eq_single v0]
              · simp [hv0_eq]
              · intro w _ hw
                have hne' : idx' w ≠ x := fun h => hw (hinj' (h.trans hv0_eq.symm))
                simp [hne']
              · intro hnot; exact absurd hv0_mem hnot
        rw [hlhs0]; symm
        refine Finset.sum_eq_zero fun K hKmem => ?_
        have hK : K.card = k + 1 := (Finset.mem_powersetCard.mp hKmem).2
        have hKc : Kᶜ.card = l + 1 := by
          have := Finset.card_compl K; rw [Fintype.card_fin, hK] at this; omega
        rw [dite_eq_left hK]
        dsimp only
        have hprod_mon :
            (∏ v : Fin (l + 1), (X (idx' (Kᶜ.orderEmbOfFin hKc v)) : MvPolynomial (Fin n) F)) =
              monomial (∑ v ∈ Kᶜ, Finsupp.single (idx' v) 1) 1 := by
          rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
          have hsupp : (∑ v ∈ Kᶜ, Finsupp.single (idx' v) 1).support = Kᶜ.image idx' := by
            ext x; rw [Finsupp.mem_support_iff, finsupp_finset_sum_apply, Finset.mem_image]
            constructor
            · intro hne'; by_contra hnot; apply hne'
              refine Finset.sum_eq_zero fun v hv => ?_
              have hne'' : idx' v ≠ x := fun h => hnot ⟨v, hv, h⟩
              simp [hne'']
            · rintro ⟨v, hv, rfl⟩
              rw [Finset.sum_eq_single v]
              · simp
              · intro w _ hw
                have hne'' : idx' w ≠ idx' v := fun h => hw (hinj' h)
                simp [hne'']
              · intro hnot; exact absurd hv hnot
          rw [hsupp]
          refine Finset.prod_bij (fun v _ => idx' (Kᶜ.orderEmbOfFin hKc v)) ?_ ?_ ?_ ?_
          · intro v _; exact Finset.mem_image_of_mem idx' (Kᶜ.orderEmbOfFin_mem hKc v)
          · intro _ _ _ _ h; exact (Kᶜ.orderEmbOfFin hKc).injective (hinj' h)
          · intro x hx
            obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
            have hy' : y ∈ ((Kᶜ : Finset _) : Set _) := Finset.mem_coe.mpr hy
            rw [← Finset.range_orderEmbOfFin Kᶜ hKc] at hy'
            obtain ⟨v, hv⟩ := hy'
            exact ⟨v, Finset.mem_univ v, hv ▸ rfl⟩
          · intro v _
            have hval :
                (∑ w ∈ Kᶜ, Finsupp.single (idx' w) 1) (idx' (Kᶜ.orderEmbOfFin hKc v)) = 1 := by
              rw [finsupp_finset_sum_apply, Finset.sum_eq_single (Kᶜ.orderEmbOfFin hKc v)]
              · simp
              · intro w _ hw
                have hne'' : idx' w ≠ idx' (Kᶜ.orderEmbOfFin hKc v) := fun h => hw (hinj' h)
                simp [hne'']
              · intro hnot; exact absurd (Kᶜ.orderEmbOfFin_mem hKc v) hnot
            rw [hval, pow_one]
        rw [hprod_mon, C_mul_monomial, mul_one, MvPolynomial.coeff_monomial, ite_eq_right]
        intro heq
        exact hm ⟨K, hKmem, heq.symm⟩
    rw [hevc_expand]
    refine Finset.sum_congr rfl fun K _ => ?_
    split_ifs
    · dsimp only
      rw [← mul_assoc, ← map_mul]
      congr 2
      ring
    · simp
  · -- `idx` is not injective: `evc = 0` and `orientedSimplex F idx' = 0`!
    rw [evc_eq_zero_of_not_injective a k l hinj]
    let eCongr : Fin ((k + 1) + (l + 1)) ≃ Fin (k + l + 2) := finCongr (by omega)
    have h0 : orientedSimplex F idx' = 0 :=
      orientedSimplex_eq_zero_of_not_injective F fun h => hinj (fun r₁ r₂ heq => by
        have h' := h (a₁ := eCongr.symm r₁) (a₂ := eCongr.symm r₂)
          (by simpa [idx', eCongr] using heq)
        exact eCongr.symm.injective h')
    have hη0 : η = 0 := Subtype.ext (by simp [η, idx', h0])
    rw [hη0, map_zero, smul_zero]

end SimplicialEVC

end Papers.arxiv_2211_01062
