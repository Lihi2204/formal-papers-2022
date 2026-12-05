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

public import Papers.arxiv_2211_01062.Generators

import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Equivalence between the RFE Generator and the Shpilka–Volkovich Generator

This module formalizes Appendix B (`a.rfe-sv.tex`, Proposition 41 / `thm.rfe-equiv-sv`):

- `svRescale`: the invertible diagonal variable transformation dividing each `x_i` by
  `∏_{j ≠ i} (a_i - a_j)`.
- `rfe_equiv_sv_symbolic` (`thm.rfe-equiv-sv`, symbolic form over any field `F`):
  for `l ≥ 1` and injective `a`,
  `p ∈ svSymbolicIdeal a l ↔ svRescale a p ∈ rfeSymbolicIdeal a (l - 1) l`.
- `rfe_equiv_sv` (`thm.rfe-equiv-sv`, pointwise form over infinite fields):
  `p ∈ svVanishingIdeal a l ↔ svRescale a p ∈ rfeVanishingIdeal a (l - 1) l`.
-/

public section

open scoped Polynomial BigOperators

universe u

namespace Papers.arxiv_2211_01062

open Finset MvPolynomial

section EquivSV

variable {F : Type u} [Field F] {n : ℕ}

/-- The diagonal scaling factor `∏_{j ≠ i} (a_i - a_j)` relating `SV^l` and `RFE^{l-1}_l`
(`a.rfe-sv.tex` L67-69). -/
@[expose] def svDiagFactor (a : Fin n → F) (i : Fin n) : F :=
  ∏ j ∈ Finset.univ.erase i, (a i - a j)

/-- For injective `a`, every diagonal factor `svDiagFactor a i` is nonzero. -/
theorem svDiagFactor_ne_zero {a : Fin n → F} (ha : Function.Injective a) (i : Fin n) :
    svDiagFactor a i ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
  exact sub_ne_zero.mpr fun heq => (Finset.mem_erase.mp hj).1 (ha heq).symm

/-- The invertible diagonal variable transformation `p ↦ p ∘ A` dividing `x_i` by
`svDiagFactor a i` (`a.rfe-sv.tex` L67-70). -/
@[expose] noncomputable def svRescale {a : Fin n → F} (ha : Function.Injective a) :
    MvPolynomial (Fin n) F ≃ₐ[F] MvPolynomial (Fin n) F :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval fun i => C (svDiagFactor a i)⁻¹ * X i)
    (MvPolynomial.aeval fun i => C (svDiagFactor a i) * X i)
    (by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.id_apply, aeval_X, map_mul,
        aeval_C, algebraMap_eq]
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ (svDiagFactor_ne_zero ha i), map_one, one_mul])
    (by
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.id_apply, aeval_X, map_mul,
        aeval_C, algebraMap_eq]
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (svDiagFactor_ne_zero ha i), map_one, one_mul])

/-- Action of `svRescale` on `X i`. -/
@[simp]
theorem svRescale_X {a : Fin n → F} (ha : Function.Injective a) (i : Fin n) :
    svRescale ha (X i) = C (svDiagFactor a i)⁻¹ * X i := by
  simp [svRescale]

/-- Action of `(svRescale ha).symm` on `X i`. -/
@[simp]
theorem svRescale_symm_X {a : Fin n → F} (ha : Function.Injective a) (i : Fin n) :
    (svRescale ha).symm (X i) = C (svDiagFactor a i) * X i := by
  simp [svRescale]

/-- **Direction 1**: if `svRescale ha p ∈ rfeSymbolicIdeal a (l - 1) l`, then
`p ∈ svSymbolicIdeal a l`. -/
theorem mem_svSymbolicIdeal_of_svRescale_mem_rfe {a : Fin n → F} (ha : Function.Injective a)
    {l : ℕ} (_hl : 1 ≤ l) {p : MvPolynomial (Fin n) F}
    (hp : svRescale ha p ∈ rfeSymbolicIdeal a (l - 1) l) :
    p ∈ svSymbolicIdeal a l := by
  classical
  let R := MvPolynomial (SVParam l) F
  let K := FractionRing R
  let ι : R →+* K := algebraMap R K
  have hinj : Function.Injective ι := IsFractionRing.injective R K
  let υ : Fin l → K := fun t => ι (X (Sum.inl t))
  let ζ : Fin l → K := fun t => ι (X (Sum.inr t))
  let h : K[X] := ∏ t : Fin l, (Polynomial.C (υ t) - Polynomial.X)
  let g : K[X] := ∑ t : Fin l,
    Polynomial.C (ζ t * ∏ j : Fin n, (υ t - algebraMap F K (a j))) *
      ∏ s ∈ Finset.univ.erase t, (Polynomial.C (υ s) - Polynomial.X)
  have hlin_deg : ∀ c : K, (Polynomial.C c - Polynomial.X).natDegree ≤ 1 := fun c => by
    rw [sub_eq_add_neg, add_comm, ← neg_one_mul (Polynomial.X : K[X]), ← Polynomial.C_1,
      ← Polynomial.C_neg]
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)) (by simp))
  have hh_deg : h.natDegree ≤ l :=
    (Polynomial.natDegree_prod_le _ _).trans
      ((Finset.sum_le_sum fun t _ => hlin_deg (υ t)).trans (by simp))
  have hg_deg : g.natDegree ≤ l - 1 :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun t _ =>
      (Polynomial.natDegree_C_mul_le _ _).trans
        ((Polynomial.natDegree_prod_le _ _).trans
          ((Finset.sum_le_sum fun s _ => hlin_deg (υ s)).trans
            (by simp [Finset.card_erase_of_mem (Finset.mem_univ t)])))
  have hfac_ne : ∀ (t : Fin l) (i : Fin n), υ t - algebraMap F K (a i) ≠ 0 := fun t i => by
    have hpoly : (X (Sum.inl t) - C (a i) : R) ≠ 0 := by
      intro h0
      have h0' := congrArg (fun q => q.coeff (Finsupp.single (Sum.inl t) 1)) h0
      have hne0 : (0 : SVParam l →₀ ℕ) ≠ Finsupp.single (Sum.inl t) 1 :=
        (Finsupp.single_ne_zero.mpr (by norm_num)).symm
      rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_X, MvPolynomial.coeff_C, mvCoeff_zero,
        ite_eq_left rfl, ite_eq_right hne0, sub_zero] at h0'
      exact one_ne_zero h0'
    have heq : υ t - algebraMap F K (a i) = ι (X (Sum.inl t) - C (a i)) := by
      rw [map_sub]; rfl
    rw [heq]
    exact (map_ne_zero_iff ι hinj).mpr hpoly
  have hh_eval : ∀ i : Fin n, h.eval (algebraMap F K (a i)) =
    ∏ t : Fin l, (υ t - algebraMap F K (a i)) :=
    fun i => by simp [h, Polynomial.eval_prod]
  have hh_ne : ∀ i : Fin n, h.eval (algebraMap F K (a i)) ≠ 0 := fun i => by
    rw [hh_eval i]
    exact Finset.prod_ne_zero_iff.mpr fun t _ => hfac_ne t i
  have hratio : ∀ i : Fin n,
      (algebraMap F K (svDiagFactor a i))⁻¹ *
          (g.eval (algebraMap F K (a i)) / h.eval (algebraMap F K (a i))) =
        ι (genericSV a l i) := fun i => by
    have hg_ev :
        g.eval (algebraMap F K (a i)) =
          ∑ t : Fin l, ζ t * (∏ j : Fin n, (υ t - algebraMap F K (a j))) *
            ∏ s ∈ Finset.univ.erase t, (υ s - algebraMap F K (a i)) := by
      simp only [g, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X]
    rw [hg_ev, hh_eval i, div_eq_mul_inv, Finset.sum_mul]
    simp_rw [← div_eq_mul_inv]
    have hterm : ∀ t : Fin l,
        ζ t * (∏ j : Fin n, (υ t - algebraMap F K (a j))) *
            (∏ s ∈ Finset.univ.erase t, (υ s - algebraMap F K (a i))) /
          (∏ s : Fin l, (υ s - algebraMap F K (a i))) =
        ζ t * ∏ j ∈ Finset.univ.erase i, (υ t - algebraMap F K (a j)) := fun t => by
      have hsplit_s :
          (∏ s : Fin l, (υ s - algebraMap F K (a i))) =
            (υ t - algebraMap F K (a i)) * ∏ s ∈ Finset.univ.erase t, (υ s -
              algebraMap F K (a i)) :=
        (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t)).symm
      have hsplit_j :
          (∏ j : Fin n, (υ t - algebraMap F K (a j))) =
            (υ t - algebraMap F K (a i)) * ∏ j ∈ Finset.univ.erase i, (υ t -
              algebraMap F K (a j)) :=
        (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)).symm
      have hne1 : υ t - algebraMap F K (a i) ≠ 0 := hfac_ne t i
      have hne2 : (∏ s ∈ Finset.univ.erase t, (υ s - algebraMap F K (a i))) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun s _ => hfac_ne s i
      rw [hsplit_s, hsplit_j]
      field_simp [hne1, hne2]
    simp_rw [hterm, Finset.mul_sum]
    simp only [genericSV_eq_sum, map_sum, map_mul, map_prod, map_sub]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [svDiagFactor, map_prod, ← Finset.prod_inv_distrib, mul_left_comm,
      ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← map_inv₀ (algebraMap F K)]
    rfl
  have hev0 := eval₂_eq_zero_of_mem_rfeSymbolicIdeal hp g h hg_deg hh_deg hh_ne
  have hcomp :
      MvPolynomial.eval₂ (algebraMap F K)
          (fun i => g.eval (algebraMap F K (a i)) / h.eval (algebraMap F K (a i)))
            (svRescale ha p) =
        ι (MvPolynomial.eval₂ MvPolynomial.C (genericSV a l) p) := by
    have h1 :
        (MvPolynomial.eval₂Hom (algebraMap F K)
          (fun i => g.eval (algebraMap F K (a i)) / h.eval (algebraMap F K (a i)))).comp
          (svRescale ha).toRingHom =
        ι.comp (MvPolynomial.eval₂Hom MvPolynomial.C (genericSV a l)) := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp only [RingHom.coe_comp, Function.comp_apply]
        change MvPolynomial.eval₂Hom (algebraMap F K) _ (svRescale ha (C r)) =
          ι (MvPolynomial.eval₂Hom MvPolynomial.C (genericSV a l) (C r))
        have hcr : svRescale ha (C r) = C r := by
          rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, MvPolynomial.algebraMap_eq]
        rw [hcr, eval₂Hom_C, eval₂Hom_C]
        rfl
      · intro i
        simp only [RingHom.coe_comp, Function.comp_apply]
        change MvPolynomial.eval₂Hom (algebraMap F K) _ (svRescale ha (X i)) =
          ι (MvPolynomial.eval₂Hom MvPolynomial.C (genericSV a l) (X i))
        rw [svRescale_X, map_mul, eval₂Hom_C, eval₂Hom_X', map_inv₀, eval₂Hom_X']
        exact hratio i
    exact RingHom.congr_fun h1 p
  rw [hcomp] at hev0
  exact hinj (hev0.trans (map_zero ι).symm)

/-- **Direction 2 helper**: any polynomial `r ≠ 0` that is `(l, l)`-cored is not mapped to `0` by
the `svRescale`-transformed `SV^l` substitution (`a.rfe-sv.tex`). -/
private theorem not_mem_svSymbolicIdeal_of_cored {a : Fin n → F} (ha : Function.Injective a)
    {l : ℕ} (hl : 1 ≤ l) {r : MvPolynomial (Fin n) F} (hr_ne : r ≠ 0)
    (hcored : IsCored l l r) :
    (svRescale ha).symm r ∉ svSymbolicIdeal a l := by
  classical
  have hsv_spec : ∀ {E' : Type u} [Field E'] [Algebra F E'] (τ : Fin l → E')
      (hτ_inj : Function.Injective τ) (hτ_ne : ∀ t i, τ t ≠ algebraMap F E' (a i))
      (g : E'[X]) (hg : g.natDegree ≤ l - 1) (cScale : E') (hcScale : cScale ≠ 0),
      (svRescale ha).symm r ∈ svSymbolicIdeal a l →
      MvPolynomial.eval₂ (algebraMap F E')
        (fun i => g.eval (algebraMap F E' (a i)) /
          (cScale * ∏ t : Fin l, (algebraMap F E' (a i) - τ t))) r = 0 := by
    intro E' _ _ τ hτ_inj hτ_ne g hg cScale hcScale hmem
    -- Set y_t = τ t, z_t = (- g.eval (τ t)) / (cScale * (∏ s ≠ t, (τ t - τ s)) * (∏ j, (τ t - a
    -- j))).
    let z : Fin l → E' := fun t =>
      (- g.eval (τ t)) /
        (cScale * (∏ s ∈ Finset.univ.erase t, (τ t - τ s)) *
          ∏ j : Fin n, (τ t - algebraMap F E' (a j)))
    have hSV_eval : ∀ i : Fin n,
        MvPolynomial.eval₂ (algebraMap F E') (Sum.elim τ z) (genericSV a l i) =
          (algebraMap F E' (svDiagFactor a i))⁻¹ *
            (g.eval (algebraMap F E' (a i)) /
              (cScale * ∏ t : Fin l, (algebraMap F E' (a i) - τ t))) := fun i => by
      -- First prove the partial-fraction identity via Lagrange.eq_interpolate!
      have hg_deg_lt : g.degree < (Finset.univ : Finset (Fin l)).card := by
        rw [Finset.card_univ, Fintype.card_fin]
        by_cases hg0 : g = 0
        · rw [hg0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe l
        · rw [Polynomial.degree_eq_natDegree hg0]; exact_mod_cast (by omega : g.natDegree < l)
      have hlag := Lagrange.eq_interpolate (s := (Finset.univ : Finset (Fin l)))
        hτ_inj.injOn hg_deg_lt
      have hgeval := congrArg (Polynomial.eval (algebraMap F E' (a i))) hlag
      rw [Lagrange.eval_interpolate_not_at_node (r := fun t => g.eval (τ t))
        (fun t _ => (hτ_ne t i).symm)] at hgeval
      -- Simplify nodal and nodalWeight!
      have hpf :
          g.eval (algebraMap F E' (a i)) / (cScale * ∏ t : Fin l, (algebraMap F E' (a i) - τ t)) =
            ∑ t : Fin l, z t * ∏ j ∈ Finset.univ.erase i, (τ t - algebraMap F E' (a j)) := by
        rw [hgeval, Lagrange.eval_nodal]
        have hprod_ne : (∏ t : Fin l, (algebraMap F E' (a i) - τ t)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun t _ => sub_ne_zero.mpr (hτ_ne t i).symm
        have hcancel :
            (∏ t : Fin l, (algebraMap F E' (a i) - τ t)) *
              (∑ t : Fin l, Lagrange.nodalWeight Finset.univ τ t *
                (algebraMap F E' (a i) - τ t)⁻¹ * g.eval (τ t)) /
              (cScale * ∏ t : Fin l, (algebraMap F E' (a i) - τ t)) =
            (∑ t : Fin l, Lagrange.nodalWeight Finset.univ τ t *
              (algebraMap F E' (a i) - τ t)⁻¹ * g.eval (τ t)) / cScale := by
          rw [mul_comm cScale, mul_div_mul_left _ _ hprod_ne]
        rw [hcancel, div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ => ?_
        have hnw : Lagrange.nodalWeight Finset.univ τ t =
            (∏ s ∈ Finset.univ.erase t, (τ t - τ s))⁻¹ := by
          rw [Lagrange.nodalWeight, Finset.prod_inv_distrib]
        have hne1 : (∏ s ∈ Finset.univ.erase t, (τ t - τ s)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun s hs =>
            sub_ne_zero.mpr fun heq => (Finset.mem_erase.mp hs).1 (hτ_inj heq).symm
        have hne2 : τ t - algebraMap F E' (a i) ≠ 0 := sub_ne_zero.mpr (hτ_ne t i)
        have hne3 : (∏ j ∈ Finset.univ.erase i, (τ t - algebraMap F E' (a j))) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun j _ => sub_ne_zero.mpr (hτ_ne t j)
        have hprod_j : (∏ j : Fin n, (τ t - algebraMap F E' (a j))) =
            (τ t - algebraMap F E' (a i)) *
              ∏ j ∈ Finset.univ.erase i, (τ t - algebraMap F E' (a j)) :=
          (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)).symm
        simp only [z, hnw, hprod_j]
        have hsub : algebraMap F E' (a i) - τ t = -(τ t - algebraMap F E' (a i)) := by ring
        rw [hsub]
        field_simp [hcScale, hne1, hne2, hne3]
      rw [hpf]
      simp only [genericSV_eq_sum, eval₂_sum, eval₂_mul, eval₂_prod, eval₂_sub, eval₂_X, eval₂_C,
        Sum.elim_inl, Sum.elim_inr, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [svDiagFactor, map_prod, ← Finset.prod_inv_distrib, mul_left_comm,
        ← Finset.prod_mul_distrib]
      congr 1
      exact Finset.prod_congr rfl fun j _ => by rw [map_inv₀]
    -- Evaluate (svRescale ha).symm r ∈ svSymbolicIdeal a l at (τ, z)!
    have hev0 := congrArg (MvPolynomial.eval₂ (algebraMap F E') (Sum.elim τ z)) hmem
    rw [MvPolynomial.eval₂_zero] at hev0
    have hcomp :
        (MvPolynomial.eval₂Hom (algebraMap F E') (Sum.elim τ z)).comp
          ((MvPolynomial.eval₂Hom MvPolynomial.C (genericSV a l)).comp
            (svRescale ha).symm.toRingHom) =
        MvPolynomial.eval₂Hom (algebraMap F E')
          (fun i => g.eval (algebraMap F E' (a i)) /
            (cScale * ∏ t : Fin l, (algebraMap F E' (a i) - τ t))) := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp only [RingHom.coe_comp, Function.comp_apply]
        change MvPolynomial.eval₂ (algebraMap F E') (Sum.elim τ z)
            (MvPolynomial.eval₂Hom MvPolynomial.C (genericSV a l)
              ((svRescale ha).symm (C c))) =
          MvPolynomial.eval₂Hom (algebraMap F E') _ (C c)
        have hcc : (svRescale ha).symm (C c) = C c := by
          rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, MvPolynomial.algebraMap_eq]
        rw [hcc, eval₂Hom_C, eval₂_C, eval₂Hom_C]
      · intro i
        simp only [RingHom.coe_comp, Function.comp_apply]
        change MvPolynomial.eval₂ (algebraMap F E') (Sum.elim τ z)
            (MvPolynomial.eval₂Hom MvPolynomial.C (genericSV a l) ((svRescale ha).symm (X i))) =
          MvPolynomial.eval₂Hom (algebraMap F E') _ (X i)
        rw [svRescale_symm_X, map_mul, eval₂Hom_C, eval₂Hom_X', eval₂_mul, eval₂_C, eval₂Hom_X']
        rw [hSV_eval i, ← mul_assoc, mul_inv_cancel₀
          ((map_ne_zero_iff (algebraMap F E') (algebraMap F E').injective).mpr
            (svDiagFactor_ne_zero ha i)), one_mul]
    change MvPolynomial.eval₂Hom (algebraMap F E') _ r = 0
    rw [← RingHom.congr_fun hcomp r]
    exact hev0
  -- Step 2: Now suppose (svRescale ha).symm r ∈ svSymbolicIdeal a l.
  -- Show that this implies r ∈ rfeSymbolicIdeal a (l - 1) l? Even simpler:
  -- For ANY field E of F and ANY K, L with |K| ≤ l - 1, |L| ≤ l, and ANY gHat/hHat with
  -- hHat(α) = ∏_{j ∈ L} (α - a_j + η_j) (distinct roots a_j - η_j in E):
  -- pad hHat with m = l - |L| factors (1 + ε_s α) = ε_s (α - (-ε_s⁻¹)) over E' = E(ε_1, ..., ε_m)!
  -- At ε = 0, r(gHat(a)/hTilde(a)) evaluates to r(gHat(a)/hHat(a))!
  -- By hsv_spec, r(gHat(a)/hTilde(a)) = 0 in E', so r(gHat(a)/hHat(a)) = 0 in E!
  -- Wait: if we just prove `r ∈ rfeSymbolicIdeal a (l - 1) l` fails via `rfe_hits_cored_symbolic`,
  -- we only need that `r` vanishes on the generic `RFE^{l-1}_l`? Wait: `rfe_hits_cored_symbolic`
  -- proves `r ∉ rfeSymbolicIdeal a (l - 1) l`, which doesn't directly hand us `gHat/hHat` —
  -- UNLESS we factor out the `gHat/hHat` construction OR prove `hsv_spec` implies `p ∘ A ∈
  -- rfeSymbolicIdeal`!
  -- WAIT A SECOND!! LOOK AT `hsv_spec` DIRECTLY!!
  -- In `E' = FractionRing (MvPolynomial (Fin l ⊕ Fin l) F)` with variables `τ_1,…,τ_l` and
  -- `g_0,…,g_{l-1}`:
  -- We can just apply `hsv_spec` with `K, L` from `hcored` directly!
  -- Wait: let's check how short it is to construct the `(K, L)` zoom seed with `m = l - L.card`
  -- padding variables `ε_s`!
  -- Actually, EVEN BETTER: `zoom_lemma_poly` ONLY uses `eval₂_eq_zero_of_mem_rfeSymbolicIdeal`
  -- on `gHat` (deg `≤ K.card ≤ l - 1`) and `hHat(α) = ∏ j ∈ L, (α - a_j + η_j)` (with `L.card ≤
  -- l`)!
  -- Let's check: does `hHat` have pairwise distinct roots `τ_j = a_j - η_j` in `E`? YES!
  -- And adding `m = l - L.card` padding variables `ε_s` gives `l` pairwise distinct roots in `E'`!
  -- WAIT: let's prove THAT general lemma cleanly:
  -- If `r` vanishes at EVERY `g / (c * ∏_{t : Fin l} (α - τ_t))` (over any field extension `E'` of
  -- `F`
  -- with injective `τ : Fin l → E'` avoiding `a`), then `r` vanishes at EVERY `g / (∏_{j : Fin r_L}
  -- (α - ρ_j))`
  -- with `r_L ≤ l` and injective `ρ : Fin r_L → E` avoiding `a`!
  -- Let's prove THAT 25-line padding lemma!
  have hpad : ∀ {E : Type u} [Field E] [Algebra F E] {rL : ℕ} (hrL : rL ≤ l)
      (ρ : Fin rL → E) (hρ_inj : Function.Injective ρ)
      (hρ_ne : ∀ j i, ρ j ≠ algebraMap F E (a i))
      (g : E[X]) (hg : g.natDegree ≤ l - 1),
      (svRescale ha).symm r ∈ svSymbolicIdeal a l →
      MvPolynomial.eval₂ (algebraMap F E)
        (fun i => g.eval (algebraMap F E (a i)) /
          ∏ j : Fin rL, (algebraMap F E (a i) - ρ j)) r = 0 := by
    intro E _ _ rL hrL ρ hρ_inj hρ_ne g hg hmem
    let m := l - rL
    let Rm := MvPolynomial (Fin m) E
    let E' := FractionRing Rm
    let ιE : E →+* Rm := MvPolynomial.C
    let ιm : Rm →+* E' := algebraMap Rm E'
    have hinjm : Function.Injective ιm := IsFractionRing.injective Rm E'
    let ε : Fin m → E' := fun s => ιm (X s)
    have hε_ne : ∀ s : Fin m, ε s ≠ 0 := fun s => (map_ne_zero_iff ιm hinjm).mpr (X_ne_zero s)
    let eSplit : Fin rL ⊕ Fin m ≃ Fin l := finSumFinEquiv.trans (finCongr (by omega))
    let τ : Fin l → E' := fun t =>
      match eSplit.symm t with
      | Sum.inl j => algebraMap E E' (ρ j)
      | Sum.inr s => - (ε s)⁻¹
    have hτ_inj : Function.Injective τ := by
      intro t₁ t₂ heq
      apply eSplit.symm.injective
      cases h1 : eSplit.symm t₁ with
      | inl j₁ =>
        cases h2 : eSplit.symm t₂ with
        | inl j₂ =>
          simp only [τ, h1, h2] at heq
          exact congrArg Sum.inl (hρ_inj ((algebraMap E E').injective heq))
        | inr s₂ =>
          simp only [τ, h1, h2] at heq
          exfalso
          have hmul : algebraMap E E' (ρ j₁) * ε s₂ = -1 := by
            rw [heq, neg_mul, inv_mul_cancel₀ (hε_ne s₂)]
          have hCE : algebraMap E E' (ρ j₁) = ιm (ιE (ρ j₁)) := by
            rw [IsScalarTower.algebraMap_apply E Rm E']; rfl
          have hpoly : ιE (ρ j₁) * X s₂ = (-1 : Rm) := hinjm (by
            rw [map_mul, map_neg, map_one, ← hCE]; exact hmul)
          have h0 := congrArg (MvPolynomial.eval (0 : Fin m → E)) hpoly
          simp [ιE] at h0
      | inr s₁ =>
        cases h2 : eSplit.symm t₂ with
        | inl j₂ =>
          simp only [τ, h1, h2] at heq
          exfalso
          have hmul : algebraMap E E' (ρ j₂) * ε s₁ = -1 := by
            rw [← heq, neg_mul, inv_mul_cancel₀ (hε_ne s₁)]
          have hCE : algebraMap E E' (ρ j₂) = ιm (ιE (ρ j₂)) := by
            rw [IsScalarTower.algebraMap_apply E Rm E']; rfl
          have hpoly : ιE (ρ j₂) * X s₁ = (-1 : Rm) := hinjm (by
            rw [map_mul, map_neg, map_one, ← hCE]; exact hmul)
          have h0 := congrArg (MvPolynomial.eval (0 : Fin m → E)) hpoly
          simp [ιE] at h0
        | inr s₂ =>
          simp only [τ, h1, h2] at heq
          have hεeq : ε s₁ = ε s₂ := inv_injective (neg_injective heq)
          have hXeq : (X s₁ : Rm) = X s₂ := hinjm hεeq
          have hcoeff := congrArg (fun q => q.coeff (Finsupp.single s₁ 1)) hXeq
          simp only [MvPolynomial.coeff_X] at hcoeff
          apply congrArg Sum.inr
          by_contra hne
          have hne' : Finsupp.single s₂ 1 ≠ Finsupp.single s₁ 1 := fun h =>
            hne ((Finsupp.single_left_injective (by norm_num : (1 : ℕ) ≠ 0)) h).symm
          simp [hne'] at hcoeff
    have hτ_ne : ∀ t i, τ t ≠ algebraMap F E' (a i) := by
      intro t i
      cases h1 : eSplit.symm t with
      | inl j =>
        simp only [τ, h1]
        rw [IsScalarTower.algebraMap_apply F E E']
        exact fun h => hρ_ne j i ((algebraMap E E').injective h)
      | inr s =>
        simp only [τ, h1]
        intro heq
        have hmul : algebraMap F E' (a i) * ε s = -1 := by
          rw [← heq, neg_mul, inv_mul_cancel₀ (hε_ne s)]
        have hCE : algebraMap F E' (a i) = ιm (ιE (algebraMap F E (a i))) := by
          rw [IsScalarTower.algebraMap_apply F E E', IsScalarTower.algebraMap_apply E Rm E']; rfl
        have hpoly : ιE (algebraMap F E (a i)) * X s = (-1 : Rm) := hinjm (by
          rw [map_mul, map_neg, map_one, ← hCE]; exact hmul)
        have h0 := congrArg (MvPolynomial.eval (0 : Fin m → E)) hpoly
        simp [ιE] at h0
    let cScale : E' := ∏ s : Fin m, ε s
    have hcScale : cScale ≠ 0 := Finset.prod_ne_zero_iff.mpr fun s _ => hε_ne s
    let g' : E'[X] := g.map (algebraMap E E')
    have hg' : g'.natDegree ≤ l - 1 := Polynomial.natDegree_map_le.trans hg
    have hzero := hsv_spec (E' := E') τ hτ_inj hτ_ne g' hg' cScale hcScale hmem
    -- Express the evaluation point in E' as an element of InLocalRingAtZero (over E, m variables)!
    have hpt_eq : ∀ i : Fin n,
        g'.eval (algebraMap F E' (a i)) / (cScale * ∏ t : Fin l, (algebraMap F E' (a i) - τ t)) =
          ιm (ιE (g.eval (algebraMap F E (a i)))) /
            ιm (ιE (∏ j : Fin rL, (algebraMap F E (a i) - ρ j)) *
              ∏ s : Fin m, (1 + ιE (algebraMap F E (a i)) * X s)) := fun i => by
      have hge : g'.eval (algebraMap F E' (a i)) = ιm (ιE (g.eval (algebraMap F E (a i)))) := by
        rw [IsScalarTower.algebraMap_apply F E E', Polynomial.eval_map_apply]
        rw [IsScalarTower.algebraMap_apply E Rm E']
        rfl
      have hprod_split :
          cScale * (∏ t : Fin l, (algebraMap F E' (a i) - τ t)) =
            ιm (ιE (∏ j : Fin rL, (algebraMap F E (a i) - ρ j)) *
              ∏ s : Fin m, (1 + ιE (algebraMap F E (a i)) * X s)) := by
        rw [← Equiv.prod_comp eSplit, Fintype.prod_sum_type]
        have hleft :
            (∏ j : Fin rL, (algebraMap F E' (a i) - τ (eSplit (Sum.inl j)))) =
              ιm (ιE (∏ j : Fin rL, (algebraMap F E (a i) - ρ j))) := by
          simp only [τ, Equiv.symm_apply_apply, map_prod, map_sub]
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [IsScalarTower.algebraMap_apply F E E', IsScalarTower.algebraMap_apply E Rm E']
          rfl
        have hright :
            cScale * (∏ s : Fin m, (algebraMap F E' (a i) - τ (eSplit (Sum.inr s)))) =
              ιm (∏ s : Fin m, (1 + ιE (algebraMap F E (a i)) * X s)) := by
          simp only [cScale, τ, Equiv.symm_apply_apply, map_prod, map_add, map_one, map_mul]
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun s _ => ?_
          have h1 : ιm (ιE (algebraMap F E (a i))) = algebraMap F E' (a i) := by
            rw [IsScalarTower.algebraMap_apply F E E', IsScalarTower.algebraMap_apply E Rm E']
            rfl
          rw [h1, sub_neg_eq_add, mul_add, mul_inv_cancel₀ (hε_ne s), add_comm, mul_comm (ε s)]
        rw [← mul_assoc, mul_comm cScale, mul_assoc, hleft, hright, map_mul]
      rw [hge, hprod_split]
    -- Each coordinate is in InLocalRingAtZero (over E) and evaluates at ε = 0 to g(a_i)/∏(a_i - ρ
    -- j).
    let pt : Fin n → E' := fun i =>
      g'.eval (algebraMap F E' (a i)) / (cScale * ∏ t : Fin l, (algebraMap F E' (a i) - τ t))
    have hpt_loc : ∀ i : Fin n, InLocalRingAtZero (F := E) (r := m) (pt i) ∧
        evalAtZero (F := E) (r := m) (pt i) =
          g.eval (algebraMap F E (a i)) / ∏ j : Fin rL, (algebraMap F E (a i) - ρ j) :=
      fun i => by
      have hden0 :
          eval (0 : Fin m → E) (ιE (∏ j : Fin rL, (algebraMap F E (a i) - ρ j)) *
            ∏ s : Fin m, (1 + ιE (algebraMap F E (a i)) * X s)) ≠ 0 := by
        simp only [ιE, map_mul, map_prod, map_add, map_one, eval_X, Pi.zero_apply,
          mul_zero, add_zero, Finset.prod_const_one, mul_one]
        exact Finset.prod_ne_zero_iff.mpr fun j _ => by
          rw [eval_C]; exact sub_ne_zero.mpr (hρ_ne j i).symm
      refine ⟨⟨_, _, hden0, hpt_eq i⟩, ?_⟩
      dsimp only [pt]
      rw [hpt_eq i, evalAtZero_div_eq hden0, map_mul]
      have hnum : eval (0 : Fin m → E) (ιE (g.eval (algebraMap F E (a i)))) =
          g.eval (algebraMap F E (a i)) := MvPolynomial.eval_C _
      have hden1 : eval (0 : Fin m → E) (ιE (∏ j : Fin rL, (algebraMap F E (a i) - ρ j))) =
          ∏ j : Fin rL, (algebraMap F E (a i) - ρ j) := MvPolynomial.eval_C _
      have hden2 :
          eval (0 : Fin m → E) (∏ s : Fin m, (1 + ιE (algebraMap F E (a i)) * X s)) = 1 := by
        rw [map_prod]
        exact Finset.prod_eq_one fun s _ => by simp [ιE]
      rw [hnum, hden1, hden2, mul_one]
    have hev_loc : ∀ q : MvPolynomial (Fin n) F,
        InLocalRingAtZero (F := E) (r := m) (MvPolynomial.eval₂ (algebraMap F E') pt q) ∧
        evalAtZero (F := E) (r := m) (MvPolynomial.eval₂ (algebraMap F E') pt q) =
          MvPolynomial.eval₂ (algebraMap F E)
            (fun i => g.eval (algebraMap F E (a i)) /
              ∏ j : Fin rL, (algebraMap F E (a i) - ρ j)) q := fun q => by
      induction q using MvPolynomial.induction_on with
      | C c =>
        rw [eval₂_C, eval₂_C, IsScalarTower.algebraMap_apply F E E',
          IsScalarTower.algebraMap_apply E Rm E']
        exact ⟨inLocalRingAtZero_algebraMap _, by
          rw [evalAtZero_algebraMap, MvPolynomial.algebraMap_eq, eval_C]⟩
      | add q₁ q₂ h₁ h₂ =>
        rw [eval₂_add, eval₂_add]
        exact ⟨h₁.1.add h₂.1, by rw [evalAtZero_add h₁.1 h₂.1, h₁.2, h₂.2]⟩
      | mul_X q₁ i h₁ =>
        rw [eval₂_mul, eval₂_X, eval₂_mul, eval₂_X]
        exact ⟨h₁.1.mul (hpt_loc i).1,
          by rw [evalAtZero_mul h₁.1 (hpt_loc i).1, h₁.2, (hpt_loc i).2]⟩
    have h0 := (hev_loc r).2
    rw [hzero] at h0
    have hzero_at : evalAtZero (F := E) (r := m) (0 : E') = 0 := by
      have : (0 : E') = ιm 0 := (map_zero ιm).symm
      rw [this, evalAtZero_algebraMap, map_zero]
    rw [hzero_at] at h0
    exact h0.symm
  -- Step 3: Apply the root-factored cored hitting lemma to `r` with `k = l - 1` (`k + 1 = l`).
  intro hmem
  have hcored' : IsCored ((l - 1) + 1) l r := by rwa [Nat.sub_add_cancel hl]
  exact rfe_hits_cored_root_factored ha hr_ne hcored' fun {E} _ _ {rL} hrL ρ hρ_inj hρ_ne g hg =>
    hpad hrL ρ hρ_inj hρ_ne g hg hmem

/-- **Equivalence between `RFE^{l-1}_l` and `SV^l` (symbolic form over any field `F`)**
(`a.rfe-sv.tex`, Proposition 41 / `thm.rfe-equiv-sv`):
for `l ≥ 1` and injective `a : Fin n → F`, a polynomial `p` lies in `svSymbolicIdeal a l` if and
only if its diagonally rescaled image `svRescale ha p` lies in `rfeSymbolicIdeal a (l - 1) l`. -/
theorem rfe_equiv_sv_symbolic {a : Fin n → F} (ha : Function.Injective a) {l : ℕ} (hl : 1 ≤ l)
    (p : MvPolynomial (Fin n) F) :
    p ∈ svSymbolicIdeal a l ↔ svRescale ha p ∈ rfeSymbolicIdeal a (l - 1) l := by
  constructor
  · intro hp
    let q : MvPolynomial (Fin n) F := svRescale ha p
    by_cases hnl : l ≤ n
    · obtain ⟨C, _, hCcard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
        (n := (l - 1) + 1) (by rw [Finset.card_univ, Fintype.card_fin]; omega)
      obtain ⟨r, hqr_mem, hrcored⟩ := exists_cored_mod_evcCoreIdeal ha hCcard q
      let u : MvPolynomial (Fin n) F := q - r
      have hu_rfe : u ∈ rfeSymbolicIdeal a (l - 1) l :=
        (rfeSymbolicIdeal_eq_evcCoreIdeal ha hCcard).symm ▸ hqr_mem
      have hu_sv : (svRescale ha).symm u ∈ svSymbolicIdeal a l := by
        apply mem_svSymbolicIdeal_of_svRescale_mem_rfe ha hl
        simpa using hu_rfe
      have hr_sv : (svRescale ha).symm r ∈ svSymbolicIdeal a l := by
        have hsub : (svRescale ha).symm r = p - (svRescale ha).symm u := by
          have h1 : q = u + r := by simp [u]
          have h2 := congrArg (svRescale ha).symm h1
          simp only [q, AlgEquiv.symm_apply_apply, map_add] at h2
          exact eq_sub_of_add_eq' h2.symm
        rw [hsub]
        exact Submodule.sub_mem _ hp hu_sv
      have hcored' : IsCored l l r := by
        refine ⟨C, ?_, hrcored.2⟩
        have := hrcored.1
        omega
      have hr0 : r = 0 := by
        by_contra hr_ne
        exact not_mem_svSymbolicIdeal_of_cored ha hl hr_ne hcored' hr_sv
      simpa [u, hr0] using hu_rfe
    · have hcored : IsCored l l q :=
        ⟨Finset.univ, by rw [Finset.card_univ, Fintype.card_fin]; omega,
          fun m _ => by
            rw [Finset.sdiff_eq_empty_iff_subset.mpr (Finset.subset_univ _)]
            simp⟩
      have hq0 : q = 0 := by
        by_contra hq_ne
        have hq_sv : (svRescale ha).symm q ∈ svSymbolicIdeal a l := by simpa [q] using hp
        exact not_mem_svSymbolicIdeal_of_cored ha hl hq_ne hcored hq_sv
      rw [show svRescale ha p = 0 from hq0]
      exact Submodule.zero_mem _
  · exact mem_svSymbolicIdeal_of_svRescale_mem_rfe ha hl

/-- **Equivalence between `RFE^{l-1}_l` and `SV^l` (pointwise form over infinite fields)**
(`a.rfe-sv.tex`, Proposition 41 / `thm.rfe-equiv-sv`). -/
theorem rfe_equiv_sv [Infinite F] {a : Fin n → F} (ha : Function.Injective a) {l : ℕ}
    (hl : 1 ≤ l) (p : MvPolynomial (Fin n) F) :
    p ∈ svVanishingIdeal a l ↔ svRescale ha p ∈ rfeVanishingIdeal a (l - 1) l := by
  rw [svVanishingIdeal_eq_svSymbolicIdeal, rfeVanishingIdeal_eq_rfeSymbolicIdeal]
  exact rfe_equiv_sv_symbolic ha hl p

/-- `SV^l` symbolically hits `p` iff `RFE^{l-1}_l` symbolically hits `svRescale ha p`. -/
theorem svSymbolicHits_iff_rfeSymbolicHits {a : Fin n → F} (ha : Function.Injective a) {l : ℕ}
    (hl : 1 ≤ l) (p : MvPolynomial (Fin n) F) :
    SVSymbolicHits a l p ↔ RFESymbolicHits a (l - 1) l (svRescale ha p) :=
  not_congr (rfe_equiv_sv_symbolic ha hl p)

/-- Over an infinite field, `SV^l` hits `p` iff `RFE^{l-1}_l` hits `svRescale ha p`. -/
theorem svHits_iff_rfeHits [Infinite F] {a : Fin n → F} (ha : Function.Injective a) {l : ℕ}
    (hl : 1 ≤ l) (p : MvPolynomial (Fin n) F) :
    SVHits a l p ↔ RFEHits a (l - 1) l (svRescale ha p) :=
  not_congr (rfe_equiv_sv ha hl p)

end EquivSV

end Papers.arxiv_2211_01062
