module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. A. Seyed Fakhari, "Lower bounds for the
   depth of second power of edge ideals", arXiv:2202.12661v1, https://arxiv.org/abs/2202.12661.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2202_12661.PolarizationDepth
public import Papers.arxiv_2202_12661.StarPacking

import PaperLib.RingTheory.Depth.Exact
import PaperLib.RingTheory.Depth.Grade
import PaperLib.RingTheory.GradedResolution.HomogeneousDepth
import TauCeti.RingTheory.Depth.Basic
import TauCeti.RingTheory.MvPolynomial.Ideal

/-!
# Depth of Edge Ideals, Colon Intersections, and Polarized Quadratic Colon Ideals

This module formalizes Proposition 2.1, Lemma 3.3, Corollary 3.4, and Lemma 3.5 of
S. A. Seyed Fakhari, *Lower bounds for the depth of second power of edge ideals*
(`arXiv:2202.12661v1`), in Lean with standard axioms over arbitrary universes `K : Type u`,
`V : Type v`:

1. **Exact-sequence and elimination depth helpers**:
   `depth_quotient_colon_inf_sup_le`, `depth_ideal_colon_inf_sup_le`,
   `depth_quotient_mayerVietoris_le`, `depth_ideal_map_rename_compl_sup_coordVarIdeal`, and
   `depth_quotient_edgeIdeal_of_isolated`.
2. **Proposition 2.1**:
   `packingNumber_le_depth_quotient_edgeIdeal` and
   `packingNumber_add_one_le_depth_edgeIdeal` ($\mathrm{depth}_S\, I(G) \ge \alpha_2(G) + 1$).
3. **Lemma 3.3 and Corollary 3.4**:
   `depth_colon_edgeIdeal_induce_compl_inf_ge` and
   `depth_commonNeighborGraph_sup_coordVarIdeal_ge`.
4. **Lemma 3.5**:
   `depth_colon_edgeIdeal_induce_compl_sq_mul_X_ge`,
   `depth_colon_edgeIdeal_induce_compl_sq_mul_X_ge_of_whiskeredTriangle_free`,
   `depth_colon_edgeIdeal_induce_compl_sq_mul_X_ge_of_cliqueFree_three`, and their signed
   `WithTop ℤ` companions.

## Main declarations

* `Papers.arxiv_2202_12661.depth_quotient_colon_inf_sup_le`
* `Papers.arxiv_2202_12661.depth_ideal_colon_inf_sup_le`
* `Papers.arxiv_2202_12661.depth_ideal_map_rename_compl_sup_coordVarIdeal`
* `Papers.arxiv_2202_12661.packingNumber_le_depth_quotient_edgeIdeal`
* `Papers.arxiv_2202_12661.packingNumber_add_one_le_depth_edgeIdeal`
* `Papers.arxiv_2202_12661.depth_colon_edgeIdeal_induce_compl_inf_ge`
* `Papers.arxiv_2202_12661.depth_commonNeighborGraph_sup_coordVarIdeal_ge`
* `Papers.arxiv_2202_12661.depth_colon_edgeIdeal_induce_compl_sq_mul_X_ge`
  (with `_of_whiskeredTriangle_free` and `_of_cliqueFree_three` sharpenings)

## Source correspondence

Cites `main.tex` (`arXiv:2202.12661v1`):
* Proposition 2.1 (, lines 120–122):
  `packingNumber_le_depth_quotient_edgeIdeal`,
  `packingNumber_add_one_le_depth_edgeIdeal`.
* Lemma 3.3 (, lines 166–229):
  `depth_colon_edgeIdeal_induce_compl_inf_ge`.
* Corollary 3.4 (, lines 233–239):
  `depth_commonNeighborGraph_sup_coordVarIdeal_ge`.
* Lemma 3.5 (, lines 243–335):
  `depth_colon_edgeIdeal_induce_compl_sq_mul_X_ge`,
  `depth_colon_edgeIdeal_induce_compl_sq_mul_X_ge_of_whiskeredTriangle_free`, and
  `depth_colon_edgeIdeal_induce_compl_sq_mul_X_ge_of_cliqueFree_three`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators DirectSum Pointwise

universe u v

namespace Papers.arxiv_2202_12661

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### 1. Depth Exact Sequences, Elimination, and Isolated-Vertex Reduction -/

section DepthExactHelpers

/-- **Colon short exact sequence depth bound for quotients.** Over any commutative ring `R`,
ideals `K, I : Ideal R`, and element `a : R`,
`K.depth (R ⧸ I.colon {a}) ⊓ K.depth (R ⧸ (I ⊔ Ideal.span {a})) ≤ K.depth (R ⧸ I)`. -/
theorem depth_quotient_colon_inf_sup_le {R : Type u} [CommRing R] (K I : Ideal R) (a : R) :
    K.depth (ModuleCat.of R (R ⧸ I.colon {a})) ⊓
        K.depth (ModuleCat.of R (R ⧸ (I ⊔ Ideal.span {a}))) ≤
      K.depth (ModuleCat.of R (R ⧸ I)) := by
  let f : R ⧸ I.colon {a} →ₗ[R] R ⧸ I :=
    Submodule.liftQ (I.colon {a}) (I.mkQ.comp (LinearMap.mulLeft R a)) fun x hx ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mulLeft_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, mul_comm]
      exact Submodule.mem_colon_singleton.mp hx
  let g : R ⧸ I →ₗ[R] R ⧸ (I ⊔ Ideal.span {a}) :=
    Submodule.factor (le_sup_left : I ≤ I ⊔ Ideal.span {a})
  have hf_inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    induction x using Submodule.Quotient.induction_on with | H r =>
    change I.mkQ (a * r) = 0 at hx
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mul_comm] at hx
    exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_colon_singleton.mpr hx)
  have hg_surj : Function.Surjective g := Submodule.factor_surjective _
  have hfg_ex : Function.Exact f g := by
    intro x
    induction x using Submodule.Quotient.induction_on with | H r =>
    change Submodule.mkQ (I ⊔ Ideal.span {a}) r = 0 ↔ _
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_sup]
    refine ⟨fun ⟨b, hbI, c, hca, hbc⟩ ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩
    · obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hca
      refine ⟨Ideal.Quotient.mk (I.colon {a}) s, ?_⟩
      change I.mkQ (a * s) = Submodule.mkQ I r
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      have hdiff : a * s - r = -b := by rw [← hbc]; ring
      exact hdiff ▸ I.neg_mem hbI
    · induction z using Submodule.Quotient.induction_on with | H s =>
      change I.mkQ (a * s) = Submodule.mkQ I r at hz
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at hz
      refine ⟨r - a * s, ?_, s * a, Ideal.mem_span_singleton'.mpr ⟨s, rfl⟩, by ring⟩
      have hdiff : r - a * s = -(a * s - r) := by ring
      exact hdiff ▸ I.neg_mem hz
  exact Ideal.depth_min_fst_trd_le_snd_of_exact K f g hfg_ex hf_inj hg_surj

private lemma le_idealOfVars_of_isHomogeneous_ne_top {K : Type u} {V : Type v} [Field K]
    {I : Ideal (MvPolynomial V K)} (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule V K))
    (hItop : I ≠ ⊤) : I ≤ MvPolynomial.idealOfVars V K := by
  classical
  intro f hf
  rw [← MvPolynomial.ker_constantCoeff, RingHom.mem_ker]
  let f0 : MvPolynomial V K := DirectSum.decompose (MvPolynomial.homogeneousSubmodule V K) f 0
  have hcc : MvPolynomial.constantCoeff f0 = MvPolynomial.constantCoeff f := by
    conv_rhs => rw [← DirectSum.sum_support_decompose (MvPolynomial.homogeneousSubmodule V K) f,
      map_sum]
    rw [Finset.sum_eq_single 0]
    · intro p _ hp0
      have hdeg := (MvPolynomial.mem_homogeneousSubmodule p _).mp
        (DirectSum.decompose (MvPolynomial.homogeneousSubmodule V K) f p).2
      rw [MvPolynomial.constantCoeff_eq]
      exact hdeg.coeff_eq_zero (by simpa using hp0.symm)
    · intro h0
      have hz : DirectSum.decompose (MvPolynomial.homogeneousSubmodule V K) f 0 = 0 :=
        DFinsupp.notMem_support_iff.mp h0
      rw [hz, ZeroMemClass.coe_zero, map_zero]
  have hC : f0 = MvPolynomial.C (MvPolynomial.constantCoeff f) := by
    have hf0_deg : f0.totalDegree = 0 :=
      (MvPolynomial.totalDegree_zero_iff_isHomogeneous (p := f0)).mpr
        ((MvPolynomial.mem_homogeneousSubmodule 0 f0).mp
          (DirectSum.decompose (MvPolynomial.homogeneousSubmodule V K) f 0).2)
    calc f0 = MvPolynomial.C (f0.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hf0_deg
      _ = MvPolynomial.C (MvPolynomial.constantCoeff f0) := by rw [MvPolynomial.constantCoeff_eq]
      _ = MvPolynomial.C (MvPolynomial.constantCoeff f) := by rw [hcc]
  exact by_contra fun hne ↦ hItop (Ideal.eq_top_of_isUnit_mem I (hC ▸ hI 0 hf)
    (IsUnit.map MvPolynomial.C (isUnit_iff_ne_zero.mpr hne)))

/-- **Colon short exact sequence depth bound for homogeneous ideals.** Over `[Field K] [Finite V]`,
for any homogeneous ideal `I ≠ ⊤` of `MvPolynomial V K` and element `a ∈ idealOfVars V K` such that
`I.colon {a}` and `I ⊔ Ideal.span {a}` are homogeneous,
`depth ↥(I.colon {a}) ⊓ depth ↥(I ⊔ Ideal.span {a}) ≤ depth ↥I`. -/
theorem depth_ideal_colon_inf_sup_le {K : Type u} {V : Type v} [Field K] [Finite V]
    {I : Ideal (MvPolynomial V K)} {a : MvPolynomial V K}
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule V K))
    (hCol : (I.colon {a}).IsHomogeneous (MvPolynomial.homogeneousSubmodule V K))
    (hSup : (I ⊔ Ideal.span {a}).IsHomogeneous (MvPolynomial.homogeneousSubmodule V K))
    (hItop : I ≠ ⊤) (ha : a ∈ MvPolynomial.idealOfVars V K) :
    (MvPolynomial.idealOfVars V K).depth
          (ModuleCat.of (MvPolynomial V K) ↥(I.colon {a})) ⊓
        (MvPolynomial.idealOfVars V K).depth
          (ModuleCat.of (MvPolynomial V K) ↥(I ⊔ Ideal.span {a})) ≤
      (MvPolynomial.idealOfVars V K).depth (ModuleCat.of (MvPolynomial V K) ↥I) := by
  by_cases hIbot : I = ⊥
  · subst hIbot
    have : Subsingleton ↥(⊥ : Ideal (MvPolynomial V K)) := inferInstance
    exact le_top.trans_eq (Ideal.depth_eq_top_of_subsingleton (MvPolynomial.idealOfVars V K)
      (ModuleCat.of (MvPolynomial V K) ↥(⊥ : Ideal (MvPolynomial V K)))).symm
  · by_cases hCol_top : I.colon {a} = ⊤
    · have haI : a ∈ I := by
        have h1 : (1 : MvPolynomial V K) ∈ I.colon {a} := hCol_top.symm ▸ Submodule.mem_top
        simpa using Submodule.mem_colon_singleton.mp h1
      have hsup_eq : I ⊔ Ideal.span {a} = I := sup_of_le_left (Ideal.span_le.mpr (by simpa))
      rw [hsup_eq]
      exact inf_le_right
    · have hIle : I ≤ MvPolynomial.idealOfVars V K :=
        le_idealOfVars_of_isHomogeneous_ne_top hI hItop
      have hSuple : I ⊔ Ideal.span {a} ≤ MvPolynomial.idealOfVars V K :=
        sup_le hIle (Ideal.span_le.mpr (by simpa))
      have hSup_top : I ⊔ Ideal.span {a} ≠ ⊤ :=
        ne_top_of_le_ne_top (MvPolynomial.isMaximal_idealOfVars V K).ne_top hSuple
      have hSup_bot : I ⊔ Ideal.span {a} ≠ ⊥ := fun hb ↦
        hIbot (le_bot_iff.mp (hb ▸ le_sup_left))
      have hCol_bot : I.colon {a} ≠ ⊥ := fun hb ↦
        hIbot (le_bot_iff.mp (hb ▸ Ideal.le_colon))
      rw [MvPolynomial.depth_idealOfVars_ideal_eq_depth_quotient_add_one hCol hCol_bot hCol_top,
        MvPolynomial.depth_idealOfVars_ideal_eq_depth_quotient_add_one hSup hSup_bot hSup_top,
        MvPolynomial.depth_idealOfVars_ideal_eq_depth_quotient_add_one hI hIbot hItop]
      have hq := depth_quotient_colon_inf_sup_le (MvPolynomial.idealOfVars V K) I a
      rcases le_total
          ((MvPolynomial.idealOfVars V K).depth
            (ModuleCat.of (MvPolynomial V K) (MvPolynomial V K ⧸ I.colon {a})))
          ((MvPolynomial.idealOfVars V K).depth
            (ModuleCat.of (MvPolynomial V K) (MvPolynomial V K ⧸ (I ⊔ Ideal.span {a})))) with
          h12 | h21
      · refine inf_le_left.trans ?_
        have hq' := (le_inf le_rfl h12).trans hq
        gcongr
      · refine inf_le_right.trans ?_
        have hq' := (le_inf h21 le_rfl).trans hq
        gcongr

/-- **Mayer–Vietoris quotient depth lower bound.** For any commutative ring `R` and ideals
`K, I, J : Ideal R`,
`K.depth (R ⧸ I) ⊓ K.depth (R ⧸ J) ⊓ (K.depth (R ⧸ (I ⊔ J)) + 1) ≤ K.depth (R ⧸ (I ⊓ J))`. -/
theorem depth_quotient_mayerVietoris_le {R : Type u} [CommRing R] (K I J : Ideal R) :
    K.depth (ModuleCat.of R (R ⧸ I)) ⊓ K.depth (ModuleCat.of R (R ⧸ J)) ⊓
        (K.depth (ModuleCat.of R (R ⧸ (I ⊔ J))) + 1) ≤
      K.depth (ModuleCat.of R (R ⧸ (I ⊓ J))) := by
  have h := Ideal.depth_min_snd_trd_add_one_le_fst_of_exact K
    (Ideal.mayerVietorisQuotientLeft I J) (Ideal.mayerVietorisQuotientRight I J)
    (Ideal.exact_mayerVietorisQuotient I J) (Ideal.injective_mayerVietorisQuotientLeft I J)
    (Ideal.surjective_mayerVietorisQuotientRight I J)
  rwa [Ideal.depth_prod K (R ⧸ I) (R ⧸ J)] at h

/-- **Multi-variable coordinate elimination for ideal depth.** Over `[Field K] [Finite W]`, for any
subset `B : Set W` and nonzero proper homogeneous ideal `I'` of `MvPolynomial ↥Bᶜ K`, adjoining
`coordVarIdeal K B` preserves the `idealOfVars`-depth of the ideal itself. -/
theorem depth_ideal_map_rename_compl_sup_coordVarIdeal {K : Type u} {W : Type v}
    [Field K] [Finite W] (B : Set W) {I' : Ideal (MvPolynomial ↥Bᶜ K)}
    (hI' : I'.IsHomogeneous (MvPolynomial.homogeneousSubmodule ↥Bᶜ K))
    (hbot : I' ≠ ⊥) (htop : I' ≠ ⊤) :
    (MvPolynomial.idealOfVars W K).depth
        (ModuleCat.of (MvPolynomial W K)
          ↥(I'.map (MvPolynomial.rename (Subtype.val : ↥Bᶜ → W)).toRingHom ⊔
            MvPolynomial.coordVarIdeal K B)) =
      (MvPolynomial.idealOfVars ↥Bᶜ K).depth
        (ModuleCat.of (MvPolynomial ↥Bᶜ K) ↥I') := by
  let S := MvPolynomial W K
  let J : Ideal S :=
    I'.map (MvPolynomial.rename (Subtype.val : ↥Bᶜ → W)).toRingHom ⊔
      MvPolynomial.coordVarIdeal K B
  have hJhom : J.IsHomogeneous (MvPolynomial.homogeneousSubmodule W K) :=
    (isHomogeneous_map_rename Subtype.val hI').sup
      (MvPolynomial.isSquarefreeMonomialIdeal_coordVarIdeal K B).isHomogeneous
  have hJbot : J ≠ ⊥ := fun hJb ↦ hbot <| by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hmem : MvPolynomial.rename (Subtype.val : ↥Bᶜ → W) x ∈ J :=
      Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hx)
    rw [hJb, Ideal.mem_bot] at hmem
    exact MvPolynomial.rename_injective Subtype.val Subtype.val_injective
      (hmem.trans (map_zero _).symm)
  have hI'le : I' ≤ MvPolynomial.idealOfVars ↥Bᶜ K :=
    le_idealOfVars_of_isHomogeneous_ne_top hI' htop
  have hJle : J ≤ MvPolynomial.idealOfVars W K := by
    refine sup_le ?_ ?_
    · rw [Ideal.map_le_iff_le_comap]
      intro f hf
      have hf' := hI'le hf
      rw [← MvPolynomial.ker_constantCoeff, RingHom.mem_ker] at hf'
      rw [Ideal.mem_comap, ← MvPolynomial.ker_constantCoeff, RingHom.mem_ker]
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.constantCoeff_rename]
      exact hf'
    · rw [MvPolynomial.coordVarIdeal_def, Ideal.span_le]
      rintro _ ⟨w, _, rfl⟩
      exact Ideal.subset_span ⟨w, rfl⟩
  have hJtop : J ≠ ⊤ :=
    ne_top_of_le_ne_top (MvPolynomial.isMaximal_idealOfVars W K).ne_top hJle
  rw [MvPolynomial.depth_idealOfVars_ideal_eq_depth_quotient_add_one hJhom hJbot hJtop,
    MvPolynomial.depth_idealOfVars_ideal_eq_depth_quotient_add_one hI' hbot htop,
    depth_quotient_map_rename_compl_sup_coordVarIdeal B hI']

/-- **Isolated-vertex depth shift for edge ideals.** Over `[Field K] [Finite W]`, deleting a set
`B : Set W` of isolated vertices of `H : SimpleGraph W` decreases the quotient `idealOfVars`-depth
of `H.edgeIdeal K` by `(B.ncard : ℕ∞)`. -/
theorem depth_quotient_edgeIdeal_of_isolated {K : Type u} {W : Type v} [Field K] [Finite W]
    (H : SimpleGraph W) (B : Set W) (hiso : ∀ b ∈ B, ∀ w : W, ¬ H.Adj b w) :
    (MvPolynomial.idealOfVars W K).depth
        (ModuleCat.of (MvPolynomial W K) (MvPolynomial W K ⧸ H.edgeIdeal K)) =
      (MvPolynomial.idealOfVars ↥Bᶜ K).depth
        (ModuleCat.of (MvPolynomial ↥Bᶜ K)
          (MvPolynomial ↥Bᶜ K ⧸ (H.induce Bᶜ).edgeIdeal K)) +
        (B.ncard : ℕ∞) := by
  have heq : H.edgeIdeal K =
      ((H.induce Bᶜ).edgeIdeal K).map
        (MvPolynomial.rename (Subtype.val : ↥Bᶜ → W)).toRingHom := by
    refine le_antisymm ?_ (SimpleGraph.map_rename_edgeIdeal_le K
      (SimpleGraph.Embedding.induce Bᶜ).toHom)
    rw [SimpleGraph.edgeIdeal_def, Ideal.span_le]
    rintro _ ⟨u, v, hadj, rfl⟩
    have hu : u ∈ Bᶜ := fun huB ↦ hiso u huB v hadj
    have hv : v ∈ Bᶜ := fun hvB ↦ hiso v hvB u hadj.symm
    have hadj' : (H.induce Bᶜ).Adj ⟨u, hu⟩ ⟨v, hv⟩ := hadj
    have hmem := (H.induce Bᶜ).mul_X_mem_edgeIdeal_of_adj K hadj'
    simpa using Ideal.mem_map_of_mem
      (MvPolynomial.rename (Subtype.val : ↥Bᶜ → W)).toRingHom hmem
  rw [heq]
  exact depth_quotient_map_rename_compl B (isHomogeneous_edgeIdeal K (H.induce Bᶜ))

end DepthExactHelpers

/-! ### 2. Proposition 2.1: Star Packing Lower Bound on `depth_S I(G)` -/

section StarPackingDepthBound

private lemma card_lt_of_notMem {V : Type v} [Fintype V] {U : Set V} [Fintype ↥U] {y : V}
    (hy : y ∉ U) :
    Fintype.card ↥U < Fintype.card V := by
  have hle : (insert y U).ncard ≤ Fintype.card V := by
    rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ]
    exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
  rw [Set.ncard_insert_of_notMem hy (Set.toFinite U), ← Nat.card_coe_set_eq U,
    Nat.card_eq_fintype_card] at hle
  omega

/-- **Proposition 2.1 (, quotient depth form).** Over `[Field K] [Fintype V]`,
for any simple graph `G`, `(G.packingNumber : ℕ∞) ≤ depth_𝔪 (S ⧸ G.edgeIdeal K)`. -/
theorem packingNumber_le_depth_quotient_edgeIdeal {K : Type u} {V : Type v}
    [Field K] [Fintype V] (G : SimpleGraph V) :
    (G.packingNumber : ℕ∞) ≤
      (MvPolynomial.idealOfVars V K).depth
        (ModuleCat.of (MvPolynomial V K) (MvPolynomial V K ⧸ G.edgeIdeal K)) := by
  suffices key : ∀ (n : ℕ) (V : Type v) [Fintype V] (G : SimpleGraph V),
      Fintype.card V = n →
      (G.packingNumber : ℕ∞) ≤
        (MvPolynomial.idealOfVars V K).depth
          (ModuleCat.of (MvPolynomial V K) (MvPolynomial V K ⧸ G.edgeIdeal K)) from
    key (Fintype.card V) V G rfl
  intro n
  induction n using Nat.strong_induction_on with | ind n ih =>
  intro V _ G hn
  obtain ⟨T, hT, hTcard⟩ := G.exists_isTwoPacking_card_eq_packingNumber
  by_cases hTempty : T = ∅
  · rw [← hTcard, hTempty, Finset.card_empty, Nat.cast_zero]
    exact bot_le
  · obtain ⟨x, hxT⟩ := Finset.nonempty_iff_ne_empty.mpr hTempty
    classical
    by_cases hadj_ex : ∃ y : V, G.Adj x y
    · obtain ⟨y, hxy⟩ := hadj_ex
      let U₁ : Set V := (G.closedNeighborSet y)ᶜ
      let U₂ : Set V := ({y} : Set V)ᶜ
      have hcard₁ : Fintype.card ↥U₁ < n := by
        rw [← hn]
        exact card_lt_of_notMem (Set.notMem_compl_iff.mpr (G.self_mem_closedNeighborSet y))
      have hcard₂ : Fintype.card ↥U₂ < n := by
        rw [← hn]
        exact card_lt_of_notMem (Set.notMem_compl_iff.mpr (Set.mem_singleton y))
      have hIH₁ := ih (Fintype.card ↥U₁) hcard₁ ↥U₁ (G.induce U₁) rfl
      have hIH₂ := ih (Fintype.card ↥U₂) hcard₂ ↥U₂ (G.induce U₂) rfl
      have hα₁ : G.packingNumber ≤ (G.induce U₁).packingNumber + 1 :=
        packingNumber_le_induce_compl_add_one (Set.Subset.refl _)
      have hy_notMem : y ∉ T := fun hyT ↦ by
        have hne : x ≠ y := G.ne_of_adj hxy
        exact Set.disjoint_left.mp (hT hxT hyT hne)
          ((G.mem_closedNeighborSet x y).mpr (Or.inr hxy))
          (G.self_mem_closedNeighborSet y)
      have hα₂ : G.packingNumber ≤ (G.induce U₂).packingNumber := by
        let T₂ : Finset ↥U₂ := Finset.univ.filter fun u : ↥U₂ ↦ u.1 ∈ T
        have hT₂ : (G.induce U₂).IsTwoPacking (T₂ : Set ↥U₂) := by
          have hcoe : (T₂ : Set ↥U₂) = {u : ↥U₂ | u.1 ∈ (T : Set V)} := by
            ext u; simp [T₂]
          rw [hcoe]
          exact isTwoPacking_induce_compl hT {y}
        have hT₂_card : T₂.card = G.packingNumber := by
          rw [← hTcard]
          refine Finset.card_bij (fun u _ ↦ u.1) (fun u hu ↦ ?_)
            (fun _ _ _ _ h ↦ Subtype.ext h) (fun v hv ↦ ?_)
          · simp only [T₂, Finset.mem_filter, Finset.mem_univ, true_and] at hu
            exact hu
          · have hvy : v ≠ y := fun h ↦ hy_notMem (h ▸ hv)
            exact ⟨⟨v, hvy⟩, by simp [T₂, hv], rfl⟩
        exact hT₂_card ▸ (G.induce U₂).le_packingNumber_of_isTwoPacking hT₂
      have hm₁ : (G.packingNumber : ℕ∞) ≤
          (MvPolynomial.idealOfVars V K).depth
            (ModuleCat.of (MvPolynomial V K)
              (MvPolynomial V K ⧸ (G.edgeIdeal K).colon {MvPolynomial.X y})) := by
        rw [depth_quotient_colon_edgeIdeal_X (K := K) G y]
        calc (G.packingNumber : ℕ∞)
            ≤ (((G.induce U₁).packingNumber + 1 : ℕ) : ℕ∞) := Nat.cast_le.mpr hα₁
          _ = ((G.induce U₁).packingNumber : ℕ∞) + 1 := by push_cast; rfl
          _ ≤ _ := by gcongr
      have hm₂ : (G.packingNumber : ℕ∞) ≤
          (MvPolynomial.idealOfVars V K).depth
            (ModuleCat.of (MvPolynomial V K)
              (MvPolynomial V K ⧸ (G.edgeIdeal K ⊔ Ideal.span {MvPolynomial.X y}))) := by
        rw [depth_quotient_edgeIdeal_sup_span_X (K := K) G y]
        exact (Nat.cast_le.mpr hα₂).trans hIH₂
      exact (le_inf hm₁ hm₂).trans (depth_quotient_colon_inf_sup_le
        (MvPolynomial.idealOfVars V K) (G.edgeIdeal K) (MvPolynomial.X y))
    · push Not at hadj_ex
      have hcard : Fintype.card ↥({x} : Set V)ᶜ < n := by
        rw [← hn]
        exact card_lt_of_notMem (Set.notMem_compl_iff.mpr (Set.mem_singleton x))
      have hIH := ih (Fintype.card ↥({x} : Set V)ᶜ) hcard ↥({x} : Set V)ᶜ
        (G.induce ({x} : Set V)ᶜ) rfl
      have hα : G.packingNumber = (G.induce ({x} : Set V)ᶜ).packingNumber + 1 :=
        packingNumber_eq_induce_compl_singleton_add_one_of_isolated hadj_ex
      have hdep_eq := depth_quotient_edgeIdeal_of_isolated (K := K) G {x} fun b hb w ↦ by
        rw [Set.mem_singleton_iff.mp hb]
        exact hadj_ex w
      rw [Set.ncard_singleton, Nat.cast_one] at hdep_eq
      rw [hα, hdep_eq]
      push_cast
      gcongr

/-- **Proposition 2.1 (, ideal depth form).** Over `[Field K] [Fintype V]`, for any
simple graph `G`, `(G.packingNumber : ℕ∞) + 1 ≤ depth_𝔪 (G.edgeIdeal K)`. -/
theorem packingNumber_add_one_le_depth_edgeIdeal {K : Type u} {V : Type v}
    [Field K] [Fintype V] (G : SimpleGraph V) :
    (G.packingNumber : ℕ∞) + 1 ≤
      (MvPolynomial.idealOfVars V K).depth
        (ModuleCat.of (MvPolynomial V K) ↥(G.edgeIdeal K)) := by
  by_cases hbot : G.edgeIdeal K = ⊥
  · rw [hbot]
    have : Subsingleton ↥(⊥ : Ideal (MvPolynomial V K)) := inferInstance
    exact le_top.trans_eq (Ideal.depth_eq_top_of_subsingleton (MvPolynomial.idealOfVars V K)
      (ModuleCat.of (MvPolynomial V K) ↥(⊥ : Ideal (MvPolynomial V K)))).symm
  · rw [MvPolynomial.depth_idealOfVars_ideal_eq_depth_quotient_add_one
        (isHomogeneous_edgeIdeal K G) hbot (G.edgeIdeal_ne_top K)]
    have hq := packingNumber_le_depth_quotient_edgeIdeal (K := K) G
    gcongr

end StarPackingDepthBound

/-! ### 3. Lemma 3.3 and Corollary 3.4: Depth of Colon Intersections -/

section ColonIntersectionDepth

/-- **Lemma 3.3.** Over `[Field K] [Fintype V]`, if `G.Adj xi xj` and
`A ⊆ G.neighborSet xi ∪ G.neighborSet xj` with `xi, xj ∉ A`, then setting
`J := ((G.induce Aᶜ).edgeIdeal K).colon {X ⟨xi, hxi⟩} ⊓`
`  ((G.induce Aᶜ).edgeIdeal K).colon {X ⟨xj, hxj⟩}`,
we have `(G.packingNumber : ℕ∞) ≤ depth_{S_A} J`. -/
theorem depth_colon_edgeIdeal_induce_compl_inf_ge {K : Type u} {V : Type v}
    [Field K] [Fintype V] (G : SimpleGraph V) {xi xj : V} (hij : G.Adj xi xj)
    {A : Set V} (hA : A ⊆ G.neighborSet xi ∪ G.neighborSet xj) (hxi : xi ∉ A) (hxj : xj ∉ A) :
    (G.packingNumber : ℕ∞) ≤
      (MvPolynomial.idealOfVars ↥Aᶜ K).depth
        (ModuleCat.of (MvPolynomial ↥Aᶜ K)
          ↥(((G.induce Aᶜ).edgeIdeal K).colon {MvPolynomial.X ⟨xi, hxi⟩} ⊓
            ((G.induce Aᶜ).edgeIdeal K).colon {MvPolynomial.X ⟨xj, hxj⟩})) := by
  let HA := G.induce Aᶜ
  let xi' : ↥Aᶜ := ⟨xi, hxi⟩
  let xj' : ↥Aᶜ := ⟨xj, hxj⟩
  let Ii : Ideal (MvPolynomial ↥Aᶜ K) := (HA.edgeIdeal K).colon {MvPolynomial.X xi'}
  let Ij : Ideal (MvPolynomial ↥Aᶜ K) := (HA.edgeIdeal K).colon {MvPolynomial.X xj'}
  let J : Ideal (MvPolynomial ↥Aᶜ K) := Ii ⊓ Ij
  have hA_closed : A ⊆ G.closedNeighborSet xi ∪ G.closedNeighborSet xj := fun z hz ↦
    (hA hz).imp (fun h ↦ G.neighborSet_subset_closedNeighborSet xi h)
      (fun h ↦ G.neighborSet_subset_closedNeighborSet xj h)
  have hbranch_u (u : V) (hu : u ∉ A) (hu_sub : u = xi ∨ u = xj) :
      (G.packingNumber : ℕ∞) ≤
        (MvPolynomial.idealOfVars ↥Aᶜ K).depth
            (ModuleCat.of (MvPolynomial ↥Aᶜ K)
              (MvPolynomial ↥Aᶜ K ⧸ (HA.edgeIdeal K).colon {MvPolynomial.X ⟨u, hu⟩})) + 1 := by
    classical
    rw [depth_quotient_colon_edgeIdeal_X (K := K) HA ⟨u, hu⟩]
    let H₁ := HA.induce (HA.closedNeighborSet ⟨u, hu⟩)ᶜ
    let H₂ := G.induce (A ∪ G.closedNeighborSet u)ᶜ
    have he : H₁ ≃g H₂ :=
      { toFun := fun z ↦ ⟨z.1.1, fun hz ↦ hz.elim z.1.2 fun hzN ↦ z.2 <| by
          rw [SimpleGraph.mem_closedNeighborSet] at hzN ⊢
          rcases hzN with h | hadj
          · exact Or.inl (Subtype.ext h)
          · exact Or.inr hadj⟩
        invFun := fun w ↦ ⟨⟨w.1, fun hwA ↦ w.2 (Or.inl hwA)⟩, fun hwN ↦ w.2 <| by
          rw [SimpleGraph.mem_closedNeighborSet] at hwN
          refine Or.inr ((G.mem_closedNeighborSet u w.1).mpr ?_)
          rcases hwN with h | hadj
          · exact Or.inl (congrArg Subtype.val h)
          · exact Or.inr hadj⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl
        map_rel_iff' := Iff.rfl }
    have hsub2 : A ∪ G.closedNeighborSet u ⊆ G.closedNeighborSet xi ∪ G.closedNeighborSet xj := by
      refine Set.union_subset hA_closed ?_
      rcases hu_sub with rfl | rfl
      · exact Set.subset_union_left
      · exact Set.subset_union_right
    have hα : G.packingNumber ≤ H₁.packingNumber + 2 := by
      rw [he.packingNumber_eq]
      exact packingNumber_le_induce_compl_add_two hsub2
    have hq := packingNumber_le_depth_quotient_edgeIdeal (K := K) H₁
    calc (G.packingNumber : ℕ∞)
        ≤ ((H₁.packingNumber + 2 : ℕ) : ℕ∞) := Nat.cast_le.mpr hα
      _ = (H₁.packingNumber : ℕ∞) + 1 + 1 := by push_cast; ring
      _ ≤ (MvPolynomial.idealOfVars ↥(HA.closedNeighborSet ⟨u, hu⟩)ᶜ K).depth
            (ModuleCat.of _ (_ ⧸ H₁.edgeIdeal K)) + 1 + 1 := by gcongr
  have ha := hbranch_u xi hxi (Or.inl rfl)
  have hb := hbranch_u xj hxj (Or.inr rfl)
  have hc : (G.packingNumber : ℕ∞) ≤
      (MvPolynomial.idealOfVars ↥Aᶜ K).depth
          (ModuleCat.of (MvPolynomial ↥Aᶜ K) (MvPolynomial ↥Aᶜ K ⧸ (Ii ⊔ Ij))) + 2 := by
    classical
    have hij' : HA.Adj xi' xj' := hij
    rw [depth_quotient_colon_edgeIdeal_X_sup_of_adj (K := K) hij']
    let H₁ := HA.induce (HA.closedNeighborSet xi' ∪ HA.closedNeighborSet xj')ᶜ
    let H₂ := G.induce (G.closedNeighborSet xi ∪ G.closedNeighborSet xj)ᶜ
    have he : H₁ ≃g H₂ :=
      { toFun := fun z ↦ ⟨z.1.1, fun hz ↦ by
          apply z.2
          rcases hz with hzi | hzj
          · refine Or.inl ((HA.mem_closedNeighborSet xi' z.1).mpr ?_)
            rcases (G.mem_closedNeighborSet xi z.1.1).mp hzi with h | hadj
            · exact Or.inl (Subtype.ext h)
            · exact Or.inr hadj
          · refine Or.inr ((HA.mem_closedNeighborSet xj' z.1).mpr ?_)
            rcases (G.mem_closedNeighborSet xj z.1.1).mp hzj with h | hadj
            · exact Or.inl (Subtype.ext h)
            · exact Or.inr hadj⟩
        invFun := fun w ↦ ⟨⟨w.1, fun hwA ↦ w.2 (hA_closed hwA)⟩, fun hwN ↦ w.2 <| by
          rcases hwN with hwi | hwj
          · refine Or.inl ((G.mem_closedNeighborSet xi w.1).mpr ?_)
            rcases (HA.mem_closedNeighborSet xi' _).mp hwi with h | hadj
            · exact Or.inl (congrArg Subtype.val h)
            · exact Or.inr hadj
          · refine Or.inr ((G.mem_closedNeighborSet xj w.1).mpr ?_)
            rcases (HA.mem_closedNeighborSet xj' _).mp hwj with h | hadj
            · exact Or.inl (congrArg Subtype.val h)
            · exact Or.inr hadj⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl
        map_rel_iff' := Iff.rfl }
    have hα : G.packingNumber ≤ H₁.packingNumber + 2 := by
      rw [he.packingNumber_eq]
      exact packingNumber_le_induce_compl_add_two (Set.Subset.refl _)
    have hq := packingNumber_le_depth_quotient_edgeIdeal (K := K) H₁
    calc (G.packingNumber : ℕ∞)
        ≤ ((H₁.packingNumber + 2 : ℕ) : ℕ∞) := Nat.cast_le.mpr hα
      _ = (H₁.packingNumber : ℕ∞) + 2 := by push_cast; rfl
      _ ≤ (MvPolynomial.idealOfVars ↥(HA.closedNeighborSet xi' ∪ HA.closedNeighborSet xj')ᶜ K).depth
            (ModuleCat.of _ (_ ⧸ H₁.edgeIdeal K)) + 2 := by gcongr
  have hIi_mon : MvPolynomial.IsMonomialIdeal Ii := by
    dsimp only [Ii]
    rw [show (MvPolynomial.X xi' : MvPolynomial ↥Aᶜ K) =
      MvPolynomial.monomial (Finsupp.single xi' 1) 1 from rfl]
    exact (isMonomialIdeal_edgeIdeal K HA).isMonomialIdeal_colon_singleton_monomial _
  have hIj_mon : MvPolynomial.IsMonomialIdeal Ij := by
    dsimp only [Ij]
    rw [show (MvPolynomial.X xj' : MvPolynomial ↥Aᶜ K) =
      MvPolynomial.monomial (Finsupp.single xj' 1) 1 from rfl]
    exact (isMonomialIdeal_edgeIdeal K HA).isMonomialIdeal_colon_singleton_monomial _
  have hJ_hom : J.IsHomogeneous (MvPolynomial.homogeneousSubmodule ↥Aᶜ K) :=
    (hIi_mon.inf hIj_mon).isHomogeneous
  have hJ_bot : J ≠ ⊥ := fun hb ↦ by
    have hmem : MvPolynomial.X xi' * MvPolynomial.X xj' ∈ J := by
      have hedg : MvPolynomial.X xi' * MvPolynomial.X xj' ∈ HA.edgeIdeal K :=
        HA.mul_X_mem_edgeIdeal_of_adj K hij
      exact ⟨Ideal.le_colon hedg, Ideal.le_colon hedg⟩
    rw [hb, Ideal.mem_bot] at hmem
    have hcoeff : (MvPolynomial.X xi' * MvPolynomial.X xj' : MvPolynomial ↥Aᶜ K).coeff
        (Finsupp.single xi' 1 + Finsupp.single xj' 1) = 1 := by
      classical
      rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one,
        MvPolynomial.coeff_monomial, ite_eq_left rfl]
    rw [hmem, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff
    exact zero_ne_one hcoeff
  have hJ_top : J ≠ ⊤ := fun ht ↦ by
    have h1 : (1 : MvPolynomial ↥Aᶜ K) ∈ Ii := (ht ▸ Submodule.mem_top : (1 : _) ∈ J).1
    have hX : MvPolynomial.X xi' ∈ HA.edgeIdeal K := by
      simpa using Submodule.mem_colon_singleton.mp h1
    have hsupp : Finsupp.single xi' 1 ∈ (MvPolynomial.X xi' : MvPolynomial ↥Aᶜ K).support := by
      classical
      rw [MvPolynomial.X, MvPolynomial.support_monomial, ite_eq_right one_ne_zero]
      exact Finset.mem_singleton_self _
    have hnot := (SimpleGraph.mem_edgeIdeal_iff.mp hX) (Finsupp.single xi' 1) hsupp
    have hsupp_eq : ((Finsupp.single xi' 1).support : Set ↥Aᶜ) = {xi'} := by
      classical simp [Finsupp.support_single]
    rw [hsupp_eq] at hnot
    exact hnot (by simp)
  rw [MvPolynomial.depth_idealOfVars_ideal_eq_depth_quotient_add_one hJ_hom hJ_bot hJ_top]
  have hmv := depth_quotient_mayerVietoris_le (MvPolynomial.idealOfVars ↥Aᶜ K) Ii Ij
  have hmv1 :
      ((MvPolynomial.idealOfVars ↥Aᶜ K).depth (ModuleCat.of _ (MvPolynomial ↥Aᶜ K ⧸ Ii)) + 1) ⊓
        ((MvPolynomial.idealOfVars ↥Aᶜ K).depth (ModuleCat.of _ (MvPolynomial ↥Aᶜ K ⧸ Ij)) + 1) ⊓
        ((MvPolynomial.idealOfVars ↥Aᶜ K).depth
          (ModuleCat.of _ (MvPolynomial ↥Aᶜ K ⧸ (Ii ⊔ Ij))) + 2) ≤
      (MvPolynomial.idealOfVars ↥Aᶜ K).depth (ModuleCat.of _ (MvPolynomial ↥Aᶜ K ⧸ J)) + 1 := by
    let di := (MvPolynomial.idealOfVars ↥Aᶜ K).depth (ModuleCat.of _ (MvPolynomial ↥Aᶜ K ⧸ Ii))
    let dj := (MvPolynomial.idealOfVars ↥Aᶜ K).depth (ModuleCat.of _ (MvPolynomial ↥Aᶜ K ⧸ Ij))
    let ds :=
      (MvPolynomial.idealOfVars ↥Aᶜ K).depth (ModuleCat.of _ (MvPolynomial ↥Aᶜ K ⧸ (Ii ⊔ Ij)))
    change (di + 1) ⊓ (dj + 1) ⊓ (ds + 2) ≤ _
    rw [show ds + 2 = (ds + 1) + 1 from by ring]
    rcases le_total (di ⊓ dj) (ds + 1) with h1 | h2
    · rcases le_total di dj with hij_le | hji_le
      · refine (inf_le_left.trans inf_le_left).trans ?_
        have hstep : di ≤ (MvPolynomial.idealOfVars ↥Aᶜ K).depth
            (ModuleCat.of _ (MvPolynomial ↥Aᶜ K ⧸ J)) :=
          (le_inf (le_inf le_rfl hij_le) ((le_inf le_rfl hij_le).trans h1)).trans hmv
        gcongr
      · refine (inf_le_left.trans inf_le_right).trans ?_
        have hstep : dj ≤ (MvPolynomial.idealOfVars ↥Aᶜ K).depth
            (ModuleCat.of _ (MvPolynomial ↥Aᶜ K ⧸ J)) :=
          (le_inf (le_inf hji_le le_rfl) ((le_inf hji_le le_rfl).trans h1)).trans hmv
        gcongr
    · refine inf_le_right.trans ?_
      have hstep : ds + 1 ≤ (MvPolynomial.idealOfVars ↥Aᶜ K).depth
          (ModuleCat.of _ (MvPolynomial ↥Aᶜ K ⧸ J)) :=
        (le_inf h2 le_rfl).trans hmv
      gcongr
  exact (le_inf (le_inf ha hb) hc).trans hmv1

/-- **Corollary 3.4.** Over `[Field K] [Fintype V]`, if `G.Adj xi xj` and
`A ⊆ G.neighborSet xi ∪ G.neighborSet xj` with `xi, xj ∉ A`, let `HA := G.induce Aᶜ`,
`xi' := ⟨xi, hxi⟩`, `xj' := ⟨xj, hxj⟩`, and `L := HA.neighborSet xi' ∩ HA.neighborSet xj'`. Then
`(G.packingNumber : ℕ∞) ≤ depth_{S_A} (I(commonNeighborGraph HA xi' xj') + (L))`. -/
theorem depth_commonNeighborGraph_sup_coordVarIdeal_ge {K : Type u} {V : Type v}
    [Field K] [Fintype V] (G : SimpleGraph V) {xi xj : V} (hij : G.Adj xi xj)
    {A : Set V} (hA : A ⊆ G.neighborSet xi ∪ G.neighborSet xj) (hxi : xi ∉ A) (hxj : xj ∉ A) :
    (G.packingNumber : ℕ∞) ≤
      (MvPolynomial.idealOfVars ↥Aᶜ K).depth
        (ModuleCat.of (MvPolynomial ↥Aᶜ K)
          ↥(Ideal.map
              (MvPolynomial.rename
                (Subtype.val : ↥((G.induce Aᶜ).neighborSet ⟨xi, hxi⟩ ∩
                  (G.induce Aᶜ).neighborSet ⟨xj, hxj⟩)ᶜ → ↥Aᶜ)).toRingHom
              ((commonNeighborGraph (G.induce Aᶜ) ⟨xi, hxi⟩ ⟨xj, hxj⟩).edgeIdeal K) ⊔
            MvPolynomial.coordVarIdeal K
              ((G.induce Aᶜ).neighborSet ⟨xi, hxi⟩ ∩ (G.induce Aᶜ).neighborSet ⟨xj, hxj⟩))) := by
  rw [← colon_edgeIdeal_X_inf_colon_edgeIdeal_X K (G.induce Aᶜ) ⟨xi, hxi⟩ ⟨xj, hxj⟩]
  exact depth_colon_edgeIdeal_induce_compl_inf_ge G hij hA hxi hxj

end ColonIntersectionDepth

/-! ### 4. Lemma 3.5: Depth of Polarized Quadratic Colon Ideals -/

section QuadraticColonDepth

private lemma packingNumber_sub_one_le_induce_compl_of_max_neighborhood {V : Type v}
    [Fintype V] (G : SimpleGraph V) {xi xj : V} (hij : G.Adj xi xj)
    [Fintype ↥((G.neighborSet xi ∪ G.neighborSet xj) \ {xi, xj})ᶜ] :
    G.packingNumber ≤
      (G.induce ((G.neighborSet xi ∪ G.neighborSet xj) \ {xi, xj})ᶜ).packingNumber + 1 := by
  classical
  let A : Set V := (G.neighborSet xi ∪ G.neighborSet xj) \ {xi, xj}
  let HA := G.induce Aᶜ
  change G.packingNumber ≤ HA.packingNumber + 1
  have hxi : xi ∉ A := fun h ↦ h.2 (by simp)
  have hxj : xj ∉ A := fun h ↦ h.2 (by simp)
  let xi' : ↥Aᶜ := ⟨xi, hxi⟩
  let xj' : ↥Aᶜ := ⟨xj, hxj⟩
  obtain ⟨T, hT, hTcard⟩ := G.exists_isTwoPacking_card_eq_packingNumber
  let C : Set V := G.closedNeighborSet xi ∪ G.closedNeighborSet xj
  have hAC : A ⊆ C := fun z hz ↦
    hz.1.imp (fun h ↦ G.neighborSet_subset_closedNeighborSet xi h)
      (fun h ↦ G.neighborSet_subset_closedNeighborSet xj h)
  let TA : Finset V := T.filter (· ∈ A)
  let TC : Finset V := T.filter (· ∈ C)
  have hTA_sub_TC : TA ⊆ TC := fun _ hz ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1, hAC (Finset.mem_filter.mp hz).2⟩
  have hTC_le2 : TC.card ≤ 2 := by
    have hP : G.IsSubsetTwoPacking C (TC : Set V) := by
      rw [G.isSubsetTwoPacking_iff]
      refine ⟨fun z hz ↦ ?_, hT.subset fun z hz ↦ ?_⟩
      · exact (Finset.mem_filter.mp hz).2
      · exact (Finset.mem_filter.mp hz).1
    have hD : G.IsSubsetDominatingSet C (({xi, xj} : Finset V) : Set V) := by
      rw [G.isSubsetDominatingSet_def, Finset.coe_insert, Finset.coe_singleton,
        G.setClosedNeighborSet_eq_biUnion_closedNeighborSet]
      intro z hz
      rcases hz with hz | hz
      · exact Set.mem_biUnion (Set.mem_insert xi {xj}) hz
      · exact Set.mem_biUnion (Set.mem_insert_of_mem xi (Set.mem_singleton xj)) hz
    exact (SimpleGraph.card_le_card_of_isSubsetTwoPacking_of_isSubsetDominatingSet hP hD).trans
      ((Finset.card_insert_le xi {xj}).trans (by simp))
  have hTA_le : TA.card ≤ 2 := (Finset.card_le_card hTA_sub_TC).trans hTC_le2
  let T' : Finset ↥Aᶜ := Finset.univ.filter fun u : ↥Aᶜ ↦ u.1 ∈ T
  have hT'_coe : (T' : Set ↥Aᶜ) = {u : ↥Aᶜ | u.1 ∈ (T : Set V)} := by
    ext u; simp [T']
  have hT'_pack : HA.IsTwoPacking (T' : Set ↥Aᶜ) := by
    rw [hT'_coe]
    exact isTwoPacking_induce_compl hT A
  have hT'_card : T'.card = (T \ TA).card := by
    refine Finset.card_bij (fun u _ ↦ u.1) (fun u hu ↦ ?_)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun v hv ↦ ?_)
    · simp only [T', Finset.mem_filter, Finset.mem_univ, true_and] at hu
      simp only [TA, Finset.mem_sdiff, Finset.mem_filter]
      exact ⟨hu, fun h ↦ u.2 h.2⟩
    · simp only [TA, Finset.mem_sdiff, Finset.mem_filter, not_and] at hv
      exact ⟨⟨v, hv.2 hv.1⟩, by simp [T', hv.1], rfl⟩
  have hT_split : (T \ TA).card + TA.card = G.packingNumber := by
    rw [Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _), hTcard]
  by_cases hTA2 : TA.card ≤ 1
  · have hind := HA.le_packingNumber_of_isTwoPacking hT'_pack
    omega
  · have hTA_eq2 : TA.card = 2 := by omega
    have hTA_eq_TC : TA = TC :=
      Finset.eq_of_subset_of_card_le hTA_sub_TC (by omega)
    have hxi_notMem : xi ∉ T := fun h ↦ by
      have hmem : xi ∈ TC := Finset.mem_filter.mpr ⟨h, Or.inl (G.self_mem_closedNeighborSet xi)⟩
      rw [← hTA_eq_TC] at hmem
      exact hxi (Finset.mem_filter.mp hmem).2
    have hxj_notMem : xj ∉ T := fun h ↦ by
      have hmem : xj ∈ TC := Finset.mem_filter.mpr ⟨h, Or.inr (G.self_mem_closedNeighborSet xj)⟩
      rw [← hTA_eq_TC] at hmem
      exact hxj (Finset.mem_filter.mp hmem).2
    have hclosed_xi' : HA.closedNeighborSet xi' = {xi', xj'} := by
      ext z
      rw [HA.mem_closedNeighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
      · rcases hz with rfl | hadj
        · exact Or.inl rfl
        · by_contra hnot
          push Not at hnot
          have hzA : z.1 ∈ A := ⟨Or.inl hadj, fun hpair ↦
            hpair.elim (fun h ↦ hnot.1 (Subtype.ext h)) (fun h ↦ hnot.2 (Subtype.ext h))⟩
          exact z.2 hzA
      · rcases hz with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr hij
    have hT'_ins_pack : HA.IsTwoPacking ((insert xi' T' : Finset ↥Aᶜ) : Set ↥Aᶜ) := by
      rw [Finset.coe_insert, hT'_coe]
      have hT'_base : HA.IsTwoPacking {u : ↥Aᶜ | u.1 ∈ (T : Set V)} := by
        rwa [← hT'_coe]
      intro a ha b hb hab
      rcases ha with rfl | ha' <;> rcases hb with rfl | hb'
      · exact absurd rfl hab
      · rw [hclosed_xi']
        refine Set.disjoint_left.mpr fun w hw hwb ↦ ?_
        rw [HA.mem_closedNeighborSet] at hwb
        rcases hw with rfl | rfl
        · rcases hwb with hbw | hadj
          · exact hxi_notMem (by rw [show xi = b.1 from congrArg Subtype.val hbw]; exact hb')
          · exact hab (Subtype.ext (by
              by_contra hne
              have hbA : b.1 ∈ A := ⟨Or.inl hadj.symm, fun hp ↦ hp.elim
                (fun h ↦ hne h.symm)
                (fun h ↦ hxj_notMem (h ▸ hb'))⟩
              exact b.2 hbA))
        · rcases hwb with hbw | hadj
          · exact hxj_notMem (by rw [show xj = b.1 from congrArg Subtype.val hbw]; exact hb')
          · have hbA : b.1 ∈ A := ⟨Or.inr hadj.symm, fun hp ↦ hp.elim
              (fun h ↦ hxi_notMem (h ▸ hb')) (fun h ↦ hxj_notMem (h ▸ hb'))⟩
            exact b.2 hbA
      · rw [hclosed_xi']
        refine Set.disjoint_right.mpr fun w hw hwa ↦ ?_
        rw [HA.mem_closedNeighborSet] at hwa
        rcases hw with rfl | rfl
        · rcases hwa with haw | hadj
          · exact hxi_notMem (by rw [show xi = a.1 from congrArg Subtype.val haw]; exact ha')
          · exact hab.symm (Subtype.ext (by
              by_contra hne
              have haA : a.1 ∈ A := ⟨Or.inl hadj.symm, fun hp ↦ hp.elim
                (fun h ↦ hne h.symm)
                (fun h ↦ hxj_notMem (h ▸ ha'))⟩
              exact a.2 haA))
        · rcases hwa with haw | hadj
          · exact hxj_notMem (by rw [show xj = a.1 from congrArg Subtype.val haw]; exact ha')
          · have haA : a.1 ∈ A := ⟨Or.inr hadj.symm, fun hp ↦ hp.elim
              (fun h ↦ hxi_notMem (h ▸ ha')) (fun h ↦ hxj_notMem (h ▸ ha'))⟩
            exact a.2 haA
      · exact hT'_base ha' hb' hab
    have hxi'_notMem : xi' ∉ T' := fun h ↦ hxi_notMem (by simpa [T'] using h)
    have hle_pack := HA.le_packingNumber_of_isTwoPacking hT'_ins_pack
    rw [Finset.card_insert_of_notMem hxi'_notMem, hT'_card] at hle_pack
    omega

private lemma depth_colon_edgeIdeal_induce_compl_sq_mul_X_base {K : Type u} {V : Type v}
    [Field K] [Fintype V] (G : SimpleGraph V) {xi xj : V} (hij : G.Adj xi xj)
    {A : Set V} (hA : A ⊆ G.neighborSet xi ∪ G.neighborSet xj) (hxi : xi ∉ A) (hxj : xj ∉ A)
    (hfull : ((G.neighborSet xi ∪ G.neighborSet xj) \ {xi, xj}) \ A = ∅) :
    (G.packingNumber : ℕ∞) ≤
      (MvPolynomial.idealOfVars ↥Aᶜ K).depth
        (ModuleCat.of (MvPolynomial ↥Aᶜ K)
          ↥(((G.induce Aᶜ).edgeIdeal K ^ 2).colon
            {MvPolynomial.X ⟨xi, hxi⟩ * MvPolynomial.X ⟨xj, hxj⟩})) := by
  classical
  let HA := G.induce Aᶜ
  let xi' : ↥Aᶜ := ⟨xi, hxi⟩
  let xj' : ↥Aᶜ := ⟨xj, hxj⟩
  have hA_sup : (G.neighborSet xi ∪ G.neighborSet xj) \ {xi, xj} ⊆ A :=
    Set.sdiff_eq_empty.mp hfull
  have hA_eq : A = (G.neighborSet xi ∪ G.neighborSet xj) \ {xi, xj} :=
    Set.Subset.antisymm (fun z hz ↦ ⟨hA hz, fun hp ↦ hp.elim
      (fun h ↦ hxi (h ▸ hz)) (fun h ↦ hxj (h ▸ hz))⟩) hA_sup
  have hN_i : HA.neighborSet xi' = {xj'} := by
    ext w
    simp only [SimpleGraph.mem_neighborSet, Set.mem_singleton_iff]
    refine ⟨fun hw ↦ ?_, fun hw ↦ hw ▸ hij⟩
    by_contra hne
    have hwA : w.1 ∈ A := hA_sup ⟨Or.inl hw, fun hp ↦ hp.elim
      (fun h ↦ (G.ne_of_adj hw) h.symm) (fun h ↦ hne (Subtype.ext h))⟩
    exact w.2 hwA
  have hN_j : HA.neighborSet xj' = {xi'} := by
    ext w
    simp only [SimpleGraph.mem_neighborSet, Set.mem_singleton_iff]
    refine ⟨fun hw ↦ ?_, fun hw ↦ hw ▸ hij.symm⟩
    by_contra hne
    have hwA : w.1 ∈ A := hA_sup ⟨Or.inr hw, fun hp ↦ hp.elim
      (fun h ↦ hne (Subtype.ext h)) (fun h ↦ (G.ne_of_adj hw) h.symm)⟩
    exact w.2 hwA
  have hcol_eq : (HA.edgeIdeal K ^ 2).colon {MvPolynomial.X xi' * MvPolynomial.X xj'} =
      HA.edgeIdeal K := by
    rw [colon_edgeIdeal_sq_mul_X K (show HA.Adj xi' xj' from hij)]
    refine sup_eq_left.mpr (Ideal.span_le.mpr ?_)
    rintro _ ⟨w₁, hw₁, w₂, hw₂, rfl⟩
    rw [hN_i, Set.mem_singleton_iff] at hw₁
    rw [hN_j, Set.mem_singleton_iff] at hw₂
    subst hw₁ hw₂
    rw [mul_comm]
    exact HA.mul_X_mem_edgeIdeal_of_adj K hij
  rw [hcol_eq]
  have hα : G.packingNumber ≤ HA.packingNumber + 1 := by
    let e : HA ≃g G.induce ((G.neighborSet xi ∪ G.neighborSet xj) \ {xi, xj})ᶜ :=
      { toFun := fun w ↦ ⟨w.1, fun h ↦ w.2 (hA_eq.symm ▸ h)⟩
        invFun := fun w ↦ ⟨w.1, fun h ↦ w.2 (hA_eq ▸ h)⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl
        map_rel_iff' := Iff.rfl }
    rw [e.packingNumber_eq]
    exact packingNumber_sub_one_le_induce_compl_of_max_neighborhood G hij
  have hdep := packingNumber_add_one_le_depth_edgeIdeal (K := K) HA
  calc (G.packingNumber : ℕ∞)
      ≤ ((HA.packingNumber + 1 : ℕ) : ℕ∞) := Nat.cast_le.mpr hα
    _ = (HA.packingNumber : ℕ∞) + 1 := by push_cast; rfl
    _ ≤ (MvPolynomial.idealOfVars ↥Aᶜ K).depth
          (ModuleCat.of (MvPolynomial ↥Aᶜ K) ↥(HA.edgeIdeal K)) := hdep

private lemma polarVar_eq_zero_or_one_of_colonPolarBound {W : Type*} {G₀ : SimpleGraph W}
    {u v : W} (q : MvPolynomial.PolarVar (colonPolarBound G₀ u v)) :
    q.2.val = 0 ∨ q.2.val = 1 := by
  have hmax : max 1 (colonPolarBound G₀ u v q.1) ≤ 2 := by
    rw [max_one_colonPolarBound]
    by_cases hmem : q.1 ∈ G₀.neighborSet u ∩ G₀.neighborSet v
    · rw [colonPolarBound_of_mem hmem]
    · rw [colonPolarBound_of_notMem hmem]; omega
  have hlt := q.2.isLt
  omega

private lemma polarVar_ext {W : Type*} {b : W → ℕ} {p q : MvPolynomial.PolarVar b}
    (h1 : p.1 = q.1) (h2 : p.2.val = q.2.val) : p = q :=
  Sigma.ext h1 ((Fin.heq_ext_iff (congrArg (fun x ↦ max 1 (b x)) h1)).mpr h2)

private lemma depth_colon_edgeIdeal_induce_compl_sq_mul_X_bound {K : Type u} {V : Type v}
    [Field K] [Fintype V] (G : SimpleGraph V) {xi xj : V} (hij : G.Adj xi xj)
    {k : ℕ} (hk : k = 2 ∨ (k = 1 ∧ G.IsInducedSubgraphFree whiskeredTriangle))
    {A : Set V} (hA : A ⊆ G.neighborSet xi ∪ G.neighborSet xj) (hxi : xi ∉ A) (hxj : xj ∉ A) :
    (G.packingNumber : ℕ∞) ≤
      (MvPolynomial.idealOfVars ↥Aᶜ K).depth
        (ModuleCat.of (MvPolynomial ↥Aᶜ K)
          ↥(((G.induce Aᶜ).edgeIdeal K ^ 2).colon
            {MvPolynomial.X ⟨xi, hxi⟩ * MvPolynomial.X ⟨xj, hxj⟩})) + (k : ℕ∞) := by
  let R : Set V := (G.neighborSet xi ∪ G.neighborSet xj) \ {xi, xj}
  suffices key : ∀ (m : ℕ) (A : Set V),
      (R \ A).ncard = m → A ⊆ G.neighborSet xi ∪ G.neighborSet xj →
      ∀ (hxi : xi ∉ A) (hxj : xj ∉ A),
      (G.packingNumber : ℕ∞) ≤
        (MvPolynomial.idealOfVars ↥Aᶜ K).depth
          (ModuleCat.of (MvPolynomial ↥Aᶜ K)
            ↥(((G.induce Aᶜ).edgeIdeal K ^ 2).colon
              {MvPolynomial.X ⟨xi, hxi⟩ * MvPolynomial.X ⟨xj, hxj⟩})) + (k : ℕ∞) from
    key (R \ A).ncard A rfl hA hxi hxj
  intro m
  induction m using Nat.strong_induction_on with | ind m ih =>
  intro A hm hA hxi hxj
  let HA := G.induce Aᶜ
  let xi' : ↥Aᶜ := ⟨xi, hxi⟩
  let xj' : ↥Aᶜ := ⟨xj, hxj⟩
  have hij_HA : HA.Adj xi' xj' := hij
  by_cases hm0 : m = 0
  · subst hm0
    have hRA_empty : R \ A = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp hm
    exact (depth_colon_edgeIdeal_induce_compl_sq_mul_X_base G hij hA hxi hxj hRA_empty).trans
      le_self_add
  · let L : Set ↥Aᶜ := HA.neighborSet xi' ∩ HA.neighborSet xj'
    by_cases hL_empty : L = ∅
    · rw [colon_edgeIdeal_sq_mul_X_of_neighborSet_inter_eq_empty K hij_HA hL_empty]
      have hcor := depth_commonNeighborGraph_sup_coordVarIdeal_ge (K := K) G hij hA hxi hxj
      change (G.packingNumber : ℕ∞) ≤
        (MvPolynomial.idealOfVars ↥Aᶜ K).depth
          (ModuleCat.of (MvPolynomial ↥Aᶜ K)
            ↥(Ideal.map (MvPolynomial.rename (Subtype.val : ↥Lᶜ → ↥Aᶜ)).toRingHom
                ((commonNeighborGraph HA xi' xj').edgeIdeal K) ⊔
              MvPolynomial.coordVarIdeal K L)) at hcor
      have hcoord_bot : MvPolynomial.coordVarIdeal K L = ⊥ := by
        rw [hL_empty, MvPolynomial.coordVarIdeal_empty]
      rw [hcoord_bot, sup_bot_eq] at hcor
      exact hcor.trans le_self_add
    · obtain ⟨x₁', hx₁'⟩ := Set.nonempty_iff_ne_empty.mpr hL_empty
      let x₁ : V := x₁'.1
      let b := colonPolarBound HA xi' xj'
      let W_H := MvPolynomial.PolarVar b
      let H : SimpleGraph W_H := polarizedColonGraph HA xi' xj'
      let T := MvPolynomial W_H K
      let p₁ : W_H := ⟨x₁', ⟨0, by omega⟩⟩
      let q₁ : W_H := ⟨x₁', ⟨1, by
        rw [max_one_colonPolarBound, colonPolarBound_of_mem hx₁']; omega⟩⟩
      have hpol_depth := depth_polarizedColonGraph_edgeIdeal (K := K) hij_HA
      change (MvPolynomial.idealOfVars W_H K).depth (ModuleCat.of T ↥(H.edgeIdeal K)) =
        (MvPolynomial.idealOfVars ↥Aᶜ K).depth
          (ModuleCat.of _ ↥((HA.edgeIdeal K ^ 2).colon
            {MvPolynomial.X xi' * MvPolynomial.X xj'})) + (L.ncard : ℕ∞) at hpol_depth
      have hXp₁_mem : MvPolynomial.X p₁ ∈ MvPolynomial.idealOfVars W_H K :=
        Ideal.subset_span ⟨p₁, rfl⟩
      have hCol_mon : MvPolynomial.IsMonomialIdeal ((H.edgeIdeal K).colon {MvPolynomial.X p₁}) := by
        rw [show (MvPolynomial.X p₁ : T) = MvPolynomial.monomial (Finsupp.single p₁ 1) 1 from rfl]
        exact (isMonomialIdeal_edgeIdeal K H).isMonomialIdeal_colon_singleton_monomial _
      have hSup_mon :
          MvPolynomial.IsMonomialIdeal (H.edgeIdeal K ⊔ Ideal.span {MvPolynomial.X p₁}) := by
        refine (isMonomialIdeal_edgeIdeal K H).sup ?_
        rw [show (Ideal.span {MvPolynomial.X p₁} : Ideal T) = MvPolynomial.coordVarIdeal K {p₁}
          from by rw [MvPolynomial.coordVarIdeal_def, Set.image_singleton]]
        exact MvPolynomial.isMonomialIdeal_coordVarIdeal K {p₁}
      have hsplit_dep := depth_ideal_colon_inf_sup_le (isHomogeneous_edgeIdeal K H)
        hCol_mon.isHomogeneous hSup_mon.isHomogeneous (H.edgeIdeal_ne_top K) hXp₁_mem
      have hL_pos : 1 ≤ L.ncard :=
        Set.ncard_pos (Set.toFinite L) |>.mpr ⟨x₁', hx₁'⟩
      have hx₁_tri : G.Adj xi xj ∧ G.Adj xi x₁ ∧ G.Adj xj x₁ := ⟨hij, hx₁'.1, hx₁'.2⟩
      -- Branch (i): (I(H) : X p₁)
      have hbranch_i : (G.packingNumber : ℕ∞) + (L.ncard : ℕ∞) ≤
          (MvPolynomial.idealOfVars W_H K).depth
            (ModuleCat.of T ↥((H.edgeIdeal K).colon {MvPolynomial.X p₁})) + (k : ℕ∞) := by
        have hCol_bot : (H.edgeIdeal K).colon {MvPolynomial.X p₁} ≠ ⊥ := fun hb ↦ by
          have hpq : MvPolynomial.X q₁ ∈ (H.edgeIdeal K).colon {MvPolynomial.X p₁} := by
            rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]
            exact H.mul_X_mem_edgeIdeal_of_adj K (Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
          rw [hb, Ideal.mem_bot] at hpq
          have hc : (MvPolynomial.X q₁ : T).coeff (Finsupp.single q₁ 1) = 1 := by
            classical rw [MvPolynomial.X, MvPolynomial.coeff_monomial, ite_eq_left rfl]
          rw [hpq, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
          exact zero_ne_one hc
        have hCol_top : (H.edgeIdeal K).colon {MvPolynomial.X p₁} ≠ ⊤ := fun ht ↦ by
          have h1 : (1 : T) ∈ (H.edgeIdeal K).colon {MvPolynomial.X p₁} := ht ▸ Submodule.mem_top
          have hXp : MvPolynomial.X p₁ ∈ H.edgeIdeal K := by
            simpa using Submodule.mem_colon_singleton.mp h1
          have hsupp : Finsupp.single p₁ 1 ∈ (MvPolynomial.X p₁ : T).support := by
            classical
            rw [MvPolynomial.X, MvPolynomial.support_monomial, ite_eq_right one_ne_zero]
            exact Finset.mem_singleton_self _
          have hnot := (SimpleGraph.mem_edgeIdeal_iff.mp hXp) (Finsupp.single p₁ 1) hsupp
          have hsupp_eq : ((Finsupp.single p₁ 1).support : Set W_H) = {p₁} := by
            classical simp [Finsupp.support_single]
          rw [hsupp_eq] at hnot
          exact hnot (by simp)
        rw [MvPolynomial.depth_idealOfVars_ideal_eq_depth_quotient_add_one
            hCol_mon.isHomogeneous hCol_bot hCol_top,
          depth_quotient_colon_edgeIdeal_X (K := K) H p₁]
        let H₁ := H.induce (H.closedNeighborSet p₁)ᶜ
        let B₁ : Set ↥(H.closedNeighborSet p₁)ᶜ := {z | z.1.2.val = 1}
        have hiso₁ : ∀ z ∈ B₁, ∀ w : ↥(H.closedNeighborSet p₁)ᶜ, ¬ H₁.Adj z w := by
          intro z hz w hadj_zw
          change H.Adj z.1 w.1 at hadj_zw
          rw [polarizedColonGraph_adj] at hadj_zw
          rcases hadj_zw with ⟨hz0, _, _, _⟩ | ⟨hzw1, ⟨hz0, _⟩ | ⟨_, hw0⟩⟩
          · exact absurd hz0 (by change z.1.2.val ≠ 0; rw [hz]; omega)
          · exact absurd hz0 (by change z.1.2.val ≠ 0; rw [hz]; omega)
          · have hz_ne : z.1.1 ≠ x₁' := fun heq ↦ by
              apply z.2
              refine (H.mem_closedNeighborSet p₁ z.1).mpr (Or.inr ?_)
              rw [polarizedColonGraph_adj]
              exact Or.inr ⟨heq.symm, Or.inl ⟨rfl, hz⟩⟩
            have hw_mem_L : w.1.1 ∈ L := by
              by_contra hnot
              have hlt := z.1.2.isLt
              have hmax : max 1 (b z.1.1) = 1 := by
                dsimp [b]
                rw [max_one_colonPolarBound, colonPolarBound_of_notMem (hzw1 ▸ hnot)]
              change z.1.2.val = 1 at hz
              omega
            apply w.2
            refine (H.mem_closedNeighborSet p₁ w.1).mpr (Or.inr ?_)
            rw [polarizedColonGraph_adj]
            refine Or.inl ⟨rfl, hw0, hzw1 ▸ hz_ne.symm, Or.inr (Or.inl ⟨hx₁'.1, hw_mem_L.2⟩)⟩
        have hB₁_eq : B₁.ncard = L.ncard - 1 := by
          let φ : ↥(L \ {x₁'}) → ↥B₁ := fun w ↦
            ⟨⟨⟨w.1, ⟨1, by rw [max_one_colonPolarBound, colonPolarBound_of_mem w.2.1]; omega⟩⟩,
              fun hwN ↦ by
                rw [H.mem_closedNeighborSet, polarizedColonGraph_adj] at hwN
                rcases hwN with h | (⟨_, h1, _, _⟩ | ⟨hxy, ⟨_, _⟩ | ⟨h0, _⟩⟩)
                · exact w.2.2 (congrArg Sigma.fst h)
                · dsimp at h1; omega
                · exact w.2.2 hxy.symm
                · dsimp [p₁] at h0; omega⟩, rfl⟩
          have hφ_bij : Function.Bijective φ := by
            refine ⟨fun w₁ w₂ h ↦ ?_, fun ⟨⟨z, hzN⟩, hz1⟩ ↦ ?_⟩
            · exact Subtype.ext (congrArg (fun u : ↥B₁ ↦ u.1.1.1) h)
            · have hzL : z.1 ∈ L := by
                by_contra hnot
                have hlt := z.2.isLt
                have hmax : max 1 (b z.1) = 1 := by
                  dsimp [b]
                  rw [max_one_colonPolarBound, colonPolarBound_of_notMem hnot]
                change z.2.val = 1 at hz1
                omega
              have hz_ne : z.1 ≠ x₁' := fun heq ↦ hzN <|
                (H.mem_closedNeighborSet p₁ z).mpr
                  (Or.inr (Or.inr ⟨heq.symm, Or.inl ⟨rfl, hz1⟩⟩))
              refine ⟨⟨z.1, hzL, hz_ne⟩, ?_⟩
              exact Subtype.ext (Subtype.ext (polarVar_ext rfl hz1.symm))
          have hcard := Nat.card_congr (Equiv.ofBijective φ hφ_bij)
          rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq] at hcard
          rw [← hcard, Set.ncard_sdiff_singleton_of_mem hx₁']
        let C' : Set V := G.neighborSet x₁ ∪ G.neighborSet xi ∪ G.neighborSet xj
        let H' := G.induce C'ᶜ
        have hAC' : A ⊆ C' := fun z hz ↦ (hA hz).elim (Or.inl ∘ Or.inr) Or.inr
        have he₁ : H₁.induce B₁ᶜ ≃g H' :=
          { toFun := fun z ↦ ⟨z.1.1.1.1, fun hzC ↦ by
              have hz0 : z.1.1.2.val = 0 :=
                (polarVar_eq_zero_or_one_of_colonPolarBound z.1.1).resolve_right z.2
              have hz_ne : z.1.1.1 ≠ x₁' := fun heq ↦ z.1.2 <| by
                rw [H.mem_closedNeighborSet]
                exact Or.inl (polarVar_ext heq hz0)
              apply z.1.2
              refine (H.mem_closedNeighborSet p₁ z.1.1).mpr (Or.inr ?_)
              rw [polarizedColonGraph_adj]
              rcases hzC with (hzx₁ | hzxi) | hzxj
              · exact Or.inl ⟨rfl, hz0, hz_ne.symm, Or.inl hzx₁⟩
              · exact Or.inl ⟨rfl, hz0, hz_ne.symm, Or.inr (Or.inr ⟨hzxi, hx₁'.2⟩)⟩
              · exact Or.inl ⟨rfl, hz0, hz_ne.symm, Or.inr (Or.inl ⟨hx₁'.1, hzxj⟩)⟩⟩
            invFun := fun w ↦
              have hwA : w.1 ∈ Aᶜ := fun hwA ↦ w.2 (hAC' hwA)
              have hwN : (⟨⟨w.1, hwA⟩, ⟨0, by omega⟩⟩ : W_H) ∉ H.closedNeighborSet p₁ :=
                fun hwN ↦ by
                  rw [H.mem_closedNeighborSet, polarizedColonGraph_adj] at hwN
                  rcases hwN with heq | ⟨_, _, _, hadj_case⟩ | ⟨_, ⟨_, h1⟩ | ⟨h0, _⟩⟩
                  · have hw_eq : w.1 = x₁ := congrArg (fun q : W_H ↦ q.1.1) heq
                    exact w.2 (Or.inl (Or.inr (hw_eq ▸ hx₁'.1)))
                  · rcases hadj_case with hzx₁ | ⟨_, hzxj⟩ | ⟨hzxi, _⟩
                    · exact w.2 (Or.inl (Or.inl hzx₁))
                    · exact w.2 (Or.inr hzxj)
                    · exact w.2 (Or.inl (Or.inr hzxi))
                  · change (0 : ℕ) = 1 at h1; omega
                  · dsimp [p₁] at h0; omega
              ⟨⟨⟨⟨w.1, hwA⟩, ⟨0, by omega⟩⟩, hwN⟩, by simp [B₁]⟩
            left_inv := fun ⟨⟨⟨⟨u, huA⟩, ju⟩, huN⟩, huB⟩ ↦ by
              have hju0 : ju.val = 0 :=
                (polarVar_eq_zero_or_one_of_colonPolarBound
                  (⟨⟨u, huA⟩, ju⟩ : W_H)).resolve_right huB
              exact Subtype.ext (Subtype.ext (polarVar_ext rfl hju0.symm))
            right_inv := fun ⟨_, _⟩ ↦ rfl
            map_rel_iff' := fun {u w} ↦ by
              have hu0 : u.1.1.2.val = 0 :=
                (polarVar_eq_zero_or_one_of_colonPolarBound u.1.1).resolve_right u.2
              have hw0 : w.1.1.2.val = 0 :=
                (polarVar_eq_zero_or_one_of_colonPolarBound w.1.1).resolve_right w.2
              have hux_i : u.1.1.1 ∉ HA.neighborSet xi' := fun hmem ↦ u.1.2 <| by
                refine (H.mem_closedNeighborSet p₁ u.1.1).mpr (Or.inr ?_)
                by_cases heq : u.1.1.1 = x₁'
                · exact absurd (polarVar_ext heq hu0)
                    (fun h : u.1.1 = p₁ ↦ u.1.2 (by rw [h]; exact H.self_mem_closedNeighborSet p₁))
                · exact Or.inl ⟨rfl, hu0, Ne.symm heq, Or.inr (Or.inr ⟨hmem, hx₁'.2⟩)⟩
              have hux_j : u.1.1.1 ∉ HA.neighborSet xj' := fun hmem ↦ u.1.2 <| by
                refine (H.mem_closedNeighborSet p₁ u.1.1).mpr (Or.inr ?_)
                by_cases heq : u.1.1.1 = x₁'
                · exact absurd (polarVar_ext heq hu0)
                    (fun h : u.1.1 = p₁ ↦ u.1.2 (by rw [h]; exact H.self_mem_closedNeighborSet p₁))
                · exact Or.inl ⟨rfl, hu0, Ne.symm heq, Or.inr (Or.inl ⟨hx₁'.1, hmem⟩)⟩
              have hwx_i : w.1.1.1 ∉ HA.neighborSet xi' := fun hmem ↦ w.1.2 <| by
                refine (H.mem_closedNeighborSet p₁ w.1.1).mpr (Or.inr ?_)
                by_cases heq : w.1.1.1 = x₁'
                · exact absurd (polarVar_ext heq hw0)
                    (fun h : w.1.1 = p₁ ↦ w.1.2 (by rw [h]; exact H.self_mem_closedNeighborSet p₁))
                · exact Or.inl ⟨rfl, hw0, Ne.symm heq, Or.inr (Or.inr ⟨hmem, hx₁'.2⟩)⟩
              have hwx_j : w.1.1.1 ∉ HA.neighborSet xj' := fun hmem ↦ w.1.2 <| by
                refine (H.mem_closedNeighborSet p₁ w.1.1).mpr (Or.inr ?_)
                by_cases heq : w.1.1.1 = x₁'
                · exact absurd (polarVar_ext heq hw0)
                    (fun h : w.1.1 = p₁ ↦ w.1.2 (by rw [h]; exact H.self_mem_closedNeighborSet p₁))
                · exact Or.inl ⟨rfl, hw0, Ne.symm heq, Or.inr (Or.inl ⟨hx₁'.1, hmem⟩)⟩
              dsimp only
              change G.Adj u.1.1.1.1 w.1.1.1.1 ↔ H.Adj u.1.1 w.1.1
              rw [polarizedColonGraph_adj]
              refine ⟨fun hadj ↦ ?_, fun h ↦ ?_⟩
              · exact Or.inl ⟨hu0, hw0, fun heq ↦ G.ne_of_adj hadj (congrArg Subtype.val heq),
                  Or.inl hadj⟩
              · rcases h with ⟨_, _, _, hadjG | ⟨hui, _⟩ | ⟨_, hwj⟩⟩ | ⟨_, ⟨_, hw1⟩ | ⟨hu1, _⟩⟩
                · exact hadjG
                · exact absurd hui hux_i
                · exact absurd hwj hux_j
                · exact absurd hw1 (by omega)
                · exact absurd hu1 (by omega) }
        rw [depth_quotient_edgeIdeal_of_isolated H₁ B₁ hiso₁,
          depth_quotient_edgeIdeal_of_iso he₁, hB₁_eq]
        classical
        have hq := packingNumber_le_depth_quotient_edgeIdeal (K := K) H'
        have hα_H' : G.packingNumber ≤ H'.packingNumber + (k + 1) := by
          rcases hk with rfl | ⟨rfl, hfree⟩
          · exact packingNumber_le_induce_compl_add_three fun z hz ↦ by
              rcases hz with (hzx₁ | hzxi) | hzxj
              · exact Or.inl (Or.inl (G.neighborSet_subset_closedNeighborSet x₁ hzx₁))
              · exact Or.inl (Or.inr (G.neighborSet_subset_closedNeighborSet xi hzxi))
              · exact Or.inr (G.neighborSet_subset_closedNeighborSet xj hzxj)
          · exact packingNumber_le_induce_compl_triangle_neighbors_add_two hfree
              hx₁_tri.2.1.symm hx₁_tri.1 hx₁_tri.2.2.symm
        have hL_cast : (L.ncard : ℕ∞) = ((L.ncard - 1 : ℕ) : ℕ∞) + 1 := by
          have : L.ncard = (L.ncard - 1) + 1 := by omega
          conv_lhs => rw [this]
          push_cast; rfl
        calc (G.packingNumber : ℕ∞) + (L.ncard : ℕ∞)
            ≤ ((H'.packingNumber + (k + 1) : ℕ) : ℕ∞) + (L.ncard : ℕ∞) := by
              have hc := Nat.cast_le (α := ℕ∞).mpr hα_H'
              gcongr
          _ = (H'.packingNumber : ℕ∞) + ((L.ncard - 1 : ℕ) : ℕ∞) + 1 + 1 + (k : ℕ∞) := by
              rw [hL_cast]; push_cast; ring
          _ ≤ (MvPolynomial.idealOfVars ↥C'ᶜ K).depth (ModuleCat.of _ (_ ⧸ H'.edgeIdeal K)) +
                ((L.ncard - 1 : ℕ) : ℕ∞) + 1 + 1 + (k : ℕ∞) := by
              gcongr
      -- Branch (ii): (I(H), X p₁)
      have hbranch_ii : (G.packingNumber : ℕ∞) + (L.ncard : ℕ∞) ≤
          (MvPolynomial.idealOfVars W_H K).depth
            (ModuleCat.of T ↥(H.edgeIdeal K ⊔ Ideal.span {MvPolynomial.X p₁})) + (k : ℕ∞) := by
        have hSup_bot : H.edgeIdeal K ⊔ Ideal.span {MvPolynomial.X p₁} ≠ ⊥ := fun hb ↦ by
          have hmem : MvPolynomial.X p₁ ∈ H.edgeIdeal K ⊔ Ideal.span {MvPolynomial.X p₁} :=
            Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
          rw [hb, Ideal.mem_bot] at hmem
          have hc : (MvPolynomial.X p₁ : T).coeff (Finsupp.single p₁ 1) = 1 := by
            classical rw [MvPolynomial.X, MvPolynomial.coeff_monomial, ite_eq_left rfl]
          rw [hmem, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
          exact zero_ne_one hc
        have hSup_top : H.edgeIdeal K ⊔ Ideal.span {MvPolynomial.X p₁} ≠ ⊤ :=
          ne_top_of_le_ne_top (MvPolynomial.isMaximal_idealOfVars W_H K).ne_top
            (sup_le (edgeIdeal_le_idealOfVars K H) (Ideal.span_le.mpr (by simpa)))
        rw [MvPolynomial.depth_idealOfVars_ideal_eq_depth_quotient_add_one
            hSup_mon.isHomogeneous hSup_bot hSup_top,
          depth_quotient_edgeIdeal_sup_span_X (K := K) H p₁]
        let H₂ := H.induce ({p₁} : Set W_H)ᶜ
        have hq₁_ne : q₁ ≠ p₁ := fun heq ↦ by
          have hval := congrArg (fun u : W_H ↦ u.2.val) heq
          dsimp [p₁, q₁] at hval; omega
        let q₁' : ↥({p₁} : Set W_H)ᶜ := ⟨q₁, hq₁_ne⟩
        have hiso₂ : ∀ z ∈ ({q₁'} : Set ↥({p₁} : Set W_H)ᶜ),
            ∀ w : ↥({p₁} : Set W_H)ᶜ, ¬ H₂.Adj z w := by
          intro z hz w hadj_zw
          rw [Set.mem_singleton_iff.mp hz] at hadj_zw
          change H.Adj q₁ w.1 at hadj_zw
          rw [polarizedColonGraph_adj] at hadj_zw
          rcases hadj_zw with ⟨hq0, _, _, _⟩ | ⟨hqw1, ⟨hq0, _⟩ | ⟨_, hw0⟩⟩
          · dsimp [q₁] at hq0; omega
          · dsimp [q₁] at hq0; omega
          · apply w.2
            exact polarVar_ext hqw1.symm hw0
        let A' : Set V := insert x₁ A
        have hA' : A' ⊆ G.neighborSet xi ∪ G.neighborSet xj :=
          Set.insert_subset_iff.mpr ⟨Or.inl hx₁'.1, hA⟩
        have hxi_A' : xi ∉ A' := fun h ↦
          h.elim (fun heq ↦ G.ne_of_adj (show G.Adj xi x₁ from hx₁'.1) heq) hxi
        have hxj_A' : xj ∉ A' := fun h ↦
          h.elim (fun heq ↦ G.ne_of_adj (show G.Adj xj x₁ from hx₁'.2) heq) hxj
        have hx₁_R_sdiff_A : x₁ ∈ R \ A :=
          ⟨⟨Or.inl hx₁'.1, fun hp ↦ hp.elim
            (fun h ↦ G.ne_of_adj (show G.Adj xi x₁ from hx₁'.1) h.symm)
            (fun h ↦ G.ne_of_adj (show G.Adj xj x₁ from hx₁'.2) h.symm)⟩, x₁'.2⟩
        have hRA'_lt : (R \ A').ncard < m := by
          have hdiff_eq : R \ A' = (R \ A) \ {x₁} := by
            ext z; simp only [A', Set.mem_sdiff, Set.mem_insert_iff]; tauto
          rw [hdiff_eq, Set.ncard_sdiff_singleton_of_mem hx₁_R_sdiff_A, hm]
          omega
        let HA' := G.induce A'ᶜ
        let xi'' : ↥A'ᶜ := ⟨xi, hxi_A'⟩
        let xj'' : ↥A'ᶜ := ⟨xj, hxj_A'⟩
        let H' := polarizedColonGraph HA' xi'' xj''
        have hsubA' : A ⊆ A' := Set.subset_insert x₁ A
        have hbound_eq : ∀ (w : V) (hwA : w ∉ A) (hwA' : w ∉ A'),
            max 1 (colonPolarBound HA' xi'' xj'' ⟨w, hwA'⟩) = max 1 (b ⟨w, hwA⟩) := by
          intro w hwA hwA'
          dsimp [b]
          rw [max_one_colonPolarBound, max_one_colonPolarBound]
          by_cases hL' : (⟨w, hwA'⟩ : ↥A'ᶜ) ∈ HA'.neighborSet xi'' ∩ HA'.neighborSet xj''
          · have hL : (⟨w, hwA⟩ : ↥Aᶜ) ∈ L := hL'
            rw [colonPolarBound_of_mem hL', colonPolarBound_of_mem hL]
          · have hL : (⟨w, hwA⟩ : ↥Aᶜ) ∉ L := fun hmem ↦ hL' hmem
            rw [colonPolarBound_of_notMem hL', colonPolarBound_of_notMem hL]
        let f₂ : ↥({q₁'} : Set ↥({p₁} : Set W_H)ᶜ)ᶜ →
            MvPolynomial.PolarVar (colonPolarBound HA' xi'' xj'') := fun z ↦
          have hz_ne : z.1.1.1 ≠ x₁' := fun heq ↦ by
            rcases polarVar_eq_zero_or_one_of_colonPolarBound z.1.1 with h0 | h1
            · exact z.1.2 (polarVar_ext heq h0)
            · exact z.2 (Subtype.ext (polarVar_ext heq h1))
          have hz_x₁ : z.1.1.1.1 ∉ A' := fun hzA' ↦
            hzA'.elim (fun h ↦ hz_ne (Subtype.ext h)) z.1.1.1.2
          ⟨⟨z.1.1.1.1, hz_x₁⟩, ⟨z.1.1.2.val,
            z.1.1.2.isLt.trans_eq (hbound_eq z.1.1.1.1 z.1.1.1.2 hz_x₁).symm⟩⟩
        let g₂ : MvPolynomial.PolarVar (colonPolarBound HA' xi'' xj'') →
            ↥({q₁'} : Set ↥({p₁} : Set W_H)ᶜ)ᶜ := fun w ↦
          have hwA : w.1.1 ∈ Aᶜ := fun h ↦ w.1.2 (hsubA' h)
          have hw_ne : (⟨w.1.1, hwA⟩ : ↥Aᶜ) ≠ x₁' := fun h ↦
            w.1.2 (Set.mem_insert_iff.mpr (Or.inl (congrArg Subtype.val h)))
          have hw_lt : w.2.val < max 1 (b ⟨w.1.1, hwA⟩) :=
            w.2.isLt.trans_eq (hbound_eq w.1.1 hwA w.1.2)
          have hwp : (⟨⟨w.1.1, hwA⟩, ⟨w.2.val, hw_lt⟩⟩ : W_H) ≠ p₁ := fun heq ↦
            hw_ne (congrArg Sigma.fst heq)
          have hwq : (⟨⟨⟨w.1.1, hwA⟩, ⟨w.2.val, hw_lt⟩⟩, hwp⟩ : ↥({p₁} : Set W_H)ᶜ) ≠ q₁' :=
            fun heq ↦ hw_ne (congrArg (fun u : ↥({p₁} : Set W_H)ᶜ ↦ u.1.1) heq)
          ⟨⟨⟨⟨w.1.1, hwA⟩, ⟨w.2.val, hw_lt⟩⟩, hwp⟩, hwq⟩
        have he₂ : H₂.induce ({q₁'} : Set ↥({p₁} : Set W_H)ᶜ)ᶜ ≃g H' :=
          { toFun := f₂
            invFun := g₂
            left_inv := fun ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩ ↦
              Subtype.ext (Subtype.ext (polarVar_ext rfl rfl))
            right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ polarVar_ext rfl rfl
            map_rel_iff' := fun {a b} ↦ by
              change H'.Adj (f₂ a) (f₂ b) ↔ H.Adj a.1.1 b.1.1
              dsimp only [f₂, H', H]
              rw [polarizedColonGraph_adj, polarizedColonGraph_adj]
              simp only [HA', HA, SimpleGraph.induce_adj, SimpleGraph.mem_neighborSet,
                ne_eq, Subtype.ext_iff, xi'', xj'', xi', xj'] }
        rw [depth_quotient_edgeIdeal_of_isolated H₂ {q₁'} hiso₂, Set.ncard_singleton, Nat.cast_one,
          depth_quotient_edgeIdeal_of_iso he₂]
        have hij_HA' : HA'.Adj xi'' xj'' := hij
        have hH'_bot : H'.edgeIdeal K ≠ ⊥ := fun hbot ↦ by
          let u₀ : MvPolynomial.PolarVar (colonPolarBound HA' xi'' xj'') := ⟨xi'', ⟨0, by omega⟩⟩
          let v₀ : MvPolynomial.PolarVar (colonPolarBound HA' xi'' xj'') := ⟨xj'', ⟨0, by omega⟩⟩
          have hadj_e : H'.Adj u₀ v₀ :=
            Or.inl ⟨rfl, rfl, fun h ↦ G.ne_of_adj hij (congrArg Subtype.val h), Or.inl hij_HA'⟩
          have hmem := H'.mul_X_mem_edgeIdeal_of_adj K hadj_e
          rw [hbot, Ideal.mem_bot] at hmem
          have hne_uv : u₀ ≠ v₀ := fun h ↦ G.ne_of_adj hij (congrArg (fun q ↦ q.1.1) h)
          have hcoeff : (MvPolynomial.X u₀ * MvPolynomial.X v₀ :
              MvPolynomial (MvPolynomial.PolarVar (colonPolarBound HA' xi'' xj'')) K).coeff
              (Finsupp.single u₀ 1 + Finsupp.single v₀ 1) = 1 := by
            classical
            rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one,
              MvPolynomial.coeff_monomial, ite_eq_left rfl]
          rw [hmem, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff
          exact zero_ne_one hcoeff
        have hH'_dep_eq : (MvPolynomial.idealOfVars (MvPolynomial.PolarVar
              (colonPolarBound HA' xi'' xj'')) K).depth
              (ModuleCat.of _ (_ ⧸ H'.edgeIdeal K)) + 1 =
            (MvPolynomial.idealOfVars (MvPolynomial.PolarVar
              (colonPolarBound HA' xi'' xj'')) K).depth (ModuleCat.of _ ↥(H'.edgeIdeal K)) := by
          exact (MvPolynomial.depth_idealOfVars_ideal_eq_depth_quotient_add_one
            (isHomogeneous_edgeIdeal K H') hH'_bot (H'.edgeIdeal_ne_top K)).symm
        let L' : Set ↥A'ᶜ := HA'.neighborSet xi'' ∩ HA'.neighborSet xj''
        have hL'_card : L'.ncard = L.ncard - 1 := by
          let ψ : ↥L' → ↥(L \ {x₁'}) := fun w ↦
            ⟨⟨w.1.1, fun h ↦ w.1.2 (hsubA' h)⟩, w.2, fun heq ↦
              w.1.2 (Set.mem_insert_iff.mpr (Or.inl (congrArg Subtype.val heq)))⟩
          have hψ_bij : Function.Bijective ψ := by
            refine ⟨fun w₁ w₂ h ↦ Subtype.ext (Subtype.ext (congrArg (fun u ↦ u.1.1) h)),
              fun ⟨w, hwL, hne⟩ ↦ ?_⟩
            have hwA' : w.1 ∉ A' := fun h ↦ h.elim (fun heq ↦ hne (Subtype.ext heq)) w.2
            exact ⟨⟨⟨w.1, hwA'⟩, hwL⟩, Subtype.ext (Subtype.ext rfl)⟩
          have hcard := Nat.card_congr (Equiv.ofBijective ψ hψ_bij)
          rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq,
            Set.ncard_sdiff_singleton_of_mem hx₁'] at hcard
          exact hcard
        have hpol_H' := depth_polarizedColonGraph_edgeIdeal (K := K) hij_HA'
        change (MvPolynomial.idealOfVars _ K).depth (ModuleCat.of _ ↥(H'.edgeIdeal K)) =
          (MvPolynomial.idealOfVars ↥A'ᶜ K).depth
            (ModuleCat.of _ ↥((HA'.edgeIdeal K ^ 2).colon
              {MvPolynomial.X xi'' * MvPolynomial.X xj''})) + (L'.ncard : ℕ∞) at hpol_H'
        have hIH := ih (R \ A').ncard hRA'_lt A' rfl hA' hxi_A' hxj_A'
        have hL_cast' : (L.ncard : ℕ∞) = (L'.ncard : ℕ∞) + 1 := by
          have : L.ncard = L'.ncard + 1 := by rw [hL'_card]; omega
          conv_lhs => rw [this]
          push_cast; rfl
        rw [hH'_dep_eq, hpol_H']
        calc (G.packingNumber : ℕ∞) + (L.ncard : ℕ∞)
            = (G.packingNumber : ℕ∞) + ((L'.ncard : ℕ∞) + 1) := by rw [hL_cast']
          _ ≤ ((MvPolynomial.idealOfVars ↥A'ᶜ K).depth
                (ModuleCat.of _ ↥((HA'.edgeIdeal K ^ 2).colon
                  {MvPolynomial.X xi'' * MvPolynomial.X xj''})) + (k : ℕ∞)) +
                ((L'.ncard : ℕ∞) + 1) := by gcongr
          _ = (MvPolynomial.idealOfVars ↥A'ᶜ K).depth
                (ModuleCat.of _ ↥((HA'.edgeIdeal K ^ 2).colon
                  {MvPolynomial.X xi'' * MvPolynomial.X xj''})) + (L'.ncard : ℕ∞) + 1 +
                (k : ℕ∞) := by ring
      have hcomb : (G.packingNumber : ℕ∞) + (L.ncard : ℕ∞) ≤
          (MvPolynomial.idealOfVars ↥Aᶜ K).depth
            (ModuleCat.of _ ↥((HA.edgeIdeal K ^ 2).colon
              {MvPolynomial.X xi' * MvPolynomial.X xj'})) + (k : ℕ∞) + (L.ncard : ℕ∞) := by
        have hmin : (G.packingNumber : ℕ∞) + (L.ncard : ℕ∞) ≤
            min ((MvPolynomial.idealOfVars W_H K).depth
                  (ModuleCat.of T ↥((H.edgeIdeal K).colon {MvPolynomial.X p₁})))
                ((MvPolynomial.idealOfVars W_H K).depth
                  (ModuleCat.of T ↥(H.edgeIdeal K ⊔ Ideal.span {MvPolynomial.X p₁}))) +
              (k : ℕ∞) := by
          rw [min_add]
          exact le_min hbranch_i hbranch_ii
        calc (G.packingNumber : ℕ∞) + (L.ncard : ℕ∞)
            ≤ (MvPolynomial.idealOfVars W_H K).depth (ModuleCat.of T ↥(H.edgeIdeal K)) +
                (k : ℕ∞) := hmin.trans (add_le_add_left hsplit_dep _)
          _ = _ := by rw [hpol_depth]; ring
      exact (ENat.add_le_add_iff_right (ENat.natCast_ne_top L.ncard)).mp hcomb

/-- **Lemma 3.5 (, general bound).** Over `[Field K] [Fintype V]`, if
`G.Adj xi xj` and `A ⊆ G.neighborSet xi ∪ G.neighborSet xj` with `xi, xj ∉ A`, then
`(G.packingNumber : ℕ∞) ≤ depth_{S_A} (I(G \ A)^2 : X xi * X xj) + 2`. -/
theorem depth_colon_edgeIdeal_induce_compl_sq_mul_X_ge {K : Type u} {V : Type v}
    [Field K] [Fintype V] (G : SimpleGraph V) {xi xj : V} (hij : G.Adj xi xj)
    {A : Set V} (hA : A ⊆ G.neighborSet xi ∪ G.neighborSet xj) (hxi : xi ∉ A) (hxj : xj ∉ A) :
    (G.packingNumber : ℕ∞) ≤
      (MvPolynomial.idealOfVars ↥Aᶜ K).depth
        (ModuleCat.of (MvPolynomial ↥Aᶜ K)
          ↥(((G.induce Aᶜ).edgeIdeal K ^ 2).colon
            {MvPolynomial.X ⟨xi, hxi⟩ * MvPolynomial.X ⟨xj, hxj⟩})) + 2 :=
  depth_colon_edgeIdeal_induce_compl_sq_mul_X_bound G hij (Or.inl rfl) hA hxi hxj

/-- **Lemma 3.5 (, $W(K_3)$-free bound).** If moreover `G` is $W(K_3)$-free
(`G.IsInducedSubgraphFree whiskeredTriangle`), then
`(G.packingNumber : ℕ∞) ≤ depth_{S_A} (I(G \ A)^2 : X xi * X xj) + 1`. -/
theorem depth_colon_edgeIdeal_induce_compl_sq_mul_X_ge_of_whiskeredTriangle_free
    {K : Type u} {V : Type v} [Field K] [Fintype V] (G : SimpleGraph V)
    (hfree : G.IsInducedSubgraphFree whiskeredTriangle) {xi xj : V} (hij : G.Adj xi xj)
    {A : Set V} (hA : A ⊆ G.neighborSet xi ∪ G.neighborSet xj) (hxi : xi ∉ A) (hxj : xj ∉ A) :
    (G.packingNumber : ℕ∞) ≤
      (MvPolynomial.idealOfVars ↥Aᶜ K).depth
        (ModuleCat.of (MvPolynomial ↥Aᶜ K)
          ↥(((G.induce Aᶜ).edgeIdeal K ^ 2).colon
            {MvPolynomial.X ⟨xi, hxi⟩ * MvPolynomial.X ⟨xj, hxj⟩})) + 1 :=
  depth_colon_edgeIdeal_induce_compl_sq_mul_X_bound G hij (Or.inr ⟨rfl, hfree⟩) hA hxi hxj

/-- **Lemma 3.5 (, triangle-free strengthening).** When `G.CliqueFree 3`,
`(G.packingNumber : ℕ∞) ≤ depth_{S_A} (I(G \ A)^2 : X xi * X xj)`. -/
theorem depth_colon_edgeIdeal_induce_compl_sq_mul_X_ge_of_cliqueFree_three
    {K : Type u} {V : Type v} [Field K] [Fintype V] (G : SimpleGraph V)
    (hfree : G.CliqueFree 3) {xi xj : V} (hij : G.Adj xi xj)
    {A : Set V} (hA : A ⊆ G.neighborSet xi ∪ G.neighborSet xj) (hxi : xi ∉ A) (hxj : xj ∉ A) :
    (G.packingNumber : ℕ∞) ≤
      (MvPolynomial.idealOfVars ↥Aᶜ K).depth
        (ModuleCat.of (MvPolynomial ↥Aᶜ K)
          ↥(((G.induce Aᶜ).edgeIdeal K ^ 2).colon
            {MvPolynomial.X ⟨xi, hxi⟩ * MvPolynomial.X ⟨xj, hxj⟩})) := by
  classical
  let HA := G.induce Aᶜ
  let xi' : ↥Aᶜ := ⟨xi, hxi⟩
  let xj' : ↥Aᶜ := ⟨xj, hxj⟩
  have hL_empty : HA.neighborSet xi' ∩ HA.neighborSet xj' = ∅ := by
    ext z
    simp only [Set.mem_inter_iff, SimpleGraph.mem_neighborSet, Set.mem_empty_iff_false,
      iff_false, not_and]
    intro hzi hzj
    refine hfree {xi, xj, z.1} ?_
    simp only [SimpleGraph.isNClique_iff, SimpleGraph.isClique_iff, Set.Pairwise]
    refine ⟨?_, ?_⟩
    · intro a ha b hb hab
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact (hab rfl).elim
      · exact hij
      · exact hzi
      · exact hij.symm
      · exact (hab rfl).elim
      · exact hzj
      · exact hzi.symm
      · exact hzj.symm
      · exact (hab rfl).elim
    · have hne1 : xi ≠ xj := G.ne_of_adj hij
      have hne2 : xi ≠ z.1 := G.ne_of_adj hzi
      have hne3 : xj ≠ z.1 := G.ne_of_adj hzj
      rw [Finset.card_insert_of_notMem (by simp [hne1, hne2]),
        Finset.card_insert_of_notMem (by simp [hne3]), Finset.card_singleton]
  rw [colon_edgeIdeal_sq_mul_X_of_neighborSet_inter_eq_empty K (show HA.Adj xi' xj' from hij)
    hL_empty]
  have hcor := depth_commonNeighborGraph_sup_coordVarIdeal_ge (K := K) G hij hA hxi hxj
  have hzero : MvPolynomial.coordVarIdeal K (HA.neighborSet xi' ∩ HA.neighborSet xj') = ⊥ := by
    rw [hL_empty, MvPolynomial.coordVarIdeal_empty]
  rw [hzero, sup_bot_eq] at hcor
  exact hcor

/-- Conversion from an additive `ℕ∞` bound `(a : ℕ∞) ≤ d + (k : ℕ∞)` to the signed
`WithTop ℤ` subtraction bound `(a : WithTop ℤ) - (k : WithTop ℤ) ≤ d.map Int.ofNat`. -/
theorem withTop_int_sub_le_of_enat_le_add {a k : ℕ} {d : ℕ∞} (h : (a : ℕ∞) ≤ d + (k : ℕ∞)) :
    ((a : ℤ) : WithTop ℤ) - ((k : ℤ) : WithTop ℤ) ≤ d.map Int.ofNat := by
  cases d with
  | top =>
    change _ ≤ (⊤ : WithTop ℤ)
    exact le_top
  | coe n =>
    have han : a ≤ n + k := by
      have h' : (a : ℕ∞) ≤ ((n + k : ℕ) : ℕ∞) := by simpa [Nat.cast_add] using h
      exact Nat.cast_le.mp h'
    have hsub : ((a : ℤ) : WithTop ℤ) - ((k : ℤ) : WithTop ℤ) =
        (((a : ℤ) - (k : ℤ) : ℤ) : WithTop ℤ) := rfl
    change ((a : ℤ) : WithTop ℤ) - ((k : ℤ) : WithTop ℤ) ≤ ((n : ℤ) : WithTop ℤ)
    rw [hsub, WithTop.coe_le_coe]
    omega

/-- Signed `WithTop ℤ` form of Lemma 3.5 for general graphs. -/
theorem depth_colon_edgeIdeal_induce_compl_sq_mul_X_ge_sub {K : Type u} {V : Type v}
    [Field K] [Fintype V] (G : SimpleGraph V) {xi xj : V} (hij : G.Adj xi xj)
    {A : Set V} (hA : A ⊆ G.neighborSet xi ∪ G.neighborSet xj) (hxi : xi ∉ A) (hxj : xj ∉ A) :
    ((G.packingNumber : ℤ) : WithTop ℤ) - 2 ≤
      ((MvPolynomial.idealOfVars ↥Aᶜ K).depth
        (ModuleCat.of (MvPolynomial ↥Aᶜ K)
          ↥(((G.induce Aᶜ).edgeIdeal K ^ 2).colon
            {MvPolynomial.X ⟨xi, hxi⟩ * MvPolynomial.X ⟨xj, hxj⟩}))).map Int.ofNat :=
  withTop_int_sub_le_of_enat_le_add
    (depth_colon_edgeIdeal_induce_compl_sq_mul_X_ge G hij hA hxi hxj)

/-- Signed `WithTop ℤ` form of Lemma 3.5 for $W(K_3)$-free graphs. -/
theorem depth_colon_edgeIdeal_induce_compl_sq_mul_X_ge_sub_of_whiskeredTriangle_free
    {K : Type u} {V : Type v} [Field K] [Fintype V] (G : SimpleGraph V)
    (hfree : G.IsInducedSubgraphFree whiskeredTriangle) {xi xj : V} (hij : G.Adj xi xj)
    {A : Set V} (hA : A ⊆ G.neighborSet xi ∪ G.neighborSet xj) (hxi : xi ∉ A) (hxj : xj ∉ A) :
    ((G.packingNumber : ℤ) : WithTop ℤ) - 1 ≤
      ((MvPolynomial.idealOfVars ↥Aᶜ K).depth
        (ModuleCat.of (MvPolynomial ↥Aᶜ K)
          ↥(((G.induce Aᶜ).edgeIdeal K ^ 2).colon
            {MvPolynomial.X ⟨xi, hxi⟩ * MvPolynomial.X ⟨xj, hxj⟩}))).map Int.ofNat :=
  withTop_int_sub_le_of_enat_le_add
    (depth_colon_edgeIdeal_induce_compl_sq_mul_X_ge_of_whiskeredTriangle_free
      G hfree hij hA hxi hxj)

end QuadraticColonDepth

end Papers.arxiv_2202_12661
