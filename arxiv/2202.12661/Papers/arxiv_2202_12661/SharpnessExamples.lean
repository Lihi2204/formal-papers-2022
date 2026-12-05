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

public import Papers.arxiv_2202_12661.MainTheorem

import PaperLib.RingTheory.Depth.Grade
import PaperLib.RingTheory.GradedResolution.HomogeneousDepth
import PaperLib.RingTheory.MvPolynomial.MonomialIdeal
import TauCeti.RingTheory.MvPolynomial.Ideal

/-!
# Sharpness Examples for Lower Bounds on the Depth of $I(G)^2$

This module formalizes Examples 3.7 (, parts `(1)`, `(2)`, `(3)`) of
S. A. Seyed Fakhari, *Lower bounds for the depth of second power of edge ideals*
(`arXiv:2202.12661v1`), under standard Lean axioms over any field `K : Type u`:

1. **Example 3.7(1)**: for $G = W(K_3)$ (`whiskeredTriangle`),
   $\mathrm{depth}_S\, I(W(K_3))^2 = 1 = \alpha_2(W(K_3)) - 2$.
2. **Example 3.7(2)**: for $G = W(K_3) \setminus \{\text{leaf}\}$ (`whiskeredTriangleMinusLeaf`),
   $\mathrm{depth}_S\, I(G)^2 = 1 = \alpha_2(G) - 1$.
3. **Example 3.7(3)**: for $G = P_4$ (`SimpleGraph.pathGraph 4`),
   $\mathrm{depth}_S\, I(P_4)^2 = 2 = \alpha_2(P_4)$.

Each example simultaneously establishes sharpness of the corresponding bound in Theorem 3.6 and
provides a concrete joint-hypothesis non-vacuity witness (specialized to
`K = ℚ` as well as arbitrary fields `K`).

## Main declarations

* `Papers.arxiv_2202_12661.depth_whiskeredTriangle_edgeIdeal_sq`
* `Papers.arxiv_2202_12661.depth_whiskeredTriangle_edgeIdeal_sq_eq_packingNumber_sub_two`
* `Papers.arxiv_2202_12661.depth_whiskeredTriangleMinusLeaf_edgeIdeal_sq`
* `depth_whiskeredTriangleMinusLeaf_edgeIdeal_sq_eq_packingNumber_sub_one`
  (in `Papers.arxiv_2202_12661`)
* `Papers.arxiv_2202_12661.depth_pathGraph_four_edgeIdeal_sq`
* `Papers.arxiv_2202_12661.depth_pathGraph_four_edgeIdeal_sq_eq_packingNumber`

## Source correspondence

Cites `main.tex` (`arXiv:2202.12661v1`):
* Examples 3.7 (, lines 384–390):
  parts `(1)`, `(2)`, `(3)` formalized in full.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Pointwise

universe u

namespace Papers.arxiv_2202_12661

/-! ### 1. Shared Degree-Lower-Bound, Depth-Zero, and Quotient Helpers -/

section SharedHelpers

private lemma four_le_sum_support_aeval_edgeIdeal_sq {K V W : Type*} [CommRing K]
    (G : SimpleGraph V) (φ : MvPolynomial V K →ₐ[K] MvPolynomial W K)
    (hφ : ∀ u v : V, G.Adj u v →
      ∀ m ∈ (φ (MvPolynomial.X u * MvPolynomial.X v)).support, 2 ≤ m.sum fun _ k ↦ k)
    {g : MvPolynomial V K} (hg : g ∈ G.edgeIdeal K ^ 2) :
    ∀ m ∈ (φ g).support, 4 ≤ m.sum fun _ k ↦ k := by
  classical
  have hdeg_add : ∀ α β : W →₀ ℕ,
      (α + β).sum (fun _ k ↦ k) = α.sum (fun _ k ↦ k) + β.sum (fun _ k ↦ k) := fun α β ↦
    Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
  have hI : ∀ f ∈ G.edgeIdeal K, ∀ m ∈ (φ f).support, 2 ≤ m.sum fun _ k ↦ k := by
    intro f hf
    rw [SimpleGraph.edgeIdeal_def] at hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u, v, huv, rfl⟩ := hx
      exact hφ u v huv
    | zero =>
      intro m hm
      simp at hm
    | add x y _ _ hx hy =>
      intro m hm
      rw [map_add] at hm
      rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
      · exact hx m h
      · exact hy m h
    | smul c x _ hx =>
      intro m hm
      rw [smul_eq_mul, map_mul] at hm
      obtain ⟨m₁, _, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
      rw [hdeg_add]
      have h2 := hx m₂ hm₂
      omega
  rw [sq] at hg
  refine Submodule.mul_induction_on hg (fun a ha b hb m hm ↦ ?_) (fun x y hx hy m hm ↦ ?_)
  · rw [map_mul] at hm
    obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
    rw [hdeg_add]
    have h1 := hI a ha m₁ hm₁
    have h2 := hI b hb m₂ hm₂
    omega
  · rw [map_add] at hm
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
    · exact hx m h
    · exact hy m h

private lemma mul_three_X_notMem_edgeIdeal_sq {K V : Type*} [CommRing K] [Nontrivial K]
    (G : SimpleGraph V) (v₀ v₁ v₂ : V) :
    MvPolynomial.X v₀ * MvPolynomial.X v₁ * MvPolynomial.X v₂ ∉ G.edgeIdeal K ^ 2 := by
  intro hmem
  let φ := AlgHom.id K (MvPolynomial V K)
  have hφ : ∀ u v : V, G.Adj u v →
      ∀ m ∈ (φ (MvPolynomial.X u * MvPolynomial.X v)).support, 2 ≤ m.sum fun _ k ↦ k := by
    intro u v _ m hm
    have heq : (MvPolynomial.X u * MvPolynomial.X v : MvPolynomial V K) =
        MvPolynomial.monomial (Finsupp.single u 1 + Finsupp.single v 1) 1 := by
      rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
    dsimp [φ] at hm
    rw [heq] at hm
    have hsupp := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
    rw [hsupp, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
  have h4 := four_le_sum_support_aeval_edgeIdeal_sq G φ hφ hmem
  let γ : V →₀ ℕ := Finsupp.single v₀ 1 + Finsupp.single v₁ 1 + Finsupp.single v₂ 1
  have hprod : (MvPolynomial.X v₀ * MvPolynomial.X v₁ * MvPolynomial.X v₂ : MvPolynomial V K) =
      MvPolynomial.monomial γ 1 := by
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
      MvPolynomial.monomial_mul_monomial, mul_one, mul_one]
  have hγ : γ ∈ (φ (MvPolynomial.X v₀ * MvPolynomial.X v₁ * MvPolynomial.X v₂)).support := by
    classical
    dsimp [φ]
    rw [hprod, MvPolynomial.support_monomial, ite_eq_right one_ne_zero]
    exact Finset.mem_singleton_self _
  have hsum : γ.sum (fun _ k ↦ k) = 3 := by
    dsimp [γ]
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
  have hle := h4 γ hγ
  omega

private lemma depth_quotient_eq_zero_of_witness {K : Type u} {V : Type*} [Field K]
    (J : Ideal (MvPolynomial V K)) (f : MvPolynomial V K) (hf_notMem : f ∉ J)
    (hf_ann : ∀ v : V, MvPolynomial.X v * f ∈ J) :
    (MvPolynomial.idealOfVars V K).depth
        (ModuleCat.of (MvPolynomial V K) (MvPolynomial V K ⧸ J)) = 0 := by
  let S := MvPolynomial V K
  rw [Ideal.depth_eq_zero_iff_nontrivial_linearMap]
  have hle : MvPolynomial.idealOfVars V K ≤ J.colon {f} := by
    rw [MvPolynomial.idealOfVars, Ideal.span_le]
    rintro _ ⟨v, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul]
    exact hf_ann v
  let φ : S ⧸ MvPolynomial.idealOfVars V K →ₗ[S] S ⧸ J :=
    Submodule.liftQ (MvPolynomial.idealOfVars V K) ((Submodule.mkQ J).comp (LinearMap.mulRight S f))
      fun r hr ↦ by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mulRight_apply,
          Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact Submodule.mem_colon_singleton.mp (hle hr)
  refine ⟨⟨φ, 0, fun heq ↦ hf_notMem ?_⟩⟩
  have h1 := LinearMap.congr_fun heq (Submodule.Quotient.mk (1 : S))
  change Submodule.mkQ J ((1 : S) * f) = 0 at h1
  rwa [one_mul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h1

private lemma edgeIdeal_sq_ne_bot_and_ne_top {K V : Type*} [Field K] {G : SimpleGraph V}
    {u v : V} (hadj : G.Adj u v) :
    G.edgeIdeal K ^ 2 ≠ ⊥ ∧ G.edgeIdeal K ^ 2 ≠ ⊤ := by
  refine ⟨fun hbot ↦ ?_, ?_⟩
  · have hmem : (MvPolynomial.X u * MvPolynomial.X v : MvPolynomial V K) ^ 2 ∈
        G.edgeIdeal K ^ 2 := by
      rw [sq, sq]
      have he := G.mul_X_mem_edgeIdeal_of_adj K hadj
      exact Ideal.mul_mem_mul he he
    rw [hbot, Ideal.mem_bot] at hmem
    exact pow_ne_zero 2
      (mul_ne_zero (MvPolynomial.X_ne_zero u) (MvPolynomial.X_ne_zero v)) hmem
  · exact ne_top_of_le_ne_top (MvPolynomial.isMaximal_idealOfVars V K).ne_top
      ((Ideal.pow_le_self (by decide)).trans (edgeIdeal_le_idealOfVars K G))

private noncomputable def quotSMulTopEquivQuotSup {R : Type*} [CommRing R] (J : Ideal R) (a : R) :
    QuotSMulTop a (R ⧸ J) ≃ₗ[R] R ⧸ (J ⊔ Ideal.span {a}) := by
  let π : R ⧸ J →ₗ[R] R ⧸ (J ⊔ Ideal.span {a}) :=
    Submodule.factor (le_sup_left : J ≤ J ⊔ Ideal.span {a})
  have hsurj : Function.Surjective π := Submodule.factor_surjective _
  have hker : LinearMap.ker π = a • (⊤ : Submodule R (R ⧸ J)) := by
    ext x
    induction x using Submodule.Quotient.induction_on with | H r =>
    rw [LinearMap.mem_ker]
    change Submodule.mkQ (J ⊔ Ideal.span {a}) r = 0 ↔ _
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_sup,
      Submodule.mem_smul_pointwise_iff_exists]
    refine ⟨fun ⟨h, hh, b, hb, hbr⟩ ↦ ?_, fun ⟨y, _, hy⟩ ↦ ?_⟩
    · obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hb
      refine ⟨Submodule.Quotient.mk s, trivial, ?_⟩
      change Submodule.Quotient.mk (a * s) = (Submodule.Quotient.mk r : R ⧸ J)
      rw [Submodule.Quotient.eq]
      exact (show a * s - r = -h by rw [← hbr]; ring) ▸ J.neg_mem hh
    · induction y using Submodule.Quotient.induction_on with | H s =>
      change Submodule.Quotient.mk (a * s) = (Submodule.Quotient.mk r : R ⧸ J) at hy
      rw [Submodule.Quotient.eq] at hy
      have hmem : r - a * s ∈ J := (show r - a * s = -(a * s - r) by ring) ▸ J.neg_mem hy
      exact ⟨r - a * s, hmem, a * s, Ideal.mem_span_singleton'.mpr ⟨s, mul_comm s a⟩, by ring⟩
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans (π.quotKerEquivOfSurjective hsurj)

end SharedHelpers

/-! ### 2. Examples 3.7(1) and 3.7(2): $W(K_3)$ and $W(K_3) \setminus \{\mathrm{leaf}\}$ -/

section WhiskeredTriangleExamples

/-- **Example 3.7(1).** For the whiskered triangle $G = W(K_3)$
(`whiskeredTriangle`) over any field `K`, $\mathrm{depth}_S\, I(W(K_3))^2 = 1$. -/
theorem depth_whiskeredTriangle_edgeIdeal_sq {K : Type u} [Field K] :
    (MvPolynomial.idealOfVars (Fin 3 ⊕ (Fin 3 × Unit)) K).depth
        (ModuleCat.of (MvPolynomial (Fin 3 ⊕ (Fin 3 × Unit)) K)
          ↥(whiskeredTriangle.edgeIdeal K ^ 2)) =
      1 := by
  have hadj01 : whiskeredTriangle.Adj (Sum.inl 0) (Sum.inl 1) := by decide
  obtain ⟨hbot, htop⟩ := edgeIdeal_sq_ne_bot_and_ne_top (K := K) hadj01
  have hdeg := MvPolynomial.depth_idealOfVars_ideal_eq_depth_quotient_add_one
    (isHomogeneous_edgeIdeal_pow K whiskeredTriangle 2) hbot htop
  let f : MvPolynomial (Fin 3 ⊕ (Fin 3 × Unit)) K :=
    MvPolynomial.X (Sum.inl 0) * MvPolynomial.X (Sum.inl 1) * MvPolynomial.X (Sum.inl 2)
  have hf_not : f ∉ whiskeredTriangle.edgeIdeal K ^ 2 :=
    mul_three_X_notMem_edgeIdeal_sq whiskeredTriangle (Sum.inl 0) (Sum.inl 1) (Sum.inl 2)
  have hf_ann : ∀ w : Fin 3 ⊕ (Fin 3 × Unit),
      MvPolynomial.X w * f ∈ whiskeredTriangle.edgeIdeal K ^ 2 := fun w ↦ by
    have hadj02 : whiskeredTriangle.Adj (Sum.inl 0) (Sum.inl 2) := by decide
    have hadj12 : whiskeredTriangle.Adj (Sum.inl 1) (Sum.inl 2) := by decide
    have he01 := whiskeredTriangle.mul_X_mem_edgeIdeal_of_adj K hadj01
    have he02 := whiskeredTriangle.mul_X_mem_edgeIdeal_of_adj K hadj02
    have he12 := whiskeredTriangle.mul_X_mem_edgeIdeal_of_adj K hadj12
    have hr0 : whiskeredTriangle.Adj (Sum.inr (0, ())) (Sum.inl 0) := by decide
    have hr1 : whiskeredTriangle.Adj (Sum.inr (1, ())) (Sum.inl 1) := by decide
    have hr2 : whiskeredTriangle.Adj (Sum.inr (2, ())) (Sum.inl 2) := by decide
    rw [sq]
    rcases w with i | ⟨i, ⟨⟩⟩ <;> fin_cases i
    · change MvPolynomial.X (Sum.inl 0) * f ∈ _
      rw [show MvPolynomial.X (Sum.inl 0) * f =
          (MvPolynomial.X (Sum.inl 0) * MvPolynomial.X (Sum.inl 1)) *
            (MvPolynomial.X (Sum.inl 0) * MvPolynomial.X (Sum.inl 2)) by dsimp [f]; ring]
      exact Ideal.mul_mem_mul he01 he02
    · change MvPolynomial.X (Sum.inl 1) * f ∈ _
      rw [show MvPolynomial.X (Sum.inl 1) * f =
          (MvPolynomial.X (Sum.inl 0) * MvPolynomial.X (Sum.inl 1)) *
            (MvPolynomial.X (Sum.inl 1) * MvPolynomial.X (Sum.inl 2)) by dsimp [f]; ring]
      exact Ideal.mul_mem_mul he01 he12
    · change MvPolynomial.X (Sum.inl 2) * f ∈ _
      rw [show MvPolynomial.X (Sum.inl 2) * f =
          (MvPolynomial.X (Sum.inl 0) * MvPolynomial.X (Sum.inl 2)) *
            (MvPolynomial.X (Sum.inl 1) * MvPolynomial.X (Sum.inl 2)) by dsimp [f]; ring]
      exact Ideal.mul_mem_mul he02 he12
    · change MvPolynomial.X (Sum.inr (0, ())) * f ∈ _
      rw [show MvPolynomial.X (Sum.inr (0, ())) * f =
          (MvPolynomial.X (Sum.inr (0, ())) * MvPolynomial.X (Sum.inl 0)) *
            (MvPolynomial.X (Sum.inl 1) * MvPolynomial.X (Sum.inl 2)) by dsimp [f]; ring]
      exact Ideal.mul_mem_mul (whiskeredTriangle.mul_X_mem_edgeIdeal_of_adj K hr0) he12
    · change MvPolynomial.X (Sum.inr (1, ())) * f ∈ _
      rw [show MvPolynomial.X (Sum.inr (1, ())) * f =
          (MvPolynomial.X (Sum.inr (1, ())) * MvPolynomial.X (Sum.inl 1)) *
            (MvPolynomial.X (Sum.inl 0) * MvPolynomial.X (Sum.inl 2)) by dsimp [f]; ring]
      exact Ideal.mul_mem_mul (whiskeredTriangle.mul_X_mem_edgeIdeal_of_adj K hr1) he02
    · change MvPolynomial.X (Sum.inr (2, ())) * f ∈ _
      rw [show MvPolynomial.X (Sum.inr (2, ())) * f =
          (MvPolynomial.X (Sum.inr (2, ())) * MvPolynomial.X (Sum.inl 2)) *
            (MvPolynomial.X (Sum.inl 0) * MvPolynomial.X (Sum.inl 1)) by dsimp [f]; ring]
      exact Ideal.mul_mem_mul (whiskeredTriangle.mul_X_mem_edgeIdeal_of_adj K hr2) he01
  have hq0 := depth_quotient_eq_zero_of_witness (whiskeredTriangle.edgeIdeal K ^ 2) f hf_not hf_ann
  rw [hdeg, hq0, zero_add]

/-- **Sharpness of Theorem 3.6(1) (`(1)`).** Over any field `K`,
$\mathrm{depth}_S\, I(W(K_3))^2 = \alpha_2(W(K_3)) - 2$. -/
theorem depth_whiskeredTriangle_edgeIdeal_sq_eq_packingNumber_sub_two {K : Type u} [Field K] :
    ((MvPolynomial.idealOfVars (Fin 3 ⊕ (Fin 3 × Unit)) K).depth
        (ModuleCat.of (MvPolynomial (Fin 3 ⊕ (Fin 3 × Unit)) K)
          ↥(whiskeredTriangle.edgeIdeal K ^ 2))).map Int.ofNat =
      ((whiskeredTriangle.packingNumber : ℤ) : WithTop ℤ) - 2 := by
  rw [depth_whiskeredTriangle_edgeIdeal_sq, packingNumber_whiskeredTriangle]
  rfl

private abbrev mlBase0 : ↥({Sum.inr ((2 : Fin 3), ())} : Set (Fin 3 ⊕ (Fin 3 × Unit)))ᶜ :=
  ⟨Sum.inl 0, by decide⟩

private abbrev mlBase1 : ↥({Sum.inr ((2 : Fin 3), ())} : Set (Fin 3 ⊕ (Fin 3 × Unit)))ᶜ :=
  ⟨Sum.inl 1, by decide⟩

private abbrev mlBase2 : ↥({Sum.inr ((2 : Fin 3), ())} : Set (Fin 3 ⊕ (Fin 3 × Unit)))ᶜ :=
  ⟨Sum.inl 2, by decide⟩

private abbrev mlLeaf0 : ↥({Sum.inr ((2 : Fin 3), ())} : Set (Fin 3 ⊕ (Fin 3 × Unit)))ᶜ :=
  ⟨Sum.inr (0, ()), by decide⟩

private abbrev mlLeaf1 : ↥({Sum.inr ((2 : Fin 3), ())} : Set (Fin 3 ⊕ (Fin 3 × Unit)))ᶜ :=
  ⟨Sum.inr (1, ()), by decide⟩

/-- **Example 3.7(2).** For $G = W(K_3) \setminus \{\text{leaf}\}$
(`whiskeredTriangleMinusLeaf`) over any field `K`, $\mathrm{depth}_S\, I(G)^2 = 1$. -/
theorem depth_whiskeredTriangleMinusLeaf_edgeIdeal_sq {K : Type u} [Field K] :
    (MvPolynomial.idealOfVars
        ↥({Sum.inr ((2 : Fin 3), ())} : Set (Fin 3 ⊕ (Fin 3 × Unit)))ᶜ K).depth
        (ModuleCat.of (MvPolynomial
          ↥({Sum.inr ((2 : Fin 3), ())} : Set (Fin 3 ⊕ (Fin 3 × Unit)))ᶜ K)
          ↥(whiskeredTriangleMinusLeaf.edgeIdeal K ^ 2)) =
      1 := by
  have hadj01 : whiskeredTriangleMinusLeaf.Adj mlBase0 mlBase1 :=
    (whiskeredTriangleMinusLeaf_adj _ _).mpr (by decide)
  obtain ⟨hbot, htop⟩ := edgeIdeal_sq_ne_bot_and_ne_top (K := K) hadj01
  have hdeg := MvPolynomial.depth_idealOfVars_ideal_eq_depth_quotient_add_one
    (isHomogeneous_edgeIdeal_pow K whiskeredTriangleMinusLeaf 2) hbot htop
  let f : MvPolynomial ↥({Sum.inr ((2 : Fin 3), ())} : Set (Fin 3 ⊕ (Fin 3 × Unit)))ᶜ K :=
    MvPolynomial.X mlBase0 * MvPolynomial.X mlBase1 * MvPolynomial.X mlBase2
  have hf_not : f ∉ whiskeredTriangleMinusLeaf.edgeIdeal K ^ 2 :=
    mul_three_X_notMem_edgeIdeal_sq whiskeredTriangleMinusLeaf mlBase0 mlBase1 mlBase2
  have hf_ann : ∀ w : ↥({Sum.inr ((2 : Fin 3), ())} : Set (Fin 3 ⊕ (Fin 3 × Unit)))ᶜ,
      MvPolynomial.X w * f ∈ whiskeredTriangleMinusLeaf.edgeIdeal K ^ 2 := fun ⟨x, hx⟩ ↦ by
    have hadj02 : whiskeredTriangleMinusLeaf.Adj mlBase0 mlBase2 :=
      (whiskeredTriangleMinusLeaf_adj _ _).mpr (by decide)
    have hadj12 : whiskeredTriangleMinusLeaf.Adj mlBase1 mlBase2 :=
      (whiskeredTriangleMinusLeaf_adj _ _).mpr (by decide)
    have he01 := whiskeredTriangleMinusLeaf.mul_X_mem_edgeIdeal_of_adj K hadj01
    have he02 := whiskeredTriangleMinusLeaf.mul_X_mem_edgeIdeal_of_adj K hadj02
    have he12 := whiskeredTriangleMinusLeaf.mul_X_mem_edgeIdeal_of_adj K hadj12
    have hr0 : whiskeredTriangleMinusLeaf.Adj mlLeaf0 mlBase0 :=
      (whiskeredTriangleMinusLeaf_adj _ _).mpr (by decide)
    have hr1 : whiskeredTriangleMinusLeaf.Adj mlLeaf1 mlBase1 :=
      (whiskeredTriangleMinusLeaf_adj _ _).mpr (by decide)
    rw [sq]
    rcases x with i | ⟨i, ⟨⟩⟩ <;> fin_cases i
    · change MvPolynomial.X mlBase0 * f ∈ _
      rw [show MvPolynomial.X mlBase0 * f =
          (MvPolynomial.X mlBase0 * MvPolynomial.X mlBase1) *
            (MvPolynomial.X mlBase0 * MvPolynomial.X mlBase2) by dsimp [f]; ring]
      exact Ideal.mul_mem_mul he01 he02
    · change MvPolynomial.X mlBase1 * f ∈ _
      rw [show MvPolynomial.X mlBase1 * f =
          (MvPolynomial.X mlBase0 * MvPolynomial.X mlBase1) *
            (MvPolynomial.X mlBase1 * MvPolynomial.X mlBase2) by dsimp [f]; ring]
      exact Ideal.mul_mem_mul he01 he12
    · change MvPolynomial.X mlBase2 * f ∈ _
      rw [show MvPolynomial.X mlBase2 * f =
          (MvPolynomial.X mlBase0 * MvPolynomial.X mlBase2) *
            (MvPolynomial.X mlBase1 * MvPolynomial.X mlBase2) by dsimp [f]; ring]
      exact Ideal.mul_mem_mul he02 he12
    · change MvPolynomial.X mlLeaf0 * f ∈ _
      rw [show MvPolynomial.X mlLeaf0 * f =
          (MvPolynomial.X mlLeaf0 * MvPolynomial.X mlBase0) *
            (MvPolynomial.X mlBase1 * MvPolynomial.X mlBase2) by dsimp [f]; ring]
      exact Ideal.mul_mem_mul (whiskeredTriangleMinusLeaf.mul_X_mem_edgeIdeal_of_adj K hr0) he12
    · change MvPolynomial.X mlLeaf1 * f ∈ _
      rw [show MvPolynomial.X mlLeaf1 * f =
          (MvPolynomial.X mlLeaf1 * MvPolynomial.X mlBase1) *
            (MvPolynomial.X mlBase0 * MvPolynomial.X mlBase2) by dsimp [f]; ring]
      exact Ideal.mul_mem_mul (whiskeredTriangleMinusLeaf.mul_X_mem_edgeIdeal_of_adj K hr1) he02
    · exact False.elim (hx rfl)
  have hq0 :=
    depth_quotient_eq_zero_of_witness (whiskeredTriangleMinusLeaf.edgeIdeal K ^ 2) f hf_not hf_ann
  rw [hdeg, hq0, zero_add]

/-- **Sharpness of Theorem 3.6(2) (`(2)`).** Over any field `K`,
$\mathrm{depth}_S\, I(W(K_3) \setminus \{\text{leaf}\})^2 = \alpha_2 - 1$. -/
theorem depth_whiskeredTriangleMinusLeaf_edgeIdeal_sq_eq_packingNumber_sub_one
    {K : Type u} [Field K] :
    ((MvPolynomial.idealOfVars
        ↥({Sum.inr ((2 : Fin 3), ())} : Set (Fin 3 ⊕ (Fin 3 × Unit)))ᶜ K).depth
        (ModuleCat.of (MvPolynomial
          ↥({Sum.inr ((2 : Fin 3), ())} : Set (Fin 3 ⊕ (Fin 3 × Unit)))ᶜ K)
          ↥(whiskeredTriangleMinusLeaf.edgeIdeal K ^ 2))).map Int.ofNat =
      ((whiskeredTriangleMinusLeaf.packingNumber : ℤ) : WithTop ℤ) - 1 := by
  rw [depth_whiskeredTriangleMinusLeaf_edgeIdeal_sq, packingNumber_whiskeredTriangleMinusLeaf]
  rfl

end WhiskeredTriangleExamples

/-! ### 3. Example 3.7(3): $P_4$ -/

section PathFourExample

private noncomputable def p4Monomial (a b s k : ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.single 0 k + Finsupp.single 1 a + Finsupp.single 2 b + Finsupp.single 3 (s - k)

private lemma fin4_forall_iff (P : Fin 4 → Prop) :
    (∀ i : Fin 4, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ i ↦ match i with
    | ⟨0, _⟩ => h0
    | ⟨1, _⟩ => h1
    | ⟨2, _⟩ => h2
    | ⟨3, _⟩ => h3⟩

private lemma p4Monomial_apply_zero (a b s k : ℕ) : p4Monomial a b s k 0 = k := by
  simp only [p4Monomial, Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 1),
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 2),
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 3), add_zero]

private lemma p4Monomial_apply_one (a b s k : ℕ) : p4Monomial a b s k 1 = a := by
  simp only [p4Monomial, Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 0),
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 2),
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 3), zero_add, add_zero]

private lemma p4Monomial_apply_two (a b s k : ℕ) : p4Monomial a b s k 2 = b := by
  simp only [p4Monomial, Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 0),
    Finsupp.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 1),
    Finsupp.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 3), zero_add, add_zero]

private lemma p4Monomial_apply_three (a b s k : ℕ) : p4Monomial a b s k 3 = s - k := by
  simp only [p4Monomial, Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 0),
    Finsupp.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 1),
    Finsupp.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 2), zero_add]

private lemma eq_p4Monomial_self (α : Fin 4 →₀ ℕ) :
    α = p4Monomial (α 1) (α 2) (α 0 + α 3) (α 0) := by
  rw [Finsupp.ext_iff, fin4_forall_iff, p4Monomial_apply_zero, p4Monomial_apply_one,
    p4Monomial_apply_two, p4Monomial_apply_three]
  exact ⟨rfl, rfl, rfl, (Nat.add_sub_cancel_left _ _).symm⟩

private lemma p4Monomial_sub_single_zero (a b s k : ℕ) (hk : 1 ≤ k) :
    p4Monomial a b (s + 1) k - Finsupp.single 0 1 = p4Monomial a b s (k - 1) := by
  rw [Finsupp.ext_iff, fin4_forall_iff]
  simp only [Finsupp.tsub_apply, p4Monomial_apply_zero, p4Monomial_apply_one,
    p4Monomial_apply_two, p4Monomial_apply_three, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 0),
    Finsupp.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 0),
    Finsupp.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 0), tsub_zero]
  exact ⟨trivial, trivial, trivial, by omega⟩

private lemma p4Monomial_sub_single_three (a b s k : ℕ) (hks : k ≤ s) :
    p4Monomial a b (s + 1) k - Finsupp.single 3 1 = p4Monomial a b s k := by
  rw [Finsupp.ext_iff, fin4_forall_iff]
  simp only [Finsupp.tsub_apply, p4Monomial_apply_zero, p4Monomial_apply_one,
    p4Monomial_apply_two, p4Monomial_apply_three, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 3),
    Finsupp.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 3),
    Finsupp.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 3), tsub_zero]
  exact ⟨trivial, trivial, trivial, by omega⟩

private lemma coeff_X_mul_eq {R V : Type*} [CommSemiring R]
    (v : V) (g : MvPolynomial V R) (γ : V →₀ ℕ) :
    (MvPolynomial.X v * g).coeff γ =
      if 1 ≤ γ v then g.coeff (γ - Finsupp.single v 1) else 0 := by
  classical
  conv_lhs => rw [g.as_sum, Finset.mul_sum, MvPolynomial.coeff_sum]
  have hterm : ∀ α ∈ g.support,
      (MvPolynomial.X v * MvPolynomial.monomial α (g.coeff α)).coeff γ =
        if Finsupp.single v 1 + α = γ then g.coeff α else 0 := fun α _ ↦ by
    rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial]
  rw [Finset.sum_congr rfl hterm]
  split_ifs with hγ
  · let δ : V →₀ ℕ := γ - Finsupp.single v 1
    have hδ_eq : ∀ α : V →₀ ℕ, Finsupp.single v 1 + α = γ ↔ α = δ := fun α ↦ by
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · ext w
        have hw := congrArg (fun φ : V →₀ ℕ ↦ φ w) h
        rw [Finsupp.add_apply] at hw
        dsimp [δ]
        by_cases hwv : w = v
        · subst hwv; rw [Finsupp.single_eq_same] at hw ⊢; omega
        · rw [Finsupp.single_eq_of_ne hwv] at hw ⊢; omega
      · subst h
        ext w
        rw [Finsupp.add_apply]
        dsimp [δ]
        by_cases hwv : w = v
        · subst hwv; rw [Finsupp.single_eq_same]; omega
        · rw [Finsupp.single_eq_of_ne hwv]; omega
    by_cases hmem : δ ∈ g.support
    · rw [Finset.sum_eq_single δ]
      · simp [δ, (hδ_eq δ).mpr rfl]
      · intro α _ hne
        simp [(hδ_eq α).not.mpr hne]
      · intro hnot
        exact absurd hmem hnot
    · rw [Finset.sum_eq_zero fun α hα ↦ ite_eq_right ((hδ_eq α).not.mpr fun heq ↦ hmem (heq ▸ hα))]
      exact (MvPolynomial.notMem_support_iff.mp hmem).symm
  · rw [Finset.sum_eq_zero]
    intro α _
    rw [ite_eq_right]
    intro heq
    have hv := congrArg (fun φ : V →₀ ℕ ↦ φ v) heq
    rw [Finsupp.add_apply, Finsupp.single_eq_same] at hv
    omega

private lemma coeff_X0_add_X3_mul_p4Monomial_zero {R : Type*} [CommSemiring R]
    (g : MvPolynomial (Fin 4) R) (a b s : ℕ) :
    ((MvPolynomial.X 0 + MvPolynomial.X 3 : MvPolynomial (Fin 4) R) * g).coeff
        (p4Monomial a b (s + 1) 0) =
      g.coeff (p4Monomial a b s 0) := by
  rw [add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X_mul_eq, coeff_X_mul_eq,
    p4Monomial_apply_zero, p4Monomial_apply_three, ite_eq_right (by omega),
    ite_eq_left (by omega), zero_add, p4Monomial_sub_single_three a b s 0 (Nat.zero_le s)]

private lemma coeff_X0_add_X3_mul_p4Monomial_succ {R : Type*} [CommSemiring R]
    (g : MvPolynomial (Fin 4) R) (a b s : ℕ) :
    ((MvPolynomial.X 0 + MvPolynomial.X 3 : MvPolynomial (Fin 4) R) * g).coeff
        (p4Monomial a b (s + 1) (s + 1)) =
      g.coeff (p4Monomial a b s s) := by
  rw [add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X_mul_eq, coeff_X_mul_eq,
    p4Monomial_apply_zero, p4Monomial_apply_three, ite_eq_left (by omega),
    ite_eq_right (by omega), add_zero, p4Monomial_sub_single_zero a b s (s + 1) (by omega),
    Nat.add_sub_cancel]

private lemma coeff_X0_add_X3_mul_p4Monomial_mid {R : Type*} [CommSemiring R]
    (g : MvPolynomial (Fin 4) R) (a b s j : ℕ) (hj0 : 1 ≤ j) (hjs : j ≤ s) :
    ((MvPolynomial.X 0 + MvPolynomial.X 3 : MvPolynomial (Fin 4) R) * g).coeff
        (p4Monomial a b (s + 1) j) =
      g.coeff (p4Monomial a b s (j - 1)) + g.coeff (p4Monomial a b s j) := by
  rw [add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X_mul_eq, coeff_X_mul_eq,
    p4Monomial_apply_zero, p4Monomial_apply_three, ite_eq_left hj0, ite_eq_left (by omega),
    p4Monomial_sub_single_zero a b s j hj0, p4Monomial_sub_single_three a b s j hjs]

private lemma pathGraph_four_adj_iff (u v : Fin 4) :
    (SimpleGraph.pathGraph 4).Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
      (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
      (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) := by
  revert u v
  decide

private lemma fin4_monomial_mem_sq_of_edges {K : Type*} [CommSemiring K]
    {I : Ideal (MvPolynomial (Fin 4) K)} {a b c d : Fin 4} {γ : Fin 4 →₀ ℕ}
    (hab : MvPolynomial.X a * MvPolynomial.X b ∈ I)
    (hcd : MvPolynomial.X c * MvPolynomial.X d ∈ I)
    {n0 n1 n2 n3 : ℕ}
    (h0 : n0 ≤ γ 0) (h1 : n1 ≤ γ 1) (h2 : n2 ≤ γ 2) (h3 : n3 ≤ γ 3)
    (hn0 : (if a = 0 then 1 else 0) + (if b = 0 then 1 else 0) +
      ((if c = 0 then 1 else 0) + (if d = 0 then 1 else 0)) = n0)
    (hn1 : (if a = 1 then 1 else 0) + (if b = 1 then 1 else 0) +
      ((if c = 1 then 1 else 0) + (if d = 1 then 1 else 0)) = n1)
    (hn2 : (if a = 2 then 1 else 0) + (if b = 2 then 1 else 0) +
      ((if c = 2 then 1 else 0) + (if d = 2 then 1 else 0)) = n2)
    (hn3 : (if a = 3 then 1 else 0) + (if b = 3 then 1 else 0) +
      ((if c = 3 then 1 else 0) + (if d = 3 then 1 else 0)) = n3) :
    MvPolynomial.monomial γ (1 : K) ∈ I ^ 2 := by
  have hle : (Finsupp.single a 1 + Finsupp.single b 1) +
      (Finsupp.single c 1 + Finsupp.single d 1) ≤ γ := fun i ↦ by
    simp only [Finsupp.add_apply, Finsupp.single_apply]
    match i with
    | ⟨0, _⟩ => exact hn0 ▸ h0
    | ⟨1, _⟩ => exact hn1 ▸ h1
    | ⟨2, _⟩ => exact hn2 ▸ h2
    | ⟨3, _⟩ => exact hn3 ▸ h3
  have hprod : MvPolynomial.monomial
      ((Finsupp.single a 1 + Finsupp.single b 1) +
        (Finsupp.single c 1 + Finsupp.single d 1)) (1 : K) =
      (MvPolynomial.X a * MvPolynomial.X b) * (MvPolynomial.X c * MvPolynomial.X d) := by
    simp only [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
  rw [sq]
  exact MvPolynomial.monomial_one_mem_of_le hle (hprod.symm ▸ Ideal.mul_mem_mul hab hcd)

private lemma monomial_mem_edgeIdeal_pathGraph_four_sq_iff (K : Type*) [CommSemiring K]
    [Nontrivial K] {γ : Fin 4 →₀ ℕ} :
    MvPolynomial.monomial γ (1 : K) ∈ (SimpleGraph.pathGraph 4).edgeIdeal K ^ 2 ↔
      (2 ≤ γ 0 ∧ 2 ≤ γ 1) ∨
      (1 ≤ γ 0 ∧ 2 ≤ γ 1 ∧ 1 ≤ γ 2) ∨
      (1 ≤ γ 0 ∧ 1 ≤ γ 1 ∧ 1 ≤ γ 2 ∧ 1 ≤ γ 3) ∨
      (2 ≤ γ 1 ∧ 2 ≤ γ 2) ∨
      (1 ≤ γ 1 ∧ 2 ≤ γ 2 ∧ 1 ≤ γ 3) ∨
      (2 ≤ γ 2 ∧ 2 ≤ γ 3) := by
  have he01 : MvPolynomial.X (0 : Fin 4) * MvPolynomial.X 1 ∈
      (SimpleGraph.pathGraph 4).edgeIdeal K :=
    (SimpleGraph.pathGraph 4).mul_X_mem_edgeIdeal_of_adj K (by decide)
  have he12 : MvPolynomial.X (1 : Fin 4) * MvPolynomial.X 2 ∈
      (SimpleGraph.pathGraph 4).edgeIdeal K :=
    (SimpleGraph.pathGraph 4).mul_X_mem_edgeIdeal_of_adj K (by decide)
  have he23 : MvPolynomial.X (2 : Fin 4) * MvPolynomial.X 3 ∈
      (SimpleGraph.pathGraph 4).edgeIdeal K :=
    (SimpleGraph.pathGraph 4).mul_X_mem_edgeIdeal_of_adj K (by decide)
  refine ⟨fun hmem ↦ ?_, fun hdisj ↦ ?_⟩
  · have hmonI : MvPolynomial.IsMonomialIdeal ((SimpleGraph.pathGraph 4).edgeIdeal K) :=
      isMonomialIdeal_edgeIdeal K (SimpleGraph.pathGraph 4)
    rw [sq, ← MvPolynomial.mem_monomialUpperSet_iff, hmonI.mem_monomialUpperSet_mul_iff hmonI]
      at hmem
    obtain ⟨β₁, hβ₁, β₂, hβ₂, hle⟩ := hmem
    have hex_edge : ∀ β ∈ MvPolynomial.monomialUpperSet ((SimpleGraph.pathGraph 4).edgeIdeal K),
        (1 ≤ β 0 ∧ 1 ≤ β 1) ∨ (1 ≤ β 1 ∧ 1 ≤ β 2) ∨ (1 ≤ β 2 ∧ 1 ≤ β 3) := fun β hβ ↦ by
      rw [MvPolynomial.mem_monomialUpperSet_iff] at hβ
      have hsupp : β ∈ (MvPolynomial.monomial β (1 : K)).support := by
        classical rw [MvPolynomial.support_monomial, ite_eq_right one_ne_zero]
        exact Finset.mem_singleton_self _
      have hnot := (SimpleGraph.mem_edgeIdeal_iff.mp hβ) β hsupp
      rw [SimpleGraph.isIndepSet_iff, Set.Pairwise] at hnot
      push Not at hnot
      obtain ⟨u, hu, v, hv, _, huv⟩ := hnot
      have hu1 : 1 ≤ β u := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hu)
      have hv1 : 1 ≤ β v := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hv)
      rcases (pathGraph_four_adj_iff u v).mp huv with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨hu1, hv1⟩
      · exact Or.inl ⟨hv1, hu1⟩
      · exact Or.inr (Or.inl ⟨hu1, hv1⟩)
      · exact Or.inr (Or.inl ⟨hv1, hu1⟩)
      · exact Or.inr (Or.inr ⟨hu1, hv1⟩)
      · exact Or.inr (Or.inr ⟨hv1, hu1⟩)
    have h0 : β₁ 0 + β₂ 0 ≤ γ 0 := hle 0
    have h1 : β₁ 1 + β₂ 1 ≤ γ 1 := hle 1
    have h2 : β₁ 2 + β₂ 2 ≤ γ 2 := hle 2
    have h3 : β₁ 3 + β₂ 3 ≤ γ 3 := hle 3
    rcases hex_edge β₁ hβ₁ with ⟨a0, a1⟩ | ⟨a1, a2⟩ | ⟨a2, a3⟩ <;>
      rcases hex_edge β₂ hβ₂ with ⟨b0, b1⟩ | ⟨b1, b2⟩ | ⟨b2, b3⟩
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩))
    · exact Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))))
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))))
  · rcases hdisj with ⟨h0, h1⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ |
        ⟨h2, h3⟩
    · exact fin4_monomial_mem_sq_of_edges he01 he01 h0 h1 (Nat.zero_le _) (Nat.zero_le _)
        (by decide) (by decide) (by decide) (by decide)
    · exact fin4_monomial_mem_sq_of_edges he01 he12 h0 h1 h2 (Nat.zero_le _)
        (by decide) (by decide) (by decide) (by decide)
    · exact fin4_monomial_mem_sq_of_edges he01 he23 h0 h1 h2 h3
        (by decide) (by decide) (by decide) (by decide)
    · exact fin4_monomial_mem_sq_of_edges he12 he12 (Nat.zero_le _) h1 h2 (Nat.zero_le _)
        (by decide) (by decide) (by decide) (by decide)
    · exact fin4_monomial_mem_sq_of_edges he12 he23 (Nat.zero_le _) h1 h2 h3
        (by decide) (by decide) (by decide) (by decide)
    · exact fin4_monomial_mem_sq_of_edges he23 he23 (Nat.zero_le _) (Nat.zero_le _) h2 h3
        (by decide) (by decide) (by decide) (by decide)

private lemma p4Monomial_mem_edgeIdeal_sq_iff (K : Type*) [CommSemiring K] [Nontrivial K]
    {a b s k : ℕ} (hk : k ≤ s) :
    MvPolynomial.monomial (p4Monomial a b s k) (1 : K) ∈
        (SimpleGraph.pathGraph 4).edgeIdeal K ^ 2 ↔
      (2 ≤ k ∧ 2 ≤ a) ∨
      (1 ≤ k ∧ 2 ≤ a ∧ 1 ≤ b) ∨
      (1 ≤ k ∧ 1 ≤ a ∧ 1 ≤ b ∧ k + 1 ≤ s) ∨
      (2 ≤ a ∧ 2 ≤ b) ∨
      (1 ≤ a ∧ 2 ≤ b ∧ k + 1 ≤ s) ∨
      (2 ≤ b ∧ k + 2 ≤ s) := by
  rw [monomial_mem_edgeIdeal_pathGraph_four_sq_iff K, p4Monomial_apply_zero, p4Monomial_apply_one,
    p4Monomial_apply_two, p4Monomial_apply_three]
  omega

private lemma isSMulRegular_quotient_pathGraph_four_edgeIdeal_sq (K : Type*) [Field K] :
    IsSMulRegular
      (MvPolynomial (Fin 4) K ⧸ (SimpleGraph.pathGraph 4).edgeIdeal K ^ 2)
      (MvPolynomial.X 0 + MvPolynomial.X 3 : MvPolynomial (Fin 4) K) := by
  intro q₁ q₂ hq
  induction q₁ using Submodule.Quotient.induction_on with | H g₁ =>
  induction q₂ using Submodule.Quotient.induction_on with | H g₂ =>
  change Ideal.Quotient.mk ((SimpleGraph.pathGraph 4).edgeIdeal K ^ 2)
      ((MvPolynomial.X 0 + MvPolynomial.X 3) * g₁) =
    Ideal.Quotient.mk ((SimpleGraph.pathGraph 4).edgeIdeal K ^ 2)
      ((MvPolynomial.X 0 + MvPolynomial.X 3) * g₂) at hq
  rw [Ideal.Quotient.eq, ← mul_sub] at hq
  apply Ideal.Quotient.eq.mpr
  let g : MvPolynomial (Fin 4) K := g₁ - g₂
  change g ∈ (SimpleGraph.pathGraph 4).edgeIdeal K ^ 2
  have hg_mul : (MvPolynomial.X 0 + MvPolynomial.X 3) * g ∈
      (SimpleGraph.pathGraph 4).edgeIdeal K ^ 2 := hq
  have hmonI2 : MvPolynomial.IsMonomialIdeal ((SimpleGraph.pathGraph 4).edgeIdeal K ^ 2) :=
    isMonomialIdeal_edgeIdeal_pow K (SimpleGraph.pathGraph 4) 2
  have hzero_of_notMem : ∀ γ : Fin 4 →₀ ℕ,
      MvPolynomial.monomial γ (1 : K) ∉ (SimpleGraph.pathGraph 4).edgeIdeal K ^ 2 →
      ((MvPolynomial.X 0 + MvPolynomial.X 3) * g).coeff γ = 0 := fun γ hnot ↦ by
    by_contra hne
    exact hnot (hmonI2.mem_iff.mp hg_mul γ (MvPolynomial.mem_support_iff.mpr hne))
  have hfiber : ∀ a b s k : ℕ, k ≤ s →
      MvPolynomial.monomial (p4Monomial a b s k) (1 : K) ∉
        (SimpleGraph.pathGraph 4).edgeIdeal K ^ 2 →
      g.coeff (p4Monomial a b s k) = 0 := by
    intro a b s
    rcases Nat.eq_zero_or_pos a with rfl | ha1
    · suffices key : ∀ d k : ℕ, k ≤ s → s - k = d →
          MvPolynomial.monomial (p4Monomial 0 b s k) (1 : K) ∉
            (SimpleGraph.pathGraph 4).edgeIdeal K ^ 2 →
          g.coeff (p4Monomial 0 b s k) = 0 from fun k hk hnot ↦ key (s - k) k hk rfl hnot
      intro d
      induction d with
      | zero =>
        intro k hk hdiff _
        have hks : k = s := by omega
        subst hks
        have hnot1 : MvPolynomial.monomial (p4Monomial 0 b (k + 1) (k + 1)) (1 : K) ∉
            (SimpleGraph.pathGraph 4).edgeIdeal K ^ 2 := by
          rw [p4Monomial_mem_edgeIdeal_sq_iff K (le_refl (k + 1))]
          omega
        rw [← coeff_X0_add_X3_mul_p4Monomial_succ]
        exact hzero_of_notMem _ hnot1
      | succ d ih =>
        intro k hk hdiff hnot
        have hks : k + 1 ≤ s := by omega
        have hnot_succ : MvPolynomial.monomial (p4Monomial 0 b s (k + 1)) (1 : K) ∉
            (SimpleGraph.pathGraph 4).edgeIdeal K ^ 2 := by
          rw [p4Monomial_mem_edgeIdeal_sq_iff K hk] at hnot
          rw [p4Monomial_mem_edgeIdeal_sq_iff K hks]
          omega
        have ih_next := ih (k + 1) hks (by omega) hnot_succ
        have hnot_up : MvPolynomial.monomial (p4Monomial 0 b (s + 1) (k + 1)) (1 : K) ∉
            (SimpleGraph.pathGraph 4).edgeIdeal K ^ 2 := by
          rw [p4Monomial_mem_edgeIdeal_sq_iff K hk] at hnot
          rw [p4Monomial_mem_edgeIdeal_sq_iff K (by omega : k + 1 ≤ s + 1)]
          omega
        have hmid := coeff_X0_add_X3_mul_p4Monomial_mid g 0 b s (k + 1) (by omega) hks
        have h0 := hzero_of_notMem _ hnot_up
        rw [hmid, Nat.add_sub_cancel, ih_next, add_zero] at h0
        exact h0
    · rcases Nat.eq_zero_or_pos b with rfl | hb1
      · intro k
        induction k with
        | zero =>
          intro _ _
          have hnot1 : MvPolynomial.monomial (p4Monomial a 0 (s + 1) 0) (1 : K) ∉
              (SimpleGraph.pathGraph 4).edgeIdeal K ^ 2 := by
            rw [p4Monomial_mem_edgeIdeal_sq_iff K (Nat.zero_le (s + 1))]
            omega
          rw [← coeff_X0_add_X3_mul_p4Monomial_zero]
          exact hzero_of_notMem _ hnot1
        | succ k ih =>
          intro hk hnot
          have hk_le : k ≤ s := by omega
          have hnot_prev : MvPolynomial.monomial (p4Monomial a 0 s k) (1 : K) ∉
              (SimpleGraph.pathGraph 4).edgeIdeal K ^ 2 := by
            rw [p4Monomial_mem_edgeIdeal_sq_iff K hk] at hnot
            rw [p4Monomial_mem_edgeIdeal_sq_iff K hk_le]
            omega
          have ih_prev := ih hk_le hnot_prev
          have hnot_up : MvPolynomial.monomial (p4Monomial a 0 (s + 1) (k + 1)) (1 : K) ∉
              (SimpleGraph.pathGraph 4).edgeIdeal K ^ 2 := by
            rw [p4Monomial_mem_edgeIdeal_sq_iff K hk] at hnot
            rw [p4Monomial_mem_edgeIdeal_sq_iff K (by omega : k + 1 ≤ s + 1)]
            omega
          have hmid := coeff_X0_add_X3_mul_p4Monomial_mid g a 0 s (k + 1) (by omega) hk
          have h0 := hzero_of_notMem _ hnot_up
          rw [hmid, Nat.add_sub_cancel, ih_prev, zero_add] at h0
          exact h0
      · intro k hk hnot
        rw [p4Monomial_mem_edgeIdeal_sq_iff K hk] at hnot
        rcases le_or_gt 2 a with ha2 | ha_eq
        · rcases le_or_gt 2 b with hb2 | hb_eq
          · exact False.elim (hnot (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha2, hb2⟩)))))
          · have hk0 : k = 0 := by omega
            subst hk0
            have hnot1 : MvPolynomial.monomial (p4Monomial a b (s + 1) 0) (1 : K) ∉
                (SimpleGraph.pathGraph 4).edgeIdeal K ^ 2 := by
              rw [p4Monomial_mem_edgeIdeal_sq_iff K (Nat.zero_le (s + 1))]
              omega
            rw [← coeff_X0_add_X3_mul_p4Monomial_zero]
            exact hzero_of_notMem _ hnot1
        · rcases le_or_gt 2 b with hb2 | hb_eq
          · have hks : k = s := by omega
            subst hks
            have hnot1 : MvPolynomial.monomial (p4Monomial a b (k + 1) (k + 1)) (1 : K) ∉
                (SimpleGraph.pathGraph 4).edgeIdeal K ^ 2 := by
              rw [p4Monomial_mem_edgeIdeal_sq_iff K (le_refl (k + 1))]
              omega
            rw [← coeff_X0_add_X3_mul_p4Monomial_succ]
            exact hzero_of_notMem _ hnot1
          · have hks : k = 0 ∨ k = s := by omega
            rcases hks with rfl | rfl
            · have hnot1 : MvPolynomial.monomial (p4Monomial a b (s + 1) 0) (1 : K) ∉
                  (SimpleGraph.pathGraph 4).edgeIdeal K ^ 2 := by
                rw [p4Monomial_mem_edgeIdeal_sq_iff K (Nat.zero_le (s + 1))]
                omega
              rw [← coeff_X0_add_X3_mul_p4Monomial_zero]
              exact hzero_of_notMem _ hnot1
            · have hnot1 : MvPolynomial.monomial (p4Monomial a b (k + 1) (k + 1)) (1 : K) ∉
                  (SimpleGraph.pathGraph 4).edgeIdeal K ^ 2 := by
                rw [p4Monomial_mem_edgeIdeal_sq_iff K (le_refl (k + 1))]
                omega
              rw [← coeff_X0_add_X3_mul_p4Monomial_succ]
              exact hzero_of_notMem _ hnot1
  refine hmonI2.mem_iff.mpr fun α hα ↦ ?_
  by_contra hnot
  have hsupp : g.coeff α ≠ 0 := MvPolynomial.mem_support_iff.mp hα
  rw [eq_p4Monomial_self α] at hnot hsupp
  exact hsupp (hfiber (α 1) (α 2) (α 0 + α 3) (α 0) (Nat.le_add_right _ _) hnot)

/-- **Example 3.7(3).** For the four-vertex path graph $G = P_4$
(`SimpleGraph.pathGraph 4`) over any field `K`, $\mathrm{depth}_S\, I(P_4)^2 = 2$. -/
theorem depth_pathGraph_four_edgeIdeal_sq {K : Type u} [Field K] :
    (MvPolynomial.idealOfVars (Fin 4) K).depth
        (ModuleCat.of (MvPolynomial (Fin 4) K)
          ↥((SimpleGraph.pathGraph 4).edgeIdeal K ^ 2)) =
      2 := by
  let S := MvPolynomial (Fin 4) K
  let 𝔪 := MvPolynomial.idealOfVars (Fin 4) K
  let I : Ideal S := (SimpleGraph.pathGraph 4).edgeIdeal K
  have hadj01 : (SimpleGraph.pathGraph 4).Adj 0 1 := by decide
  obtain ⟨hbot, htop⟩ := edgeIdeal_sq_ne_bot_and_ne_top (K := K) hadj01
  have hdeg := MvPolynomial.depth_idealOfVars_ideal_eq_depth_quotient_add_one
    (isHomogeneous_edgeIdeal_pow K (SimpleGraph.pathGraph 4) 2) hbot htop
  let xsum : S := MvPolynomial.X 0 + MvPolynomial.X 3
  have hxsum_mem : xsum ∈ 𝔪 :=
    Ideal.add_mem _ (Ideal.subset_span ⟨0, rfl⟩) (Ideal.subset_span ⟨3, rfl⟩)
  have hreg := isSMulRegular_quotient_pathGraph_four_edgeIdeal_sq K
  have hquot_step := 𝔪.depth_quotSMulTop_succ_eq_depth
    (ModuleCat.of S (S ⧸ I ^ 2)) hxsum_mem hreg
  rw [Ideal.depth_eq_of_linearEquiv 𝔪 (quotSMulTopEquivQuotSup (I ^ 2) xsum)] at hquot_step
  let J : Ideal S := I ^ 2 ⊔ Ideal.span {xsum}
  let f : S := MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 3
  have hf_not : f ∉ J := by
    intro hmem
    let φ : S →ₐ[K] S :=
      MvPolynomial.aeval fun i : Fin 4 ↦ if i = 0 then -MvPolynomial.X 3 else MvPolynomial.X i
    have hφX0 : φ (MvPolynomial.X 0) = -MvPolynomial.X 3 := by
      dsimp [φ]; rw [MvPolynomial.aeval_X, ite_eq_left rfl]
    have hφX1 : φ (MvPolynomial.X 1) = MvPolynomial.X 1 := by
      dsimp [φ]; rw [MvPolynomial.aeval_X, ite_eq_right (by decide)]
    have hφX2 : φ (MvPolynomial.X 2) = MvPolynomial.X 2 := by
      dsimp [φ]; rw [MvPolynomial.aeval_X, ite_eq_right (by decide)]
    have hφX3 : φ (MvPolynomial.X 3) = MvPolynomial.X 3 := by
      dsimp [φ]; rw [MvPolynomial.aeval_X, ite_eq_right (by decide)]
    have hφ_xsum : φ xsum = 0 := by
      dsimp [xsum]
      rw [map_add, hφX0, hφX3, neg_add_cancel]
    have hφ_edges : ∀ u v : Fin 4, (SimpleGraph.pathGraph 4).Adj u v →
        ∀ m ∈ (φ (MvPolynomial.X u * MvPolynomial.X v)).support, 2 ≤ m.sum fun _ k ↦ k := by
      intro u v huv m hm
      have hdeg2 (a b : Fin 4) (s : K)
          (hm' : m ∈ (s • (MvPolynomial.X a * MvPolynomial.X b : S)).support) :
          2 ≤ m.sum fun _ k ↦ k := by
        have heq : s • (MvPolynomial.X a * MvPolynomial.X b : S) =
            MvPolynomial.monomial (Finsupp.single a 1 + Finsupp.single b 1) s := by
          rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one,
            MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
        rw [heq] at hm'
        have hsupp := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm')
        rw [hsupp, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
      rcases (pathGraph_four_adj_iff u v).mp huv with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine hdeg2 3 1 (-1) ?_
        rwa [map_mul, hφX0, hφX1, neg_mul, ← neg_one_smul K] at hm
      · refine hdeg2 1 3 (-1) ?_
        rwa [map_mul, hφX1, hφX0, mul_neg, ← neg_one_smul K] at hm
      · refine hdeg2 1 2 1 ?_
        rwa [map_mul, hφX1, hφX2, ← one_smul K (MvPolynomial.X 1 * MvPolynomial.X 2)] at hm
      · refine hdeg2 2 1 1 ?_
        rwa [map_mul, hφX2, hφX1, ← one_smul K (MvPolynomial.X 2 * MvPolynomial.X 1)] at hm
      · refine hdeg2 2 3 1 ?_
        rwa [map_mul, hφX2, hφX3, ← one_smul K (MvPolynomial.X 2 * MvPolynomial.X 3)] at hm
      · refine hdeg2 3 2 1 ?_
        rwa [map_mul, hφX3, hφX2, ← one_smul K (MvPolynomial.X 3 * MvPolynomial.X 2)] at hm
    rw [Submodule.mem_sup] at hmem
    obtain ⟨g, hgI2, h, hh_span, hsum⟩ := hmem
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hh_span
    have hφ_eq : φ f = φ g := by
      have h1 := congrArg φ hsum
      rw [map_add, map_mul, hφ_xsum, mul_zero, add_zero] at h1
      exact h1.symm
    have h4 := four_le_sum_support_aeval_edgeIdeal_sq (SimpleGraph.pathGraph 4) φ hφ_edges hgI2
    have hφf : φ f = MvPolynomial.monomial
        (Finsupp.single (1 : Fin 4) 1 + Finsupp.single 2 1 + Finsupp.single 3 1) 1 := by
      dsimp [f]
      rw [map_mul, map_mul, hφX1, hφX2, hφX3, MvPolynomial.X, MvPolynomial.X, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, mul_one, mul_one]
    have hγ_supp : Finsupp.single (1 : Fin 4) 1 + Finsupp.single 2 1 + Finsupp.single 3 1 ∈
        (φ g).support := by
      classical
      rw [← hφ_eq, hφf, MvPolynomial.support_monomial, ite_eq_right one_ne_zero]
      exact Finset.mem_singleton_self _
    have hle4 := h4 _ hγ_supp
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl,
      Finsupp.sum_single_index rfl] at hle4
    omega
  have hf_ann : ∀ v : Fin 4, MvPolynomial.X v * f ∈ J := fun v ↦ by
    have he01 := (SimpleGraph.pathGraph 4).mul_X_mem_edgeIdeal_of_adj K hadj01
    have he12 := (SimpleGraph.pathGraph 4).mul_X_mem_edgeIdeal_of_adj K (by decide :
      (SimpleGraph.pathGraph 4).Adj 1 2)
    have he23 := (SimpleGraph.pathGraph 4).mul_X_mem_edgeIdeal_of_adj K (by decide :
      (SimpleGraph.pathGraph 4).Adj 2 3)
    fin_cases v
    · change MvPolynomial.X (0 : Fin 4) * f ∈ _
      refine Ideal.mem_sup_left ?_
      rw [sq, show MvPolynomial.X (0 : Fin 4) * f =
          (MvPolynomial.X 0 * MvPolynomial.X 1) * (MvPolynomial.X 2 * MvPolynomial.X 3)
          by dsimp [f]; ring]
      exact Ideal.mul_mem_mul he01 he23
    · change MvPolynomial.X (1 : Fin 4) * f ∈ _
      have hid : MvPolynomial.X (1 : Fin 4) * f =
          (MvPolynomial.X 1 * MvPolynomial.X 1 * MvPolynomial.X 2) * xsum -
            (MvPolynomial.X 0 * MvPolynomial.X 1) * (MvPolynomial.X 1 * MvPolynomial.X 2) := by
        dsimp [f, xsum]; ring
      rw [hid]
      refine J.sub_mem (Ideal.mem_sup_right (Ideal.mul_mem_left _ _
        (Ideal.mem_span_singleton_self _))) (Ideal.mem_sup_left ?_)
      rw [sq]
      exact Ideal.mul_mem_mul he01 he12
    · change MvPolynomial.X (2 : Fin 4) * f ∈ _
      refine Ideal.mem_sup_left ?_
      rw [sq, show MvPolynomial.X (2 : Fin 4) * f =
          (MvPolynomial.X 1 * MvPolynomial.X 2) * (MvPolynomial.X 2 * MvPolynomial.X 3)
          by dsimp [f]; ring]
      exact Ideal.mul_mem_mul he12 he23
    · change MvPolynomial.X (3 : Fin 4) * f ∈ _
      have hid : MvPolynomial.X (3 : Fin 4) * f =
          (MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 3) * xsum -
            (MvPolynomial.X 0 * MvPolynomial.X 1) * (MvPolynomial.X 2 * MvPolynomial.X 3) := by
        dsimp [f, xsum]; ring
      rw [hid]
      refine J.sub_mem (Ideal.mem_sup_right (Ideal.mul_mem_left _ _
        (Ideal.mem_span_singleton_self _))) (Ideal.mem_sup_left ?_)
      rw [sq]
      exact Ideal.mul_mem_mul he01 he23
  have hJ0 := depth_quotient_eq_zero_of_witness J f hf_not hf_ann
  change 𝔪.depth (ModuleCat.of S (S ⧸ J)) + 1 = 𝔪.depth (ModuleCat.of S (S ⧸ I ^ 2))
    at hquot_step
  rw [hJ0, zero_add] at hquot_step
  rw [hdeg, ← hquot_step]
  rfl

/-- **Sharpness of Theorem 3.6(3) (`(3)`).** Over any field `K`,
$\mathrm{depth}_S\, I(P_4)^2 = \alpha_2(P_4)$. -/
theorem depth_pathGraph_four_edgeIdeal_sq_eq_packingNumber {K : Type u} [Field K] :
    (MvPolynomial.idealOfVars (Fin 4) K).depth
        (ModuleCat.of (MvPolynomial (Fin 4) K)
          ↥((SimpleGraph.pathGraph 4).edgeIdeal K ^ 2)) =
      ((SimpleGraph.pathGraph 4).packingNumber : ℕ∞) := by
  rw [depth_pathGraph_four_edgeIdeal_sq, packingNumber_pathGraph_four]
  rfl

end PathFourExample

/-! ### 4. Concrete Joint-Hypothesis Witnesses over `ℚ` -/

section ConcreteWitnesses

/-- Concrete rational witness verifying Theorem 3.6(1) and Example 3.7(1) on $W(K_3)$ (`K = ℚ`).
-/
theorem witness_whiskeredTriangle_rat :
    whiskeredTriangle.packingNumber = 3 ∧
      (MvPolynomial.idealOfVars (Fin 3 ⊕ (Fin 3 × Unit)) ℚ).depth
          (ModuleCat.of (MvPolynomial (Fin 3 ⊕ (Fin 3 × Unit)) ℚ)
            ↥(whiskeredTriangle.edgeIdeal ℚ ^ 2)) = 1 ∧
      ((whiskeredTriangle.packingNumber : ℤ) : WithTop ℤ) - 2 ≤
        ((MvPolynomial.idealOfVars (Fin 3 ⊕ (Fin 3 × Unit)) ℚ).depth
          (ModuleCat.of (MvPolynomial (Fin 3 ⊕ (Fin 3 × Unit)) ℚ)
            ↥(whiskeredTriangle.edgeIdeal ℚ ^ 2))).map Int.ofNat :=
  ⟨packingNumber_whiskeredTriangle, depth_whiskeredTriangle_edgeIdeal_sq,
    packingNumber_sub_two_le_depth_edgeIdeal_sq whiskeredTriangle⟩

/-- Concrete rational witness verifying Theorem 3.6(2) and Example 3.7(2) on
$W(K_3) \setminus \{\text{leaf}\}$ (`K = ℚ`). -/
theorem witness_whiskeredTriangleMinusLeaf_rat :
    whiskeredTriangleMinusLeaf.IsInducedSubgraphFree whiskeredTriangle ∧
      ¬ whiskeredTriangleMinusLeaf.CliqueFree 3 ∧
      whiskeredTriangleMinusLeaf.packingNumber = 2 ∧
      (MvPolynomial.idealOfVars
          ↥({Sum.inr ((2 : Fin 3), ())} : Set (Fin 3 ⊕ (Fin 3 × Unit)))ᶜ ℚ).depth
          (ModuleCat.of (MvPolynomial
            ↥({Sum.inr ((2 : Fin 3), ())} : Set (Fin 3 ⊕ (Fin 3 × Unit)))ᶜ ℚ)
            ↥(whiskeredTriangleMinusLeaf.edgeIdeal ℚ ^ 2)) = 1 :=
  ⟨isInducedSubgraphFree_whiskeredTriangle_whiskeredTriangleMinusLeaf,
    not_cliqueFree_three_whiskeredTriangleMinusLeaf,
    packingNumber_whiskeredTriangleMinusLeaf,
    depth_whiskeredTriangleMinusLeaf_edgeIdeal_sq⟩

/-- Concrete rational witness verifying Theorem 3.6(3), Rinaldo–Terai–Yoshida
(`I(P_4)^2 = I(P_4)^{(2)}`), and Example 3.7(3) on $P_4$ (`K = ℚ`). -/
theorem witness_pathGraph_four_rat :
    (SimpleGraph.pathGraph 4).CliqueFree 3 ∧
      (SimpleGraph.pathGraph 4).packingNumber = 2 ∧
      (SimpleGraph.pathGraph 4).edgeIdeal ℚ ^ 2 =
        ((SimpleGraph.pathGraph 4).edgeIdeal ℚ).minimalSymbolicPow 2 ∧
      (MvPolynomial.idealOfVars (Fin 4) ℚ).depth
          (ModuleCat.of (MvPolynomial (Fin 4) ℚ)
            ↥((SimpleGraph.pathGraph 4).edgeIdeal ℚ ^ 2)) = 2 :=
  ⟨cliqueFree_three_pathGraph_four, packingNumber_pathGraph_four,
    edgeIdeal_sq_eq_minimalSymbolicPow_two_of_cliqueFree_three cliqueFree_three_pathGraph_four,
    depth_pathGraph_four_edgeIdeal_sq⟩

end ConcreteWitnesses

end Papers.arxiv_2202_12661
