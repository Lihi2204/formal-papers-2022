module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhibhav Garg, Rafael Oliveira, Akash
   Sengupta, "Robust Radical Sylvester-Gallai Theorem for Quadratics", arXiv:2203.05532,
   https://arxiv.org/abs/2203.05532. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_05532.BasicConfig

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Main Theorem: Robust Radical Sylvester–Gallai Theorem for Quadratics (`sg-proof.tex`, §1 & §5.5)

Formalizes the headline results of `arXiv:2203.05532`:

* **Theorem 1.3 / Theorem 5.1 (, `intro.tex:100-106`,
  `sg-proof.tex:178-189`)**:
  `robust_radical_sg_quadratics` proves that there exists a universal constant `C > 0` such that
  every `(δ, 2)`-rad-SG configuration `F` over an algebraically closed field `K` of characteristic
  zero spans a `K`-vector space of dimension at most `C / δ ^ 54`.
* **Degree-`2` Case of Conjecture 1.1 (`intro.tex:58-66, 73`)**:
  `gupta_first_conjecture_deg_two` derives the uniform transcendence-degree bound for exact
  radical Sylvester–Gallai configurations of irreducible forms of degree at most `2` directly from
  `robust_radical_sg_quadratics` at `δ = 1`.
* **Joint Non-Vacuity Witness (standard Lean axioms)**:
  `exists_nondegenerate_deltaRadSG2Config` constructs a concrete mixed linear-and-quadratic
  `(2 / 5, 2)`-rad-SG configuration in `MvPolynomial (Fin 4) K` of span dimension `4` containing
  three irreducible rank-`2` quadratics and three linear forms over any algebraically closed field
  `K` of characteristic zero.
-/

public section

noncomputable section

universe u v

namespace Papers.arxiv_2203_05532

open MvPolynomial PaperLib Module

section MainTheoremSec

/-- Degree-`2` elements of `Algebra.adjoin K W` (`W ≤ linearForms σ K`) lie in the linear span of
pairwise products `w₁ * w₂` (`w₁, w₂ ∈ W`). -/
private lemma mem_span_image2_of_mem_adjoin_quadForms {σ K : Type*} [CommRing K]
    {W : Submodule K (MvPolynomial σ K)} (hW : W ≤ linearForms σ K)
    {Q : MvPolynomial σ K} (hQ_adj : Q ∈ Algebra.adjoin K (W : Set (MvPolynomial σ K)))
    (hQq : Q ∈ quadForms σ K) :
    Q ∈ Submodule.span K (Set.image2 (· * ·) (W : Set (MvPolynomial σ K))
      (W : Set (MvPolynomial σ K))) := by
  let P2 := Submodule.span K (Set.image2 (· * ·) (W : Set (MvPolynomial σ K))
    (W : Set (MvPolynomial σ K)))
  let S_sub : Subalgebra K (MvPolynomial σ K) :=
    { carrier := {f | homogeneousComponent 1 f ∈ W ∧ homogeneousComponent 2 f ∈ P2}
      mul_mem' := fun {a b} ⟨ha1, ha2⟩ ⟨hb1, hb2⟩ ↦ by
        refine ⟨?_, ?_⟩
        · rw [homogeneousComponent_one_mul]
          exact W.add_mem (W.smul_mem _ hb1) (W.smul_mem _ ha1)
        · rw [homogeneousComponent_two_mul]
          exact P2.add_mem (P2.add_mem (P2.smul_mem _ hb2)
            (Submodule.subset_span ⟨_, ha1, _, hb1, rfl⟩)) (P2.smul_mem _ ha2)
      one_mem' := by
        have h1 : (1 : MvPolynomial σ K) ∈ homogeneousSubmodule σ K 0 := isHomogeneous_one σ K
        exact ⟨by rw [homogeneousComponent_of_mem h1]; simp,
          by rw [homogeneousComponent_of_mem h1]; simp⟩
      add_mem' := fun {a b} ⟨ha1, ha2⟩ ⟨hb1, hb2⟩ ↦
        ⟨by rw [map_add]; exact W.add_mem ha1 hb1, by rw [map_add]; exact P2.add_mem ha2 hb2⟩
      zero_mem' := ⟨by simp, by simp⟩
      algebraMap_mem' := fun r ↦ by
        have hr : algebraMap K (MvPolynomial σ K) r ∈ homogeneousSubmodule σ K 0 :=
          isHomogeneous_C σ r
        exact ⟨by rw [homogeneousComponent_of_mem hr]; simp,
          by rw [homogeneousComponent_of_mem hr]; simp⟩ }
  have hle : Algebra.adjoin K (W : Set (MvPolynomial σ K)) ≤ S_sub :=
    Algebra.adjoin_le fun w hw ↦
      ⟨by rw [homogeneousComponent_eq_self (hW hw)]; exact hw,
       by rw [homogeneousComponent_of_mem (hW hw)]; simp⟩
  have h2 := (hle hQ_adj).2
  rwa [homogeneousComponent_eq_self hQq] at h2

/-- **Theorem 1.3 / Theorem 5.1 (, `intro.tex:100-106`,
`sg-proof.tex:178-189`)**:
There exists a universal constant `C > 0` such that for any finite variable type `σ`, any
algebraically closed field `K` of characteristic zero, any `δ ∈ (0, 1]`, and any
`(δ, 2)`-rad-SG configuration `F ⊆ MvPolynomial σ K`, the linear span of `F` over `K` has
dimension at most `C / δ ^ 54`. -/
theorem robust_radical_sg_quadratics :
    ∃ C : ℝ, 0 < C ∧
      ∀ {σ : Type u} [Finite σ] {K : Type v} [Field K] [CharZero K] [IsAlgClosed K]
        {δ : ℝ} {F : Finset (MvPolynomial σ K)},
        IsDeltaRadSG2Config δ F →
        (Module.finrank K (Submodule.span K (F : Set (MvPolynomial σ K))) : ℝ) ≤ C / δ ^ 54 := by
  classical
  obtain ⟨C₁, hC₁_pos, hbasic⟩ := basic_sg_configuration.{u, v}
  set K₁ := C₁ + 10000000000000
  set C := K₁ ^ 2 + 2 * K₁ + 1000000000
  have hK₁_pos : 0 < K₁ := by positivity
  refine ⟨C, by positivity, ?_⟩
  intro σ _ K _ _ _ δ F hcfg
  have hδ0 : 0 < δ := (isDeltaRadSG2Config_iff.mp hcfg).1
  have hδ1 : δ ≤ 1 := (isDeltaRadSG2Config_iff.mp hcfg).2.1
  obtain ⟨V, hVcl, hVf1, hVf2, hV_d1, hV_d2, hV_univ, hV_sq_lin, hV_deg⟩ :=
    reduction_to_basic hcfg
  obtain ⟨U, hU_lin, hUf, hU_dim, hF_in⟩ :=
    hbasic hcfg hVcl hV_univ hV_sq_lin hV_deg
  have : Module.Finite K V.V₁ := hVf1
  have : Module.Finite K V.V₂ := hVf2
  have : Module.Finite K U := hUf
  let W : Submodule K (MvPolynomial σ K) := V.V₁ ⊔ U
  have : Module.Finite K W := inferInstance
  have hW_lin : W ≤ linearForms σ K := sup_le V.hV₁ hU_lin
  have hW_dim : (Module.finrank K W : ℝ) ≤ K₁ / δ ^ 27 := by
    have h1 := Submodule.finrank_add_le_finrank_add_finrank V.V₁ U
    have h1r : (Module.finrank K W : ℝ) ≤
        (Module.finrank K V.V₁ : ℝ) + (Module.finrank K U : ℝ) := by exact_mod_cast h1
    have hp4_27 : 1 / δ ^ 4 ≤ 1 / δ ^ 27 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h23 : δ ^ 23 ≤ 1 := pow_le_one₀ hδ0.le hδ1
      have heq : δ ^ 27 = δ ^ 4 * δ ^ 23 := by ring
      rw [heq]; nlinarith [show (0 : ℝ) ≤ δ ^ 4 by positivity]
    have hpos27 : (0 : ℝ) ≤ (δ ^ 27)⁻¹ := by positivity
    dsimp only [K₁]
    simp only [div_eq_mul_inv, one_mul] at hp4_27 hV_d1 hU_dim ⊢
    linarith
  -- Every `f ∈ F` lies in `W ⊔ S₂(W) ⊔ V.V₂`, where `S₂(W) := span (image2 (· * ·) W W)`.
  let S₂ := Submodule.span K (Set.image2 (· * ·) (W : Set (MvPolynomial σ K))
    (W : Set (MvPolynomial σ K)))
  have hS₂_info : Module.Finite K S₂ ∧
      Module.finrank K S₂ ≤ Module.finrank K W * (Module.finrank K W + 1) / 2 := by
    have h := finrank_span_sq_in_subspace_le (V := W)
      (S := Set.image2 (· * ·) (W : Set (MvPolynomial σ K)) (W : Set (MvPolynomial σ K)))
      (fun _ hq ↦ Submodule.subset_span hq)
    exact h
  have : Module.Finite K S₂ := hS₂_info.1
  have hspan_le : Submodule.span K (F : Set (MvPolynomial σ K)) ≤ (W ⊔ S₂) ⊔ V.V₂ := by
    rw [Submodule.span_le]
    intro f hf
    have hf_aug : f ∈ (V.addLinear hU_lin).subalgebra := hF_in f hf
    rcases (isDeltaRadSG2Config_iff.mp hcfg).2.2.2.1 f hf with hf1 | hf2
    · have hfW : f ∈ W := (mem_subalgebra_linearForms_iff (V.addLinear hU_lin) hf1).mp hf_aug
      exact Submodule.mem_sup_left (Submodule.mem_sup_left hfW)
    · obtain ⟨Q₁, hQ₁_adj, hQ₁_q, Q₂, hQ₂, rfl⟩ :=
        (mem_subalgebra_quadForms_iff (V.addLinear hU_lin) hf2).mp hf_aug
      have hQ₁_S₂ : Q₁ ∈ S₂ := mem_span_image2_of_mem_adjoin_quadForms hW_lin hQ₁_adj hQ₁_q
      exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_sup_right hQ₁_S₂))
        (Submodule.mem_sup_right hQ₂)
  have : Module.Finite K ↥((W ⊔ S₂) ⊔ V.V₂) := inferInstance
  have hfin_le : Module.finrank K (Submodule.span K (F : Set (MvPolynomial σ K))) ≤
      Module.finrank K W + Module.finrank K W * (Module.finrank K W + 1) / 2 +
        Module.finrank K V.V₂ := by
    have h1 := Submodule.finrank_mono hspan_le
    have h2 := Submodule.finrank_add_le_finrank_add_finrank (W ⊔ S₂) V.V₂
    have h3 := Submodule.finrank_add_le_finrank_add_finrank W S₂
    have h4 := hS₂_info.2
    omega
  have hfin_r : (Module.finrank K (Submodule.span K (F : Set (MvPolynomial σ K))) : ℝ) ≤
      (Module.finrank K W : ℝ) ^ 2 + 2 * (Module.finrank K W : ℝ) +
        (Module.finrank K V.V₂ : ℝ) := by
    have hquad_n : Module.finrank K W * (Module.finrank K W + 1) / 2 ≤
        Module.finrank K W * Module.finrank K W + Module.finrank K W := by
      have hle : Module.finrank K W * (Module.finrank K W + 1) / 2 ≤
          Module.finrank K W * (Module.finrank K W + 1) := Nat.div_le_self _ _
      linarith [show Module.finrank K W * (Module.finrank K W + 1) =
        Module.finrank K W * Module.finrank K W + Module.finrank K W by ring]
    have htot_n : Module.finrank K (Submodule.span K (F : Set (MvPolynomial σ K))) ≤
        Module.finrank K W * Module.finrank K W + 2 * Module.finrank K W +
          Module.finrank K V.V₂ := by omega
    have htot_r : (Module.finrank K (Submodule.span K (F : Set (MvPolynomial σ K))) : ℝ) ≤
        ((Module.finrank K W * Module.finrank K W + 2 * Module.finrank K W +
          Module.finrank K V.V₂ : ℕ) : ℝ) := by exact_mod_cast htot_n
    push_cast at htot_r
    linarith [sq (Module.finrank K W : ℝ)]
  have hW_sq : (Module.finrank K W : ℝ) ^ 2 ≤ K₁ ^ 2 / δ ^ 54 := by
    have h1 : (Module.finrank K W : ℝ) ^ 2 ≤ (K₁ / δ ^ 27) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hW_dim 2
    have h2 : (K₁ / δ ^ 27) ^ 2 = K₁ ^ 2 / δ ^ 54 := by ring
    linarith
  have hp27_54 : 1 / δ ^ 27 ≤ 1 / δ ^ 54 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h27 : δ ^ 27 ≤ 1 := pow_le_one₀ hδ0.le hδ1
    have heq : δ ^ 54 = δ ^ 27 * δ ^ 27 := by ring
    rw [heq]; nlinarith [show (0 : ℝ) ≤ δ ^ 27 by positivity]
  have hp3_54 : 1 / δ ^ 3 ≤ 1 / δ ^ 54 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h51 : δ ^ 51 ≤ 1 := pow_le_one₀ hδ0.le hδ1
    have heq : δ ^ 54 = δ ^ 3 * δ ^ 51 := by ring
    rw [heq]; nlinarith [show (0 : ℝ) ≤ δ ^ 3 by positivity]
  have hW_54 : (Module.finrank K W : ℝ) ≤ K₁ / δ ^ 54 := by
    have h1 : K₁ / δ ^ 27 ≤ K₁ / δ ^ 54 := by
      have := mul_le_mul_of_nonneg_left hp27_54 hK₁_pos.le
      simpa only [mul_one_div] using this
    exact hW_dim.trans h1
  have hV₂_54 : (Module.finrank K V.V₂ : ℝ) ≤ 1000000000 / δ ^ 54 := by
    have h1 : (1000000000 : ℝ) / δ ^ 3 ≤ 1000000000 / δ ^ 54 := by
      have := mul_le_mul_of_nonneg_left hp3_54 (by positivity : (0 : ℝ) ≤ 1000000000)
      simpa only [mul_one_div] using this
    exact hV_d2.trans h1
  have hsum_eq : K₁ ^ 2 / δ ^ 54 + 2 * (K₁ / δ ^ 54) + 1000000000 / δ ^ 54 = C / δ ^ 54 := by
    dsimp only [C]; ring
  linarith

/-- **Degree-`2` Case of Conjecture 1.1 (Gupta's Radical Sylvester–Gallai Conjecture)**
(`intro.tex:58-66, 73`):
There exists a universal constant `C : ℕ` such that for any algebraically closed field `K` of
characteristic zero, any `n : ℕ`, and any finite pairwise non-associated family `F` of irreducible
homogeneous polynomials of degree at most `2` in `MvPolynomial (Fin n) K` satisfying the exact
radical Sylvester–Gallai condition (`∀ Q₁ ≠ Q₂ ∈ F, ∃ Q₃ ∈ F \ {Q₁, Q₂}, Q₃ ∈ √(Q₁, Q₂)`), the
subalgebra `K[F]` has transcendence degree at most `C` over `K`. -/
theorem gupta_first_conjecture_deg_two :
    ∃ C : ℕ, ∀ (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
      (n : ℕ) (F : Finset (MvPolynomial (Fin n) K)),
      (∀ Q ∈ F, Irreducible Q ∧ ∃ e ≤ 2, MvPolynomial.IsHomogeneous Q e) →
      (∀ Q₁ ∈ F, ∀ Q₂ ∈ F, Q₁ ≠ Q₂ →
        Q₁ ∉ Ideal.span ({Q₂} : Set (MvPolynomial (Fin n) K))) →
      (∀ Q₁ ∈ F, ∀ Q₂ ∈ F, Q₁ ≠ Q₂ →
        ∃ Q₃ ∈ F, Q₃ ≠ Q₁ ∧ Q₃ ≠ Q₂ ∧
          Q₃ ∈ (Ideal.span ({Q₁, Q₂} : Set (MvPolynomial (Fin n) K))).radical) →
      Algebra.trdeg K (Algebra.adjoin K (F : Set (MvPolynomial (Fin n) K))) ≤ (C : Cardinal) := by
  classical
  obtain ⟨C₀, hC₀_pos, hmain⟩ := robust_radical_sg_quadratics.{0, u}
  refine ⟨Nat.ceil C₀, fun K _ _ _ n F hdeg hnonassoc hsg ↦ ?_⟩
  have hcfg : IsDeltaRadSG2Config (1 : ℝ) F := by
    rw [isDeltaRadSG2Config_iff]
    refine ⟨by norm_num, le_rfl, fun f hf ↦ (hdeg f hf).1, fun f hf ↦ ?_, hnonassoc, fun f hf ↦ ?_⟩
    · obtain ⟨hirr, e, he2, hhom⟩ := hdeg f hf
      have he0 : e ≠ 0 := by
        rintro rfl
        have hfC : f = C (constantCoeff f) := by
          have h1 := (homogeneousComponent_eq_self hhom).symm.trans (homogeneousComponent_zero f)
          rwa [← MvPolynomial.constantCoeff_eq] at h1
        have hc0 : constantCoeff f ≠ 0 := fun h0 ↦ hirr.ne_zero (by rw [hfC, h0, map_zero])
        exact hirr.not_isUnit (hfC ▸ (IsUnit.mk0 _ hc0).map (C : K →+* MvPolynomial (Fin n) K))
      have he12 : e = 1 ∨ e = 2 := by omega
      rcases he12 with rfl | rfl
      · exact Or.inl hhom
      · exact Or.inr hhom
    · refine ⟨F.erase f, Finset.erase_subset f F, Finset.notMem_erase f F, ?_, fun g hg ↦ ?_⟩
      · have hcard : (F.erase f).card = F.card - 1 := Finset.card_erase_of_mem hf
        have hpos : 1 ≤ F.card := Finset.one_le_card.mpr ⟨f, hf⟩
        rw [hcard, one_mul, Nat.cast_sub hpos, Nat.cast_one]
      · exact hsg f hf g (Finset.mem_of_mem_erase hg) (Finset.ne_of_mem_erase hg).symm
  have hdim_r : (Module.finrank K (Submodule.span K (F : Set (MvPolynomial (Fin n) K))) : ℝ) ≤
      (Nat.ceil C₀ : ℝ) := by
    have h1 := hmain hcfg
    rw [one_pow, div_one] at h1
    exact h1.trans (Nat.le_ceil C₀)
  have hdim_le : Module.finrank K (Submodule.span K (F : Set (MvPolynomial (Fin n) K))) ≤
      Nat.ceil C₀ := by exact_mod_cast hdim_r
  let W := Submodule.span K (F : Set (MvPolynomial (Fin n) K))
  have : Module.Finite K W := FiniteDimensional.span_of_finite K (Set.toFinite _)
  have : FiniteDimensional K W := inferInstance
  set d := Module.finrank K W
  let b := Module.finBasis K W
  let A := Algebra.adjoin K (F : Set (MvPolynomial (Fin n) K))
  have hW_le_A : W ≤ A.toSubmodule := by
    rw [Submodule.span_le]; intro f hf; exact Algebra.subset_adjoin hf
  let φ : MvPolynomial (Fin d) K →ₐ[K] A :=
    MvPolynomial.aeval fun i : Fin d ↦ (⟨(b i : MvPolynomial (Fin n) K), hW_le_A (b i).2⟩ : A)
  have hφ_surj : Function.Surjective φ := by
    intro ⟨x, hx⟩
    have hx_mem : x ∈ (φ.range.map A.val : Subalgebra K (MvPolynomial (Fin n) K)) := by
      have hle : A ≤ φ.range.map A.val := by
        refine Algebra.adjoin_le fun f hf ↦ ?_
        have hfW : f ∈ W := Submodule.subset_span hf
        refine ⟨⟨f, Algebra.subset_adjoin hf⟩, ?_, rfl⟩
        refine ⟨∑ i : Fin d, C (b.repr ⟨f, hfW⟩ i) * X i, ?_⟩
        have hcomp : ∀ p, (φ p : MvPolynomial (Fin n) K) =
            MvPolynomial.aeval (fun i ↦ (b i : MvPolynomial (Fin n) K)) p := fun p ↦ by
          change (A.val.comp φ) p = _
          congr 1; apply MvPolynomial.algHom_ext; intro i; simp [φ]
        apply Subtype.ext
        rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hcomp, map_sum]
        have hsum := congrArg Subtype.val (b.sum_repr ⟨f, hfW⟩)
        rw [Submodule.coe_sum] at hsum
        rw [← hsum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [map_mul, aeval_C, aeval_X, Submodule.coe_smul_of_tower,
          MvPolynomial.smul_eq_C_mul]
        rfl
      exact hle hx
    rcases hx_mem with ⟨⟨y, hy⟩, hy_rng, hyx⟩
    obtain ⟨p, hp⟩ := hy_rng
    exact ⟨p, by apply Subtype.ext; simpa using congrArg Subtype.val hp |>.trans hyx⟩
  have htr_le : Algebra.trdeg K A ≤ Algebra.trdeg K (MvPolynomial (Fin d) K) :=
    trdeg_le_of_surjective φ hφ_surj
  rw [MvPolynomial.trdeg_of_isDomain, Cardinal.mk_fintype, Fintype.card_fin,
    Cardinal.lift_natCast] at htr_le
  exact htr_le.trans (Nat.cast_le.mpr hdim_le)

end MainTheoremSec

section NondegenerateWitness

/-- Helper: `X 0 * X 1 + c • (X 2 * X 3)` (`c ≠ 0`) is irreducible in `MvPolynomial (Fin 4) K`
over any field `K`. -/
private lemma irreducible_quad_four_vars {K : Type*} [Field K] {c : K} (hc : c ≠ 0) :
    Irreducible (X (0 : Fin 4) * X 1 + c • (X 2 * X 3) : MvPolynomial (Fin 4) K) := by
  set Q : MvPolynomial (Fin 4) K := X 0 * X 1 + c • (X 2 * X 3)
  have hQ_q : Q ∈ quadForms (Fin 4) K :=
    Submodule.add_mem _ (mul_mem_quadForms (MvPolynomial.isHomogeneous_X K 0)
      (MvPolynomial.isHomogeneous_X K 1))
      (Submodule.smul_mem _ c (mul_mem_quadForms (MvPolynomial.isHomogeneous_X K 2)
        (MvPolynomial.isHomogeneous_X K 3)))
  have hQ_ne : Q ≠ 0 := by
    intro h0
    have h := congrArg (MvPolynomial.eval ![1, 1, 0, 0]) h0
    simp [Q] at h
  have hQ_not_unit : ¬ IsUnit Q := not_isUnit_of_mem_quadForms hQ_q
  refine ⟨hQ_not_unit, fun a b hab ↦ ?_⟩
  have ha0 : a ≠ 0 := fun h0 ↦ hQ_ne (by rw [hab, h0, zero_mul])
  have hb0 : b ≠ 0 := fun h0 ↦ hQ_ne (by rw [hab, h0, mul_zero])
  have ha_hom : a.IsHomogeneous a.totalDegree := (hab ▸ hQ_q).of_mul_left hb0
  have hb_hom : b.IsHomogeneous b.totalDegree := (hab ▸ hQ_q).of_mul_right ha0
  have hdeg_sum : a.totalDegree + b.totalDegree = 2 :=
    MvPolynomial.IsHomogeneous.inj_right (hab ▸ ha_hom.mul hb_hom) hQ_q hQ_ne
  by_cases ha_d0 : a.totalDegree = 0
  · left
    have haC :=
      (homogeneousComponent_eq_self (ha_d0 ▸ ha_hom)).symm.trans (homogeneousComponent_zero a)
    rw [← MvPolynomial.constantCoeff_eq] at haC
    have hca0 : constantCoeff a ≠ 0 := fun h0 ↦ ha0 (by rw [haC, h0, map_zero])
    exact haC ▸ (IsUnit.mk0 _ hca0).map (C : K →+* MvPolynomial (Fin 4) K)
  · by_cases hb_d0 : b.totalDegree = 0
    · right
      have hbC :=
        (homogeneousComponent_eq_self (hb_d0 ▸ hb_hom)).symm.trans (homogeneousComponent_zero b)
      rw [← MvPolynomial.constantCoeff_eq] at hbC
      have hcb0 : constantCoeff b ≠ 0 := fun h0 ↦ hb0 (by rw [hbC, h0, map_zero])
      exact hbC ▸ (IsUnit.mk0 _ hcb0).map (C : K →+* MvPolynomial (Fin 4) K)
    · exfalso
      have ha1 : a ∈ linearForms (Fin 4) K := by
        change a.IsHomogeneous 1; rwa [← show a.totalDegree = 1 by omega]
      have hb1 : b ∈ linearForms (Fin 4) K := by
        change b.IsHomogeneous 1; rwa [← show b.totalDegree = 1 by omega]
      have hexp : ∀ f ∈ linearForms (Fin 4) K,
          f = (MvPolynomial.eval ![1, 0, 0, 0] f) • X 0 +
              (MvPolynomial.eval ![0, 1, 0, 0] f) • X 1 +
              (MvPolynomial.eval ![0, 0, 1, 0] f) • X 2 +
              (MvPolynomial.eval ![0, 0, 0, 1] f) • X 3 := by
        intro f hf
        rw [linearForms_eq_span_range_X, Submodule.mem_span_range_iff_exists_fun] at hf
        obtain ⟨w, rfl⟩ := hf
        rw [Fin.sum_univ_four]
        have he0 : MvPolynomial.eval ![1, 0, 0, 0]
            (w 0 • X 0 + w 1 • X 1 + w 2 • X 2 + w 3 • X 3) = w 0 := by
          simp [MvPolynomial.smul_eq_C_mul]
        have he1 : MvPolynomial.eval ![0, 1, 0, 0]
            (w 0 • X 0 + w 1 • X 1 + w 2 • X 2 + w 3 • X 3) = w 1 := by
          simp [MvPolynomial.smul_eq_C_mul]
        have he2 : MvPolynomial.eval ![0, 0, 1, 0]
            (w 0 • X 0 + w 1 • X 1 + w 2 • X 2 + w 3 • X 3) = w 2 := by
          simp [MvPolynomial.smul_eq_C_mul]
        have he3 : MvPolynomial.eval ![0, 0, 0, 1]
            (w 0 • X 0 + w 1 • X 1 + w 2 • X 2 + w 3 • X 3) = w 3 := by
          simp [MvPolynomial.smul_eq_C_mul]
        rw [he0, he1, he2, he3]
      set a0 := MvPolynomial.eval ![1, 0, 0, 0] a
      set a1 := MvPolynomial.eval ![0, 1, 0, 0] a
      set a2 := MvPolynomial.eval ![0, 0, 1, 0] a
      set a3 := MvPolynomial.eval ![0, 0, 0, 1] a
      set b0 := MvPolynomial.eval ![1, 0, 0, 0] b
      set b1 := MvPolynomial.eval ![0, 1, 0, 0] b
      set b2 := MvPolynomial.eval ![0, 0, 1, 0] b
      set b3 := MvPolynomial.eval ![0, 0, 0, 1] b
      have hev : ∀ v : Fin 4 → K, MvPolynomial.eval v Q =
          MvPolynomial.eval v a * MvPolynomial.eval v b :=
        fun v ↦ by rw [hab, map_mul]
      have h00 : a0 * b0 = 0 := by simpa [Q, a0, b0] using (hev ![1, 0, 0, 0]).symm
      have h11 : a1 * b1 = 0 := by simpa [Q, a1, b1] using (hev ![0, 1, 0, 0]).symm
      have h22 : a2 * b2 = 0 := by simpa [Q, a2, b2] using (hev ![0, 0, 1, 0]).symm
      have h33 : a3 * b3 = 0 := by simpa [Q, a3, b3] using (hev ![0, 0, 0, 1]).symm
      have ha_ev : ∀ v : Fin 4 → K, MvPolynomial.eval v a =
          a0 * v 0 + a1 * v 1 + a2 * v 2 + a3 * v 3 := fun v ↦ by
        conv_lhs => rw [hexp a ha1]
        simp [a0, a1, a2, a3, MvPolynomial.smul_eq_C_mul]
      have hb_ev : ∀ v : Fin 4 → K, MvPolynomial.eval v b =
          b0 * v 0 + b1 * v 1 + b2 * v 2 + b3 * v 3 := fun v ↦ by
        conv_lhs => rw [hexp b hb1]
        simp [b0, b1, b2, b3, MvPolynomial.smul_eq_C_mul]
      have h01 : (a0 + a1) * (b0 + b1) = 1 := by
        have h := hev ![1, 1, 0, 0]; rw [ha_ev, hb_ev] at h; simpa [Q] using h.symm
      have h02 : (a0 + a2) * (b0 + b2) = 0 := by
        have h := hev ![1, 0, 1, 0]; rw [ha_ev, hb_ev] at h; simpa [Q] using h.symm
      have h03 : (a0 + a3) * (b0 + b3) = 0 := by
        have h := hev ![1, 0, 0, 1]; rw [ha_ev, hb_ev] at h; simpa [Q] using h.symm
      have h12 : (a1 + a2) * (b1 + b2) = 0 := by
        have h := hev ![0, 1, 1, 0]; rw [ha_ev, hb_ev] at h; simpa [Q] using h.symm
      have h13 : (a1 + a3) * (b1 + b3) = 0 := by
        have h := hev ![0, 1, 0, 1]; rw [ha_ev, hb_ev] at h; simpa [Q] using h.symm
      have h23 : (a2 + a3) * (b2 + b3) = c := by
        have h := hev ![0, 0, 1, 1]; rw [ha_ev, hb_ev] at h; simpa [Q] using h.symm
      rcases mul_eq_zero.mp h00 with ha0' | hb0'
      · rw [ha0', zero_add] at h01 h02 h03
        have hb0_ne : b0 ≠ 0 := by
          intro h0; rw [h0, zero_add] at h01; rw [h11] at h01; exact zero_ne_one h01
        have ha1_ne : a1 ≠ 0 := fun h0 ↦ zero_ne_one (by rwa [h0, zero_mul] at h01)
        have hb1' : b1 = 0 := (mul_eq_zero.mp h11).resolve_left ha1_ne
        have ha2' : a2 = 0 := by
          have h1 : a2 * b0 = 0 := by linear_combination h02 - h22
          exact (mul_eq_zero.mp h1).resolve_right hb0_ne
        have ha3' : a3 = 0 := by
          have h1 : a3 * b0 = 0 := by linear_combination h03 - h33
          exact (mul_eq_zero.mp h1).resolve_right hb0_ne
        rw [ha2', ha3', add_zero, zero_mul] at h23
        exact hc h23.symm
      · rw [hb0', zero_add] at h01 h02 h03
        have ha0_ne : a0 ≠ 0 := by
          intro h0; rw [h0, zero_add] at h01; rw [h11] at h01; exact zero_ne_one h01
        have hb1_ne : b1 ≠ 0 := fun h0 ↦ zero_ne_one (by rwa [h0, mul_zero] at h01)
        have ha1' : a1 = 0 := (mul_eq_zero.mp h11).resolve_right hb1_ne
        have hb2' : b2 = 0 := by
          have h1 : a0 * b2 = 0 := by linear_combination h02 - h22
          exact (mul_eq_zero.mp h1).resolve_left ha0_ne
        have hb3' : b3 = 0 := by
          have h1 : a0 * b3 = 0 := by linear_combination h03 - h33
          exact (mul_eq_zero.mp h1).resolve_left ha0_ne
        rw [hb2', hb3', add_zero, mul_zero] at h23
        exact hc h23.symm

/-- **Unconditional Joint Non-Vacuity Witness** (standard Lean axioms, `0` megatheorems):
Over every field `K` of characteristic zero (in particular over every algebraically closed field
of characteristic zero), `MvPolynomial (Fin 4) K` contains a mixed `(2 / 5, 2)`-rad-SG
configuration `F` of cardinality `6` consisting of three irreducible rank-`2` quadratic forms
`X 0 * X 1 + c • (X 2 * X 3)` (`c = 1, 2, 3`) and three linear forms `X 0, X 1, X 0 + X 1`,
spanning a `4`-dimensional subspace over `K`. -/
theorem exists_nondegenerate_deltaRadSG2Config (K : Type u) [Field K] [CharZero K] :
    ∃ F : Finset (MvPolynomial (Fin 4) K),
      IsDeltaRadSG2Config (2 / 5 : ℝ) F ∧
      F.card = 6 ∧
      (∃ Q ∈ F, Q ∈ quadForms (Fin 4) K) ∧
      (∃ ℓ ∈ F, ℓ ∈ linearForms (Fin 4) K) ∧
      Module.finrank K (Submodule.span K (F : Set (MvPolynomial (Fin 4) K))) = 4 := by
  classical
  let Q₁ : MvPolynomial (Fin 4) K := X 0 * X 1 + (1 : K) • (X 2 * X 3)
  let Q₂ : MvPolynomial (Fin 4) K := X 0 * X 1 + (2 : K) • (X 2 * X 3)
  let Q₃ : MvPolynomial (Fin 4) K := X 0 * X 1 + (3 : K) • (X 2 * X 3)
  let L₁ : MvPolynomial (Fin 4) K := X 0
  let L₂ : MvPolynomial (Fin 4) K := X 1
  let L₃ : MvPolynomial (Fin 4) K := X 0 + X 1
  let F : Finset (MvPolynomial (Fin 4) K) := {Q₁, Q₂, Q₃, L₁, L₂, L₃}
  have hQ_mem : ∀ c : K, X 0 * X 1 + c • (X 2 * X 3) ∈ quadForms (Fin 4) K := fun c ↦
    Submodule.add_mem _ (mul_mem_quadForms (MvPolynomial.isHomogeneous_X K 0)
      (MvPolynomial.isHomogeneous_X K 1))
      (Submodule.smul_mem _ c (mul_mem_quadForms (MvPolynomial.isHomogeneous_X K 2)
        (MvPolynomial.isHomogeneous_X K 3)))
  have hL₁_l : L₁ ∈ linearForms (Fin 4) K := MvPolynomial.isHomogeneous_X K 0
  have hL₂_l : L₂ ∈ linearForms (Fin 4) K := MvPolynomial.isHomogeneous_X K 1
  have hL₃_l : L₃ ∈ linearForms (Fin 4) K := Submodule.add_mem _ hL₁_l hL₂_l
  have hQ₁_q : Q₁ ∈ quadForms (Fin 4) K := hQ_mem 1
  have hQ₂_q : Q₂ ∈ quadForms (Fin 4) K := hQ_mem 2
  have hQ₃_q : Q₃ ∈ quadForms (Fin 4) K := hQ_mem 3
  -- Pairwise non-ideal-containment among the 6 forms, proved via point evaluations.
  have hnot_id_QL : ∀ (c : K) (L : MvPolynomial (Fin 4) K), c ≠ 0 →
      (L = L₁ ∨ L = L₂ ∨ L = L₃) →
      X 0 * X 1 + c • (X 2 * X 3) ∉ Ideal.span ({L} : Set (MvPolynomial (Fin 4) K)) := by
    intro c L hc hL hmem
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hmem
    have h := congrArg (MvPolynomial.eval ![0, 0, 1, 1]) hr
    rcases hL with rfl | rfl | rfl <;> exact hc (by simpa [L₁, L₂, L₃] using h)
  have hnot_id_LQ : ∀ (L Q : MvPolynomial (Fin 4) K), L ∈ linearForms (Fin 4) K → L ≠ 0 →
      Q ∈ quadForms (Fin 4) K → L ∉ Ideal.span ({Q} : Set (MvPolynomial (Fin 4) K)) := by
    intro L Q hL hL0 hQ hmem
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hmem
    rw [mul_comm Q r] at hr
    have hcomp := congrArg (homogeneousComponent 1) hr
    have hQ_hom : Q.IsHomogeneous 2 := hQ
    rw [hQ_hom.homogeneousComponent_mul_right r 1, homogeneousComponent_eq_self hL] at hcomp
    simp only [show ¬ (2 ≤ 1) by omega, ↓reduceIte] at hcomp
    exact hL0 hcomp
  have hnot_id_QQ : ∀ (c₁ c₂ : K), c₁ ≠ c₂ →
      X 0 * X 1 + c₁ • (X 2 * X 3) ∉
        Ideal.span ({X 0 * X 1 + c₂ • (X 2 * X 3)} : Set (MvPolynomial (Fin 4) K)) := by
    intro c₁ c₂ hne hmem
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hmem
    rw [mul_comm _ r] at hr
    have hcomp := congrArg (homogeneousComponent 2) hr
    have h1 : (X 0 * X 1 + c₁ • (X 2 * X 3) : MvPolynomial (Fin 4) K).IsHomogeneous 2 := hQ_mem c₁
    have h2 : (X 0 * X 1 + c₂ • (X 2 * X 3) : MvPolynomial (Fin 4) K).IsHomogeneous 2 := hQ_mem c₂
    rw [h2.homogeneousComponent_mul_right r 2, homogeneousComponent_eq_self h1] at hcomp
    simp only [le_refl, ↓reduceIte, Nat.sub_self, homogeneousComponent_zero,
      ← MvPolynomial.constantCoeff_eq, ← MvPolynomial.smul_eq_C_mul] at hcomp
    have hev1 : (1 : K) = constantCoeff r := by
      simpa [MvPolynomial.smul_eq_C_mul] using congrArg (MvPolynomial.eval ![1, 1, 0, 0]) hcomp
    have hev2 : c₁ = constantCoeff r * c₂ := by
      simpa [MvPolynomial.smul_eq_C_mul] using congrArg (MvPolynomial.eval ![0, 0, 1, 1]) hcomp
    rw [← hev1, one_mul] at hev2
    exact hne hev2
  have hnot_id_LL : ∀ (A B : MvPolynomial (Fin 4) K),
      (A = L₁ ∨ A = L₂ ∨ A = L₃) → (B = L₁ ∨ B = L₂ ∨ B = L₃) → A ≠ B →
      A ∉ Ideal.span ({B} : Set (MvPolynomial (Fin 4) K)) := by
    intro A B hA hB hne hmem
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hmem
    rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl
    · exact hne rfl
    · have h := congrArg (MvPolynomial.eval ![1, 0, 0, 0]) hr; simp [L₁, L₂] at h
    · have h := congrArg (MvPolynomial.eval ![1, -1, 0, 0]) hr; simp [L₁, L₃] at h
    · have h := congrArg (MvPolynomial.eval ![0, 1, 0, 0]) hr; simp [L₁, L₂] at h
    · exact hne rfl
    · have h := congrArg (MvPolynomial.eval ![1, -1, 0, 0]) hr; simp [L₂, L₃] at h
    · have h := congrArg (MvPolynomial.eval ![0, 1, 0, 0]) hr; simp [L₁, L₃] at h
    · have h := congrArg (MvPolynomial.eval ![1, 0, 0, 0]) hr; simp [L₂, L₃] at h
    · exact hne rfl
  have hL₁0 : L₁ ≠ 0 := by
    intro h; have := congrArg (MvPolynomial.eval ![1, 0, 0, 0]) h; simp [L₁] at this
  have hL₂0 : L₂ ≠ 0 := by
    intro h; have := congrArg (MvPolynomial.eval ![0, 1, 0, 0]) h; simp [L₂] at this
  have hL₃0 : L₃ ≠ 0 := by
    intro h; have := congrArg (MvPolynomial.eval ![1, 0, 0, 0]) h; simp [L₃] at this
  have hne_of_not_id : ∀ {A B : MvPolynomial (Fin 4) K},
      A ∉ Ideal.span ({B} : Set (MvPolynomial (Fin 4) K)) → A ≠ B :=
    fun h heq ↦ h (heq ▸ Ideal.subset_span (Set.mem_singleton _))
  have h12 : (1 : K) ≠ 2 := by norm_num
  have h13 : (1 : K) ≠ 3 := by norm_num
  have h23 : (2 : K) ≠ 3 := by norm_num
  have hQ₁Q₂ : Q₁ ≠ Q₂ := hne_of_not_id (hnot_id_QQ 1 2 h12)
  have hQ₁Q₃ : Q₁ ≠ Q₃ := hne_of_not_id (hnot_id_QQ 1 3 h13)
  have hQ₂Q₃ : Q₂ ≠ Q₃ := hne_of_not_id (hnot_id_QQ 2 3 h23)
  have hL₁L₂ : L₁ ≠ L₂ := by
    intro h; have := congrArg (MvPolynomial.eval ![1, 0, 0, 0]) h; simp [L₁, L₂] at this
  have hL₁L₃ : L₁ ≠ L₃ := by
    intro h; have := congrArg (MvPolynomial.eval ![0, 1, 0, 0]) h; simp [L₁, L₃] at this
  have hL₂L₃ : L₂ ≠ L₃ := by
    intro h; have := congrArg (MvPolynomial.eval ![1, 0, 0, 0]) h; simp [L₂, L₃] at this
  have hQ_ne_L : ∀ (c : K) (L : MvPolynomial (Fin 4) K), c ≠ 0 →
      (L = L₁ ∨ L = L₂ ∨ L = L₃) → X 0 * X 1 + c • (X 2 * X 3) ≠ L :=
    fun c L hc hL ↦ hne_of_not_id (hnot_id_QL c L hc hL)
  have hcard6 : F.card = 6 := by
    dsimp only [F]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hL₂L₃]
    · simp [hL₁L₂, hL₁L₃]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hQ_ne_L 3 L₁ (by norm_num) (Or.inl rfl),
        hQ_ne_L 3 L₂ (by norm_num) (Or.inr (Or.inl rfl)),
        hQ_ne_L 3 L₃ (by norm_num) (Or.inr (Or.inr rfl))⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hQ₂Q₃, hQ_ne_L 2 L₁ (by norm_num) (Or.inl rfl),
        hQ_ne_L 2 L₂ (by norm_num) (Or.inr (Or.inl rfl)),
        hQ_ne_L 2 L₃ (by norm_num) (Or.inr (Or.inr rfl))⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hQ₁Q₂, hQ₁Q₃, hQ_ne_L 1 L₁ one_ne_zero (Or.inl rfl),
        hQ_ne_L 1 L₂ one_ne_zero (Or.inr (Or.inl rfl)),
        hQ_ne_L 1 L₃ one_ne_zero (Or.inr (Or.inr rfl))⟩
  -- Linear relations inside `{Q₁, Q₂, Q₃}` and `{L₁, L₂, L₃}` put the third element in the ideal.
  have hQ₃_in_12 : Q₃ ∈ (Ideal.span ({Q₁, Q₂} : Set (MvPolynomial (Fin 4) K))).radical :=
    Ideal.le_radical (by
      have heq : Q₃ = C (-1 : K) * Q₁ + C (2 : K) * Q₂ := by
        dsimp only [Q₁, Q₂, Q₃]; simp only [MvPolynomial.smul_eq_C_mul, map_neg, map_one,
          map_ofNat]; ring
      rw [heq]
      exact Ideal.add_mem _
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
        (Ideal.mul_mem_left _ _
          (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))))
  have hQ₂_in_13 : Q₂ ∈ (Ideal.span ({Q₁, Q₃} : Set (MvPolynomial (Fin 4) K))).radical :=
    Ideal.le_radical (by
      have heq : Q₂ = C ((2 : K)⁻¹) * Q₁ + C ((2 : K)⁻¹) * Q₃ := by
        dsimp only [Q₁, Q₂, Q₃]
        have h2 : (C (2 : K)⁻¹ : MvPolynomial (Fin 4) K) * 2 = 1 := by
          rw [← map_ofNat (C : K →+* MvPolynomial (Fin 4) K) 2, ← map_mul,
            inv_mul_cancel₀ (by norm_num), map_one]
        simp only [MvPolynomial.smul_eq_C_mul, map_one, map_ofNat]
        linear_combination -(X 0 * X 1 + 2 * (X 2 * X 3)) * h2
      rw [heq]
      exact Ideal.add_mem _
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
        (Ideal.mul_mem_left _ _
          (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))))
  have hQ₁_in_23 : Q₁ ∈ (Ideal.span ({Q₂, Q₃} : Set (MvPolynomial (Fin 4) K))).radical :=
    Ideal.le_radical (by
      have heq : Q₁ = C (2 : K) * Q₂ + C (-1 : K) * Q₃ := by
        dsimp only [Q₁, Q₂, Q₃]; simp only [MvPolynomial.smul_eq_C_mul, map_neg, map_one,
          map_ofNat]; ring
      rw [heq]
      exact Ideal.add_mem _
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
        (Ideal.mul_mem_left _ _
          (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))))
  have hL₃_in_12 : L₃ ∈ (Ideal.span ({L₁, L₂} : Set (MvPolynomial (Fin 4) K))).radical :=
    Ideal.le_radical (Ideal.add_mem _ (Ideal.subset_span (Set.mem_insert _ _))
      (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  have hL₂_in_13 : L₂ ∈ (Ideal.span ({L₁, L₃} : Set (MvPolynomial (Fin 4) K))).radical :=
    Ideal.le_radical (by
      have heq : L₂ = L₃ - L₁ := by dsimp only [L₁, L₂, L₃]; abel
      rw [heq]
      exact Ideal.sub_mem _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
        (Ideal.subset_span (Set.mem_insert _ _)))
  have hL₁_in_23 : L₁ ∈ (Ideal.span ({L₂, L₃} : Set (MvPolynomial (Fin 4) K))).radical :=
    Ideal.le_radical (by
      have heq : L₁ = L₃ - L₂ := by dsimp only [L₁, L₂, L₃]; abel
      rw [heq]
      exact Ideal.sub_mem _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
        (Ideal.subset_span (Set.mem_insert _ _)))
  have hcfg : IsDeltaRadSG2Config (2 / 5 : ℝ) F := by
    rw [isDeltaRadSG2Config_iff]
    refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
    · intro f hf
      simp only [F, Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
      · exact irreducible_quad_four_vars one_ne_zero
      · exact irreducible_quad_four_vars (by norm_num)
      · exact irreducible_quad_four_vars (by norm_num)
      · exact irreducible_of_mem_linearForms hL₁_l hL₁0
      · exact irreducible_of_mem_linearForms hL₂_l hL₂0
      · exact irreducible_of_mem_linearForms hL₃_l hL₃0
    · intro f hf
      simp only [F, Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inr hQ₁_q
      · exact Or.inr hQ₂_q
      · exact Or.inr hQ₃_q
      · exact Or.inl hL₁_l
      · exact Or.inl hL₂_l
      · exact Or.inl hL₃_l
    · have hsplit : ∀ u ∈ F,
          (∃ c : K, c ≠ 0 ∧ u = X 0 * X 1 + c • (X 2 * X 3)) ∨
          ((u = L₁ ∨ u = L₂ ∨ u = L₃) ∧ u ∈ linearForms (Fin 4) K ∧ u ≠ 0) := by
        intro u hu
        simp only [F, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl ⟨1, one_ne_zero, rfl⟩
        · exact Or.inl ⟨2, by norm_num, rfl⟩
        · exact Or.inl ⟨3, by norm_num, rfl⟩
        · exact Or.inr ⟨Or.inl rfl, hL₁_l, hL₁0⟩
        · exact Or.inr ⟨Or.inr (Or.inl rfl), hL₂_l, hL₂0⟩
        · exact Or.inr ⟨Or.inr (Or.inr rfl), hL₃_l, hL₃0⟩
      intro f hf g hg hne
      rcases hsplit f hf with ⟨c₁, hc₁, rfl⟩ | ⟨hfL, hf_lin, hf0⟩ <;>
        rcases hsplit g hg with ⟨c₂, -, rfl⟩ | ⟨hgL, -, -⟩
      · exact hnot_id_QQ c₁ c₂ fun heq ↦ hne (heq ▸ rfl)
      · exact hnot_id_QL c₁ g hc₁ hgL
      · exact hnot_id_LQ f _ hf_lin hf0 (hQ_mem c₂)
      · exact hnot_id_LL f g hfL hgL hne
    · have hQ₁F : Q₁ ∈ F := Finset.mem_insert_self _ _
      have hQ₂F : Q₂ ∈ F := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      have hQ₃F : Q₃ ∈ F := Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      have hL₁F : L₁ ∈ F := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
      have hL₂F : L₂ ∈ F := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))
      have hL₃F : L₃ ∈ F := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_singleton_self _)))))
      have hnotPair : ∀ {a b c : MvPolynomial (Fin 4) K}, a ≠ b → a ≠ c → a ∉ ({b, c} : Finset _) :=
        fun hab hac h ↦ by
          rcases Finset.mem_insert.mp h with rfl | h'
          · exact hab rfl
          · exact hac (Finset.mem_singleton.mp h')
      intro f hf
      simp only [F, Finset.mem_insert, Finset.mem_singleton] at hf
      have h25 : (2 / 5 : ℝ) * ((F.card : ℝ) - 1) = 2 := by rw [hcard6]; norm_num
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
      · refine ⟨{Q₂, Q₃}, Finset.insert_subset hQ₂F (Finset.singleton_subset_iff.mpr hQ₃F),
          hnotPair hQ₁Q₂ hQ₁Q₃, ?_, ?_⟩
        · rw [h25, Finset.card_pair hQ₂Q₃]; norm_num
        · intro g hg; simp only [Finset.mem_insert, Finset.mem_singleton] at hg
          rcases hg with rfl | rfl
          · exact ⟨Q₃, hQ₃F, hQ₁Q₃.symm, hQ₂Q₃.symm, hQ₃_in_12⟩
          · exact ⟨Q₂, hQ₂F, hQ₁Q₂.symm, hQ₂Q₃, hQ₂_in_13⟩
      · refine ⟨{Q₁, Q₃}, Finset.insert_subset hQ₁F (Finset.singleton_subset_iff.mpr hQ₃F),
          hnotPair hQ₁Q₂.symm hQ₂Q₃, ?_, ?_⟩
        · rw [h25, Finset.card_pair hQ₁Q₃]; norm_num
        · intro g hg; simp only [Finset.mem_insert, Finset.mem_singleton] at hg
          rcases hg with rfl | rfl
          · exact ⟨Q₃, hQ₃F, hQ₂Q₃.symm, hQ₁Q₃.symm, by rw [Set.pair_comm]; exact hQ₃_in_12⟩
          · exact ⟨Q₁, hQ₁F, hQ₁Q₂, hQ₁Q₃, hQ₁_in_23⟩
      · refine ⟨{Q₁, Q₂}, Finset.insert_subset hQ₁F (Finset.singleton_subset_iff.mpr hQ₂F),
          hnotPair hQ₁Q₃.symm hQ₂Q₃.symm, ?_, ?_⟩
        · rw [h25, Finset.card_pair hQ₁Q₂]; norm_num
        · intro g hg; simp only [Finset.mem_insert, Finset.mem_singleton] at hg
          rcases hg with rfl | rfl
          · exact ⟨Q₂, hQ₂F, hQ₂Q₃, hQ₁Q₂.symm, by rw [Set.pair_comm]; exact hQ₂_in_13⟩
          · exact ⟨Q₁, hQ₁F, hQ₁Q₃, hQ₁Q₂, by rw [Set.pair_comm]; exact hQ₁_in_23⟩
      · refine ⟨{L₂, L₃}, Finset.insert_subset hL₂F (Finset.singleton_subset_iff.mpr hL₃F),
          hnotPair hL₁L₂ hL₁L₃, ?_, ?_⟩
        · rw [h25, Finset.card_pair hL₂L₃]; norm_num
        · intro g hg; simp only [Finset.mem_insert, Finset.mem_singleton] at hg
          rcases hg with rfl | rfl
          · exact ⟨L₃, hL₃F, hL₁L₃.symm, hL₂L₃.symm, hL₃_in_12⟩
          · exact ⟨L₂, hL₂F, hL₁L₂.symm, hL₂L₃, hL₂_in_13⟩
      · refine ⟨{L₁, L₃}, Finset.insert_subset hL₁F (Finset.singleton_subset_iff.mpr hL₃F),
          hnotPair hL₁L₂.symm hL₂L₃, ?_, ?_⟩
        · rw [h25, Finset.card_pair hL₁L₃]; norm_num
        · intro g hg; simp only [Finset.mem_insert, Finset.mem_singleton] at hg
          rcases hg with rfl | rfl
          · exact ⟨L₃, hL₃F, hL₂L₃.symm, hL₁L₃.symm, by rw [Set.pair_comm]; exact hL₃_in_12⟩
          · exact ⟨L₁, hL₁F, hL₁L₂, hL₁L₃, hL₁_in_23⟩
      · refine ⟨{L₁, L₂}, Finset.insert_subset hL₁F (Finset.singleton_subset_iff.mpr hL₂F),
          hnotPair hL₁L₃.symm hL₂L₃.symm, ?_, ?_⟩
        · rw [h25, Finset.card_pair hL₁L₂]; norm_num
        · intro g hg; simp only [Finset.mem_insert, Finset.mem_singleton] at hg
          rcases hg with rfl | rfl
          · exact ⟨L₂, hL₂F, hL₂L₃, hL₁L₂.symm, by rw [Set.pair_comm]; exact hL₂_in_13⟩
          · exact ⟨L₁, hL₁F, hL₁L₃, hL₁L₂, by rw [Set.pair_comm]; exact hL₁_in_23⟩
  -- Prove `Module.finrank K (Submodule.span K F) = 4` via the basis `![X 0, X 1, X 0 * X 1, X 2 * X
  -- 3]`.
  have hspan_eq : Submodule.span K (F : Set (MvPolynomial (Fin 4) K)) =
      Submodule.span K (Set.range ![X 0, X 1, X 0 * X 1, X 2 * X 3]) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      intro f hf
      simp only [Finset.mem_coe, F, Finset.mem_insert, Finset.mem_singleton] at hf
      have h0 : (X 0 : MvPolynomial (Fin 4) K) ∈
          Submodule.span K (Set.range ![X 0, X 1, X 0 * X 1, X 2 * X 3]) :=
        Submodule.subset_span ⟨0, rfl⟩
      have h1 : (X 1 : MvPolynomial (Fin 4) K) ∈
          Submodule.span K (Set.range ![X 0, X 1, X 0 * X 1, X 2 * X 3]) :=
        Submodule.subset_span ⟨1, rfl⟩
      have h2 : (X 0 * X 1 : MvPolynomial (Fin 4) K) ∈
          Submodule.span K (Set.range ![X 0, X 1, X 0 * X 1, X 2 * X 3]) :=
        Submodule.subset_span ⟨2, rfl⟩
      have h3 : (X 2 * X 3 : MvPolynomial (Fin 4) K) ∈
          Submodule.span K (Set.range ![X 0, X 1, X 0 * X 1, X 2 * X 3]) :=
        Submodule.subset_span ⟨3, rfl⟩
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Submodule.add_mem _ h2 (Submodule.smul_mem _ _ h3)
      · exact Submodule.add_mem _ h2 (Submodule.smul_mem _ _ h3)
      · exact Submodule.add_mem _ h2 (Submodule.smul_mem _ _ h3)
      · exact h0
      · exact h1
      · exact Submodule.add_mem _ h0 h1
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      have hQ₁_in : Q₁ ∈ Submodule.span K (F : Set (MvPolynomial (Fin 4) K)) :=
        Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
      have hQ₂_in : Q₂ ∈ Submodule.span K (F : Set (MvPolynomial (Fin 4) K)) :=
        Submodule.subset_span (Finset.mem_coe.mpr
          (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
      have hL₁_in : L₁ ∈ Submodule.span K (F : Set (MvPolynomial (Fin 4) K)) :=
        Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))))
      have hL₂_in : L₂ ∈ Submodule.span K (F : Set (MvPolynomial (Fin 4) K)) :=
        Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))))))
      fin_cases i
      · exact hL₁_in
      · exact hL₂_in
      · have heq : (X 0 * X 1 : MvPolynomial (Fin 4) K) = (2 : K) • Q₁ - Q₂ := by
          dsimp only [Q₁, Q₂]; simp only [MvPolynomial.smul_eq_C_mul, map_one, map_ofNat]; ring
        rw [heq]; exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hQ₁_in) hQ₂_in
      · have heq : (X 2 * X 3 : MvPolynomial (Fin 4) K) = Q₂ - Q₁ := by
          dsimp only [Q₁, Q₂]; simp only [MvPolynomial.smul_eq_C_mul, map_one, map_ofNat]; ring
        rw [heq]; exact Submodule.sub_mem _ hQ₂_in hQ₁_in
  have hind4 : LinearIndependent K
      (![X 0, X 1, X 0 * X 1, X 2 * X 3] : Fin 4 → MvPolynomial (Fin 4) K) := by
    rw [Fintype.linearIndependent_iff]; intro w hw
    rw [Fin.sum_univ_four] at hw
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hw
    have hw0 : w 0 = 0 := by
      have h := congrArg (MvPolynomial.eval ![1, 0, 0, 0]) hw
      simpa [MvPolynomial.smul_eq_C_mul] using h
    have hw1 : w 1 = 0 := by
      have h := congrArg (MvPolynomial.eval ![0, 1, 0, 0]) hw
      simpa [MvPolynomial.smul_eq_C_mul] using h
    have hw2 : w 2 = 0 := by
      have h := congrArg (MvPolynomial.eval ![1, 1, 0, 0]) hw
      simpa [MvPolynomial.smul_eq_C_mul, hw0, hw1] using h
    have hw3 : w 3 = 0 := by
      have h := congrArg (MvPolynomial.eval ![0, 0, 1, 1]) hw
      simpa [MvPolynomial.smul_eq_C_mul] using h
    intro i; fin_cases i <;> assumption
  have hdim4 : Module.finrank K (Submodule.span K (F : Set (MvPolynomial (Fin 4) K))) = 4 := by
    rw [hspan_eq, finrank_span_eq_card hind4, Fintype.card_fin]
  exact ⟨F, hcfg, hcard6, ⟨Q₁, Finset.mem_insert_self _ _, hQ₁_q⟩,
    ⟨L₁, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))), hL₁_l⟩, hdim4⟩

end NondegenerateWitness

end Papers.arxiv_2203_05532

end
