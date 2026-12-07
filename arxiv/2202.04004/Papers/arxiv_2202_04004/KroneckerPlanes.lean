module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriele Bianchi, Richard J. Gardner, Paolo
   Gronchi, "Full rotational symmetry from reflections or rotational symmetries in finitely many
   subspaces", arXiv:2202.04004v2, https://arxiv.org/abs/2202.04004v2, DOI:
   https://doi.org/10.1512/iumj.2022.71.9818. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_04004.Defs
public import Papers.arxiv_2202_04004.PrincipalAngles

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import TauCeti.NumberTheory.DiophantineApproximation.Kronecker

/-!
# Kronecker Density and Canonical Triples of `i`-Planes (`arXiv:2202.04004`)

Density of powers of products of reflections in principal-angle pairs (`pr_kronecker`), the
canonical triple of `i`-dimensional subspaces eq. (13) (`choicePlane1`,
`choicePlane2`, `choicePlane3`), and spherical-slice invariance from three reflection symmetries
(`pr_sh1sh2sh3`, `pr_sh1sh2sh3_invariant`) for Section 3 of Bianchi–Gardner–Gronchi
(`arXiv:2202.04004`).

## Main declarations

- `Papers.arxiv_2202_04004.pr_kronecker`: density of `{(R_{H₂} R_{H₁})^m : m ∈ ℕ}` and
  `{(R_{H₂ᗮ} R_{H₁ᗮ})^m : m ∈ ℕ}` in each coordinate-plane special orthogonal stabilizer
  `SO(n)_{span{e_j, e_{2i-1-j}}ᗮ}` when `π, α₀, ..., α_{i-1}` are `ℚ`-linearly independent.
- `Papers.arxiv_2202_04004.choicePlane1`, `Papers.arxiv_2202_04004.choicePlane2`,
  `Papers.arxiv_2202_04004.choicePlane3`, with dimension formulas `finrank_choicePlane1`,
  `finrank_choicePlane2`, `finrank_choicePlane3` and span identity
  `choicePlane1_sup_choicePlane2_sup_choicePlane3`.
- `Papers.arxiv_2202_04004.pr_sh1sh2sh3`, `Papers.arxiv_2202_04004.pr_sh1sh2sh3_invariant`:
  invariance of a closed subset of the unit sphere under reflection in the canonical triple (or
  their orthogonal complements) yields full rotational symmetry in the `2i`-dimensional span.

## Source correspondence

- Section 3 (`Reflections9.tex`, lines 290–307): Lemma 3.5 (eq. (11)).
- Section 3 (`Reflections9.tex`, lines 309–347): eq. (13) and Lemma 3.6.
-/

public section

namespace Papers.arxiv_2202_04004

open scoped Pointwise RealInnerProductSpace
open Convex Metric Module Submodule

/-! ### Helper lemmas for 2-plane rotations and operator-norm closure -/

section RotationHelpers

private theorem exists_angle_of_sq_add_sq_eq_one {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    ∃ θ : ℝ, Real.cos θ = a ∧ Real.sin θ = b := by
  have ha1 : -1 ≤ a := by nlinarith [sq_nonneg b]
  have ha2 : a ≤ 1 := by nlinarith [sq_nonneg b]
  by_cases hb : 0 ≤ b
  · refine ⟨Real.arccos a, Real.cos_arccos ha1 ha2, ?_⟩
    rw [Real.sin_arccos, show 1 - a ^ 2 = b ^ 2 by linarith, Real.sqrt_sq hb]
  · refine ⟨-Real.arccos a, by rw [Real.cos_neg, Real.cos_arccos ha1 ha2], ?_⟩
    rw [Real.sin_neg, Real.sin_arccos, show 1 - a ^ 2 = b ^ 2 by linarith,
      Real.sqrt_sq_eq_abs, abs_of_neg (not_le.mp hb), neg_neg]

private theorem basis_mem_pair_orthogonal {n : ℕ}
    (e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) {p q r : Fin n}
    (hrp : r ≠ p) (hrq : r ≠ q) :
    e r ∈ (Submodule.span ℝ ({e p, e q} : Set (EuclideanSpace ℝ (Fin n))))ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro w hw
  rw [Submodule.mem_span_pair] at hw
  obtain ⟨a, b, rfl⟩ := hw
  rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real,
    e.orthonormal.2 hrp.symm, e.orthonormal.2 hrq.symm, mul_zero, mul_zero, add_zero]

private theorem specialOrthogonalStabilizer_pair_action {n : ℕ}
    (e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) {p q : Fin n} (hpq : p ≠ q)
    {g : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)}
    (hg : g ∈ specialOrthogonalStabilizer
      (Submodule.span ℝ ({e p, e q} : Set (EuclideanSpace ℝ (Fin n))))ᗮ) :
    ∃ θ : ℝ,
      g (e p) = Real.cos θ • e p + Real.sin θ • e q ∧
      g (e q) = -Real.sin θ • e p + Real.cos θ • e q ∧
      ∀ r : Fin n, r ≠ p → r ≠ q → g (e r) = e r := by
  let E := EuclideanSpace ℝ (Fin n)
  let P : Submodule ℝ E := Submodule.span ℝ ({e p, e q} : Set E)
  have hdet_g : LinearMap.det g.toLinearMap = 1 :=
    (mem_specialOrthogonalStabilizer_iff.mp hg).1
  have hfix : ∀ x ∈ Pᗮ, g x = x := (mem_specialOrthogonalStabilizer_iff.mp hg).2
  have hfix_basis : ∀ r : Fin n, r ≠ p → r ≠ q → g (e r) = e r := fun r hrp hrq ↦
    hfix (e r) (basis_mem_pair_orthogonal e hrp hrq)
  have hmap_P : ∀ x ∈ P, g x ∈ P := by
    intro x hx
    have hx' : x ∈ Pᗮᗮ := by rwa [P.orthogonal_orthogonal]
    have hgx' : g x ∈ Pᗮᗮ :=
      orthogonalStabilizer.map_orthogonal_mem
        (specialOrthogonalStabilizer_le_orthogonalStabilizer _ hg) hx'
    rwa [P.orthogonal_orthogonal] at hgx'
  have hep_mem : e p ∈ P := Submodule.subset_span (Set.mem_insert _ _)
  have heq_mem : e q ∈ P := Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  obtain ⟨c, s, hgp⟩ := Submodule.mem_span_pair.mp (hmap_P (e p) hep_mem)
  obtain ⟨c', s', hgq⟩ := Submodule.mem_span_pair.mp (hmap_P (e q) heq_mem)
  have hnorm_p : c ^ 2 + s ^ 2 = 1 := by
    have h1 : ‖g (e p)‖ ^ 2 = 1 := by rw [g.norm_map, e.orthonormal.1 p, one_pow]
    rw [← hgp, norm_add_sq_real, inner_smul_left, inner_smul_right, e.orthonormal.2 hpq,
      mul_zero, mul_zero, mul_zero, add_zero, norm_smul, norm_smul, e.orthonormal.1 p,
      e.orthonormal.1 q, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      at h1
    exact h1
  have hnorm_q : c' ^ 2 + s' ^ 2 = 1 := by
    have h1 : ‖g (e q)‖ ^ 2 = 1 := by rw [g.norm_map, e.orthonormal.1 q, one_pow]
    rw [← hgq, norm_add_sq_real, inner_smul_left, inner_smul_right, e.orthonormal.2 hpq,
      mul_zero, mul_zero, mul_zero, add_zero, norm_smul, norm_smul, e.orthonormal.1 p,
      e.orthonormal.1 q, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      at h1
    exact h1
  let gP : P →ₗ[ℝ] P := g.toLinearMap.restrict (fun x hx ↦ hmap_P x hx)
  have hdet_eq : LinearMap.det g.toLinearMap = LinearMap.det gP := by
    let eSplit := P.prodEquivOfIsCompl Pᗮ P.isCompl_orthogonal
    have hconj : eSplit.symm.toLinearMap ∘ₗ g.toLinearMap ∘ₗ eSplit.toLinearMap =
        LinearMap.prodMap gP (LinearMap.id : Pᗮ →ₗ[ℝ] Pᗮ) := by
      refine LinearMap.ext fun z ↦ ?_
      rcases z with ⟨x, y⟩
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.prodMap_apply,
        LinearMap.id_apply]
      apply eSplit.injective
      rw [eSplit.apply_symm_apply]
      change g ((x : E) + (y : E)) = (gP x : E) + (y : E)
      rw [map_add, hfix y y.2]
      rfl
    rw [← LinearMap.det_conj g.toLinearMap eSplit.symm]
    change LinearMap.det (eSplit.symm.toLinearMap ∘ₗ g.toLinearMap ∘ₗ eSplit.toLinearMap) = _
    rw [hconj, LinearMap.det_prodMap, LinearMap.det_id, mul_one]
  let vP : Fin 2 → P := ![⟨e p, hep_mem⟩, ⟨e q, heq_mem⟩]
  have hvP_orth : Orthonormal ℝ vP := by
    refine ⟨fun a ↦ ?_, fun a b hab ↦ ?_⟩
    · fin_cases a
      · exact e.orthonormal.1 p
      · exact e.orthonormal.1 q
    · fin_cases a <;> fin_cases b
      · exact (hab rfl).elim
      · exact e.orthonormal.2 hpq
      · exact e.orthonormal.2 hpq.symm
      · exact (hab rfl).elim
  have hvP_span : ⊤ ≤ Submodule.span ℝ (Set.range vP) := by
    rintro ⟨x, hx⟩ _
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hx
    have hsum : a • vP 0 + b • vP 1 = ⟨a • e p + b • e q, hx⟩ := Subtype.ext rfl
    rw [← hsum]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  let bP : OrthonormalBasis (Fin 2) ℝ P := OrthonormalBasis.mk hvP_orth hvP_span
  have hbP0 : bP 0 = ⟨e p, hep_mem⟩ :=
    congrFun (OrthonormalBasis.coe_mk hvP_orth hvP_span) 0
  have hbP1 : bP 1 = ⟨e q, heq_mem⟩ :=
    congrFun (OrthonormalBasis.coe_mk hvP_orth hvP_span) 1
  have hmat : LinearMap.toMatrix bP.toBasis bP.toBasis gP = !![c, c'; s, s'] := by
    have h0 : gP (bP 0) = c • bP 0 + s • bP 1 := by
      apply Subtype.ext
      rw [hbP0, hbP1]
      exact hgp.symm
    have h1 : gP (bP 1) = c' • bP 0 + s' • bP 1 := by
      apply Subtype.ext
      rw [hbP0, hbP1]
      exact hgq.symm
    ext a b
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis]
    fin_cases b
    · change bP.toBasis.repr (gP (bP 0)) a = !![c, c'; s, s'] a 0
      rw [h0, map_add, map_smul, map_smul]
      fin_cases a <;> simp [← OrthonormalBasis.coe_toBasis]
    · change bP.toBasis.repr (gP (bP 1)) a = !![c, c'; s, s'] a 1
      rw [h1, map_add, map_smul, map_smul]
      fin_cases a <;> simp [← OrthonormalBasis.coe_toBasis]
  have hdet_val : c * s' - c' * s = 1 := by
    have h2 : LinearMap.det gP = (LinearMap.toMatrix bP.toBasis bP.toBasis gP).det :=
      (LinearMap.det_toMatrix bP.toBasis gP).symm
    rw [hmat, Matrix.det_fin_two_of] at h2
    linarith [hdet_g, hdet_eq, h2]
  have hc' : c' = -s := by nlinarith [sq_nonneg (c' + s), sq_nonneg (s' - c)]
  have hs' : s' = c := by nlinarith [sq_nonneg (c' + s), sq_nonneg (s' - c)]
  obtain ⟨θ, hcos, hsin⟩ := exists_angle_of_sq_add_sq_eq_one hnorm_p
  refine ⟨θ, ?_, ?_, hfix_basis⟩
  · rw [hcos, hsin, hgp]
  · rw [hcos, hsin, ← hc', ← hs', hgq]

private theorem opNorm_sub_le_of_basis {n : ℕ}
    (e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (f g : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) {δ : ℝ} (hδ : 0 ≤ δ)
    (hbound : ∀ r : Fin n, ‖f (e r) - g (e r)‖ ≤ δ) :
    ‖(f : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) -
      (g : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ ≤ (n : ℝ) * δ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Nat.cast_nonneg n) hδ) fun x ↦ ?_
  have hdecomp : ((f : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) -
      (g : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))) x =
      ∑ r : Fin n, (e.repr x).ofLp r • (f (e r) - g (e r)) := by
    change f x - g x = _
    conv_lhs => rw [← e.sum_repr x]
    rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_smul, map_smul, ← smul_sub]
  rw [hdecomp]
  calc ‖∑ r : Fin n, (e.repr x).ofLp r • (f (e r) - g (e r))‖
    _ ≤ ∑ r : Fin n, ‖(e.repr x).ofLp r • (f (e r) - g (e r))‖ := norm_sum_le _ _
    _ ≤ ∑ _r : Fin n, δ * ‖x‖ := by
        refine Finset.sum_le_sum fun r _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs, mul_comm]
        have hcoord : |(e.repr x).ofLp r| ≤ ‖x‖ := by
          rw [e.repr_apply_apply]
          calc |⟪e r, x⟫| ≤ ‖e r‖ * ‖x‖ := abs_real_inner_le_norm (e r) x
            _ = ‖x‖ := by rw [e.orthonormal.1 r, one_mul]
        exact mul_le_mul (hbound r) hcoord (abs_nonneg _) hδ
    _ = (n : ℝ) * δ * ‖x‖ := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_assoc]

private theorem mem_closure_linearIsometryEquiv_iff_opNorm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set (E ≃ₗᵢ[ℝ] E)} {g : E ≃ₗᵢ[ℝ] E} :
    g ∈ closure S ↔ ∀ ε > 0, ∃ f ∈ S,
      ‖(f : E →L[ℝ] E) - (g : E →L[ℝ] E)‖ < ε := by
  let ι : (E ≃ₗᵢ[ℝ] E) → (E →L[ℝ] E) := fun f ↦ (f : E →L[ℝ] E)
  have hind : Topology.IsInducing ι := ⟨rfl⟩
  rw [hind.closure_eq_preimage_closure_image, Set.mem_preimage, Metric.mem_closure_iff]
  constructor
  · intro h ε hε
    obtain ⟨_, ⟨f, hfS, rfl⟩, hdist⟩ := h ε hε
    refine ⟨f, hfS, ?_⟩
    simpa [ι, dist_eq_norm, norm_sub_rev] using hdist
  · intro h ε hε
    obtain ⟨f, hfS, hnorm⟩ := h ε hε
    refine ⟨ι f, ⟨f, hfS, rfl⟩, ?_⟩
    simpa [ι, dist_eq_norm, norm_sub_rev] using hnorm

private theorem abs_cos_sub_cos_le_of_mod_two_pi (a b : ℝ) (k : ℤ) :
    |Real.cos a - Real.cos b| ≤ |a - (k : ℝ) * (2 * Real.pi) - b| := by
  have h1 := Real.lipschitzWith_cos.dist_le_mul (a - (k : ℝ) * (2 * Real.pi)) b
  rw [Real.dist_eq, Real.dist_eq, Real.cos_sub_int_mul_two_pi, NNReal.coe_one, one_mul] at h1
  exact h1

private theorem abs_sin_sub_sin_le_of_mod_two_pi (a b : ℝ) (k : ℤ) :
    |Real.sin a - Real.sin b| ≤ |a - (k : ℝ) * (2 * Real.pi) - b| := by
  have h1 := Real.lipschitzWith_sin.dist_le_mul (a - (k : ℝ) * (2 * Real.pi)) b
  rw [Real.dist_eq, Real.dist_eq, Real.sin_sub_int_mul_two_pi, NNReal.coe_one, one_mul] at h1
  exact h1

end RotationHelpers

/-! ### Lemma 3.5 (`pr_kronecker`) -/

section KroneckerDensity

/-- For `2 * i ≤ n` and angles `α : Fin i → ℝ` such that `π, α₀, ..., α_{i-1}` are linearly
independent over `ℚ`, the nonnegative powers of `R_{H₂} ∘ R_{H₁}` (equivalently
`R_{H₂ᗮ} ∘ R_{H₁ᗮ}`) are dense in each coordinate-plane special orthogonal stabilizer
`SO(n)_{span{e_j, e_{2i-1-j}}ᗮ}`. -/
theorem pr_kronecker {n i : ℕ} (hi : 2 * i ≤ n)
    (e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (α : Fin i → ℝ) (hα_indep : LinearIndependent ℚ (Fin.cons Real.pi α))
    (H₁ H₂ : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hH₁ : H₁ = Submodule.span ℝ (Set.range fun r : Fin i ↦ e ⟨r.1, by omega⟩))
    (hH₂ : H₂ = Submodule.span ℝ (Set.range fun j : Fin i ↦
      Real.cos (α j) • e ⟨j.1, by omega⟩ + Real.sin (α j) • e ⟨2 * i - 1 - j.1, by omega⟩))
    (j : Fin i) :
    (specialOrthogonalStabilizer
        (Submodule.span ℝ ({e ⟨j.1, by omega⟩, e ⟨2 * i - 1 - j.1, by omega⟩} :
          Set (EuclideanSpace ℝ (Fin n))))ᗮ :
      Set (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))) ⊆
      closure (Set.range fun m : ℕ ↦ (H₂.reflection * H₁.reflection) ^ m) ∧
    (specialOrthogonalStabilizer
        (Submodule.span ℝ ({e ⟨j.1, by omega⟩, e ⟨2 * i - 1 - j.1, by omega⟩} :
          Set (EuclideanSpace ℝ (Fin n))))ᗮ :
      Set (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))) ⊆
      closure (Set.range fun m : ℕ ↦ (H₂ᗮ.reflection * H₁ᗮ.reflection) ^ m) := by
  have hmain :
      (specialOrthogonalStabilizer
          (Submodule.span ℝ ({e ⟨j.1, by omega⟩, e ⟨2 * i - 1 - j.1, by omega⟩} :
            Set (EuclideanSpace ℝ (Fin n))))ᗮ :
        Set (EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))) ⊆
        closure (Set.range fun m : ℕ ↦ (H₂.reflection * H₁.reflection) ^ m) := by
    intro g hg
    have hpq : (⟨j.1, by omega⟩ : Fin n) ≠ ⟨2 * i - 1 - j.1, by omega⟩ := by
      intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
    obtain ⟨θ₀, hgp, hgq, hgfix⟩ := specialOrthogonalStabilizer_pair_action e hpq hg
    rw [mem_closure_linearIsometryEquiv_iff_opNorm]
    intro ε hε
    let δ : ℝ := ε / (4 * Real.pi * ((n : ℝ) + 1))
    have hδ_pos : 0 < δ := by positivity
    let target : Fin i → ℝ := fun l ↦ if l = j then θ₀ / (2 * Real.pi) else 0
    obtain ⟨m, x, hx⟩ :=
      (TauCeti.kronecker_approximation_nat (kronecker_hyp_of_linearIndependent_pi hα_indep)
        target hδ_pos).nonempty
    let φ : Fin i → ℝ := fun l ↦ if l = j then θ₀ else 0
    have hang (l : Fin i) :
        |2 * (m : ℝ) * α l - (x l : ℝ) * (2 * Real.pi) - φ l| ≤ 2 * Real.pi * δ := by
      have hpos : 0 < 2 * Real.pi := by positivity
      have hident : 2 * (m : ℝ) * α l - (x l : ℝ) * (2 * Real.pi) - φ l =
          2 * Real.pi * (α l / Real.pi * (m : ℝ) - (x l : ℝ) - target l) := by
        dsimp [target, φ]
        split_ifs
        · field_simp [Real.pi_ne_zero]
        · field_simp [Real.pi_ne_zero]; ring
      calc |2 * (m : ℝ) * α l - (x l : ℝ) * (2 * Real.pi) - φ l|
        _ = |2 * Real.pi * (α l / Real.pi * (m : ℝ) - (x l : ℝ) - target l)| := by rw [hident]
        _ = 2 * Real.pi * |α l / Real.pi * (m : ℝ) - (x l : ℝ) - target l| := by
            rw [abs_mul, abs_of_pos hpos]
        _ ≤ 2 * Real.pi * δ := mul_le_mul_of_nonneg_left (hx l) hpos.le
    have hcos_b (l : Fin i) : |Real.cos (2 * (m : ℝ) * α l) - Real.cos (φ l)| ≤ 2 * Real.pi * δ :=
      (abs_cos_sub_cos_le_of_mod_two_pi _ _ (x l)).trans (hang l)
    have hsin_b (l : Fin i) : |Real.sin (2 * (m : ℝ) * α l) - Real.sin (φ l)| ≤ 2 * Real.pi * δ :=
      (abs_sin_sub_sin_le_of_mod_two_pi _ _ (x l)).trans (hang l)
    let f := (H₂.reflection * H₁.reflection) ^ m
    obtain ⟨hf1, hf2, hf3⟩ := pr_two_i_reflections_pow_basis e hi α H₁ H₂ hH₁ hH₂ m
    refine ⟨f, ⟨m, rfl⟩, ?_⟩
    have hbasis : ∀ r : Fin n, ‖f (e r) - g (e r)‖ ≤ 4 * Real.pi * δ := by
      intro r
      by_cases hr1 : r.1 < i
      · let l : Fin i := ⟨r.1, hr1⟩
        have hr_eq : r = ⟨l.1, by omega⟩ := Fin.ext rfl
        rw [hr_eq]
        have hfr : f (e ⟨l.1, by omega⟩) =
            Real.cos (2 * (m : ℝ) * α l) • e ⟨l.1, by omega⟩ +
              Real.sin (2 * (m : ℝ) * α l) • e ⟨2 * i - 1 - l.1, by omega⟩ := hf1 l
        have hgr : g (e ⟨l.1, by omega⟩) =
            Real.cos (φ l) • e ⟨l.1, by omega⟩ +
              Real.sin (φ l) • e ⟨2 * i - 1 - l.1, by omega⟩ := by
          by_cases hlj : l = j
          · subst hlj; simpa [φ] using hgp
          · have hne1 : (⟨l.1, by omega⟩ : Fin n) ≠ ⟨j.1, by omega⟩ := fun h ↦
              hlj (Fin.ext (by simpa using congrArg Fin.val h))
            have hne2 : (⟨l.1, by omega⟩ : Fin n) ≠ ⟨2 * i - 1 - j.1, by omega⟩ := by
              intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
            simp [φ, hlj, hgfix _ hne1 hne2]
        rw [hfr, hgr]
        have hsub :
            (Real.cos (2 * (m : ℝ) * α l) • e ⟨l.1, by omega⟩ +
              Real.sin (2 * (m : ℝ) * α l) • e ⟨2 * i - 1 - l.1, by omega⟩) -
            (Real.cos (φ l) • e ⟨l.1, by omega⟩ +
              Real.sin (φ l) • e ⟨2 * i - 1 - l.1, by omega⟩) =
            (Real.cos (2 * (m : ℝ) * α l) - Real.cos (φ l)) • e ⟨l.1, by omega⟩ +
              (Real.sin (2 * (m : ℝ) * α l) - Real.sin (φ l)) • e ⟨2 * i - 1 - l.1, by omega⟩ := by
          module
        rw [hsub]
        calc ‖(Real.cos (2 * (m : ℝ) * α l) - Real.cos (φ l)) • e ⟨l.1, by omega⟩ +
                (Real.sin (2 * (m : ℝ) * α l) - Real.sin (φ l)) •
                  e ⟨2 * i - 1 - l.1, by omega⟩‖
          _ ≤ ‖(Real.cos (2 * (m : ℝ) * α l) - Real.cos (φ l)) • e ⟨l.1, by omega⟩‖ +
              ‖(Real.sin (2 * (m : ℝ) * α l) - Real.sin (φ l)) •
                e ⟨2 * i - 1 - l.1, by omega⟩‖ := norm_add_le _ _
          _ = |Real.cos (2 * (m : ℝ) * α l) - Real.cos (φ l)| +
              |Real.sin (2 * (m : ℝ) * α l) - Real.sin (φ l)| := by
              rw [norm_smul, norm_smul, e.orthonormal.1, e.orthonormal.1, mul_one, mul_one,
                Real.norm_eq_abs, Real.norm_eq_abs]
          _ ≤ 2 * Real.pi * δ + 2 * Real.pi * δ := add_le_add (hcos_b l) (hsin_b l)
          _ = 4 * Real.pi * δ := by ring
      · by_cases hr2 : r.1 < 2 * i
        · let l : Fin i := ⟨2 * i - 1 - r.1, by omega⟩
          have hr_eq : r = ⟨2 * i - 1 - l.1, by omega⟩ := Fin.ext (by dsimp [l]; omega)
          rw [hr_eq]
          have hfr : f (e ⟨2 * i - 1 - l.1, by omega⟩) =
              -Real.sin (2 * (m : ℝ) * α l) • e ⟨l.1, by omega⟩ +
                Real.cos (2 * (m : ℝ) * α l) • e ⟨2 * i - 1 - l.1, by omega⟩ := hf2 l
          have hgr : g (e ⟨2 * i - 1 - l.1, by omega⟩) =
              -Real.sin (φ l) • e ⟨l.1, by omega⟩ +
                Real.cos (φ l) • e ⟨2 * i - 1 - l.1, by omega⟩ := by
            by_cases hlj : l = j
            · subst hlj; simpa [φ] using hgq
            · have hne1 : (⟨2 * i - 1 - l.1, by omega⟩ : Fin n) ≠ ⟨j.1, by omega⟩ := by
                intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
              have hne2 : (⟨2 * i - 1 - l.1, by omega⟩ : Fin n) ≠
                  ⟨2 * i - 1 - j.1, by omega⟩ := by
                intro h; have hv := congrArg Fin.val h; dsimp at hv
                exact hlj (Fin.ext (by omega))
              simp [φ, hlj, hgfix _ hne1 hne2]
          rw [hfr, hgr]
          have hsub :
              (-Real.sin (2 * (m : ℝ) * α l) • e ⟨l.1, by omega⟩ +
                Real.cos (2 * (m : ℝ) * α l) • e ⟨2 * i - 1 - l.1, by omega⟩) -
              (-Real.sin (φ l) • e ⟨l.1, by omega⟩ +
                Real.cos (φ l) • e ⟨2 * i - 1 - l.1, by omega⟩) =
              (-(Real.sin (2 * (m : ℝ) * α l) - Real.sin (φ l))) • e ⟨l.1, by omega⟩ +
                (Real.cos (2 * (m : ℝ) * α l) - Real.cos (φ l)) •
                  e ⟨2 * i - 1 - l.1, by omega⟩ := by
            module
          rw [hsub]
          calc ‖(-(Real.sin (2 * (m : ℝ) * α l) - Real.sin (φ l))) • e ⟨l.1, by omega⟩ +
                  (Real.cos (2 * (m : ℝ) * α l) - Real.cos (φ l)) •
                    e ⟨2 * i - 1 - l.1, by omega⟩‖
            _ ≤ ‖(-(Real.sin (2 * (m : ℝ) * α l) - Real.sin (φ l))) • e ⟨l.1, by omega⟩‖ +
                ‖(Real.cos (2 * (m : ℝ) * α l) - Real.cos (φ l)) •
                  e ⟨2 * i - 1 - l.1, by omega⟩‖ := norm_add_le _ _
            _ = |Real.sin (2 * (m : ℝ) * α l) - Real.sin (φ l)| +
                |Real.cos (2 * (m : ℝ) * α l) - Real.cos (φ l)| := by
                rw [norm_smul, norm_smul, e.orthonormal.1, e.orthonormal.1, mul_one, mul_one,
                  Real.norm_eq_abs, Real.norm_eq_abs, abs_neg]
            _ ≤ 2 * Real.pi * δ + 2 * Real.pi * δ := add_le_add (hsin_b l) (hcos_b l)
            _ = 4 * Real.pi * δ := by ring
        · have hge : 2 * i ≤ r.1 := by omega
          have hne1 : r ≠ ⟨j.1, by omega⟩ := by
            intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
          have hne2 : r ≠ ⟨2 * i - 1 - j.1, by omega⟩ := by
            intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
          rw [hf3 r hge, hgfix r hne1 hne2, sub_self, norm_zero]
          positivity
    have hop := opNorm_sub_le_of_basis e f g (by positivity) hbasis
    have hlt : (n : ℝ) * (4 * Real.pi * δ) < ε := by
      dsimp [δ]
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have heq : (n : ℝ) * (4 * Real.pi * (ε / (4 * Real.pi * ((n : ℝ) + 1)))) =
          ε * ((n : ℝ) / ((n : ℝ) + 1)) := by
        field_simp [Real.pi_ne_zero, hpos.ne']
      rw [heq]
      have hfrac : (n : ℝ) / ((n : ℝ) + 1) < 1 := (div_lt_one hpos).mpr (by linarith)
      nlinarith
    exact hop.trans_lt hlt
  refine ⟨hmain, ?_⟩
  simpa only [reflection_orthogonal_mul_reflection_orthogonal H₁ H₂] using hmain

end KroneckerDensity

/-! ### Canonical triple of `i`-planes (eq. (13)) -/

section ChoicePlanes

/-- First canonical `i`-plane: `span {e_{2j} : j < i}`. -/
noncomputable def choicePlane1 {n : ℕ} (e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    {i : ℕ} (hi : 2 * i ≤ n) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℝ (Set.range fun j : Fin i ↦ e ⟨2 * j.1, by omega⟩)

/-- Definitional unfolding of `choicePlane1`. -/
theorem choicePlane1_def {n : ℕ} (e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    {i : ℕ} (hi : 2 * i ≤ n) :
    choicePlane1 e hi = Submodule.span ℝ (Set.range fun j : Fin i ↦ e ⟨2 * j.1, by omega⟩) := by
  rfl

/-- Second canonical `i`-plane: `span {cos(α_j) e_{2j} + sin(α_j) e_{2j+1} : j < i}`. -/
noncomputable def choicePlane2 {n : ℕ} (e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    {i : ℕ} (hi : 2 * i ≤ n) (α : Fin i → ℝ) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℝ (Set.range fun j : Fin i ↦
    Real.cos (α j) • e ⟨2 * j.1, by omega⟩ + Real.sin (α j) • e ⟨2 * j.1 + 1, by omega⟩)

/-- Definitional unfolding of `choicePlane2`. -/
theorem choicePlane2_def {n : ℕ} (e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    {i : ℕ} (hi : 2 * i ≤ n) (α : Fin i → ℝ) :
    choicePlane2 e hi α = Submodule.span ℝ (Set.range fun j : Fin i ↦
      Real.cos (α j) • e ⟨2 * j.1, by omega⟩ + Real.sin (α j) • e ⟨2 * j.1 + 1, by omega⟩) := by
  rfl

/-- Third canonical `i`-plane:
`span {cos(α₀) e₀ + sin(α₀) e_{2i-1}} ∪ {cos(α_j) e_{2j} + sin(α_j) e_{2j-1} : 1 ≤ j < i}`. -/
noncomputable def choicePlane3 {n : ℕ} (e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    {i : ℕ} (hi : 2 * i ≤ n) (α : Fin i → ℝ) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℝ (Set.range fun j : Fin i ↦
    Real.cos (α j) • e ⟨2 * j.1, by omega⟩ +
      Real.sin (α j) • e ⟨if j.1 = 0 then 2 * i - 1 else 2 * j.1 - 1, by split_ifs <;> omega⟩)

/-- Definitional unfolding of `choicePlane3`. -/
theorem choicePlane3_def {n : ℕ} (e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    {i : ℕ} (hi : 2 * i ≤ n) (α : Fin i → ℝ) :
    choicePlane3 e hi α = Submodule.span ℝ (Set.range fun j : Fin i ↦
      Real.cos (α j) • e ⟨2 * j.1, by omega⟩ +
        Real.sin (α j) •
          e ⟨if j.1 = 0 then 2 * i - 1 else 2 * j.1 - 1, by split_ifs <;> omega⟩) := by
  rfl

private theorem orthonormal_cos_sin_pair {n i : ℕ}
    (e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (p q : Fin i → Fin n) (hp : Function.Injective p) (hq : Function.Injective q)
    (hdisj : ∀ j l : Fin i, p j ≠ q l) (α : Fin i → ℝ) :
    Orthonormal ℝ (fun j : Fin i ↦ Real.cos (α j) • e (p j) + Real.sin (α j) • e (q j)) := by
  refine ⟨fun j ↦ ?_, fun j l hjl ↦ ?_⟩
  · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, norm_add_sq_real,
      inner_smul_left, inner_smul_right, e.orthonormal.2 (hdisj j j), mul_zero, mul_zero,
      mul_zero, add_zero, norm_smul, norm_smul, e.orthonormal.1, e.orthonormal.1, mul_one,
      mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, Real.cos_sq_add_sin_sq]
  · simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, e.orthonormal.2 (hp.ne hjl), e.orthonormal.2 (hdisj j l),
      e.orthonormal.2 (hdisj l j).symm, e.orthonormal.2 (hq.ne hjl), mul_zero, add_zero]

private theorem finrank_span_range_of_orthonormal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {i : ℕ} {v : Fin i → E} (hv : Orthonormal ℝ v) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range v)) = i := by
  rw [finrank_span_eq_card hv.linearIndependent, Fintype.card_fin]

/-- The first canonical plane `choicePlane1 e hi` has dimension `i`. -/
theorem finrank_choicePlane1 {n i : ℕ} (hi : 2 * i ≤ n)
    (e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) :
    Module.finrank ℝ (choicePlane1 e hi) = i := by
  rw [choicePlane1_def]
  refine finrank_span_range_of_orthonormal ⟨fun j ↦ e.orthonormal.1 _, fun j l hjl ↦ ?_⟩
  refine e.orthonormal.2 fun h ↦ hjl (Fin.ext ?_)
  have hv := congrArg Fin.val h; dsimp at hv; omega

/-- The second canonical plane `choicePlane2 e hi α` has dimension `i`. -/
theorem finrank_choicePlane2 {n i : ℕ} (hi : 2 * i ≤ n)
    (e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (α : Fin i → ℝ) :
    Module.finrank ℝ (choicePlane2 e hi α) = i := by
  rw [choicePlane2_def]
  refine finrank_span_range_of_orthonormal
    (orthonormal_cos_sin_pair e (fun j : Fin i ↦ ⟨2 * j.1, by omega⟩)
      (fun j : Fin i ↦ ⟨2 * j.1 + 1, by omega⟩) ?_ ?_ ?_ α)
  · intro a b h; have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega)
  · intro a b h; have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega)
  · intro a b h; have hv := congrArg Fin.val h; dsimp at hv; omega

/-- The third canonical plane `choicePlane3 e hi α` has dimension `i`. -/
theorem finrank_choicePlane3 {n i : ℕ} (hi : 2 * i ≤ n)
    (e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (α : Fin i → ℝ) :
    Module.finrank ℝ (choicePlane3 e hi α) = i := by
  rw [choicePlane3_def]
  refine finrank_span_range_of_orthonormal
    (orthonormal_cos_sin_pair e (fun j : Fin i ↦ ⟨2 * j.1, by omega⟩)
      (fun j : Fin i ↦ ⟨if j.1 = 0 then 2 * i - 1 else 2 * j.1 - 1, by split_ifs <;> omega⟩)
      ?_ ?_ ?_ α)
  · intro a b h; have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega)
  · intro a b h
    have hv := congrArg Fin.val h; dsimp at hv
    split_ifs at hv <;> exact Fin.ext (by omega)
  · intro a b h
    have hv := congrArg Fin.val h; dsimp at hv
    split_ifs at hv <;> omega

/-- The supremum of the canonical triple `choicePlane1`, `choicePlane2`, `choicePlane3` equals
`span {e₀, ..., e_{2i-1}}` whenever `α j ∈ (0, π / 2)` for all `j`. -/
theorem choicePlane1_sup_choicePlane2_sup_choicePlane3 {n i : ℕ} (hi : 2 * i ≤ n)
    (e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (α : Fin i → ℝ) (hα_mem : ∀ j, α j ∈ Set.Ioo 0 (Real.pi / 2)) :
    choicePlane1 e hi ⊔ choicePlane2 e hi α ⊔ choicePlane3 e hi α =
      Submodule.span ℝ (Set.range fun r : Fin (2 * i) ↦ e ⟨r.1, by omega⟩) := by
  let L := Submodule.span ℝ (Set.range fun r : Fin (2 * i) ↦ e ⟨r.1, by omega⟩)
  refine le_antisymm ?_ ?_
  · refine sup_le (sup_le ?_ ?_) ?_
    · rw [choicePlane1_def, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact Submodule.subset_span ⟨⟨2 * j.1, by omega⟩, rfl⟩
    · rw [choicePlane2_def, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨2 * j.1, by omega⟩, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨2 * j.1 + 1, by omega⟩, rfl⟩))
    · rw [choicePlane3_def, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨2 * j.1, by omega⟩, rfl⟩))
        (Submodule.smul_mem _ _
          (Submodule.subset_span
            ⟨⟨if j.1 = 0 then 2 * i - 1 else 2 * j.1 - 1, by split_ifs <;> omega⟩, rfl⟩))
  · rw [Submodule.span_le]
    rintro _ ⟨r, rfl⟩
    dsimp only
    by_cases heven : r.1 % 2 = 0
    · let j : Fin i := ⟨r.1 / 2, by omega⟩
      have heq : (⟨r.1, by omega⟩ : Fin n) = ⟨2 * j.1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
      rw [heq]
      exact Submodule.mem_sup_left (Submodule.mem_sup_left
        (by rw [choicePlane1_def]; exact Submodule.subset_span ⟨j, rfl⟩))
    · let j : Fin i := ⟨r.1 / 2, by omega⟩
      have heq : (⟨r.1, by omega⟩ : Fin n) = ⟨2 * j.1 + 1, by omega⟩ :=
        Fin.ext (by dsimp [j]; omega)
      rw [heq]
      have h1 : e ⟨2 * j.1, by omega⟩ ∈ choicePlane1 e hi ⊔ choicePlane2 e hi α :=
        Submodule.mem_sup_left (by rw [choicePlane1_def]; exact Submodule.subset_span ⟨j, rfl⟩)
      have h2 : Real.cos (α j) • e ⟨2 * j.1, by omega⟩ +
          Real.sin (α j) • e ⟨2 * j.1 + 1, by omega⟩ ∈ choicePlane1 e hi ⊔ choicePlane2 e hi α :=
        Submodule.mem_sup_right (by rw [choicePlane2_def]; exact Submodule.subset_span ⟨j, rfl⟩)
      have hsin_pos : 0 < Real.sin (α j) :=
        Real.sin_pos_of_pos_of_lt_pi (hα_mem j).1 ((hα_mem j).2.trans (by linarith [Real.pi_pos]))
      have hcomb : e ⟨2 * j.1 + 1, by omega⟩ =
          (Real.sin (α j))⁻¹ • ((Real.cos (α j) • e ⟨2 * j.1, by omega⟩ +
            Real.sin (α j) • e ⟨2 * j.1 + 1, by omega⟩) -
            Real.cos (α j) • e ⟨2 * j.1, by omega⟩) := by
        rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hsin_pos.ne', one_smul]
      refine Submodule.mem_sup_left ?_
      rw [hcomb]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _ h2 (Submodule.smul_mem _ _ h1))

/-- The supremum of the canonical triple `choicePlane1`, `choicePlane2`, `choicePlane3` has
dimension `2 * i` whenever `α j ∈ (0, π / 2)` for all `j`. -/
theorem finrank_choicePlane1_sup_choicePlane2_sup_choicePlane3 {n i : ℕ} (hi : 2 * i ≤ n)
    (e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (α : Fin i → ℝ) (hα_mem : ∀ j, α j ∈ Set.Ioo 0 (Real.pi / 2)) :
    Module.finrank ℝ ↥(choicePlane1 e hi ⊔ choicePlane2 e hi α ⊔ choicePlane3 e hi α) = 2 * i := by
  rw [choicePlane1_sup_choicePlane2_sup_choicePlane3 hi e α hα_mem]
  refine finrank_span_range_of_orthonormal ⟨fun r ↦ e.orthonormal.1 _, fun r₁ r₂ h ↦ ?_⟩
  refine e.orthonormal.2 fun heq ↦ h (Fin.ext ?_)
  have hv := congrArg Fin.val heq; dsimp at hv; omega

end ChoicePlanes

/-! ### Lemma 3.6 (`pr_sh1sh2sh3`) -/

section ThreePlanesSymmetry

private def permPairEvenOdd {n i : ℕ} (hi : 2 * i ≤ n) : Equiv.Perm (Fin n) where
  toFun r :=
    if h1 : r.1 < i then ⟨2 * r.1, by omega⟩
    else if h2 : r.1 < 2 * i then ⟨2 * (2 * i - 1 - r.1) + 1, by omega⟩
    else r
  invFun r :=
    if h : r.1 < 2 * i then
      if r.1 % 2 = 0 then ⟨r.1 / 2, by omega⟩
      else ⟨2 * i - 1 - r.1 / 2, by omega⟩
    else r
  left_inv r := by
    dsimp only
    by_cases h1 : r.1 < i
    · have h2 : 2 * r.1 < 2 * i := by omega
      have hev : (2 * r.1) % 2 = 0 := by omega
      simp only [h1, h2, hev, ↓reduceDIte, ↓reduceIte]
      exact Fin.ext (by dsimp; omega)
    · by_cases h2 : r.1 < 2 * i
      · have hlt : 2 * (2 * i - 1 - r.1) + 1 < 2 * i := by omega
        have hodd : ¬ ((2 * (2 * i - 1 - r.1) + 1) % 2 = 0) := by omega
        simp only [h1, h2, hlt, hodd, ↓reduceDIte, ↓reduceIte]
        exact Fin.ext (by dsimp; omega)
      · simp only [h1, h2, ↓reduceDIte]
  right_inv r := by
    dsimp only
    by_cases h : r.1 < 2 * i
    · by_cases hev : r.1 % 2 = 0
      · have h1 : r.1 / 2 < i := by omega
        simp only [h, hev, h1, ↓reduceDIte, ↓reduceIte]
        exact Fin.ext (by dsimp; omega)
      · have h1 : ¬ (2 * i - 1 - r.1 / 2 < i) := by omega
        have h2 : 2 * i - 1 - r.1 / 2 < 2 * i := by omega
        simp only [h, hev, h1, h2, ↓reduceDIte, ↓reduceIte]
        exact Fin.ext (by dsimp; omega)
    · have h1 : ¬ (r.1 < i) := by omega
      simp only [h, h1, ↓reduceDIte]

private def permPairCyclic {n i : ℕ} (hi : 2 * i ≤ n) : Equiv.Perm (Fin n) where
  toFun r :=
    if h1 : r.1 < i then ⟨2 * r.1, by omega⟩
    else if h2 : r.1 < 2 * i then
      if r.1 = 2 * i - 1 then ⟨2 * i - 1, by omega⟩
      else ⟨2 * (2 * i - 1 - r.1) - 1, by omega⟩
    else r
  invFun r :=
    if h : r.1 < 2 * i then
      if r.1 % 2 = 0 then ⟨r.1 / 2, by omega⟩
      else if r.1 = 2 * i - 1 then ⟨2 * i - 1, by omega⟩
      else ⟨2 * i - 1 - (r.1 + 1) / 2, by omega⟩
    else r
  left_inv r := by
    dsimp only
    by_cases h1 : r.1 < i
    · have hlt : 2 * r.1 < 2 * i := by omega
      have hev : (2 * r.1) % 2 = 0 := by omega
      simp only [h1, hlt, hev, ↓reduceDIte, ↓reduceIte]
      exact Fin.ext (by dsimp; omega)
    · by_cases h2 : r.1 < 2 * i
      · by_cases hlast : r.1 = 2 * i - 1
        · have hlt : 2 * i - 1 < 2 * i := by omega
          have hodd : ¬ ((2 * i - 1) % 2 = 0) := by omega
          simp only [h1, h2, ↓reduceDIte]
          simp only [hlast, ↓reduceIte]
          simp only [hlt, hodd, ↓reduceDIte, ↓reduceIte]
          exact Fin.ext hlast.symm
        · have hlt : 2 * (2 * i - 1 - r.1) - 1 < 2 * i := by omega
          have hodd : ¬ ((2 * (2 * i - 1 - r.1) - 1) % 2 = 0) := by omega
          have hne : ¬ (2 * (2 * i - 1 - r.1) - 1 = 2 * i - 1) := by omega
          simp only [h1, h2, hlast, hlt, hodd, hne, ↓reduceDIte, ↓reduceIte]
          exact Fin.ext (by dsimp; omega)
      · simp only [h1, h2, ↓reduceDIte]
  right_inv r := by
    dsimp only
    by_cases h : r.1 < 2 * i
    · by_cases hev : r.1 % 2 = 0
      · have h1 : r.1 / 2 < i := by omega
        simp only [h, hev, h1, ↓reduceDIte, ↓reduceIte]
        exact Fin.ext (by dsimp; omega)
      · by_cases hlast : r.1 = 2 * i - 1
        · have h1 : ¬ (2 * i - 1 < i) := by omega
          have h2 : 2 * i - 1 < 2 * i := by omega
          simp only [h, hev, ↓reduceDIte, ↓reduceIte]
          simp only [hlast, ↓reduceIte]
          simp only [h1, h2, ↓reduceDIte]
          exact Fin.ext hlast.symm
        · have h1 : ¬ (2 * i - 1 - (r.1 + 1) / 2 < i) := by omega
          have h2 : 2 * i - 1 - (r.1 + 1) / 2 < 2 * i := by omega
          have hne : ¬ (2 * i - 1 - (r.1 + 1) / 2 = 2 * i - 1) := by omega
          simp only [h, hev, hlast, h1, h2, hne, ↓reduceDIte, ↓reduceIte]
          exact Fin.ext (by dsimp; omega)
    · have h1 : ¬ (r.1 < i) := by omega
      simp only [h, h1, ↓reduceDIte]

private theorem closure_mapsTo_of_isClosed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : Set (E ≃ₗᵢ[ℝ] E)} {S : Set E} (hS_cl : IsClosed S)
    (hT : ∀ f ∈ T, ∀ x ∈ S, f x ∈ S) :
    ∀ g ∈ closure T, ∀ x ∈ S, g x ∈ S := by
  intro g hg x hx
  have hcl : IsClosed {f : E ≃ₗᵢ[ℝ] E | f x ∈ S} :=
    hS_cl.preimage (continuous_linearIsometryEquiv_apply_prod.comp
      (continuous_id.prodMk continuous_const))
  exact closure_minimal (fun f hf ↦ hT f hf x hx) hcl hg

private theorem image_pow_eq_of_image_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E ≃ₗᵢ[ℝ] E} {S : Set E} (hf : f '' S = S) (m : ℕ) :
    (f ^ m) '' S = S := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [pow_succ', LinearIsometryEquiv.coe_mul, Set.image_comp, ih, hf]

private theorem exists_givens_rotation {n : ℕ}
    (e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    {p q : Fin n} (hpq : p ≠ q) (w : EuclideanSpace ℝ (Fin n)) :
    ∃ φ ∈ specialOrthogonalStabilizer
        (Submodule.span ℝ ({e p, e q} : Set (EuclideanSpace ℝ (Fin n))))ᗮ,
      0 ≤ (e.repr (φ w)).ofLp p ∧
      (e.repr (φ w)).ofLp q = 0 ∧
      ∀ t : Fin n, t ≠ p → t ≠ q → (e.repr (φ w)).ofLp t = (e.repr w).ofLp t := by
  let E := EuclideanSpace ℝ (Fin n)
  let P : Submodule ℝ E := Submodule.span ℝ ({e p, e q} : Set E)
  let a : ℝ := (e.repr w).ofLp p
  let b : ℝ := (e.repr w).ofLp q
  let uP : E := a • e p + b • e q
  let vP : E := Real.sqrt (a ^ 2 + b ^ 2) • e p
  have hdim : 2 ≤ Module.finrank ℝ Pᗮᗮ := by
    rw [P.orthogonal_orthogonal]
    have horth : Orthonormal ℝ (![e p, e q] : Fin 2 → E) := by
      refine ⟨fun k ↦ ?_, fun k l hkl ↦ ?_⟩
      · fin_cases k <;> exact e.orthonormal.1 _
      · fin_cases k <;> fin_cases l
        · exact (hkl rfl).elim
        · exact e.orthonormal.2 hpq
        · exact e.orthonormal.2 hpq.symm
        · exact (hkl rfl).elim
    have hP_eq : P = Submodule.span ℝ (Set.range (![e p, e q] : Fin 2 → E)) := by
      dsimp [P]
      congr 1
      ext x
      simp [or_comm]
    rw [hP_eq, finrank_span_range_of_orthonormal horth]
  have hu_mem : uP ∈ Pᗮᗮ := by
    rw [P.orthogonal_orthogonal]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  have hv_mem : vP ∈ Pᗮᗮ := by
    rw [P.orthogonal_orthogonal]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _))
  have hnorm : ‖uP‖ = ‖vP‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    have hu_sq : ‖uP‖ ^ 2 = a ^ 2 + b ^ 2 := by
      dsimp [uP]
      rw [norm_add_sq_real, inner_smul_left, inner_smul_right, e.orthonormal.2 hpq, mul_zero,
        mul_zero, mul_zero, add_zero, norm_smul, norm_smul, e.orthonormal.1 p, e.orthonormal.1 q,
        mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    have hv_sq : ‖vP‖ ^ 2 = a ^ 2 + b ^ 2 := by
      dsimp [vP]
      rw [norm_smul, e.orthonormal.1 p, mul_one, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (by positivity)]
    rw [hu_sq, hv_sq]
  obtain ⟨φ, hφ_mem, hφ_eq⟩ := exists_specialOrthogonalStabilizer_apply_eq hdim hu_mem hv_mem hnorm
  have hrem_orth : w - uP ∈ Pᗮ := by
    rw [Submodule.mem_orthogonal]
    intro z hz
    obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.mp hz
    have hdot_p : ⟪e p, w - uP⟫ = 0 := by
      rw [inner_sub_right, ← e.repr_apply_apply w p]
      dsimp [uP, a]
      rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq,
        e.orthonormal.1 p, e.orthonormal.2 hpq]
      ring
    have hdot_q : ⟪e q, w - uP⟫ = 0 := by
      rw [inner_sub_right, ← e.repr_apply_apply w q]
      dsimp [uP, b]
      rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq,
        e.orthonormal.1 q, e.orthonormal.2 hpq.symm]
      ring
    rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
      RCLike.conj_to_real, hdot_p, hdot_q, mul_zero, mul_zero, add_zero]
  have hφw : φ w = vP + (w - uP) := by
    have hfix := (mem_specialOrthogonalStabilizer_iff.mp hφ_mem).2 (w - uP) hrem_orth
    calc φ w = φ (uP + (w - uP)) := by rw [add_sub_cancel]
      _ = φ uP + φ (w - uP) := map_add φ _ _
      _ = vP + (w - uP) := by rw [hφ_eq, hfix]
  refine ⟨φ, hφ_mem, ?_, ?_, ?_⟩
  · rw [e.repr_apply_apply, hφw, inner_add_right]
    have h1 : ⟪e p, w - uP⟫ = 0 :=
      Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (Set.mem_insert _ _)) hrem_orth
    rw [h1, add_zero]
    dsimp [vP]
    rw [inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 p, one_pow, mul_one]
    exact Real.sqrt_nonneg _
  · rw [e.repr_apply_apply, hφw, inner_add_right]
    have h1 : ⟪e q, w - uP⟫ = 0 :=
      Submodule.inner_right_of_mem_orthogonal
        (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))) hrem_orth
    rw [h1, add_zero]
    dsimp [vP]
    rw [inner_smul_right, e.orthonormal.2 hpq.symm, mul_zero]
  · intro t htp htq
    rw [e.repr_apply_apply, e.repr_apply_apply, hφw, inner_add_right, inner_sub_right]
    dsimp [vP, uP]
    rw [inner_smul_right, inner_add_right, inner_smul_right, inner_smul_right,
      e.orthonormal.2 htp, e.orthonormal.2 htq, mul_zero, mul_zero, mul_zero, add_zero, sub_zero,
      zero_add]

/-- If `S ⊆ sphere 0 1` is closed and invariant under reflection in the canonical triple
`choicePlane1`, `choicePlane2`, `choicePlane3` (or in their orthogonal complements), where `2 ≤ i`,
`2 * i ≤ n`, and `π, α₀, ..., α_{i-1}` are `ℚ`-linearly independent, then for every `x ∈ S` the
spherical slice `sphere 0 1 ∩ (span{e₀, ..., e_{2i-1}} + {x})` is contained in `S`. -/
theorem pr_sh1sh2sh3 {n i : ℕ} (hi2 : 2 ≤ i) (hi : 2 * i ≤ n)
    (e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (α : Fin i → ℝ) (hα_indep : LinearIndependent ℚ (Fin.cons Real.pi α))
    {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS_sub : S ⊆ sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (hS_cl : IsClosed S)
    (hS_refl :
      ((choicePlane1 e hi).reflection '' S = S ∧
        (choicePlane2 e hi α).reflection '' S = S ∧
        (choicePlane3 e hi α).reflection '' S = S) ∨
      ((choicePlane1 e hi)ᗮ.reflection '' S = S ∧
        (choicePlane2 e hi α)ᗮ.reflection '' S = S ∧
        (choicePlane3 e hi α)ᗮ.reflection '' S = S)) :
    ∀ x ∈ S,
      sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ∩
        ((Submodule.span ℝ (Set.range fun r : Fin (2 * i) ↦ e ⟨r.1, by omega⟩) :
          Set (EuclideanSpace ℝ (Fin n))) + {x}) ⊆ S := by
  let E := EuclideanSpace ℝ (Fin n)
  let H₁ := choicePlane1 e hi
  let H₂ := choicePlane2 e hi α
  let H₃ := choicePlane3 e hi α
  have hrot2 : (H₂.reflection * H₁.reflection) '' S = S := by
    rcases hS_refl with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
    · rw [LinearIsometryEquiv.coe_mul, Set.image_comp, h1, h2]
    · rw [← reflection_orthogonal_mul_reflection_orthogonal H₁ H₂,
        LinearIsometryEquiv.coe_mul, Set.image_comp, h1, h2]
  have hrot3 : (H₃.reflection * H₁.reflection) '' S = S := by
    rcases hS_refl with ⟨h1, _, h3⟩ | ⟨h1, _, h3⟩
    · rw [LinearIsometryEquiv.coe_mul, Set.image_comp, h1, h3]
    · rw [← reflection_orthogonal_mul_reflection_orthogonal H₁ H₃,
        LinearIsometryEquiv.coe_mul, Set.image_comp, h1, h3]
  have hcl2 : ∀ g ∈ closure (Set.range fun m : ℕ ↦ (H₂.reflection * H₁.reflection) ^ m),
      ∀ x ∈ S, g x ∈ S := by
    refine closure_mapsTo_of_isClosed hS_cl ?_
    rintro _ ⟨m, rfl⟩ x hx
    rw [← image_pow_eq_of_image_eq hrot2 m]
    exact ⟨x, hx, rfl⟩
  have hcl3 : ∀ g ∈ closure (Set.range fun m : ℕ ↦ (H₃.reflection * H₁.reflection) ^ m),
      ∀ x ∈ S, g x ∈ S := by
    refine closure_mapsTo_of_isClosed hS_cl ?_
    rintro _ ⟨m, rfl⟩ x hx
    rw [← image_pow_eq_of_image_eq hrot3 m]
    exact ⟨x, hx, rfl⟩
  let e₁ : OrthonormalBasis (Fin n) ℝ E := e.reindex (permPairEvenOdd hi).symm
  have he₁_lo (j : Fin i) : e₁ ⟨j.1, by omega⟩ = e ⟨2 * j.1, by omega⟩ := by
    dsimp [e₁]
    rw [OrthonormalBasis.reindex_apply, Equiv.symm_symm]
    dsimp [permPairEvenOdd]
    simp only [j.2, ↓reduceDIte]
  have he₁_hi (j : Fin i) : e₁ ⟨2 * i - 1 - j.1, by omega⟩ = e ⟨2 * j.1 + 1, by omega⟩ := by
    dsimp [e₁]
    rw [OrthonormalBasis.reindex_apply, Equiv.symm_symm]
    dsimp [permPairEvenOdd]
    have h1 : ¬ (2 * i - 1 - j.1 < i) := by omega
    have h2 : 2 * i - 1 - j.1 < 2 * i := by omega
    simp only [h1, h2, ↓reduceDIte]
    congr 1
    exact Fin.ext (by dsimp; omega)
  have hH₁_e₁ : H₁ = Submodule.span ℝ (Set.range fun r : Fin i ↦ e₁ ⟨r.1, by omega⟩) := by
    dsimp [H₁]; rw [choicePlane1_def]; simp_rw [he₁_lo]
  have hH₂_e₁ : H₂ = Submodule.span ℝ (Set.range fun j : Fin i ↦
      Real.cos (α j) • e₁ ⟨j.1, by omega⟩ + Real.sin (α j) • e₁ ⟨2 * i - 1 - j.1, by omega⟩) := by
    dsimp [H₂]; rw [choicePlane2_def]; simp_rw [he₁_lo, he₁_hi]
  let e₂ : OrthonormalBasis (Fin n) ℝ E := e.reindex (permPairCyclic hi).symm
  have he₂_lo (j : Fin i) : e₂ ⟨j.1, by omega⟩ = e ⟨2 * j.1, by omega⟩ := by
    dsimp [e₂]
    rw [OrthonormalBasis.reindex_apply, Equiv.symm_symm]
    dsimp [permPairCyclic]
    simp only [j.2, ↓reduceDIte]
  have he₂_hi (j : Fin i) : e₂ ⟨2 * i - 1 - j.1, by omega⟩ =
      e ⟨if j.1 = 0 then 2 * i - 1 else 2 * j.1 - 1, by split_ifs <;> omega⟩ := by
    dsimp [e₂]
    rw [OrthonormalBasis.reindex_apply, Equiv.symm_symm]
    dsimp [permPairCyclic]
    have h1 : ¬ (2 * i - 1 - j.1 < i) := by omega
    have h2 : 2 * i - 1 - j.1 < 2 * i := by omega
    simp only [h1, h2, ↓reduceDIte]
    by_cases hj0 : j.1 = 0
    · simp only [hj0, Nat.sub_zero, ↓reduceIte]
    · have hne : ¬ (2 * i - 1 - j.1 = 2 * i - 1) := by omega
      simp only [hj0, hne, ↓reduceIte]
      congr 1
      exact Fin.ext (by dsimp; omega)
  have hH₁_e₂ : H₁ = Submodule.span ℝ (Set.range fun r : Fin i ↦ e₂ ⟨r.1, by omega⟩) := by
    dsimp [H₁]; rw [choicePlane1_def]; simp_rw [he₂_lo]
  have hH₃_e₂ : H₃ = Submodule.span ℝ (Set.range fun j : Fin i ↦
      Real.cos (α j) • e₂ ⟨j.1, by omega⟩ + Real.sin (α j) • e₂ ⟨2 * i - 1 - j.1, by omega⟩) := by
    dsimp [H₃]; rw [choicePlane3_def]; simp_rw [he₂_lo, he₂_hi]
  let adjStab (r : ℕ) (hr : r + 1 < 2 * i) : Subgroup (E ≃ₗᵢ[ℝ] E) :=
    specialOrthogonalStabilizer
      (Submodule.span ℝ ({e ⟨r, by omega⟩, e ⟨r + 1, by omega⟩} : Set E))ᗮ
  have hadj_inv (r : ℕ) (hr : r + 1 < 2 * i) :
      IsGroupInvariantSet (adjStab r hr) S := by
    rw [isGroupInvariantSet_iff_mapsTo]
    intro g hg
    by_cases hev : r % 2 = 0
    · let j : Fin i := ⟨r / 2, by omega⟩
      have hkr := (pr_kronecker hi e₁ α hα_indep H₁ H₂ hH₁_e₁ hH₂_e₁ j).1
      have hpair : ({e₁ ⟨j.1, by omega⟩, e₁ ⟨2 * i - 1 - j.1, by omega⟩} : Set E) =
          {e ⟨r, by omega⟩, e ⟨r + 1, by omega⟩} := by
        rw [he₁_lo j, he₁_hi j]
        have h1 : (⟨2 * j.1, by omega⟩ : Fin n) = ⟨r, by omega⟩ := Fin.ext (by dsimp [j]; omega)
        have h2 : (⟨2 * j.1 + 1, by omega⟩ : Fin n) = ⟨r + 1, by omega⟩ :=
          Fin.ext (by dsimp [j]; omega)
        rw [h1, h2]
      refine hcl2 g (hkr ?_)
      rwa [hpair]
    · let j : Fin i := ⟨r / 2 + 1, by omega⟩
      have hkr := (pr_kronecker hi e₂ α hα_indep H₁ H₃ hH₁_e₂ hH₃_e₂ j).1
      have hpair : ({e₂ ⟨j.1, by omega⟩, e₂ ⟨2 * i - 1 - j.1, by omega⟩} : Set E) =
          {e ⟨r, by omega⟩, e ⟨r + 1, by omega⟩} := by
        rw [he₂_lo j, he₂_hi j]
        have hj0 : j.1 ≠ 0 := by dsimp [j]; omega
        simp only [hj0, ↓reduceIte]
        have h1 : (⟨2 * j.1, by omega⟩ : Fin n) = ⟨r + 1, by omega⟩ :=
          Fin.ext (by dsimp [j]; omega)
        have h2 : (⟨2 * j.1 - 1, by omega⟩ : Fin n) = ⟨r, by omega⟩ :=
          Fin.ext (by dsimp [j]; omega)
        rw [h1, h2, Set.pair_comm]
      refine hcl3 g (hkr ?_)
      rwa [hpair]
  let L : Submodule ℝ E := Submodule.span ℝ (Set.range fun r : Fin (2 * i) ↦ e ⟨r.1, by omega⟩)
  let gen : Set (E ≃ₗᵢ[ℝ] E) := ⋃ (r : ℕ) (hr : r + 1 < 2 * i), (adjStab r hr : Set (E ≃ₗᵢ[ℝ] E))
  let G : Subgroup (E ≃ₗᵢ[ℝ] E) := Subgroup.closure gen
  have hG_inv : IsGroupInvariantSet G S := by
    rw [isGroupInvariantSet_closure_iff]
    intro g hg
    simp only [gen, Set.mem_iUnion, SetLike.mem_coe] at hg
    obtain ⟨r, hr, hgr⟩ := hg
    exact (hadj_inv r hr).image_eq hgr
  have hG_le : G ≤ orthogonalStabilizer Lᗮ := by
    rw [Subgroup.closure_le]
    intro g hg
    simp only [gen, Set.mem_iUnion, SetLike.mem_coe] at hg
    obtain ⟨r, hr, hgr⟩ := hg
    have hsub : Submodule.span ℝ ({e ⟨r, by omega⟩, e ⟨r + 1, by omega⟩} : Set E) ≤ L := by
      rw [Submodule.span_le]
      rintro _ (rfl | rfl)
      · exact Submodule.subset_span ⟨⟨r, by omega⟩, rfl⟩
      · exact Submodule.subset_span ⟨⟨r + 1, by omega⟩, rfl⟩
    rw [SetLike.mem_coe, mem_orthogonalStabilizer_iff]
    intro z hz
    exact (mem_specialOrthogonalStabilizer_iff.mp hgr).2 z (Submodule.orthogonal_le hsub hz)
  have hreduce : ∀ (d : ℕ), d ≤ 2 * i - 1 → ∀ u : E,
      ∃ g ∈ G,
        (0 < d → 0 ≤ (e.repr (g u)).ofLp ⟨2 * i - 1 - d, by omega⟩) ∧
        (∀ t : Fin n, 2 * i - 1 - d < t.1 → t.1 < 2 * i → (e.repr (g u)).ofLp t = 0) := by
    intro d
    induction d with
    | zero =>
      intro _ u
      refine ⟨1, G.one_mem, fun h ↦ (lt_irrefl 0 h).elim, fun t ht1 ht2 ↦ ?_⟩
      omega
    | succ d ih =>
      intro hd u
      obtain ⟨g₁, hg₁, _, hzero₁⟩ := ih (by omega) u
      let r : ℕ := 2 * i - 1 - (d + 1)
      have hr : r + 1 < 2 * i := by omega
      have hpq : (⟨r, by omega⟩ : Fin n) ≠ ⟨r + 1, by omega⟩ := by
        intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
      obtain ⟨φ, hφ_stab, hφ_nonneg, hφ_zero, hφ_keep⟩ :=
        exists_givens_rotation e hpq (g₁ u)
      have hφ_mem : φ ∈ G := Subgroup.subset_closure <| by
        simp only [gen, Set.mem_iUnion, SetLike.mem_coe]
        exact ⟨r, hr, hφ_stab⟩
      refine ⟨φ * g₁, G.mul_mem hφ_mem hg₁, ?_, ?_⟩
      · intro _
        exact hφ_nonneg
      · intro t ht1 ht2
        change (e.repr (φ (g₁ u))).ofLp t = 0
        by_cases hteq : t.1 = r + 1
        · have ht_fin : t = ⟨r + 1, by omega⟩ := Fin.ext hteq
          rw [ht_fin]
          exact hφ_zero
        · have hne1 : t ≠ ⟨r, by omega⟩ := by
            intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
          have hne2 : t ≠ ⟨r + 1, by omega⟩ := fun h ↦ hteq (by simpa using congrArg Fin.val h)
          rw [hφ_keep t hne1 hne2]
          exact hzero₁ t (by omega) ht2
  have hcanon (u : E) : ∃ g ∈ G,
      0 ≤ (e.repr (g u)).ofLp ⟨0, by omega⟩ ∧
      (∀ t : Fin n, 0 < t.1 → t.1 < 2 * i → (e.repr (g u)).ofLp t = 0) := by
    obtain ⟨g, hg, hnn, hzr⟩ := hreduce (2 * i - 1) le_rfl u
    refine ⟨g, hg, ?_, ?_⟩
    · have h0 : (⟨2 * i - 1 - (2 * i - 1), by omega⟩ : Fin n) = ⟨0, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [← h0]
      exact hnn (by omega)
    · intro t ht1 ht2
      exact hzr t (by omega) ht2
  have het_orth (t : Fin n) (ht : 2 * i ≤ t.1) : e t ∈ Lᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    rw [Submodule.mem_span_range_iff_exists_fun] at hw
    obtain ⟨c, rfl⟩ := hw
    rw [sum_inner]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [inner_smul_left]
    have hne : (⟨r.1, by omega⟩ : Fin n) ≠ t := by
      intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
    rw [e.orthonormal.2 hne, mul_zero]
  have htail (g : E ≃ₗᵢ[ℝ] E) (hg : g ∈ G) (u : E) (t : Fin n) (ht : 2 * i ≤ t.1) :
      (e.repr (g u)).ofLp t = (e.repr u).ofLp t := by
    have hfix : g (e t) = e t := mem_orthogonalStabilizer_iff.mp (hG_le hg) (e t) (het_orth t ht)
    calc (e.repr (g u)).ofLp t = ⟪e t, g u⟫ := e.repr_apply_apply _ _
      _ = ⟪g (e t), g u⟫ := by rw [hfix]
      _ = ⟪e t, u⟫ := g.inner_map_map _ _
      _ = (e.repr u).ofLp t := (e.repr_apply_apply _ _).symm
  intro x hx u hu
  rcases hu with ⟨hu_sp, l, hl, x', hx', hadd⟩
  rw [Set.mem_singleton_iff] at hx'
  rw [hx'] at hadd
  have htail_ux (t : Fin n) (ht : 2 * i ≤ t.1) :
      (e.repr u).ofLp t = (e.repr x).ofLp t := by
    rw [← hadd, e.repr_apply_apply, e.repr_apply_apply, inner_add_right,
      Submodule.inner_left_of_mem_orthogonal hl (het_orth t ht), zero_add]
  obtain ⟨g₁, hg₁, hnn₁, hzr₁⟩ := hcanon x
  obtain ⟨g₂, hg₂, hnn₂, hzr₂⟩ := hcanon u
  have hcoord_eq (t : Fin n) (ht : t ≠ ⟨0, by omega⟩) :
      (e.repr (g₁ x)).ofLp t = (e.repr (g₂ u)).ofLp t := by
    by_cases hlt : t.1 < 2 * i
    · have hpos : 0 < t.1 := by
        by_contra h0
        exact ht (Fin.ext (by dsimp; omega))
      rw [hzr₁ t hpos hlt, hzr₂ t hpos hlt]
    · have hge : 2 * i ≤ t.1 := by omega
      rw [htail g₁ hg₁ x t hge, htail g₂ hg₂ u t hge, htail_ux t hge]
  have hsq_sum (v : E) : ∑ t : Fin n, ((e.repr v).ofLp t) ^ 2 = ‖v‖ ^ 2 := by
    have hnorm := e.repr.norm_map v
    rw [EuclideanSpace.norm_eq] at hnorm
    have hsq := congrArg (· ^ 2) hnorm
    dsimp only at hsq
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq
    simpa [Real.norm_eq_abs, sq_abs] using hsq
  have h0_sq :
      ((e.repr (g₁ x)).ofLp ⟨0, by omega⟩) ^ 2 = ((e.repr (g₂ u)).ofLp ⟨0, by omega⟩) ^ 2 := by
    have hs1 : ∑ t : Fin n, ((e.repr (g₁ x)).ofLp t) ^ 2 = 1 := by
      rw [hsq_sum, g₁.norm_map, mem_sphere_zero_iff_norm.mp (hS_sub hx), one_pow]
    have hs2 : ∑ t : Fin n, ((e.repr (g₂ u)).ofLp t) ^ 2 = 1 := by
      rw [hsq_sum, g₂.norm_map, mem_sphere_zero_iff_norm.mp hu_sp, one_pow]
    have hsplit1 := Finset.add_sum_erase Finset.univ
      (fun t : Fin n ↦ ((e.repr (g₁ x)).ofLp t) ^ 2) (Finset.mem_univ ⟨0, by omega⟩)
    have hsplit2 := Finset.add_sum_erase Finset.univ
      (fun t : Fin n ↦ ((e.repr (g₂ u)).ofLp t) ^ 2) (Finset.mem_univ ⟨0, by omega⟩)
    have hrest :
        ∑ t ∈ Finset.univ.erase ⟨0, by omega⟩, ((e.repr (g₁ x)).ofLp t) ^ 2 =
        ∑ t ∈ Finset.univ.erase ⟨0, by omega⟩, ((e.repr (g₂ u)).ofLp t) ^ 2 := by
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [hcoord_eq t (Finset.ne_of_mem_erase ht)]
    linarith
  have h0_eq : (e.repr (g₁ x)).ofLp ⟨0, by omega⟩ = (e.repr (g₂ u)).ofLp ⟨0, by omega⟩ :=
    (sq_eq_sq₀ hnn₁ hnn₂).mp h0_sq
  have hgx_eq_gu : g₁ x = g₂ u := by
    apply e.repr.injective
    ext t
    by_cases ht : t = ⟨0, by omega⟩
    · rw [ht]; exact h0_eq
    · exact hcoord_eq t ht
  have hu_eq : u = (g₂⁻¹ * g₁) x := by
    change u = g₂.symm (g₁ x)
    rw [hgx_eq_gu, g₂.symm_apply_apply]
  rw [hu_eq]
  exact hG_inv.apply_mem (G.mul_mem (G.inv_mem hg₂) hg₁) hx

/-- If `S ⊆ sphere 0 1` is closed and invariant under reflection in the canonical triple
`choicePlane1`, `choicePlane2`, `choicePlane3` (or in their orthogonal complements), where `2 ≤ i`,
`2 * i ≤ n`, `α j ∈ (0, π / 2)`, and `π, α₀, ..., α_{i-1}` are `ℚ`-linearly independent, then `S`
is invariant under the orthogonal stabilizer of
`(choicePlane1 e hi ⊔ choicePlane2 e hi α ⊔ choicePlane3 e hi α)ᗮ`. -/
theorem pr_sh1sh2sh3_invariant {n i : ℕ} (hi2 : 2 ≤ i) (hi : 2 * i ≤ n)
    (e : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (α : Fin i → ℝ) (hα_mem : ∀ j, α j ∈ Set.Ioo 0 (Real.pi / 2))
    (hα_indep : LinearIndependent ℚ (Fin.cons Real.pi α))
    {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS_sub : S ⊆ sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (hS_cl : IsClosed S)
    (hS_refl :
      ((choicePlane1 e hi).reflection '' S = S ∧
        (choicePlane2 e hi α).reflection '' S = S ∧
        (choicePlane3 e hi α).reflection '' S = S) ∨
      ((choicePlane1 e hi)ᗮ.reflection '' S = S ∧
        (choicePlane2 e hi α)ᗮ.reflection '' S = S ∧
        (choicePlane3 e hi α)ᗮ.reflection '' S = S)) :
    IsGroupInvariantSet
      (orthogonalStabilizer
        (choicePlane1 e hi ⊔ choicePlane2 e hi α ⊔ choicePlane3 e hi α)ᗮ) S := by
  rw [choicePlane1_sup_choicePlane2_sup_choicePlane3 hi e α hα_mem]
  exact (forall_sphere_inter_add_subset_iff_isGroupInvariantSet _ hS_sub).mp
    (pr_sh1sh2sh3 hi2 hi e α hα_indep hS_sub hS_cl hS_refl)

end ThreePlanesSymmetry

end Papers.arxiv_2202_04004
