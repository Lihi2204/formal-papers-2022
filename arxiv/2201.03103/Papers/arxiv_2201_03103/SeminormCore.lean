module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulia De Pasquale, Kevin D. Smith,
   Francesco Bullo, Maria Elena Valcher, "Dual Seminorms, Ergodic Coefficients and
   Semicontraction Theory", arXiv:2201.03103 (v3), https://arxiv.org/abs/2201.03103. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.NormedSpace.Smoothness
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2201_03103.Defs

import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Orthogonal Projectors, Normed Quotient Space, Distance/Projection Seminorms, and Log Seminorms

Formalization of Section II-B and Section III-A of `arXiv:2201.03103v3` (*Dual Seminorms,
Ergodic Coefficients and Semicontraction Theory*).

## Main declarations

* `orthProjMatrix_mulVec`, `orthProjMatrix_transpose`, `orthProjMatrix_mul_self`,
  `orthProjMatrix_span_onesVec`: algebraic and symmetry properties of `orthProjMatrix`.
* `seminorm_orthProjMatrix_mulVec`: $\seminorm{\Pi_\perp x} =
  \seminorm{x}$.
* `OrthSpace`, `projRestrictCLM`, `inducedSeminorm_eq_opNorm`, `projNormSeminorm`: normed
  orthogonal complement induced by a seminorm and the
  converse construction of a seminorm from a norm on $\mathcal{K}^\perp$.
* `projSeminorm`, `distSeminorm`, `seminormKernel_projSeminorm`, `seminormKernel_distSeminorm`,
  `distSeminorm_le_min_norm_projSeminorm`.
* `logSeminorm`, `tendsto_logSeminorm`,
  `logSeminorm_proj_orthProjMatrix`.
* `lpMatrixNorm_two_eq_isLeast`: $\|A\|_2 = \min \{b \ge 0 : A^\top A \preceq
  b^2 I_n\}$.
-/

public section

open ENNReal Filter Matrix Set Submodule Topology
open scoped Matrix InnerProductSpace MatrixOrder

namespace Papers.arxiv_2201_03103

/-! ### 1. Orthogonal projection matrix identities -/

section OrthProjMatrixAPI
variable {n : ℕ}

private lemma toLp_two_inner {n : ℕ} (x y : Fin n → ℝ) :
    ⟪(WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm x,
      (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm y⟫_ℝ = dotProduct y x := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

theorem orthProjMap_apply (K : Submodule ℝ (Fin n → ℝ)) (x : Fin n → ℝ) :
    orthProjMap K x =
      (WithLp.linearEquiv 2 ℝ (Fin n → ℝ))
        ((K.map (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap)ᗮ.starProjection
          ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm x)) := by rfl

theorem orthProjMatrix_mulVec (K : Submodule ℝ (Fin n → ℝ)) (x : Fin n → ℝ) :
    orthProjMatrix K *ᵥ x = orthProjMap K x := by
  have hx : x = ∑ j : Fin n, x j • Pi.single j (1 : ℝ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  ext i
  rw [mulVec, dotProduct]
  have hcol : ∀ j : Fin n, orthProjMatrix K i j = orthProjMap K (Pi.single j 1) i := by
    intro j
    change (LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin n))
      (orthProjMap K)) i j = orthProjMap K (Pi.single j 1) i
    rw [LinearMap.toMatrix_apply, Pi.basisFun_apply]
    simp
  simp_rw [hcol]
  have hmap : orthProjMap K x = ∑ j : Fin n, x j • orthProjMap K (Pi.single j 1) := by
    nth_rw 1 [hx]
    simp [map_sum, map_smul]
  rw [hmap, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [smul_eq_mul, mul_comm]

theorem orthProjMatrix_mulVec_mem_orthComplement (K : Submodule ℝ (Fin n → ℝ)) (x : Fin n → ℝ) :
    orthProjMatrix K *ᵥ x ∈ orthComplement K := by
  rw [orthProjMatrix_mulVec, orthProjMap_apply, mem_orthComplement_iff]
  intro w hw
  let e := (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm
  let K' : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := K.map e.toLinearMap
  have hmem : K'ᗮ.starProjection (e x) ∈ K'ᗮ := Submodule.starProjection_apply_mem _ _
  have hwK' : e w ∈ K' := Submodule.mem_map_of_mem hw
  have hinner := (Submodule.mem_orthogonal' K' _).mp hmem (e w) hwK'
  change dotProduct w (WithLp.linearEquiv 2 ℝ (Fin n → ℝ) (K'ᗮ.starProjection (e x))) = 0
  rw [← toLp_two_inner]
  simpa [e] using hinner

theorem orthProjMatrix_mulVec_of_mem {K : Submodule ℝ (Fin n → ℝ)} {w : Fin n → ℝ} (hw : w ∈ K) :
    orthProjMatrix K *ᵥ w = 0 := by
  rw [orthProjMatrix_mulVec, orthProjMap_apply]
  let e := (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm
  let K' : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := K.map e.toLinearMap
  let p : EuclideanSpace ℝ (Fin n) := K'ᗮ.starProjection (e w)
  have hp_mem : p ∈ K'ᗮ := Submodule.starProjection_apply_mem _ _
  have hsub_orth : e w - p ∈ (K'ᗮ)ᗮ := Submodule.sub_starProjection_mem_orthogonal _
  have hw_orth : e w ∈ (K'ᗮ)ᗮ :=
    Submodule.le_orthogonal_orthogonal K' (Submodule.mem_map_of_mem hw)
  have hp_orth : p ∈ (K'ᗮ)ᗮ := by
    simpa [sub_sub_cancel] using (K'ᗮ)ᗮ.sub_mem hw_orth hsub_orth
  have hinner : ⟪p, p⟫_ℝ = 0 := (Submodule.mem_orthogonal' K'ᗮ p).mp hp_orth p hp_mem
  have hp0 : p = 0 := inner_self_eq_zero.mp hinner
  change (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)) p = 0
  rw [hp0, map_zero]

theorem orthProjMatrix_mulVec_of_mem_orthComplement {K : Submodule ℝ (Fin n → ℝ)}
    {x : Fin n → ℝ} (hx : x ∈ orthComplement K) :
    orthProjMatrix K *ᵥ x = x := by
  rw [orthProjMatrix_mulVec, orthProjMap_apply]
  let e := (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm
  let K' : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := K.map e.toLinearMap
  have hxK' : e x ∈ K'ᗮ := by
    rw [Submodule.mem_orthogonal']
    rintro u hu
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hu
    change ⟪e x, e w⟫_ℝ = 0
    rw [toLp_two_inner]
    exact (mem_orthComplement_iff.mp hx) w hw
  have hproj : K'ᗮ.starProjection (e x) = e x :=
    Submodule.starProjection_eq_self_iff.mpr hxK'
  change (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)) (K'ᗮ.starProjection (e x)) = x
  rw [hproj]
  exact e.symm_apply_apply x

theorem orthProjMatrix_mulVec_eq_self_iff (K : Submodule ℝ (Fin n → ℝ)) (x : Fin n → ℝ) :
    orthProjMatrix K *ᵥ x = x ↔ x ∈ orthComplement K :=
  ⟨fun h ↦ h ▸ orthProjMatrix_mulVec_mem_orthComplement K x,
    orthProjMatrix_mulVec_of_mem_orthComplement⟩

theorem sub_orthProjMatrix_mulVec_mem (K : Submodule ℝ (Fin n → ℝ)) (x : Fin n → ℝ) :
    x - orthProjMatrix K *ᵥ x ∈ K := by
  obtain ⟨x₁, hx₁, x₂, hx₂, hdecomp⟩ := exists_orth_decomp K x
  have hproj : orthProjMatrix K *ᵥ x = x₂ := by
    rw [hdecomp, mulVec_add, orthProjMatrix_mulVec_of_mem hx₁,
      orthProjMatrix_mulVec_of_mem_orthComplement hx₂, zero_add]
  rw [hproj, hdecomp, add_sub_cancel_right]
  exact hx₁

theorem orthProjMatrix_mulVec_eq_zero_iff (K : Submodule ℝ (Fin n → ℝ)) (x : Fin n → ℝ) :
    orthProjMatrix K *ᵥ x = 0 ↔ x ∈ K := by
  refine ⟨fun h ↦ ?_, orthProjMatrix_mulVec_of_mem⟩
  have hmem := sub_orthProjMatrix_mulVec_mem K x
  simpa [h] using hmem

@[simp]
theorem orthProjMatrix_mul_self (K : Submodule ℝ (Fin n → ℝ)) :
    orthProjMatrix K * orthProjMatrix K = orthProjMatrix K := by
  ext i j
  have hmul : (orthProjMatrix K * orthProjMatrix K) *ᵥ Pi.single j (1 : ℝ) =
      orthProjMatrix K *ᵥ Pi.single j (1 : ℝ) := by
    rw [← mulVec_mulVec]
    exact orthProjMatrix_mulVec_of_mem_orthComplement
      (orthProjMatrix_mulVec_mem_orthComplement K (Pi.single j (1 : ℝ)))
  have h := congrFun hmul i
  simpa [mulVec_single] using h

theorem dotProduct_orthProjMatrix_mulVec (K : Submodule ℝ (Fin n → ℝ)) (x y : Fin n → ℝ) :
    dotProduct (orthProjMatrix K *ᵥ x) y = dotProduct x (orthProjMatrix K *ᵥ y) := by
  obtain ⟨x₁, hx₁, x₂, hx₂, hx⟩ := exists_orth_decomp K x
  obtain ⟨y₁, hy₁, y₂, hy₂, hy⟩ := exists_orth_decomp K y
  have hpx : orthProjMatrix K *ᵥ x = x₂ := by
    rw [hx, mulVec_add, orthProjMatrix_mulVec_of_mem hx₁,
      orthProjMatrix_mulVec_of_mem_orthComplement hx₂, zero_add]
  have hpy : orthProjMatrix K *ᵥ y = y₂ := by
    rw [hy, mulVec_add, orthProjMatrix_mulVec_of_mem hy₁,
      orthProjMatrix_mulVec_of_mem_orthComplement hy₂, zero_add]
  have h1 : dotProduct x₂ y₁ = 0 := by
    rw [dotProduct_comm]
    exact (mem_orthComplement_iff.mp hx₂) y₁ hy₁
  have h2 : dotProduct x₁ y₂ = 0 := (mem_orthComplement_iff.mp hy₂) x₁ hx₁
  calc dotProduct (orthProjMatrix K *ᵥ x) y
      = dotProduct x₂ (y₁ + y₂) := by rw [hpx, hy]
    _ = dotProduct x₂ y₁ + dotProduct x₂ y₂ := dotProduct_add _ _ _
    _ = dotProduct x₁ y₂ + dotProduct x₂ y₂ := by rw [h1, h2]
    _ = dotProduct (x₁ + x₂) y₂ := (add_dotProduct _ _ _).symm
    _ = dotProduct x (orthProjMatrix K *ᵥ y) := by rw [← hx, ← hpy]

@[simp]
theorem orthProjMatrix_transpose (K : Submodule ℝ (Fin n → ℝ)) :
    (orthProjMatrix K)ᵀ = orthProjMatrix K := by
  ext i j
  have hd := dotProduct_orthProjMatrix_mulVec K (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ))
  have hl : dotProduct (orthProjMatrix K *ᵥ Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ)) =
      orthProjMatrix K j i := by
    simp [mulVec_single, dotProduct, Pi.single_apply]
  have hr : dotProduct (Pi.single i (1 : ℝ)) (orthProjMatrix K *ᵥ Pi.single j (1 : ℝ)) =
      orthProjMatrix K i j := by
    simp [mulVec_single, dotProduct, Pi.single_apply]
  rw [hl, hr] at hd
  simpa [transpose_apply] using hd

theorem orthProjMatrix_span_onesVec (n : ℕ) :
    orthProjMatrix (Submodule.span ℝ {onesVec n}) = centeringProj n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Subsingleton.elim _ _
  ext i j
  have hcol : orthProjMatrix (Submodule.span ℝ {onesVec n}) *ᵥ Pi.single j (1 : ℝ) =
      centeringProj n *ᵥ Pi.single j (1 : ℝ) := by
    let p := orthProjMatrix (Submodule.span ℝ {onesVec n}) *ᵥ Pi.single j (1 : ℝ)
    let q := centeringProj n *ᵥ Pi.single j (1 : ℝ)
    have hpO : p ∈ orthComplement (Submodule.span ℝ {onesVec n}) :=
      orthProjMatrix_mulVec_mem_orthComplement _ _
    have hqO : q ∈ orthComplement (Submodule.span ℝ {onesVec n}) := by
      rw [mem_orthComplement_iff]
      rintro w hw
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
      rw [smul_dotProduct, smul_eq_mul]
      dsimp only [q]
      rw [centeringProj_def, dotProduct_orthProjVec_mulVec, mul_zero]
    have hpK : Pi.single j (1 : ℝ) - p ∈ Submodule.span ℝ {onesVec n} :=
      sub_orthProjMatrix_mulVec_mem _ _
    have hqK : Pi.single j (1 : ℝ) - q ∈ Submodule.span ℝ {onesVec n} := by
      rw [Submodule.mem_span_singleton]
      refine ⟨avgVec (Pi.single j (1 : ℝ)), funext fun k ↦ ?_⟩
      dsimp only [q]
      rw [Pi.sub_apply, centeringProj_mulVec_apply hn]
      simp [onesVec_apply]
    have hdiffK : p - q ∈ Submodule.span ℝ {onesVec n} := by
      simpa using (Submodule.span ℝ {onesVec n}).sub_mem hqK hpK
    have hdiffO : p - q ∈ orthComplement (Submodule.span ℝ {onesVec n}) :=
      (orthComplement _).sub_mem hpO hqO
    exact sub_eq_zero.mp (eq_zero_of_mem_inter_orthComplement hdiffK hdiffO)
  have h := congrFun hcol i
  simpa [mulVec_single] using h

theorem isKernelInvariant_iff_orthProjMatrix_mul {n : ℕ} (s : Seminorm ℝ (Fin n → ℝ))
    (A : Matrix (Fin n) (Fin n) ℝ) :
    IsKernelInvariant s A ↔
      orthProjMatrix (seminormKernel s) * A * orthProjMatrix (seminormKernel s) =
        orthProjMatrix (seminormKernel s) * A := by
  let K := seminormKernel s
  let P := orthProjMatrix K
  refine ⟨fun hinv ↦ ?_, fun heq w hw ↦ ?_⟩
  · ext i j
    let e : Fin n → ℝ := Pi.single j (1 : ℝ)
    have hcol : (P * A * P) *ᵥ e = (P * A) *ᵥ e := by
      have hsub : e - P *ᵥ e ∈ K := sub_orthProjMatrix_mulVec_mem K e
      have hAsub : A *ᵥ (e - P *ᵥ e) ∈ K := hinv _ hsub
      have hPA : P *ᵥ (A *ᵥ e - A *ᵥ (P *ᵥ e)) = 0 := by
        rw [← mulVec_sub]
        exact orthProjMatrix_mulVec_of_mem hAsub
      rw [mulVec_sub] at hPA
      rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
      exact (sub_eq_zero.mp hPA).symm
    have h := congrFun hcol i
    simpa [e, mulVec_single] using h
  · rw [← orthProjMatrix_mulVec_eq_zero_iff]
    have hwP : P *ᵥ w = 0 := orthProjMatrix_mulVec_of_mem hw
    have h1 : P *ᵥ (A *ᵥ w) = (P * A) *ᵥ w := by rw [mulVec_mulVec]
    rw [h1, ← heq, ← mulVec_mulVec, hwP, mulVec_zero]

theorem forall_mem_orthComplement_mulVec_iff {K : Submodule ℝ (Fin n → ℝ)}
    (A : Matrix (Fin n) (Fin n) ℝ) :
    (∀ x ∈ orthComplement K, A *ᵥ x ∈ orthComplement K) ↔ ∀ w ∈ K, Aᵀ *ᵥ w ∈ K := by
  refine ⟨fun hAx w hw ↦ ?_, fun hAT x hx w hw ↦ ?_⟩
  · rw [← orthProjMatrix_mulVec_eq_zero_iff]
    ext i
    have hpi : orthProjMatrix K *ᵥ Pi.single i (1 : ℝ) ∈ orthComplement K :=
      orthProjMatrix_mulVec_mem_orthComplement K _
    have hApx : A *ᵥ (orthProjMatrix K *ᵥ Pi.single i (1 : ℝ)) ∈ orthComplement K := hAx _ hpi
    have hdot := (mem_orthComplement_iff.mp hApx) w hw
    have hdot' : dotProduct (orthProjMatrix K *ᵥ (Aᵀ *ᵥ w)) (Pi.single i (1 : ℝ)) = 0 := by
      calc dotProduct (orthProjMatrix K *ᵥ (Aᵀ *ᵥ w)) (Pi.single i (1 : ℝ))
          = dotProduct (Aᵀ *ᵥ w) (orthProjMatrix K *ᵥ Pi.single i (1 : ℝ)) :=
            dotProduct_orthProjMatrix_mulVec K (Aᵀ *ᵥ w) (Pi.single i 1)
        _ = dotProduct w (A *ᵥ (orthProjMatrix K *ᵥ Pi.single i (1 : ℝ))) := by
            rw [← Matrix.vecMul_transpose, ← dotProduct_mulVec, transpose_transpose]
        _ = 0 := hdot
    simpa [dotProduct, Pi.single_apply] using hdot'
  · have hd := (mem_orthComplement_iff.mp hx) (Aᵀ *ᵥ w) (hAT w hw)
    simpa [← Matrix.vecMul_transpose, ← dotProduct_mulVec] using hd

end OrthProjMatrixAPI

/-! ### 2. Projection lemma, orthogonal quotient normed space, and induced operator norm -/

section NormSeminorm
variable {n : ℕ}

/-- Lemma: $\seminorm{\Pi_\perp x} = \seminorm{x}$ for every $x$. -/
theorem seminorm_orthProjMatrix_mulVec (s : Seminorm ℝ (Fin n → ℝ)) (x : Fin n → ℝ) :
    s (orthProjMatrix (seminormKernel s) *ᵥ x) = s x := by
  have hx : x = (x - orthProjMatrix (seminormKernel s) *ᵥ x) +
      orthProjMatrix (seminormKernel s) *ᵥ x := by ring
  nth_rw 2 [hx]
  exact (seminorm_add_eq_of_mem_kernel (sub_orthProjMatrix_mulVec_mem (seminormKernel s) x)).symm

/-- Conditional vector submultiplicativity: for $x \perp \mathcal{K}$,
$\seminorm{Ax} \le \seminorm{A}\seminorm{x}$. -/
theorem inducedSeminorm_mulVec_le (s : Seminorm ℝ (Fin n → ℝ))
    (A : Matrix (Fin n) (Fin n) ℝ) {x : Fin n → ℝ}
    (hx : x ∈ orthComplement (seminormKernel s)) :
    s (A *ᵥ x) ≤ inducedSeminorm s A * s x := by
  by_cases hsx : s x = 0
  · have hx0 : x = 0 :=
      eq_zero_of_mem_inter_orthComplement (mem_seminormKernel_iff.mpr hsx) hx
    subst hx0
    simp
  · have hsx_pos : 0 < s x := lt_of_le_of_ne (apply_nonneg s x) (Ne.symm hsx)
    let u : Fin n → ℝ := (s x)⁻¹ • x
    have huO : u ∈ orthComplement (seminormKernel s) :=
      (orthComplement (seminormKernel s)).smul_mem _ hx
    have hsu : s u ≤ 1 := by
      change s ((s x)⁻¹ • x) ≤ 1
      rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsx_pos), inv_mul_cancel₀ hsx]
    have hle : s (A *ᵥ u) ≤ inducedSeminorm s A := le_inducedSeminorm huO hsu
    have hAu : s (A *ᵥ u) = (s x)⁻¹ * s (A *ᵥ x) := by
      change s (A *ᵥ ((s x)⁻¹ • x)) = (s x)⁻¹ * s (A *ᵥ x)
      rw [mulVec_smul, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsx_pos)]
    rw [hAu] at hle
    calc s (A *ᵥ x) = s x * ((s x)⁻¹ * s (A *ᵥ x)) := by
          rw [← mul_assoc, mul_inv_cancel₀ hsx, one_mul]
      _ ≤ s x * inducedSeminorm s A := mul_le_mul_of_nonneg_left hle hsx_pos.le
      _ = inducedSeminorm s A * s x := mul_comm _ _

theorem inducedSeminorm_orthProjMatrix_mul (s : Seminorm ℝ (Fin n → ℝ))
    (A : Matrix (Fin n) (Fin n) ℝ) :
    inducedSeminorm s (orthProjMatrix (seminormKernel s) * A) = inducedSeminorm s A := by
  simp only [inducedSeminorm_def]
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq]
  constructor <;> rintro ⟨x, hxO, hxs, rfl⟩ <;> refine ⟨x, hxO, hxs, ?_⟩ <;>
    rw [← mulVec_mulVec, seminorm_orthProjMatrix_mulVec]

/-- The orthogonal complement $\mathcal{K}^\perp$ equipped with the norm restricted from a
seminorm `s` with kernel $\mathcal{K}$ (Remark ). -/
@[ext]
structure OrthSpace {n : ℕ} (s : Seminorm ℝ (Fin n → ℝ)) where
  /-- Ambient vector in $\mathbb{R}^n$. -/
  val : Fin n → ℝ
  /-- Membership in the Euclidean orthogonal complement $\mathcal{K}^\perp$. -/
  mem : val ∈ orthComplement (seminormKernel s)

section OrthSpaceInstances
variable {s : Seminorm ℝ (Fin n → ℝ)}

instance : Zero (OrthSpace s) := ⟨⟨0, (orthComplement (seminormKernel s)).zero_mem⟩⟩
instance : Add (OrthSpace s) :=
  ⟨fun x y ↦ ⟨x.val + y.val, (orthComplement (seminormKernel s)).add_mem x.mem y.mem⟩⟩
instance : Neg (OrthSpace s) :=
  ⟨fun x ↦ ⟨-x.val, (orthComplement (seminormKernel s)).neg_mem x.mem⟩⟩
instance : Sub (OrthSpace s) :=
  ⟨fun x y ↦ ⟨x.val - y.val, (orthComplement (seminormKernel s)).sub_mem x.mem y.mem⟩⟩
instance : SMul ℝ (OrthSpace s) :=
  ⟨fun c x ↦ ⟨c • x.val, (orthComplement (seminormKernel s)).smul_mem c x.mem⟩⟩

instance : AddCommGroup (OrthSpace s) where
  add_assoc _ _ _ := OrthSpace.ext (add_assoc _ _ _)
  zero_add _ := OrthSpace.ext (zero_add _)
  add_zero _ := OrthSpace.ext (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := OrthSpace.ext (neg_add_cancel _)
  add_comm _ _ := OrthSpace.ext (add_comm _ _)

instance : Module ℝ (OrthSpace s) where
  one_smul _ := OrthSpace.ext (one_smul _ _)
  mul_smul _ _ _ := OrthSpace.ext (mul_smul _ _ _)
  smul_zero _ := OrthSpace.ext (smul_zero _)
  smul_add _ _ _ := OrthSpace.ext (smul_add _ _ _)
  add_smul _ _ _ := OrthSpace.ext (add_smul _ _ _)
  zero_smul _ := OrthSpace.ext (zero_smul ℝ _)

noncomputable instance : NormedAddCommGroup (OrthSpace s) :=
  let _ : Norm (OrthSpace s) := ⟨fun x ↦ s x.val⟩
  NormedAddCommGroup.ofCore
    { norm_nonneg := fun x ↦ apply_nonneg s x.val
      norm_smul := fun c x ↦ map_smul_eq_mul s c x.val
      norm_triangle := fun x y ↦ map_add_le_add s x.val y.val
      norm_eq_zero_iff := fun x ↦
        ⟨fun hx ↦ OrthSpace.ext
          (eq_zero_of_mem_inter_orthComplement (mem_seminormKernel_iff.mpr hx) x.mem),
        fun hx ↦ by rw [hx]; exact map_zero s⟩ }

noncomputable instance : NormedSpace ℝ (OrthSpace s) :=
  NormedSpace.ofCore
    { norm_nonneg := fun x ↦ apply_nonneg s x.val
      norm_smul := fun c x ↦ map_smul_eq_mul s c x.val
      norm_triangle := fun x y ↦ map_add_le_add s x.val y.val
      norm_eq_zero_iff := fun x ↦
        ⟨fun hx ↦ OrthSpace.ext
          (eq_zero_of_mem_inter_orthComplement (mem_seminormKernel_iff.mpr hx) x.mem),
        fun hx ↦ by rw [hx]; exact map_zero s⟩ }

@[simp]
theorem norm_orthSpace_eq (x : OrthSpace s) : ‖x‖ = s x.val := by rfl

@[simp]
theorem val_zero_orthSpace : (0 : OrthSpace s).val = 0 := by rfl

@[simp]
theorem val_add_orthSpace (x y : OrthSpace s) : (x + y).val = x.val + y.val := by rfl

@[simp]
theorem val_sub_orthSpace (x y : OrthSpace s) : (x - y).val = x.val - y.val := by rfl

@[simp]
theorem val_smul_orthSpace (c : ℝ) (x : OrthSpace s) : (c • x).val = c • x.val := by rfl

end OrthSpaceInstances

/-- Restriction of $\Pi_\perp A$ as a continuous linear endomorphism on `OrthSpace s`. -/
noncomputable def projRestrictCLM (s : Seminorm ℝ (Fin n → ℝ))
    (A : Matrix (Fin n) (Fin n) ℝ) : OrthSpace s →L[ℝ] OrthSpace s :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨orthProjMatrix (seminormKernel s) *ᵥ (A *ᵥ x.val),
        orthProjMatrix_mulVec_mem_orthComplement _ _⟩
      map_add' := fun x y ↦ OrthSpace.ext (by
        dsimp only
        rw [val_add_orthSpace, mulVec_add, mulVec_add, val_add_orthSpace])
      map_smul' := fun c x ↦ OrthSpace.ext (by
        dsimp only
        rw [val_smul_orthSpace, mulVec_smul, mulVec_smul, RingHom.id_apply, val_smul_orthSpace]) }
    (inducedSeminorm s A)
    (fun x ↦ by
      change s (orthProjMatrix (seminormKernel s) *ᵥ (A *ᵥ x.val)) ≤ inducedSeminorm s A * s x.val
      rw [seminorm_orthProjMatrix_mulVec]
      exact inducedSeminorm_mulVec_le s A x.mem)

@[simp]
theorem projRestrictCLM_apply (s : Seminorm ℝ (Fin n → ℝ)) (A : Matrix (Fin n) (Fin n) ℝ)
    (x : OrthSpace s) :
    (projRestrictCLM s A x).val = orthProjMatrix (seminormKernel s) *ᵥ (A *ᵥ x.val) := by rfl

theorem projRestrictCLM_one (s : Seminorm ℝ (Fin n → ℝ)) :
    projRestrictCLM s 1 = 1 := by
  ext1 x
  apply OrthSpace.ext
  rw [projRestrictCLM_apply, one_mulVec, orthProjMatrix_mulVec_of_mem_orthComplement x.mem]
  rfl

theorem projRestrictCLM_add (s : Seminorm ℝ (Fin n → ℝ)) (A B : Matrix (Fin n) (Fin n) ℝ) :
    projRestrictCLM s (A + B) = projRestrictCLM s A + projRestrictCLM s B := by
  ext1 x
  apply OrthSpace.ext
  rw [projRestrictCLM_apply, add_mulVec, mulVec_add, add_apply,
    val_add_orthSpace, projRestrictCLM_apply, projRestrictCLM_apply]

theorem projRestrictCLM_smul (s : Seminorm ℝ (Fin n → ℝ)) (c : ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    projRestrictCLM s (c • A) = c • projRestrictCLM s A := by
  ext1 x
  apply OrthSpace.ext
  rw [projRestrictCLM_apply, smul_mulVec, mulVec_smul, smul_apply,
    val_smul_orthSpace, projRestrictCLM_apply]

theorem projRestrictCLM_orthProjMatrix_mul (s : Seminorm ℝ (Fin n → ℝ))
    (A : Matrix (Fin n) (Fin n) ℝ) :
    projRestrictCLM s (orthProjMatrix (seminormKernel s) * A) = projRestrictCLM s A := by
  ext1 x
  apply OrthSpace.ext
  rw [projRestrictCLM_apply, projRestrictCLM_apply, ← mulVec_mulVec]
  exact orthProjMatrix_mulVec_of_mem_orthComplement
    (orthProjMatrix_mulVec_mem_orthComplement _ _)

theorem inducedSeminorm_eq_opNorm (s : Seminorm ℝ (Fin n → ℝ)) (A : Matrix (Fin n) (Fin n) ℝ) :
    inducedSeminorm s A = ‖projRestrictCLM s A‖ := by
  refine le_antisymm ?_ ?_
  · obtain ⟨x, hxO, hxs, hmax⟩ := exists_isMaxOn_inducedSeminorm s A
    let y : OrthSpace s := ⟨x, hxO⟩
    have hy_le : ‖y‖ ≤ 1 := hxs
    calc inducedSeminorm s A = s (A *ᵥ x) := hmax
      _ = ‖projRestrictCLM s A y‖ := by
          rw [norm_orthSpace_eq, projRestrictCLM_apply, seminorm_orthProjMatrix_mulVec]
      _ ≤ ‖projRestrictCLM s A‖ * ‖y‖ := (projRestrictCLM s A).le_opNorm y
      _ ≤ ‖projRestrictCLM s A‖ * 1 := mul_le_mul_of_nonneg_left hy_le (norm_nonneg _)
      _ = ‖projRestrictCLM s A‖ := mul_one _
  · refine ContinuousLinearMap.opNorm_le_iff (inducedSeminorm_nonneg s A) |>.mpr fun x ↦ ?_
    rw [norm_orthSpace_eq, norm_orthSpace_eq, projRestrictCLM_apply, seminorm_orthProjMatrix_mulVec]
    exact inducedSeminorm_mulVec_le s A x.mem

theorem nontrivial_orthSpace_of_ne_top {s : Seminorm ℝ (Fin n → ℝ)}
    (hker : seminormKernel s ≠ ⊤) : Nontrivial (OrthSpace s) := by
  have hex : ∃ z : Fin n → ℝ, z ∉ seminormKernel s := by
    by_contra! h
    apply hker
    ext z
    simp [h z]
  obtain ⟨z, hz⟩ := hex
  obtain ⟨z₁, hz₁, z₂, hz₂, hdecomp⟩ := exists_orth_decomp (seminormKernel s) z
  have hz₂0 : z₂ ≠ 0 := by
    rintro rfl
    apply hz
    simpa [hdecomp] using hz₁
  refine ⟨⟨⟨z₂, hz₂⟩, 0, fun h ↦ hz₂0 (congrArg OrthSpace.val h)⟩⟩

/-- Converse direction of Remark : a positive-definite seminorm (norm)
`N` on $\mathcal{K}^\perp$ induces a seminorm on $\mathbb{R}^n$ with kernel $\mathcal{K}$ via
$x \mapsto N(\Pi_\perp x)$. -/
noncomputable def projNormSeminorm (K : Submodule ℝ (Fin n → ℝ))
    (N : Seminorm ℝ (orthComplement K)) : Seminorm ℝ (Fin n → ℝ) where
  toFun x := N ⟨orthProjMatrix K *ᵥ x, orthProjMatrix_mulVec_mem_orthComplement K x⟩
  map_zero' := by
    have h0 : (⟨orthProjMatrix K *ᵥ (0 : Fin n → ℝ),
        orthProjMatrix_mulVec_mem_orthComplement K 0⟩ : orthComplement K) = 0 := by
      ext i; simp
    rw [h0, map_zero]
  add_le' x y := by
    have hadd : (⟨orthProjMatrix K *ᵥ (x + y),
        orthProjMatrix_mulVec_mem_orthComplement K (x + y)⟩ : orthComplement K) =
        ⟨orthProjMatrix K *ᵥ x, orthProjMatrix_mulVec_mem_orthComplement K x⟩ +
          ⟨orthProjMatrix K *ᵥ y, orthProjMatrix_mulVec_mem_orthComplement K y⟩ := by
      ext i; simp [mulVec_add]
    rw [hadd]
    exact map_add_le_add N _ _
  neg' x := by
    have hneg : (⟨orthProjMatrix K *ᵥ (-x),
        orthProjMatrix_mulVec_mem_orthComplement K (-x)⟩ : orthComplement K) =
        -⟨orthProjMatrix K *ᵥ x, orthProjMatrix_mulVec_mem_orthComplement K x⟩ := by
      ext i; simp [mulVec_neg]
    rw [hneg, map_neg_eq_map]
  smul' c x := by
    have hsmul : (⟨orthProjMatrix K *ᵥ (c • x),
        orthProjMatrix_mulVec_mem_orthComplement K (c • x)⟩ : orthComplement K) =
        c • ⟨orthProjMatrix K *ᵥ x, orthProjMatrix_mulVec_mem_orthComplement K x⟩ := by
      ext i; simp [mulVec_smul]
    rw [hsmul, map_smul_eq_mul]

theorem projNormSeminorm_apply (K : Submodule ℝ (Fin n → ℝ))
    (N : Seminorm ℝ (orthComplement K)) (x : Fin n → ℝ) :
    projNormSeminorm K N x =
      N ⟨orthProjMatrix K *ᵥ x, orthProjMatrix_mulVec_mem_orthComplement K x⟩ := by rfl

theorem seminormKernel_projNormSeminorm (K : Submodule ℝ (Fin n → ℝ))
    (N : Seminorm ℝ (orthComplement K)) (hN : ∀ y : orthComplement K, N y = 0 → y = 0) :
    seminormKernel (projNormSeminorm K N) = K := by
  ext x
  rw [mem_seminormKernel_iff, projNormSeminorm_apply, ← orthProjMatrix_mulVec_eq_zero_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hy := hN _ h
    exact congrArg Subtype.val hy
  · have hy : (⟨orthProjMatrix K *ᵥ x, orthProjMatrix_mulVec_mem_orthComplement K x⟩ :
        orthComplement K) = 0 := Subtype.ext h
    rw [hy, map_zero]

end NormSeminorm

/-! ### 3. Projection and distance seminorms (`eq:def-proj`, `eq:def-dist`, `lem:seminorm-props`) -/

section ProjAndDist
variable {n : ℕ}

/-- The $\ell_p$-projection seminorm $\seminorm{x}{\proj, p} = \|\Pi_\perp x\|_p$. -/
noncomputable def projSeminorm (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (K : Submodule ℝ (Fin n → ℝ)) : Seminorm ℝ (Fin n → ℝ) :=
  weightedSeminorm p (orthProjMatrix K)

@[simp]
theorem projSeminorm_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (K : Submodule ℝ (Fin n → ℝ))
    (x : Fin n → ℝ) :
    projSeminorm p K x = ‖WithLp.toLp p (orthProjMatrix K *ᵥ x)‖ := by rfl

theorem projSeminorm_span_onesVec (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) :
    projSeminorm p (Submodule.span ℝ {onesVec n}) = weightedSeminorm p (centeringProj n) := by
  rw [projSeminorm, orthProjMatrix_span_onesVec]

private lemma continuous_toLp_norm (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Continuous fun x : Fin n → ℝ ↦ ‖WithLp.toLp p x‖ :=
  continuous_norm.comp (WithLp.linearEquiv p ℝ (Fin n → ℝ)).symm.continuous_of_finiteDimensional

/-- Existence of a minimizer $u \in \mathcal{K}$ for $\|x - u\|_p$. -/
theorem exists_isMinOn_distSeminorm (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (K : Submodule ℝ (Fin n → ℝ)) (x : Fin n → ℝ) :
    ∃ u ∈ K, ∀ v ∈ K, ‖WithLp.toLp p (x - u)‖ ≤ ‖WithLp.toLp p (x - v)‖ := by
  let S : Set (Fin n → ℝ) :=
    {u : Fin n → ℝ | u ∈ K ∧ ‖WithLp.toLp p (x - u)‖ ≤ ‖WithLp.toLp p x‖}
  have hcont : Continuous fun u : Fin n → ℝ ↦ ‖WithLp.toLp p (x - u)‖ :=
    (continuous_toLp_norm p).comp (continuous_const.sub continuous_id)
  have hclosed : IsClosed S :=
    (Submodule.isClosed_of_finiteDimensional K).inter (isClosed_le hcont continuous_const)
  have hbdd : Bornology.IsBounded S := by
    refine isBounded_iff_forall_norm_le.mpr ⟨‖x‖ + ‖WithLp.toLp p x‖, fun u hu ↦ ?_⟩
    have hpi : ‖x - u‖ ≤ ‖WithLp.toLp p x‖ := by
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro i
      exact (PiLp.norm_apply_le (WithLp.toLp p (x - u)) i).trans hu.2
    calc ‖u‖ = ‖x - (x - u)‖ := by ring_nf
      _ ≤ ‖x‖ + ‖x - u‖ := norm_sub_le _ _
      _ ≤ ‖x‖ + ‖WithLp.toLp p x‖ := add_le_add_right hpi _
  have hcomp : IsCompact S := Metric.isCompact_iff_isClosed_bounded.mpr ⟨hclosed, hbdd⟩
  have h0 : (0 : Fin n → ℝ) ∈ S := ⟨K.zero_mem, by simp⟩
  obtain ⟨u₀, hu₀S, hmin⟩ := hcomp.exists_isMinOn ⟨0, h0⟩ hcont.continuousOn
  refine ⟨u₀, hu₀S.1, fun v hvK ↦ ?_⟩
  by_cases hvS : v ∈ S
  · exact hmin hvS
  · have hlt : ‖WithLp.toLp p x‖ < ‖WithLp.toLp p (x - v)‖ := by
      by_contra! hle
      exact hvS ⟨hvK, hle⟩
    exact (hu₀S.2).trans hlt.le

private noncomputable def distSeminormFun (p : ℝ≥0∞)
    (K : Submodule ℝ (Fin n → ℝ)) (x : Fin n → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ u ∈ K, r = ‖WithLp.toLp p (x - u)‖}

private lemma distSeminormFun_bddBelow (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (K : Submodule ℝ (Fin n → ℝ)) (x : Fin n → ℝ) :
    BddBelow {r : ℝ | ∃ u ∈ K, r = ‖WithLp.toLp p (x - u)‖} :=
  ⟨0, by rintro r ⟨u, _, rfl⟩; exact norm_nonneg _⟩

private lemma exists_distSeminormFun_eq (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (K : Submodule ℝ (Fin n → ℝ)) (x : Fin n → ℝ) :
    ∃ u ∈ K, distSeminormFun p K x = ‖WithLp.toLp p (x - u)‖ := by
  obtain ⟨u, huK, hmin⟩ := exists_isMinOn_distSeminorm p K x
  refine ⟨u, huK, le_antisymm ?_ ?_⟩
  · exact csInf_le (distSeminormFun_bddBelow p K x) ⟨u, huK, rfl⟩
  · refine le_csInf ⟨‖WithLp.toLp p x‖, 0, K.zero_mem, by simp⟩ ?_
    rintro r ⟨v, hvK, rfl⟩
    exact hmin v hvK

/-- The $\ell_p$-distance seminorm $\seminorm{x}{\dist, p} = \min_{u \in \mathcal{K}} \|x -
u\|_p$. -/
noncomputable def distSeminorm (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (K : Submodule ℝ (Fin n → ℝ)) : Seminorm ℝ (Fin n → ℝ) where
  toFun := distSeminormFun p K
  map_zero' := by
    refine le_antisymm
      (csInf_le (distSeminormFun_bddBelow p K 0) ⟨0, K.zero_mem, by simp⟩) ?_
    refine le_csInf ⟨‖WithLp.toLp p (0 : Fin n → ℝ)‖, 0, K.zero_mem, by simp⟩ ?_
    rintro r ⟨u, _, rfl⟩
    exact norm_nonneg _
  add_le' x y := by
    obtain ⟨u, huK, hux⟩ := exists_distSeminormFun_eq p K x
    obtain ⟨v, hvK, hvy⟩ := exists_distSeminormFun_eq p K y
    calc distSeminormFun p K (x + y)
        ≤ ‖WithLp.toLp p ((x + y) - (u + v))‖ :=
          csInf_le (distSeminormFun_bddBelow p K (x + y)) ⟨u + v, K.add_mem huK hvK, rfl⟩
      _ = ‖WithLp.toLp p (x - u) + WithLp.toLp p (y - v)‖ := by
          congr 1; ext i; simp; ring
      _ ≤ ‖WithLp.toLp p (x - u)‖ + ‖WithLp.toLp p (y - v)‖ := norm_add_le _ _
      _ = distSeminormFun p K x + distSeminormFun p K y := by rw [hux, hvy]
  neg' x := by
    refine le_antisymm ?_ ?_
    · obtain ⟨u, huK, hux⟩ := exists_distSeminormFun_eq p K x
      calc distSeminormFun p K (-x)
          ≤ ‖WithLp.toLp p (-x - (-u))‖ :=
            csInf_le (distSeminormFun_bddBelow p K (-x)) ⟨-u, K.neg_mem huK, rfl⟩
        _ = ‖-WithLp.toLp p (x - u)‖ := by congr 1; ext i; simp; ring
        _ = distSeminormFun p K x := by rw [norm_neg, ← hux]
    · obtain ⟨u, huK, hux⟩ := exists_distSeminormFun_eq p K (-x)
      calc distSeminormFun p K x
          ≤ ‖WithLp.toLp p (x - (-u))‖ :=
            csInf_le (distSeminormFun_bddBelow p K x) ⟨-u, K.neg_mem huK, rfl⟩
        _ = ‖-WithLp.toLp p (-x - u)‖ := by congr 1; ext i; simp; ring
        _ = distSeminormFun p K (-x) := by rw [norm_neg, ← hux]
  smul' c x := by
    by_cases hc : c = 0
    · subst hc
      rw [zero_smul, norm_zero, zero_mul]
      refine le_antisymm
        (csInf_le (distSeminormFun_bddBelow p K 0) ⟨0, K.zero_mem, by simp⟩) ?_
      refine le_csInf ⟨‖WithLp.toLp p (0 : Fin n → ℝ)‖, 0, K.zero_mem, by simp⟩ ?_
      rintro r ⟨u, _, rfl⟩
      exact norm_nonneg _
    · refine le_antisymm ?_ ?_
      · obtain ⟨u, huK, hux⟩ := exists_distSeminormFun_eq p K x
        calc distSeminormFun p K (c • x)
            ≤ ‖WithLp.toLp p (c • x - c • u)‖ :=
              csInf_le (distSeminormFun_bddBelow p K (c • x)) ⟨c • u, K.smul_mem c huK, rfl⟩
          _ = ‖c • WithLp.toLp p (x - u)‖ := by congr 1; ext i; simp [mul_sub]
          _ = ‖c‖ * distSeminormFun p K x := by rw [norm_smul, ← hux]
      · obtain ⟨v, hvK, hvcx⟩ := exists_distSeminormFun_eq p K (c • x)
        have hle : distSeminormFun p K x ≤ ‖c⁻¹‖ * distSeminormFun p K (c • x) := by
          calc distSeminormFun p K x
              ≤ ‖WithLp.toLp p (x - c⁻¹ • v)‖ :=
                csInf_le (distSeminormFun_bddBelow p K x) ⟨c⁻¹ • v, K.smul_mem c⁻¹ hvK, rfl⟩
            _ = ‖c⁻¹ • WithLp.toLp p (c • x - v)‖ := by
                congr 1; ext i; simp [mul_sub, inv_mul_cancel_left₀ hc]
            _ = ‖c⁻¹‖ * distSeminormFun p K (c • x) := by rw [norm_smul, ← hvcx]
        have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
        have hmul := mul_le_mul_of_nonneg_left hle hcpos.le
        have hcancel : ‖c‖ * (‖c⁻¹‖ * distSeminormFun p K (c • x)) =
            distSeminormFun p K (c • x) := by
          rw [← mul_assoc, norm_inv, mul_inv_cancel₀ hcpos.ne', one_mul]
        linarith

theorem distSeminorm_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (K : Submodule ℝ (Fin n → ℝ))
    (x : Fin n → ℝ) :
    distSeminorm p K x = sInf {r : ℝ | ∃ u ∈ K, r = ‖WithLp.toLp p (x - u)‖} := by rfl

theorem exists_distSeminorm_eq_norm_sub (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (K : Submodule ℝ (Fin n → ℝ)) (x : Fin n → ℝ) :
    ∃ u ∈ K, distSeminorm p K x = ‖WithLp.toLp p (x - u)‖ :=
  exists_distSeminormFun_eq p K x

theorem distSeminorm_le_norm_sub {p : ℝ≥0∞} [Fact (1 ≤ p)] {K : Submodule ℝ (Fin n → ℝ)}
    {x u : Fin n → ℝ} (hu : u ∈ K) :
    distSeminorm p K x ≤ ‖WithLp.toLp p (x - u)‖ :=
  csInf_le (distSeminormFun_bddBelow p K x) ⟨u, hu, rfl⟩

theorem le_distSeminorm_iff {p : ℝ≥0∞} [Fact (1 ≤ p)] {K : Submodule ℝ (Fin n → ℝ)}
    {x : Fin n → ℝ} {r : ℝ} :
    r ≤ distSeminorm p K x ↔ ∀ u ∈ K, r ≤ ‖WithLp.toLp p (x - u)‖ := by
  refine ⟨fun hr u hu ↦ hr.trans (distSeminorm_le_norm_sub hu), fun h ↦ ?_⟩
  obtain ⟨u, huK, heq⟩ := exists_distSeminorm_eq_norm_sub p K x
  rw [heq]
  exact h u huK

theorem distSeminorm_span_onesVec_eq (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) (x : Fin n → ℝ) :
    distSeminorm p (Submodule.span ℝ {onesVec n}) x =
      sInf {r : ℝ | ∃ α : ℝ, r = ‖WithLp.toLp p (x - α • onesVec n)‖} := by
  rw [distSeminorm_def]
  congr 1
  ext r
  simp [Submodule.mem_span_singleton]

/-- Lemma  part 1 (projection kernel):
$\ker(\seminorm{\cdot}{\proj, p}) = \mathcal{K}$. -/
theorem seminormKernel_projSeminorm (p : ℝ≥0∞) [Fact (1 ≤ p)] (K : Submodule ℝ (Fin n → ℝ)) :
    seminormKernel (projSeminorm p K) = K := by
  ext x
  rw [projSeminorm, mem_seminormKernel_weightedSeminorm_iff, orthProjMatrix_mulVec_eq_zero_iff]

/-- Lemma  part 1 (distance kernel):
$\ker(\seminorm{\cdot}{\dist, p}) = \mathcal{K}$. -/
theorem seminormKernel_distSeminorm (p : ℝ≥0∞) [Fact (1 ≤ p)] (K : Submodule ℝ (Fin n → ℝ)) :
    seminormKernel (distSeminorm p K) = K := by
  ext x
  rw [mem_seminormKernel_iff]
  refine ⟨fun h ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨u, huK, heq⟩ := exists_distSeminorm_eq_norm_sub p K x
    rw [h, eq_comm, norm_eq_zero] at heq
    have hxu : x = u := sub_eq_zero.mp (congrArg WithLp.ofLp heq)
    rwa [hxu]
  · refine le_antisymm ?_ (apply_nonneg _ _)
    have := distSeminorm_le_norm_sub (p := p) (x := x) hx
    simpa using this

/-- Lemma  part 2:
$\seminorm{x}{\dist, p} \le \min\{\|x\|_p, \seminorm{x}{\proj, p}\}$
for all $x \in \mathbb{R}^n$. -/
theorem distSeminorm_le_min_norm_projSeminorm (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (K : Submodule ℝ (Fin n → ℝ)) (x : Fin n → ℝ) :
    distSeminorm p K x ≤ min ‖WithLp.toLp p x‖ (projSeminorm p K x) := by
  refine le_min ?_ ?_
  · have := distSeminorm_le_norm_sub (p := p) (x := x) K.zero_mem
    simpa using this
  · rw [projSeminorm_apply]
    have hmem : x - orthProjMatrix K *ᵥ x ∈ K := sub_orthProjMatrix_mulVec_mem K x
    have := distSeminorm_le_norm_sub (p := p) (x := x) hmem
    simpa [sub_sub_cancel] using this

end ProjAndDist

/-! ### 4. Matrix logarithmic seminorms (`eq:log-norm-limit`) and LMI (`lem:lmi`) -/

section LogSeminormAndLMI
variable {n : ℕ}

/-- The induced matrix logarithmic seminorm $\mu_{\seminorm{\cdot}}(A) =
\lim_{h \to 0^+} \frac{\seminorm{I_n + h A} - 1}{h}$, realized
as the right directional derivative `NormedSpace.normTangentPos` of the operator norm on
`OrthSpace s`. -/
noncomputable def logSeminorm (s : Seminorm ℝ (Fin n → ℝ)) (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  NormedSpace.normTangentPos (1 : OrthSpace s →L[ℝ] OrthSpace s) (projRestrictCLM s A)

theorem logSeminorm_def (s : Seminorm ℝ (Fin n → ℝ)) (A : Matrix (Fin n) (Fin n) ℝ) :
    logSeminorm s A =
      NormedSpace.normTangentPos (1 : OrthSpace s →L[ℝ] OrthSpace s)
        (projRestrictCLM s A) := by rfl

private lemma norm_projRestrictCLM_one_add_smul (s : Seminorm ℝ (Fin n → ℝ))
    (A : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) :
    ‖(1 : OrthSpace s →L[ℝ] OrthSpace s) + h • projRestrictCLM s A‖ =
      inducedSeminorm s (1 + h • A) := by
  rw [inducedSeminorm_eq_opNorm, projRestrictCLM_add, projRestrictCLM_one, projRestrictCLM_smul]

theorem tendsto_logSeminorm {s : Seminorm ℝ (Fin n → ℝ)} (hker : seminormKernel s ≠ ⊤)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    Tendsto (fun h : ℝ ↦ (inducedSeminorm s (1 + h • A) - 1) / h) (𝓝[>] 0)
      (𝓝 (logSeminorm s A)) := by
  have : Nontrivial (OrthSpace s) := nontrivial_orthSpace_of_ne_top hker
  have hid : ‖(1 : OrthSpace s →L[ℝ] OrthSpace s)‖ = 1 := ContinuousLinearMap.norm_id
  simpa [norm_projRestrictCLM_one_add_smul, hid, logSeminorm_def] using
    NormedSpace.tendsto_norm_sub_div_nhdsGT_zero
      (1 : OrthSpace s →L[ℝ] OrthSpace s) (projRestrictCLM s A)

theorem logSeminorm_eq_sInf {s : Seminorm ℝ (Fin n → ℝ)} (hker : seminormKernel s ≠ ⊤)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    logSeminorm s A =
      sInf ((fun h : ℝ ↦ (inducedSeminorm s (1 + h • A) - 1) / h) '' Set.Ioi 0) := by
  have : Nontrivial (OrthSpace s) := nontrivial_orthSpace_of_ne_top hker
  have hid : ‖(1 : OrthSpace s →L[ℝ] OrthSpace s)‖ = 1 := ContinuousLinearMap.norm_id
  simpa [norm_projRestrictCLM_one_add_smul, hid, logSeminorm_def] using
    NormedSpace.normTangentPos_def
      (1 : OrthSpace s →L[ℝ] OrthSpace s) (projRestrictCLM s A)

theorem logSeminorm_le_div {s : Seminorm ℝ (Fin n → ℝ)} (hker : seminormKernel s ≠ ⊤)
    (A : Matrix (Fin n) (Fin n) ℝ) {h : ℝ} (hh : 0 < h) :
    logSeminorm s A ≤ (inducedSeminorm s (1 + h • A) - 1) / h := by
  have : Nontrivial (OrthSpace s) := nontrivial_orthSpace_of_ne_top hker
  have hid : ‖(1 : OrthSpace s →L[ℝ] OrthSpace s)‖ = 1 := ContinuousLinearMap.norm_id
  simpa [norm_projRestrictCLM_one_add_smul, hid, logSeminorm_def] using
    NormedSpace.normTangentPos_le_div
      (1 : OrthSpace s →L[ℝ] OrthSpace s) (projRestrictCLM s A) hh

theorem monotoneOn_inducedSeminorm_sub_div {s : Seminorm ℝ (Fin n → ℝ)}
    (hker : seminormKernel s ≠ ⊤) (A : Matrix (Fin n) (Fin n) ℝ) :
    MonotoneOn (fun h : ℝ ↦ (inducedSeminorm s (1 + h • A) - 1) / h) (Set.Ioi 0) := by
  have : Nontrivial (OrthSpace s) := nontrivial_orthSpace_of_ne_top hker
  have hid : ‖(1 : OrthSpace s →L[ℝ] OrthSpace s)‖ = 1 := ContinuousLinearMap.norm_id
  simpa [norm_projRestrictCLM_one_add_smul, hid] using
    NormedSpace.monotoneOn_norm_add_smul_sub_div
      (1 : OrthSpace s →L[ℝ] OrthSpace s) (projRestrictCLM s A)

theorem logSeminorm_proj_orthProjMatrix (s : Seminorm ℝ (Fin n → ℝ))
    (A : Matrix (Fin n) (Fin n) ℝ) :
    logSeminorm s (orthProjMatrix (seminormKernel s) * A) = logSeminorm s A := by
  rw [logSeminorm_def, logSeminorm_def, projRestrictCLM_orthProjMatrix_mul]

theorem logSeminorm_add_le (s : Seminorm ℝ (Fin n → ℝ)) (A B : Matrix (Fin n) (Fin n) ℝ) :
    logSeminorm s (A + B) ≤ logSeminorm s A + logSeminorm s B := by
  rw [logSeminorm_def, projRestrictCLM_add]
  exact NormedSpace.normTangentPos_add_le _ _ _

theorem logSeminorm_smul_of_nonneg (s : Seminorm ℝ (Fin n → ℝ)) {c : ℝ} (hc : 0 ≤ c)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    logSeminorm s (c • A) = c * logSeminorm s A := by
  rw [logSeminorm_def, projRestrictCLM_smul]
  exact NormedSpace.normTangentPos_smul_right_of_nonneg _ _ hc

theorem logSeminorm_le_inducedSeminorm (s : Seminorm ℝ (Fin n → ℝ))
    (A : Matrix (Fin n) (Fin n) ℝ) :
    logSeminorm s A ≤ inducedSeminorm s A := by
  rw [logSeminorm_def, inducedSeminorm_eq_opNorm]
  exact NormedSpace.normTangentPos_le_norm _ _

theorem logSeminorm_add_smul_one {s : Seminorm ℝ (Fin n → ℝ)} (hker : seminormKernel s ≠ ⊤)
    (a : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    logSeminorm s (a • (1 : Matrix (Fin n) (Fin n) ℝ) + A) = a + logSeminorm s A := by
  have : Nontrivial (OrthSpace s) := nontrivial_orthSpace_of_ne_top hker
  have hid : ‖(1 : OrthSpace s →L[ℝ] OrthSpace s)‖ = 1 := ContinuousLinearMap.norm_id
  rw [logSeminorm_def, projRestrictCLM_add, projRestrictCLM_smul, projRestrictCLM_one,
    NormedSpace.normTangentPos_add_smul_self, hid, mul_one, logSeminorm_def]

/-- Lemma : $\|A\|_2 = \min \{b \ge 0 : A^\top A \preceq b^2 I_n\}$. -/
theorem lpMatrixNorm_two_eq_isLeast (A : Matrix (Fin n) (Fin n) ℝ) :
    IsLeast {b : ℝ | 0 ≤ b ∧ Aᵀ * A ≤ (b ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)}
      (lpMatrixNorm 2 A) := by
  have hlmi : ∀ b : ℝ, 0 ≤ b →
      (Aᵀ * A ≤ (b ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) ↔ lpMatrixNorm 2 A ≤ b) := by
    intro b hb
    have hquad : Aᵀ * A ≤ (b ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) ↔
        ∀ x : Fin n → ℝ, ‖WithLp.toLp 2 (A *ᵥ x)‖ ^ 2 ≤ (b * ‖WithLp.toLp 2 x‖) ^ 2 := by
      rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
      have hH : ((b ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) - Aᵀ * A).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, transpose_sub,
          transpose_smul, transpose_one, transpose_mul, transpose_transpose]
      refine ⟨fun ⟨_, hquad⟩ x ↦ ?_, fun hle ↦ ⟨hH, fun x ↦ ?_⟩⟩
      · have hx := hquad x
        have hATA : dotProduct x ((Aᵀ * A) *ᵥ x) = ‖WithLp.toLp 2 (A *ᵥ x)‖ ^ 2 := by
          rw [norm_toLp_two_sq, ← mulVec_mulVec, dotProduct_mulVec, Matrix.vecMul_transpose]
        simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
          dotProduct_smul, smul_eq_mul, ← norm_toLp_two_sq x, hATA] at hx
        linarith [show (b * ‖WithLp.toLp 2 x‖) ^ 2 = b ^ 2 * ‖WithLp.toLp 2 x‖ ^ 2 from by ring]
      · have hATA : dotProduct x ((Aᵀ * A) *ᵥ x) = ‖WithLp.toLp 2 (A *ᵥ x)‖ ^ 2 := by
          rw [norm_toLp_two_sq, ← mulVec_mulVec, dotProduct_mulVec, Matrix.vecMul_transpose]
        simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
          dotProduct_smul, smul_eq_mul, ← norm_toLp_two_sq x, hATA]
        linarith [hle x, show (b * ‖WithLp.toLp 2 x‖) ^ 2 =
          b ^ 2 * ‖WithLp.toLp 2 x‖ ^ 2 from by ring]
    rw [hquad, lpMatrixNorm_le_iff 2 A hb]
    refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
    · have hx := h x
      have h1 : 0 ≤ ‖WithLp.toLp 2 (A *ᵥ x)‖ := norm_nonneg _
      have h2 : 0 ≤ b * ‖WithLp.toLp 2 x‖ := mul_nonneg hb (norm_nonneg _)
      nlinarith
    · have hx := h x
      have h1 : 0 ≤ ‖WithLp.toLp 2 (A *ᵥ x)‖ := norm_nonneg _
      have h2 : 0 ≤ b * ‖WithLp.toLp 2 x‖ := mul_nonneg hb (norm_nonneg _)
      nlinarith
  refine ⟨⟨lpMatrixNorm_nonneg 2 A, (hlmi _ (lpMatrixNorm_nonneg 2 A)).mpr le_rfl⟩, ?_⟩
  rintro b ⟨hb0, hble⟩
  exact (hlmi b hb0).mp hble

end LogSeminormAndLMI

end Papers.arxiv_2201_03103
