module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tirthankar Bhattacharyya, Sushil Singla,
   "Sequences of operator algebras converging to odd spheres in the quantum Gromov-Hausdorff
   distance", arXiv:2211.04321, https://arxiv.org/abs/2211.04321. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fredholm.CalkinAlgebra
public import PaperLib.Analysis.OperatorSpace.CommutativeCompletelyPositive
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Topology.ContinuousMap.Ordered
public import Papers.arxiv_2211_04321.ToeplitzIrreducibility

import PaperLib.Analysis.CStarAlgebra.Calkin
import Mathlib.Analysis.CStarAlgebra.Hom

/-!
# Boundary Restriction, Radial Extension, and Calkin Symbol Map

Establishes the boundary restriction $*$-homomorphism $C(\overline{B}^{2d}, \mathbb{C})
\to_{\star} C(S^{2d-1}, \mathbb{C})$, the concrete unital positive linear radial extension
$C(S^{2d-1}, \mathbb{C}) \to_{\mathrm{p}} C(\overline{B}^{2d}, \mathbb{C})$, and the Calkin
symbol $*$-homomorphism $\varphi \mapsto [T_{\varphi, \alpha}]$ for the generalized Toeplitz
algebra $\mathcal{T}_\alpha$.

## Main declarations

* `Papers.«arxiv-2211.04321».restrictToUnitSphere`, `sphereRadialExtend`: boundary restriction
  $C(\overline{B}^{2d}, \mathbb{C}) \to_{\star} C(S^{2d-1}, \mathbb{C})$ and unital positive
  linear norm-preserving radial extension $C(S^{2d-1}, \mathbb{C}) \to_{\mathrm{p}}
  C(\overline{B}^{2d}, \mathbb{C})$.
* `Papers.«arxiv-2211.04321».toeplitzBallCalkinHom`: Calkin symbol $*$-homomorphism
  $\varphi \mapsto [T_{\varphi, \alpha}]$.

## Source correspondence

Formalizes `arXiv:2211.04321v2` (`main.tex`):
* Boundary symbol restriction and Calkin homomorphism (`main.tex:119--123`).
* Positive linear radial extension (`main.tex:130`).

## Formalization notes

None. All declarations in this module depend only on standard Lean axioms.
-/

public section
noncomputable section
namespace Papers.arxiv_2211_04321

open Complex ContinuousLinearMap Filter Finset Function Metric Set TopologicalSpace
open scoped CStarAlgebra ComplexOrder Topology

/-! ### 1. Sphere Restriction and Unital Positive Linear Radial Extension (`main.tex:119, 130`) -/

/-- Canonical basepoint $(1, 0, \dots, 0) \in S^{2d-1}$ for $d \ge 1$. -/
def baseSpherePoint {d : ℕ} (hd : 0 < d) : unitSphere d :=
  ⟨EuclideanSpace.single ⟨0, hd⟩ (1 : ℂ), by
    rw [mem_unitSphere_iff, PiLp.norm_single, norm_one]⟩

theorem baseSpherePoint_def {d : ℕ} (hd : 0 < d) :
    (baseSpherePoint hd : EuclideanSpace ℂ (Fin d)) =
      EuclideanSpace.single ⟨0, hd⟩ (1 : ℂ) := by rfl

theorem nonempty_unitSphere {d : ℕ} (hd : 0 < d) : Nonempty (unitSphere d) :=
  ⟨baseSpherePoint hd⟩

instance instNonemptyUnitSphere (d : ℕ) [NeZero d] : Nonempty (unitSphere d) :=
  nonempty_unitSphere (Nat.pos_of_ne_zero (NeZero.ne d))

instance instCompactSpaceUnitSphere (d : ℕ) : CompactSpace (unitSphere d) :=
  isCompact_iff_compactSpace.mp (isCompact_unitSphere d)

/-- Canonical inclusion $S^{2d-1} \hookrightarrow \overline{B}^{2d}$. -/
def unitSphereToClosedBall {d : ℕ} (ζ : unitSphere d) : closedUnitBall d :=
  ⟨ζ.1, unitSphere_subset_closedUnitBall d ζ.2⟩

theorem continuous_unitSphereToClosedBall (d : ℕ) :
    Continuous (unitSphereToClosedBall (d := d)) :=
  continuous_subtype_val.subtype_mk _

@[simp, grind =]
theorem coe_unitSphereToClosedBall {d : ℕ} (ζ : unitSphere d) :
    (unitSphereToClosedBall ζ : EuclideanSpace ℂ (Fin d)) = ζ.1 := by rfl

/-- Restriction map $C(\overline{B}^{2d}, \mathbb{C}) \to_{\star} C(S^{2d-1}, \mathbb{C})$. -/
def restrictToUnitSphere (d : ℕ) : C(closedUnitBall d, ℂ) →⋆ₐ[ℂ] C(unitSphere d, ℂ) where
  toFun φ := φ.comp ⟨unitSphereToClosedBall, continuous_unitSphereToClosedBall d⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

@[simp, grind =]
theorem restrictToUnitSphere_apply (d : ℕ) (φ : C(closedUnitBall d, ℂ)) (ζ : unitSphere d) :
    restrictToUnitSphere d φ ζ = φ (unitSphereToClosedBall ζ) := by rfl

private noncomputable def radialNormProj (d : ℕ) (hd : 0 < d)
    (z : EuclideanSpace ℂ (Fin d)) : unitSphere d :=
  if hz : z = 0 then baseSpherePoint hd
  else ⟨‖z‖⁻¹ • z, by
    rw [mem_unitSphere_iff, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]⟩

private lemma continuousOn_radialNormProj (d : ℕ) (hd : 0 < d) :
    ContinuousOn (radialNormProj d hd) {z : EuclideanSpace ℂ (Fin d) | z ≠ 0} := by
  intro z hz
  have hz' : z ≠ 0 := hz
  have hnhds : ({w : EuclideanSpace ℂ (Fin d) | w ≠ 0} : Set _) ∈ 𝓝 z := isOpen_ne.mem_nhds hz'
  rw [ContinuousWithinAt, Topology.IsEmbedding.subtypeVal.tendsto_nhds_iff]
  have hval : ContinuousAt (fun w : EuclideanSpace ℂ (Fin d) ↦ ‖w‖⁻¹ • w) z :=
    (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hz')).smul continuousAt_id
  have hcongr : ContinuousAt (fun w : EuclideanSpace ℂ (Fin d) ↦ (radialNormProj d hd w :
      EuclideanSpace ℂ (Fin d))) z := by
    refine hval.congr (eventually_of_mem hnhds fun w (hw : w ≠ 0) ↦ ?_)
    simp [radialNormProj, hw]
  exact hcongr.continuousWithinAt

/-- Pointwise radial convex-combination extension of $f \in C(S^{2d-1}, \mathbb{C})$ to
$\overline{B}^{2d}$. -/
def sphereRadialExtendFun {d : ℕ} (hd : 0 < d) (f : C(unitSphere d, ℂ))
    (z : closedUnitBall d) : ℂ :=
  if (z : EuclideanSpace ℂ (Fin d)) = 0 then f (baseSpherePoint hd)
  else (‖(z : EuclideanSpace ℂ (Fin d))‖ : ℂ) * f (radialNormProj d hd z.1) +
    ((1 - ‖(z : EuclideanSpace ℂ (Fin d))‖ : ℝ) : ℂ) * f (baseSpherePoint hd)

private lemma continuous_sphereRadialExtendFun {d : ℕ} (hd : 0 < d) (f : C(unitSphere d, ℂ)) :
    Continuous (sphereRadialExtendFun hd f) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : (z : EuclideanSpace ℂ (Fin d)) = 0
  · rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨min 1 (ε / (2 * (‖f‖ + 1))), lt_min zero_lt_one (div_pos hε (by positivity)), ?_⟩
    intro w hw
    have hw_norm : ‖(w : EuclideanSpace ℂ (Fin d))‖ < min 1 (ε / (2 * (‖f‖ + 1))) := by
      simpa [Subtype.dist_eq, hz, dist_zero_right] using hw
    have hw_lt : ‖(w : EuclideanSpace ℂ (Fin d))‖ < ε / (2 * (‖f‖ + 1)) :=
      hw_norm.trans_le (min_le_right _ _)
    have hz_val : sphereRadialExtendFun hd f z = f (baseSpherePoint hd) := by
      simp [sphereRadialExtendFun, hz]
    rw [dist_eq_norm, hz_val]
    by_cases hw0 : (w : EuclideanSpace ℂ (Fin d)) = 0
    · simp [sphereRadialExtendFun, hw0, hε]
    · simp only [sphereRadialExtendFun, hw0, ↓reduceIte]
      have hdiff :
          ((‖(w : EuclideanSpace ℂ (Fin d))‖ : ℂ) * f (radialNormProj d hd w.1) +
            ((1 - ‖(w : EuclideanSpace ℂ (Fin d))‖ : ℝ) : ℂ) * f (baseSpherePoint hd)) -
            f (baseSpherePoint hd) =
          (‖(w : EuclideanSpace ℂ (Fin d))‖ : ℂ) *
            (f (radialNormProj d hd w.1) - f (baseSpherePoint hd)) := by
        push_cast; ring
      rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
      have hbf : ‖f (radialNormProj d hd w.1) - f (baseSpherePoint hd)‖ ≤ 2 * (‖f‖ + 1) := by
        calc ‖f (radialNormProj d hd w.1) - f (baseSpherePoint hd)‖
            ≤ ‖f (radialNormProj d hd w.1)‖ + ‖f (baseSpherePoint hd)‖ := norm_sub_le _ _
          _ ≤ ‖f‖ + ‖f‖ := add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _)
          _ ≤ 2 * (‖f‖ + 1) := by linarith
      calc ‖(w : EuclideanSpace ℂ (Fin d))‖ *
              ‖f (radialNormProj d hd w.1) - f (baseSpherePoint hd)‖
          ≤ ‖(w : EuclideanSpace ℂ (Fin d))‖ * (2 * (‖f‖ + 1)) :=
            mul_le_mul_of_nonneg_left hbf (norm_nonneg _)
        _ < (ε / (2 * (‖f‖ + 1))) * (2 * (‖f‖ + 1)) :=
            mul_lt_mul_of_pos_right hw_lt (by positivity)
        _ = ε := div_mul_cancel₀ _ (by positivity)
  · have hopen : {w : closedUnitBall d | (w : EuclideanSpace ℂ (Fin d)) ≠ 0} ∈ 𝓝 z :=
      (isOpen_ne.preimage continuous_subtype_val).mem_nhds hz
    have hcont_at : ContinuousAt (fun w : closedUnitBall d ↦
        (‖(w : EuclideanSpace ℂ (Fin d))‖ : ℂ) * f (radialNormProj d hd w.1) +
          ((1 - ‖(w : EuclideanSpace ℂ (Fin d))‖ : ℝ) : ℂ) * f (baseSpherePoint hd)) z := by
      have hproj : ContinuousAt (fun w : closedUnitBall d ↦ radialNormProj d hd w.1) z :=
        ((continuousOn_radialNormProj d hd z.1 hz).continuousAt
          (isOpen_ne.mem_nhds hz)).comp continuous_subtype_val.continuousAt
      refine ContinuousAt.add ?_ ?_
      · exact (Complex.continuous_ofReal.continuousAt.comp
          (continuous_norm.continuousAt.comp continuous_subtype_val.continuousAt)).mul
          (f.continuous.continuousAt.comp hproj)
      · exact (Complex.continuous_ofReal.continuousAt.comp
          (continuousAt_const.sub (continuous_norm.continuousAt.comp
            continuous_subtype_val.continuousAt))).mul continuousAt_const
    refine hcont_at.congr (eventually_of_mem hopen
      fun w (hw : (w : EuclideanSpace ℂ (Fin d)) ≠ 0) ↦ ?_)
    simp [sphereRadialExtendFun, hw]

/-- Unital positive linear continuous extension operator
$C(S^{2d-1}, \mathbb{C}) \to_{\mathrm{p}} C(\overline{B}^{2d}, \mathbb{C})$. -/
def sphereRadialExtend {d : ℕ} (hd : 0 < d) :
    C(unitSphere d, ℂ) →ₚ[ℂ] C(closedUnitBall d, ℂ) where
  toFun f := ⟨sphereRadialExtendFun hd f, continuous_sphereRadialExtendFun hd f⟩
  map_add' f g := by
    ext z
    dsimp [sphereRadialExtendFun]
    split_ifs <;> ring
  map_smul' c f := by
    ext z
    dsimp [sphereRadialExtendFun]
    split_ifs <;> ring
  monotone' f g hfg := by
    rw [ContinuousMap.le_def] at hfg ⊢
    intro z
    have hsub : 0 ≤ g - f := by
      rw [ContinuousMap.le_def]; intro x; simpa using sub_nonneg.mpr (hfg x)
    rw [← sub_nonneg]
    have heq : (⟨sphereRadialExtendFun hd g, continuous_sphereRadialExtendFun hd g⟩ :
        C(closedUnitBall d, ℂ)) z -
        (⟨sphereRadialExtendFun hd f, continuous_sphereRadialExtendFun hd f⟩ :
        C(closedUnitBall d, ℂ)) z = sphereRadialExtendFun hd (g - f) z := by
      dsimp [sphereRadialExtendFun]
      split_ifs <;> ring
    rw [heq]
    dsimp only [sphereRadialExtendFun]
    split_ifs with hz
    · exact ContinuousMap.le_def.mp hsub (baseSpherePoint hd)
    · have hz_norm : 0 ≤ ‖(z : EuclideanSpace ℂ (Fin d))‖ := norm_nonneg _
      have hz1 : 0 ≤ 1 - ‖(z : EuclideanSpace ℂ (Fin d))‖ :=
        sub_nonneg.mpr (mem_closedUnitBall_iff.mp z.2)
      exact add_nonneg
        (mul_nonneg (Complex.zero_le_real.mpr hz_norm)
          (ContinuousMap.le_def.mp hsub (radialNormProj d hd z.1)))
        (mul_nonneg (Complex.zero_le_real.mpr hz1)
          (ContinuousMap.le_def.mp hsub (baseSpherePoint hd)))

@[simp, grind =]
theorem sphereRadialExtend_apply {d : ℕ} (hd : 0 < d) (f : C(unitSphere d, ℂ))
    (z : closedUnitBall d) :
    sphereRadialExtend hd f z = sphereRadialExtendFun hd f z := by rfl

@[simp, grind =]
theorem sphereRadialExtend_one {d : ℕ} (hd : 0 < d) :
    sphereRadialExtend hd (1 : C(unitSphere d, ℂ)) = 1 := by
  ext z
  rw [sphereRadialExtend_apply]
  dsimp only [sphereRadialExtendFun]
  split_ifs
  · rfl
  · simp only [ContinuousMap.one_apply, mul_one]; push_cast; ring

@[simp, grind =]
theorem sphereRadialExtend_star {d : ℕ} (hd : 0 < d) (f : C(unitSphere d, ℂ)) :
    sphereRadialExtend hd (star f) = star (sphereRadialExtend hd f) := by
  ext z
  rw [ContinuousMap.star_apply, sphereRadialExtend_apply, sphereRadialExtend_apply]
  dsimp only [sphereRadialExtendFun]
  split_ifs <;> simp

@[simp, grind =]
theorem restrictToUnitSphere_sphereRadialExtend {d : ℕ} (hd : 0 < d)
    (f : C(unitSphere d, ℂ)) :
    restrictToUnitSphere d (sphereRadialExtend hd f) = f := by
  ext ζ
  have hζ_norm : ‖(ζ : EuclideanSpace ℂ (Fin d))‖ = 1 := mem_unitSphere_iff.mp ζ.2
  have hζ_ne : (ζ : EuclideanSpace ℂ (Fin d)) ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hζ_norm; norm_num at hζ_norm
  have hproj : radialNormProj d hd ζ.1 = ζ := by
    apply Subtype.ext; simp [radialNormProj, hζ_ne, hζ_norm]
  rw [restrictToUnitSphere_apply, sphereRadialExtend_apply]
  simp [sphereRadialExtendFun, unitSphereToClosedBall, hζ_ne, hζ_norm, hproj]

theorem restrictToUnitSphere_surjective {d : ℕ} (hd : 0 < d) :
    Function.Surjective (restrictToUnitSphere d) := fun f ↦
  ⟨sphereRadialExtend hd f, restrictToUnitSphere_sphereRadialExtend hd f⟩

theorem norm_sphereRadialExtend_le {d : ℕ} (hd : 0 < d) (f : C(unitSphere d, ℂ)) :
    ‖sphereRadialExtend hd f‖ ≤ ‖f‖ := by
  rw [ContinuousMap.norm_le _ (norm_nonneg f)]
  intro z
  rw [sphereRadialExtend_apply]
  dsimp only [sphereRadialExtendFun]
  split_ifs with hz
  · exact f.norm_coe_le_norm _
  · have hz_norm : 0 ≤ ‖(z : EuclideanSpace ℂ (Fin d))‖ := norm_nonneg _
    have hz1 : 0 ≤ 1 - ‖(z : EuclideanSpace ℂ (Fin d))‖ :=
      sub_nonneg.mpr (mem_closedUnitBall_iff.mp z.2)
    calc ‖(‖(z : EuclideanSpace ℂ (Fin d))‖ : ℂ) * f (radialNormProj d hd z.1) +
            ((1 - ‖(z : EuclideanSpace ℂ (Fin d))‖ : ℝ) : ℂ) * f (baseSpherePoint hd)‖
        ≤ ‖(‖(z : EuclideanSpace ℂ (Fin d))‖ : ℂ) * f (radialNormProj d hd z.1)‖ +
            ‖((1 - ‖(z : EuclideanSpace ℂ (Fin d))‖ : ℝ) : ℂ) * f (baseSpherePoint hd)‖ :=
          norm_add_le _ _
      _ = ‖(z : EuclideanSpace ℂ (Fin d))‖ * ‖f (radialNormProj d hd z.1)‖ +
            (1 - ‖(z : EuclideanSpace ℂ (Fin d))‖) * ‖f (baseSpherePoint hd)‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg hz_norm, Real.norm_of_nonneg hz1]
      _ ≤ ‖(z : EuclideanSpace ℂ (Fin d))‖ * ‖f‖ +
            (1 - ‖(z : EuclideanSpace ℂ (Fin d))‖) * ‖f‖ :=
          add_le_add (mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) hz_norm)
            (mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) hz1)
      _ = ‖f‖ := by ring

theorem norm_sphereRadialExtend_eq {d : ℕ} (hd : 0 < d) (f : C(unitSphere d, ℂ)) :
    ‖sphereRadialExtend hd f‖ = ‖f‖ := by
  refine le_antisymm (norm_sphereRadialExtend_le hd f) ?_
  rw [ContinuousMap.norm_le _ (norm_nonneg _)]
  intro ζ
  calc ‖f ζ‖ = ‖(sphereRadialExtend hd f) (unitSphereToClosedBall ζ)‖ := by
          rw [← restrictToUnitSphere_apply, restrictToUnitSphere_sphereRadialExtend]
    _ ≤ ‖sphereRadialExtend hd f‖ := (sphereRadialExtend hd f).norm_coe_le_norm _

/-! ### 2. Calkin Symbol $*$-Homomorphism on $C(\overline{B}^{2d}, \mathbb{C})$
(`main.tex:119--123`) -/

/-- Continuity of the Calkin quotient $*$-homomorphism on any complex Hilbert space. -/
theorem continuous_calkinStarAlgHom (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] : Continuous (calkinStarAlgHom H) := by
  refine LipschitzWith.continuous (K := 1) ?_
  rw [lipschitzWith_iff_dist_le_mul]
  intro S T
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, ← map_sub,
    calkinStarAlgHom_apply, norm_calkinMk]
  exact essentialNorm_le_opNorm _

private lemma calkinStarAlgHom_commute_of_isCompact {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {S T : H →L[ℂ] H}
    (h : IsCompactOperator (S * T - T * S)) :
    Commute (calkinStarAlgHom H S) (calkinStarAlgHom H T) := by
  rw [commute_iff_eq, ← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub,
    calkinStarAlgHom_apply, calkinMk_eq_zero_iff]
  exact h

private lemma calkinStarAlgHom_commute_antiWick {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {d : ℕ} (f g : Fin d → (H →L[ℂ] H))
    (a b : Fin d → ℕ) (x : CalkinAlgebra ℂ H)
    (hf : ∀ i, Commute (star (calkinStarAlgHom H (f i))) x)
    (hg : ∀ i, Commute (calkinStarAlgHom H (g i)) x) :
    Commute (calkinStarAlgHom H ((List.ofFn fun i ↦ star (f i) ^ b i).prod *
      (List.ofFn fun j ↦ g j ^ a j).prod)) x := by
  rw [map_mul, map_list_prod, map_list_prod]
  refine Commute.mul_left (Commute.list_prod_left _ _ fun y hy ↦ ?_)
    (Commute.list_prod_left _ _ fun y hy ↦ ?_)
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
    rw [map_pow, map_star]
    exact (hf i).pow_left (b i)
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
    rw [map_pow]
    exact (hg i).pow_left (a i)

private lemma commute_of_antiWick {B : Type*} [CStarAlgebra B] {d : ℕ}
    (F : C(closedUnitBall d, ℂ) → B) (hF_cont : Continuous F)
    (hF_zero : F 0 = 0) (hF_add : ∀ φ ψ, F (φ + ψ) = F φ + F ψ)
    (hF_smul : ∀ (c : ℂ) φ, F (c • φ) = c • F φ) (x : B)
    (hanti : ∀ a b : Fin d → ℕ,
      Commute (F ((∏ i : Fin d, star (coordSymbol d i) ^ b i) *
        ∏ j : Fin d, coordSymbol d j ^ a j)) x)
    (φ : C(closedUnitBall d, ℂ)) : Commute (F φ) x := by
  let Cset : Set C(closedUnitBall d, ℂ) := {ψ | Commute (F ψ) x}
  have hC_closed : IsClosed Cset :=
    isClosed_eq (hF_cont.mul continuous_const) (continuous_const.mul hF_cont)
  have hsub : (coordStarSubalgebra d : Set C(closedUnitBall d, ℂ)) ⊆ Cset := by
    intro g hg
    change g ∈ (coordStarSubalgebra d).toSubmodule at hg
    rw [coordStarSubalgebra_toSubmodule_eq_span] at hg
    refine Submodule.span_induction (p := fun u _ ↦ Commute (F u) x)
      (fun u hu ↦ ?_) (by change Commute (F 0) x; rw [hF_zero]; exact Commute.zero_left x)
      (fun u v _ _ ihu ihv ↦ by change Commute (F (u + v)) x; rw [hF_add]; exact ihu.add_left ihv)
      (fun c u _ ihu ↦ by change Commute (F (c • u)) x; rw [hF_smul]; exact ihu.smul_left c) hg
    obtain ⟨a, b, rfl⟩ := hu
    exact hanti a b
  have hcl : closure (coordStarSubalgebra d : Set C(closedUnitBall d, ℂ)) = Set.univ := by
    rw [← StarSubalgebra.topologicalClosure_coe, topologicalClosure_coordStarSubalgebra]
    simp
  have h0 := closure_minimal hsub hC_closed
  rw [hcl] at h0
  exact h0 (Set.mem_univ φ)

private lemma mul_of_coordSymbol_comm {B : Type*} [CStarAlgebra B] {d : ℕ}
    (F : C(closedUnitBall d, ℂ) → B) (hF_cont : Continuous F)
    (hF_zero : F 0 = 0) (hF_add : ∀ φ ψ, F (φ + ψ) = F φ + F ψ)
    (hF_smul : ∀ (c : ℂ) φ, F (c • φ) = c • F φ)
    (hF_one : F 1 = 1) (hF_star : ∀ φ, F (star φ) = star (F φ))
    (hmul_coord : ∀ φ (j : Fin d), F (φ * coordSymbol d j) = F φ * F (coordSymbol d j))
    (hcomm_coord : ∀ (j : Fin d) φ, Commute (F φ) (F (coordSymbol d j)))
    (φ ψ : C(closedUnitBall d, ℂ)) : F (φ * ψ) = F φ * F ψ := by
  let M : StarSubalgebra ℂ C(closedUnitBall d, ℂ) :=
    { carrier := {ψ | ∀ φ, F (φ * ψ) = F φ * F ψ ∧ F (ψ * φ) = F ψ * F φ}
      mul_mem' := fun {ψ₁ ψ₂} h₁ h₂ φ ↦ ⟨by
        rw [← mul_assoc, (h₂ (φ * ψ₁)).1, (h₁ φ).1, mul_assoc, ← (h₂ ψ₁).1], by
        rw [mul_assoc, (h₁ (ψ₂ * φ)).2, (h₂ φ).2, ← mul_assoc, ← (h₁ ψ₂).2]⟩
      one_mem' := fun φ ↦ ⟨by simp [hF_one], by simp [hF_one]⟩
      add_mem' := fun {ψ₁ ψ₂} h₁ h₂ φ ↦ ⟨by
        rw [mul_add, hF_add, hF_add, mul_add, (h₁ φ).1, (h₂ φ).1], by
        rw [add_mul, hF_add, hF_add, add_mul, (h₁ φ).2, (h₂ φ).2]⟩
      zero_mem' := fun φ ↦ ⟨by simp [hF_zero], by simp [hF_zero]⟩
      algebraMap_mem' := fun c φ ↦ ⟨by
        rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, hF_smul, hF_smul, hF_one,
          mul_smul_comm, mul_one], by
        rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, hF_smul, hF_smul, hF_one,
          smul_mul_assoc, one_mul]⟩
      star_mem' := fun {ψ} hψ φ ↦ ⟨by
        apply star_injective
        rw [star_mul, ← hF_star, ← hF_star, ← hF_star, star_mul, star_star]
        exact (hψ (star φ)).2, by
        apply star_injective
        rw [star_mul, ← hF_star, ← hF_star, ← hF_star, star_mul, star_star]
        exact (hψ (star φ)).1⟩ }
  have hadj : coordStarSubalgebra d ≤ M := by
    rw [coordStarSubalgebra_def, StarAlgebra.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩ φ
    exact ⟨hmul_coord φ j, by rw [mul_comm, hmul_coord φ j, (hcomm_coord j φ).eq]⟩
  have hM_eq : (M : Set C(closedUnitBall d, ℂ)) =
      ⋂ φ : C(closedUnitBall d, ℂ),
        {ψ | F (φ * ψ) = F φ * F ψ} ∩ {ψ | F (ψ * φ) = F ψ * F φ} := by
    ext ψ
    simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_inter_iff, Set.mem_ofPred]
    rfl
  have hM_closed : IsClosed (M : Set C(closedUnitBall d, ℂ)) := by
    rw [hM_eq]
    refine isClosed_iInter fun φ ↦ IsClosed.inter ?_ ?_
    · exact isClosed_eq (hF_cont.comp (continuous_const.mul continuous_id))
        (continuous_const.mul hF_cont)
    · exact isClosed_eq (hF_cont.comp (continuous_id.mul continuous_const))
        (hF_cont.mul continuous_const)
  have htop : (⊤ : StarSubalgebra ℂ C(closedUnitBall d, ℂ)) ≤ M := by
    rw [← topologicalClosure_coordStarSubalgebra d]
    exact StarSubalgebra.topologicalClosure_minimal hadj hM_closed
  exact (htop (Set.mem_univ ψ) φ).1

private def calkinSymbolStarAlgHom {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {d : ℕ}
    (T : C(closedUnitBall d, ℂ) →L[ℂ] (H →L[ℂ] H))
    (hone : T 1 = 1) (hstar : ∀ φ, T (star φ) = star (T φ))
    (hmul_coord : ∀ φ (j : Fin d), T (φ * coordSymbol d j) = T φ * T (coordSymbol d j))
    (hanti : ∀ (a b : Fin d → ℕ) (j : Fin d),
      Commute (calkinStarAlgHom H (T ((∏ i : Fin d, star (coordSymbol d i) ^ b i) *
        ∏ k : Fin d, coordSymbol d k ^ a k))) (calkinStarAlgHom H (T (coordSymbol d j)))) :
    C(closedUnitBall d, ℂ) →⋆ₐ[ℂ] CalkinAlgebra ℂ H :=
  let F : C(closedUnitBall d, ℂ) → CalkinAlgebra ℂ H := fun φ ↦ calkinStarAlgHom H (T φ)
  have hF_cont : Continuous F := (continuous_calkinStarAlgHom H).comp T.continuous
  have hF_zero : F 0 = 0 := by dsimp only [F]; rw [map_zero, map_zero]
  have hF_add : ∀ φ ψ, F (φ + ψ) = F φ + F ψ := fun φ ψ ↦ by
    dsimp only [F]; rw [map_add, map_add]
  have hF_smul : ∀ (c : ℂ) φ, F (c • φ) = c • F φ := fun c φ ↦ by
    dsimp only [F]; rw [map_smul, map_smul]
  have hF_one : F 1 = 1 := by dsimp only [F]; rw [hone, map_one]
  have hF_star : ∀ φ, F (star φ) = star (F φ) := fun φ ↦ by
    dsimp only [F]; rw [hstar, map_star]
  have hcomm : ∀ (j : Fin d) φ, Commute (F φ) (F (coordSymbol d j)) := fun j φ ↦
    commute_of_antiWick F hF_cont hF_zero hF_add hF_smul _ (fun a b ↦ hanti a b j) φ
  { toFun := F
    map_one' := hF_one
    map_mul' := fun φ ψ ↦
      mul_of_coordSymbol_comm F hF_cont hF_zero hF_add hF_smul hF_one hF_star
        (fun g j ↦ by dsimp only [F]; rw [hmul_coord g j, map_mul]) hcomm φ ψ
    map_zero' := hF_zero
    map_add' := hF_add
    commutes' := fun c ↦ by
      dsimp only [F]
      rw [Algebra.algebraMap_eq_smul_one, map_smul, hone, map_smul, map_one,
        Algebra.algebraMap_eq_smul_one]
    map_star' := hF_star }

/-- Unital $*$-homomorphism $C(\overline{B}^{2d}, \mathbb{C}) \to_{\star}
\mathcal{C}(\mathcal{H}_\alpha)$ sending $\varphi$ to the Calkin coset of
$T_{\varphi, \alpha}$. -/
def toeplitzBallCalkinHom {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α) :
    C(closedUnitBall d, ℂ) →⋆ₐ[ℂ] CalkinAlgebra ℂ (weightedBergmanSpace d α) :=
  calkinSymbolStarAlgHom (toeplitzCLM hd hdα)
    (by rw [toeplitzCLM_apply, toeplitzOp_one])
    (fun φ ↦ by rw [toeplitzCLM_apply, toeplitzCLM_apply, ← star_toeplitzOp])
    (fun φ j ↦ by
      simp only [toeplitzCLM_apply]
      exact toeplitzOp_mul_of_differentiableOn hd hdα φ
        (differentiableOn_closedUnitBallExtend_coordSymbol d j))
    (fun a b j ↦ by
      simp only [toeplitzCLM_apply]
      rw [toeplitzOp_antiWick_monomial hd hdα a b]
      refine calkinStarAlgHom_commute_antiWick _ _ a b _ (fun i ↦ ?_) (fun i ↦ ?_)
      · rw [← map_star]
        exact calkinStarAlgHom_commute_of_isCompact
          (isCompactOperator_commutator_coordSymbol hd hdα i j)
      · exact calkinStarAlgHom_commute_of_isCompact (by
          rw [(commute_toeplitzOp_coordSymbol hd hdα i j).eq, sub_self]
          exact isCompactOperator_zero))

theorem toeplitzBallCalkinHom_eq_calkinStarAlgHom {d : ℕ} (hd : 0 < d) {α : ℝ}
    (hdα : (d : ℝ) ≤ α) (φ : C(closedUnitBall d, ℂ)) :
    toeplitzBallCalkinHom hd hdα φ =
      calkinStarAlgHom (weightedBergmanSpace d α) (toeplitzOp hd hdα φ) := by
  change calkinStarAlgHom (weightedBergmanSpace d α) (toeplitzCLM hd hdα φ) = _
  rw [toeplitzCLM_apply]

@[simp, grind =]
theorem toeplitzBallCalkinHom_apply {d : ℕ} (hd : 0 < d) {α : ℝ} (hdα : (d : ℝ) ≤ α)
    (φ : C(closedUnitBall d, ℂ)) :
    toeplitzBallCalkinHom hd hdα φ =
      calkinMk ℂ (weightedBergmanSpace d α) (toeplitzOp hd hdα φ) := by
  rw [toeplitzBallCalkinHom_eq_calkinStarAlgHom, calkinStarAlgHom_apply]

end Papers.arxiv_2211_04321
