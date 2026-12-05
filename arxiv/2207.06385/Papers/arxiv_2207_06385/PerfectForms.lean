module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alar Leibak, Christian Porter, Cong Ling,
   "Unit Reducible Fields and Perfect Unary Forms", arXiv:2207.06385,
   https://arxiv.org/abs/2207.06385, DOI: https://doi.org/10.5802/jtnb.1267. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_06385.UnaryForms
public import Mathlib.Data.List.TFAE
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Trace.Basic
import Mathlib.Tactic.TFAE

/-!
# Perfect Unary Forms, Homothety Classes, and Convex Combinations

Let $K$ be a totally real algebraic number field. A totally positive element $a \in K_{>>0}$
defines a **perfect unary form** if it is uniquely determined among totally positive elements by
its arithmetic minimum $\mu(a)$ and its set of minimal vectors $\mathcal{M}(a)$. Equivalently,
$\{x^2 \mid x \in \mathcal{M}(a)\}$ spans $K$ over $\mathbb{Q}$. Perfect unary forms are studied
up to positive rational homotheties and squared-unit equivalence (`UnaryHomothetyEquiv`), and the
number of equivalence classes is denoted $n_K = \mathrm{perfectUnaryClassCount}\, K$.

## Main declarations

- `Papers.arxiv_2207_06385.IsPerfectUnary`,
  `Papers.arxiv_2207_06385.isPerfectUnary_tfae`,
  `Papers.arxiv_2207_06385.isPerfectUnary_one_iff`: three-way characterization of perfect unary
  forms and imperfection of `1` whenever `[K : ℚ] > 1`.
- `Papers.arxiv_2207_06385.UnaryHomothetyEquiv`,
  `Papers.arxiv_2207_06385.PerfectUnaryClass`,
  `Papers.arxiv_2207_06385.perfectUnaryClassCount`,
  `Papers.arxiv_2207_06385.perfectUnaryClassCount_eq_of_algEquiv`,
  `Papers.arxiv_2207_06385.perfectUnaryClassCount_rat`: homothety classes, isomorphism invariance,
  class-counting helpers, and $n_{\mathbb{Q}} = 1$.
- `Papers.arxiv_2207_06385.homothetyInvariant`,
  `Papers.arxiv_2207_06385.homothetyInvariant_eq_of_unaryHomothetyEquiv`: the normalized
  homothety invariant $\mu(a)^{[K:\mathbb{Q}]} / \mathrm{Nm}_{K/\mathbb{Q}}(a)$.
- `Papers.arxiv_2207_06385.unaryMin_convex_comb`,
  `Papers.arxiv_2207_06385.minimalVectors_convex_comb`: behavior of $\mu$ and $\mathcal{M}$
  along convex segments sharing a minimal vector.

## Source correspondence

- `main.tex` (`arXiv:2207.06385`): Section 1 (p. 3) and
  Section 4 (p. 11, imperfection of $x^2$ when $[K : \mathbb{Q}] > 1$).

## Formalization Notes

None.
-/

public section

open NumberField Module
open scoped NumberField

namespace Papers.arxiv_2207_06385

section PerfectUnaryForms

section WithFieldPerfect

variable {K : Type*} [Field K] [NumberField K]

/-- A totally positive element `a : K` defines a **perfect unary form** if it is uniquely
determined among totally positive elements by its minimum `unaryMin a` and its set of minimal
vectors `minimalVectors a`. -/
def IsPerfectUnary (a : K) : Prop :=
  IsTotallyPositive a ∧
    ∀ b : K, IsTotallyPositive b → unaryMin b = unaryMin a →
      minimalVectors b = minimalVectors a → b = a

/-- Definitional characterization of `IsPerfectUnary`. -/
theorem isPerfectUnary_iff (a : K) :
    IsPerfectUnary a ↔ IsTotallyPositive a ∧
      ∀ b : K, IsTotallyPositive b → unaryMin b = unaryMin a →
        minimalVectors b = minimalVectors a → b = a :=
  Iff.rfl

private theorem half_le_add_rat_mul_of_abs_le {x y : ℝ} {ε : ℚ} (hε : 0 ≤ ε)
    (hle : (ε : ℝ) * |y| ≤ (1 / 2 : ℝ) * x) :
    ((1 / 2 : ℚ) : ℝ) * x ≤ x + (ε : ℝ) * y := by
  have hbound : -((1 / 2 : ℝ) * x) ≤ (ε : ℝ) * y := (neg_le_neg hle).trans (by
    rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_abs_le y) (Rat.cast_nonneg.mpr hε))
  push_cast; linarith

private theorem exists_rat_perturbation_minimalVectors [IsTotallyReal K] {a ψ : K}
    (ha : IsTotallyPositive a) (hψ : ∀ x ∈ minimalVectors a, unaryTrace ψ (x : K) = 0) :
    ∃ ε : ℚ, 0 < ε ∧ IsTotallyPositive (a + (ε : K) * ψ) ∧
      unaryMin (a + (ε : K) * ψ) = unaryMin a ∧
      minimalVectors (a + (ε : K) * ψ) = minimalVectors a := by
  classical
  obtain ⟨σ₀⟩ := IsTotallyReal.nonempty_ringHom_real (K := K)
  have hne_emb : (Finset.univ : Finset (K →+* ℝ)).Nonempty := ⟨σ₀, Finset.mem_univ σ₀⟩
  let m : ℝ := Finset.univ.inf' hne_emb (fun σ : K →+* ℝ ↦ σ a / (2 * (|σ ψ| + 1)))
  have hm_pos : 0 < m :=
    (Finset.lt_inf'_iff hne_emb).mpr fun σ _ ↦ div_pos (ha.pos_of_ringHom_real σ) (by positivity)
  obtain ⟨ε₀, hε₀_pos, hε₀_lt⟩ := exists_rat_btwn hm_pos
  have hε₀_qpos : (0 : ℚ) < ε₀ := Rat.cast_pos.mp hε₀_pos
  have hfin2 : {x : 𝓞 K | x ≠ 0 ∧ unaryTrace a (x : K) ≤ 2 * unaryMin a}.Finite :=
    (finite_ringOfIntegers_unaryTrace_le ha (2 * unaryMin a)).subset fun _ hx ↦ hx.2
  let T : Finset (𝓞 K) := hfin2.toFinset.filter (fun x ↦ x ∉ minimalVectors a)
  let ratio : 𝓞 K → ℚ := fun x ↦ if unaryTrace ψ (x : K) < 0 then
    (unaryTrace a (x : K) - unaryMin a) / (-2 * unaryTrace ψ (x : K)) else ε₀
  let εSet : Finset ℚ := insert ε₀ (T.image ratio)
  let ε : ℚ := εSet.min' (Finset.insert_nonempty _ _)
  have hε_pos : 0 < ε := (Finset.lt_min'_iff _ _).mpr fun r hr ↦ by
    rcases Finset.mem_insert.mp hr with rfl | hrT
    · exact hε₀_qpos
    · obtain ⟨x, hxT, rfl⟩ := Finset.mem_image.mp hrT
      dsimp only [ratio]; split_ifs with hψneg
      · have hx_mem := (Set.Finite.mem_toFinset hfin2).mp (Finset.mem_filter.mp hxT).1
        exact div_pos (sub_pos.mpr (lt_of_le_of_ne (unaryMin_le ha hx_mem.1)
          (Ne.symm ((mem_minimalVectors_iff a x).not.mp (Finset.mem_filter.mp hxT).2))))
          (by linarith)
      · exact hε₀_qpos
  have hε_real_half : ∀ σ : K →+* ℝ, (ε : ℝ) * |σ ψ| ≤ (1 / 2 : ℝ) * σ a := fun σ ↦ by
    have hε_le_m : (ε : ℝ) ≤ m :=
      (Rat.cast_le.mpr (Finset.min'_le _ _ (Finset.mem_insert_self _ _))).trans hε₀_lt.le
    have hmul := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (|σ ψ| + 1))).mp
      (hε_le_m.trans (Finset.inf'_le _ (Finset.mem_univ σ)))
    have h1 : (ε : ℝ) * |σ ψ| ≤ (ε : ℝ) * (|σ ψ| + 1) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (Rat.cast_nonneg.mpr hε_pos.le)
    linarith
  let b : K := a + (ε : K) * ψ
  have hb_pos : IsTotallyPositive b := isTotallyPositive_iff_forall_ringHom_real.mpr fun σ ↦ by
    have hle := half_le_add_rat_mul_of_abs_le hε_pos.le (hε_real_half σ)
    have hσb : σ b = σ a + (ε : ℝ) * σ ψ := by simp [b, map_add, map_mul, map_ratCast]
    have hpos : (0 : ℝ) < ((1 / 2 : ℚ) : ℝ) * σ a :=
      mul_pos (by norm_num) (ha.pos_of_ringHom_real σ)
    linarith
  have hb_half : ∀ x : K, (1 / 2 : ℚ) * unaryTrace a x ≤ unaryTrace b x := fun x ↦ by
    rw [← Rat.cast_le (K := ℝ), Rat.cast_mul, unaryTrace_eq_sum_real, unaryTrace_eq_sum_real,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun σ _ ↦ ?_
    have hσb : σ b = σ a + (ε : ℝ) * σ ψ := by simp [b, map_add, map_mul, map_ratCast]
    have hcoeff := hσb ▸ half_le_add_rat_mul_of_abs_le hε_pos.le (hε_real_half σ)
    calc ((1 / 2 : ℚ) : ℝ) * (σ a * (σ x) ^ 2) = (((1 / 2 : ℚ) : ℝ) * σ a) * (σ x) ^ 2 := by ring
      _ ≤ σ b * (σ x) ^ 2 := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
  have hb_eq_min : ∀ x ∈ minimalVectors a, unaryTrace b (x : K) = unaryMin a := fun x hx ↦ by
    simpa [b, hψ x hx] using hx
  have hb_gt_min : ∀ x : 𝓞 K, x ≠ 0 → x ∉ minimalVectors a → unaryMin a < unaryTrace b (x : K) :=
    fun x hxne hxnot ↦ by
      by_cases hx2 : unaryTrace a (x : K) ≤ 2 * unaryMin a
      · have hε_le : ε ≤ ratio x := Finset.min'_le εSet (ratio x) (Finset.mem_insert.mpr (Or.inr
          (Finset.mem_image_of_mem ratio (Finset.mem_filter.mpr
            ⟨(Set.Finite.mem_toFinset hfin2).mpr ⟨hxne, hx2⟩, hxnot⟩))))
        have hgt := lt_of_le_of_ne (unaryMin_le ha hxne)
          (Ne.symm ((mem_minimalVectors_iff a x).not.mp hxnot))
        simp only [b, unaryTrace_add_left, unaryTrace_ratCast_mul_left]
        by_cases hψneg : unaryTrace ψ (x : K) < 0
        · have hratio : ratio x =
              (unaryTrace a (x : K) - unaryMin a) / (-2 * unaryTrace ψ (x : K)) := by
            simp [ratio, hψneg]
          rw [hratio, le_div_iff₀ (by linarith)] at hε_le; linarith
        · linarith [mul_nonneg hε_pos.le (not_lt.mp hψneg)]
      · linarith [lt_of_not_ge hx2, hb_half (x : K)]
  obtain ⟨x₀, hx₀⟩ := nonempty_minimalVectors ha
  have hleast_b : IsLeast {q : ℚ | ∃ x : 𝓞 K, x ≠ 0 ∧ unaryTrace b (x : K) = q} (unaryMin a) :=
    ⟨⟨x₀, ne_zero_of_mem_minimalVectors ha hx₀, hb_eq_min x₀ hx₀⟩, by
      rintro q ⟨x, hxne, rfl⟩
      by_cases hxmem : x ∈ minimalVectors a
      · exact (hb_eq_min x hxmem).ge
      · exact (hb_gt_min x hxne hxmem).le⟩
  have hmin_b : unaryMin b = unaryMin a := (unaryMin_isLeast hb_pos).unique hleast_b
  refine ⟨ε, hε_pos, hb_pos, hmin_b, ?_⟩
  ext x; rw [mem_minimalVectors_iff, hmin_b]
  refine ⟨fun hbx ↦ ?_, hb_eq_min x⟩
  by_contra hxnot
  by_cases hx0 : x = 0
  · subst hx0; rw [RingOfIntegers.coe_eq_algebraMap, map_zero, unaryTrace_zero_right] at hbx
    exact (unaryMin_pos ha).ne hbx
  · exact (hb_gt_min x hx0 hxnot).ne' hbx

/-- **Three-way characterization of perfect unary forms** over a totally real number field:
0. `IsPerfectUnary a`;
1. `a` is totally positive and uniquely determined by `unaryTrace b x = unaryMin a` for
   `x ∈ minimalVectors a`;
2. `a` is totally positive and `{x^2 | x ∈ minimalVectors a}` spans `K` over `ℚ`. -/
theorem isPerfectUnary_tfae [IsTotallyReal K] (a : K) :
    [ IsPerfectUnary a,
      IsTotallyPositive a ∧ ∀ b : K, (∀ x ∈ minimalVectors a, unaryTrace b (x : K) = unaryMin a) →
        b = a,
      IsTotallyPositive a ∧
        Submodule.span ℚ ((fun x : 𝓞 K ↦ (x : K) ^ 2) '' minimalVectors a) = ⊤ ].TFAE := by
  tfae_have 3 → 2 := by
    rintro ⟨ha, hspan⟩
    refine ⟨ha, fun b hb ↦ sub_eq_zero.mp ((traceForm_nondegenerate ℚ K).1 (b - a) fun y ↦ ?_)⟩
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ h1 h2 ↦ by rw [map_add, h1, h2, add_zero])
      (fun q _ _ h1 ↦ by rw [map_smul, h1, smul_zero]) (hspan ▸ Submodule.mem_top : y ∈ _)
    rintro _ ⟨x, hx, rfl⟩
    rw [Algebra.traceForm_apply, sub_mul, map_sub, ← unaryTrace_def, ← unaryTrace_def]
    exact sub_eq_zero.mpr ((hb x hx).trans ((mem_minimalVectors_iff a x).mp hx).symm)
  tfae_have 2 → 1 := fun ⟨ha, huniq⟩ ↦
    ⟨ha, fun b _ hmin hvec ↦ huniq b fun x hx ↦
      ((mem_minimalVectors_iff b x).mp (hvec ▸ hx)).trans hmin⟩
  tfae_have 1 → 3 := by
    rintro ⟨ha, hperf⟩
    refine ⟨ha, ?_⟩; by_contra hne
    let S : Submodule ℚ K :=
      Submodule.span ℚ ((fun x : 𝓞 K ↦ (x : K) ^ 2) '' minimalVectors a)
    obtain ⟨φ, hφne, hφS⟩ :=
      Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr hne) inferInstance
    let hnondeg := traceForm_nondegenerate ℚ K
    let ψ : K := ((Algebra.traceForm ℚ K).toDual hnondeg).symm φ
    have hψne : ψ ≠ 0 := fun h0 ↦ hφne (by
      have := congrArg ((Algebra.traceForm ℚ K).toDual hnondeg) h0; simpa [ψ] using this)
    have hψ_vanish : ∀ x ∈ minimalVectors a, unaryTrace ψ (x : K) = 0 := fun x hx ↦ by
      have hmap := Submodule.mem_map_of_mem (f := φ) (Submodule.subset_span ⟨x, hx, rfl⟩ : _ ∈ S)
      rw [hφS, Submodule.mem_bot] at hmap
      rw [unaryTrace_def, ← Algebra.traceForm_apply]
      dsimp only [ψ]; rwa [LinearMap.BilinForm.apply_toDual_symm_apply]
    obtain ⟨ε, hε_pos, hb_pos, hmin_b, hvec_b⟩ :=
      exists_rat_perturbation_minimalVectors ha hψ_vanish
    have hmul0 : (ε : K) * ψ = 0 :=
      add_left_cancel (a := a) (by simpa using hperf _ hb_pos hmin_b hvec_b)
    exact (mul_eq_zero.mp hmul0).elim (fun h ↦ hε_pos.ne' (Rat.cast_eq_zero.mp h)) hψne
  tfae_finish

/-- Characterization of `IsPerfectUnary` via linear uniqueness from minimal-vector traces. -/
theorem isPerfectUnary_iff_forall_trace_eq [IsTotallyReal K] (a : K) :
    IsPerfectUnary a ↔ IsTotallyPositive a ∧
      ∀ b : K, (∀ x ∈ minimalVectors a, unaryTrace b (x : K) = unaryMin a) → b = a :=
  (isPerfectUnary_tfae a).out 1 2

/-- Characterization of `IsPerfectUnary` via spanning of squared minimal vectors. -/
theorem isPerfectUnary_iff_span_sq_eq_top [IsTotallyReal K] (a : K) :
    IsPerfectUnary a ↔ IsTotallyPositive a ∧
      Submodule.span ℚ ((fun x : 𝓞 K ↦ (x : K) ^ 2) '' minimalVectors a) = ⊤ :=
  (isPerfectUnary_tfae a).out 1 3

/-- Positive rational scaling preserves `IsPerfectUnary`. -/
theorem IsPerfectUnary.ratCast_mul {a : K} (ha : IsPerfectUnary a) {q : ℚ} (hq : 0 < q) :
    IsPerfectUnary ((q : K) * a) := by
  refine ⟨(isTotallyPositive_ratCast hq).mul ha.1, fun b hb hmin hvec ↦ ?_⟩
  have hqinv : 0 < q⁻¹ := inv_pos.mpr hq
  have heq := ha.2 (((q⁻¹ : ℚ) : K) * b) ((isTotallyPositive_ratCast hqinv).mul hb)
    (by rw [unaryMin_ratCast_mul hqinv, hmin, unaryMin_ratCast_mul hq, ← mul_assoc,
      inv_mul_cancel₀ hq.ne', one_mul])
    (by rw [minimalVectors_ratCast_mul hqinv, hvec, minimalVectors_ratCast_mul hq])
  calc b = (q : K) * (((q⁻¹ : ℚ) : K) * b) := by
        rw [← mul_assoc, ← Rat.cast_mul, mul_inv_cancel₀ hq.ne', Rat.cast_one, one_mul]
    _ = (q : K) * a := by rw [heq]

/-- Twisting by a unit square preserves `IsPerfectUnary`. -/
theorem IsPerfectUnary.mul_unit_sq {a : K} (ha : IsPerfectUnary a) (u : (𝓞 K)ˣ) :
    IsPerfectUnary (a * ((u : 𝓞 K) : K) ^ 2) := by
  refine ⟨ha.1.mul (isTotallyPositive_sq
    (RingOfIntegers.coe_ne_zero_iff.mpr (Units.ne_zero u))), fun b hb hmin hvec ↦ ?_⟩
  let b' : K := b * (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) ^ 2
  have hb' : IsTotallyPositive b' :=
    hb.mul (isTotallyPositive_sq (RingOfIntegers.coe_ne_zero_iff.mpr (Units.ne_zero u⁻¹)))
  have hvec' : minimalVectors b' = minimalVectors a := by
    ext x; rw [mem_minimalVectors_mul_unit_sq_iff]
    have h1 : ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * x ∈ minimalVectors b ↔
        ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * x ∈ minimalVectors (a * ((u : 𝓞 K) : K) ^ 2) := by rw [hvec]
    rw [h1, mem_minimalVectors_mul_unit_sq_iff, ← mul_assoc, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, one_mul]
  have heq : b' = a := ha.2 b' hb' (by rw [unaryMin_mul_unit_sq, hmin, unaryMin_mul_unit_sq]) hvec'
  have hu : (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) * ((u : 𝓞 K) : K) = 1 := by
    rw [RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap, ← map_mul,
      ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
  calc b = b' * ((u : 𝓞 K) : K) ^ 2 := by
        dsimp only [b']; rw [mul_assoc, ← mul_pow, hu, one_pow, mul_one]
    _ = a * ((u : 𝓞 K) : K) ^ 2 := by rw [heq]

/-- A `ℚ`-algebra equivalence preserves `IsPerfectUnary`. -/
theorem isPerfectUnary_map_algEquiv {L : Type*} [Field L] [NumberField L] (e : K ≃ₐ[ℚ] L)
    {a : K} (ha : IsPerfectUnary a) : IsPerfectUnary (e a) := by
  refine ⟨ha.1.map e.toRingHom, fun b hb hmin hvec ↦ ?_⟩
  let oe : 𝓞 K ≃+* 𝓞 L := RingOfIntegers.mapRingEquiv e.toRingEquiv
  have hmin_ea : unaryMin (e a) = unaryMin a := unaryMin_algEquiv e a
  have hmin' : unaryMin (e.symm b) = unaryMin a := by
    rw [unaryMin_algEquiv, ← e.symm_apply_apply a, unaryMin_algEquiv]; exact hmin
  have hvec' : minimalVectors (e.symm b) = minimalVectors a := by
    ext x; rw [mem_minimalVectors_iff, mem_minimalVectors_iff]
    have hcoe : ((oe x : 𝓞 L) : L) = e (x : K) := rfl
    have h1 : unaryTrace (e.symm b) (x : K) = unaryTrace b ((oe x : 𝓞 L) : L) := by
      rw [hcoe, ← unaryTrace_algEquiv e, e.apply_symm_apply]
    have h2 : unaryTrace a (x : K) = unaryTrace (e a) ((oe x : 𝓞 L) : L) := by
      rw [hcoe, unaryTrace_algEquiv]
    rw [h1, h2, hmin']
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · have hmem : oe x ∈ minimalVectors b := by
        rw [mem_minimalVectors_iff, hmin, hmin_ea]; exact hx
      rw [hvec] at hmem; exact ((mem_minimalVectors_iff (e a) (oe x)).mp hmem).trans hmin_ea
    · have hmem : oe x ∈ minimalVectors (e a) :=
        (mem_minimalVectors_iff (e a) (oe x)).mpr (hx.trans hmin_ea.symm)
      rw [← hvec] at hmem
      exact ((mem_minimalVectors_iff b (oe x)).mp hmem).trans (hmin.trans hmin_ea)
  exact (e.apply_symm_apply b).symm.trans (congrArg e (ha.2 (e.symm b) (hb.map e.symm.toRingHom)
    hmin' hvec'))

/-- In a totally real number field `K`, the base form `x^2` (defined by `1 : K`) is perfect if
and only if `Module.finrank ℚ K = 1`. -/
theorem isPerfectUnary_one_iff [IsTotallyReal K] :
    IsPerfectUnary (1 : K) ↔ Module.finrank ℚ K = 1 := by
  rw [isPerfectUnary_iff_span_sq_eq_top, minimalVectors_one]
  have himg : ((fun x : 𝓞 K ↦ (x : K) ^ 2) '' {1, -1}) = {(1 : K)} := by
    ext y; simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨by rintro ⟨x, rfl | rfl, rfl⟩ <;> simp, fun h ↦ ⟨1, Or.inl rfl, by simp [h]⟩⟩
  rw [himg]
  refine ⟨fun ⟨_, htop⟩ ↦ le_antisymm ?_ Module.finrank_pos, fun hrk ↦ ⟨isTotallyPositive_one, ?_⟩⟩
  · rw [← finrank_top ℚ K, ← htop]
    exact (finrank_span_singleton (one_ne_zero : (1 : K) ≠ 0)).le
  · exact Submodule.eq_top_of_finrank_eq (by
      rw [finrank_span_singleton (one_ne_zero : (1 : K) ≠ 0), hrk])

end WithFieldPerfect

section HomothetyEquiv

variable {K : Type*} [Field K] [CharZero K]

/-- Equivalence of unary forms up to positive rational homothety and unit-square transformation:
`b = q * a * u^2` for some rational `q > 0` and `u : (𝓞 K)ˣ`. -/
def UnaryHomothetyEquiv (a b : K) : Prop :=
  ∃ (q : ℚ) (u : (𝓞 K)ˣ), 0 < q ∧ b = (q : K) * a * ((u : 𝓞 K) : K) ^ 2

omit [CharZero K] in
/-- Definitional characterization of `UnaryHomothetyEquiv`. -/
theorem unaryHomothetyEquiv_iff (a b : K) :
    UnaryHomothetyEquiv a b ↔
      ∃ (q : ℚ) (u : (𝓞 K)ˣ), 0 < q ∧ b = (q : K) * a * ((u : 𝓞 K) : K) ^ 2 :=
  (Iff.rfl)

omit [CharZero K] in
/-- Reflexivity of `UnaryHomothetyEquiv`. -/
theorem unaryHomothetyEquiv_refl (a : K) : UnaryHomothetyEquiv a a := ⟨1, 1, one_pos, by simp⟩

/-- Symmetry of `UnaryHomothetyEquiv`. -/
theorem unaryHomothetyEquiv_symm {a b : K} (h : UnaryHomothetyEquiv a b) :
    UnaryHomothetyEquiv b a := by
  obtain ⟨q, u, hq, rfl⟩ := h
  refine ⟨q⁻¹, u⁻¹, inv_pos.mpr hq, ?_⟩
  have hu : ((u : 𝓞 K) : K) * (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) = 1 := by
    rw [RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap, ← map_mul,
      ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  calc a = ((q⁻¹ * q : ℚ) : K) * a * (((u : 𝓞 K) : K) * (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K)) ^ 2 := by
        rw [inv_mul_cancel₀ hq.ne', hu, Rat.cast_one, one_pow, one_mul, mul_one]
    _ = ((q⁻¹ : ℚ) : K) * ((q : K) * a * ((u : 𝓞 K) : K) ^ 2) *
          (((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) ^ 2 := by rw [Rat.cast_mul, mul_pow]; ring

/-- Transitivity of `UnaryHomothetyEquiv`. -/
theorem unaryHomothetyEquiv_trans {a b c : K} (hab : UnaryHomothetyEquiv a b)
    (hbc : UnaryHomothetyEquiv b c) : UnaryHomothetyEquiv a c := by
  obtain ⟨q₁, u₁, hq₁, rfl⟩ := hab
  obtain ⟨q₂, u₂, hq₂, rfl⟩ := hbc
  refine ⟨q₂ * q₁, u₁ * u₂, mul_pos hq₂ hq₁, ?_⟩
  have hu : (((u₁ * u₂ : (𝓞 K)ˣ) : 𝓞 K) : K) = ((u₁ : 𝓞 K) : K) * ((u₂ : 𝓞 K) : K) := by
    rw [Units.val_mul, RingOfIntegers.coe_eq_algebraMap, map_mul,
      RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap]
  rw [hu, mul_pow, Rat.cast_mul]; ring

end HomothetyEquiv

/-- The setoid of `UnaryHomothetyEquiv` on perfect unary forms `{a : K // IsPerfectUnary a}`. -/
def perfectUnarySetoid (K : Type*) [Field K] [NumberField K] :
    Setoid {a : K // IsPerfectUnary a} where
  r a b := UnaryHomothetyEquiv a.1 b.1
  iseqv := ⟨fun a ↦ unaryHomothetyEquiv_refl a.1,
    fun h ↦ unaryHomothetyEquiv_symm h,
    fun h1 h2 ↦ unaryHomothetyEquiv_trans h1 h2⟩

/-- The type of $\mathrm{GL}_1(\mathcal{O}_K)$-homothety classes of perfect unary forms over
`K`. -/
def PerfectUnaryClass (K : Type*) [Field K] [NumberField K] : Type _ :=
  Quotient (perfectUnarySetoid K)

/-- The number $n_K$ of homothety classes of perfect unary forms over `K`. -/
noncomputable def perfectUnaryClassCount (K : Type*) [Field K] [NumberField K] : ℕ :=
  Nat.card (PerfectUnaryClass K)

/-- Definitional unfolding lemma for `perfectUnaryClassCount`. -/
theorem perfectUnaryClassCount_def (K : Type*) [Field K] [NumberField K] :
    perfectUnaryClassCount K = Nat.card (PerfectUnaryClass K) := (rfl)

/-- Constructor for `PerfectUnaryClass K` from a perfect unary form `a : K`. -/
def PerfectUnaryClass.mk {K : Type*} [Field K] [NumberField K] (a : K) (ha : IsPerfectUnary a) :
    PerfectUnaryClass K :=
  Quotient.mk (perfectUnarySetoid K) ⟨a, ha⟩

@[simp]
theorem PerfectUnaryClass.mk_eq_iff {K : Type*} [Field K] [NumberField K] {a b : K}
    (ha : IsPerfectUnary a) (hb : IsPerfectUnary b) :
    PerfectUnaryClass.mk a ha = PerfectUnaryClass.mk b hb ↔ UnaryHomothetyEquiv a b :=
  Quotient.eq (r := perfectUnarySetoid K)

/-- Every class in `PerfectUnaryClass K` has a representative `a : K` with `IsPerfectUnary a`. -/
theorem PerfectUnaryClass.exists_rep {K : Type*} [Field K] [NumberField K]
    (c : PerfectUnaryClass K) : ∃ (a : K) (ha : IsPerfectUnary a), c = PerfectUnaryClass.mk a ha :=
  Quotient.inductionOn c fun ⟨a, ha⟩ ↦ ⟨a, ha, rfl⟩

/-- If every perfect unary form is homothety-equivalent to `a`, then
`perfectUnaryClassCount K = 1`. -/
theorem perfectUnaryClassCount_eq_one_of_forall {K : Type*} [Field K] [NumberField K] {a : K}
    (ha : IsPerfectUnary a) (hall : ∀ b : K, IsPerfectUnary b → UnaryHomothetyEquiv a b) :
    perfectUnaryClassCount K = 1 := by
  have hne : Nonempty (PerfectUnaryClass K) := ⟨PerfectUnaryClass.mk a ha⟩
  have hsub : Subsingleton (PerfectUnaryClass K) := ⟨fun c₁ c₂ ↦ by
    obtain ⟨b₁, hb₁, rfl⟩ := c₁.exists_rep
    obtain ⟨b₂, hb₂, rfl⟩ := c₂.exists_rep
    rw [PerfectUnaryClass.mk_eq_iff]
    exact unaryHomothetyEquiv_trans (unaryHomothetyEquiv_symm (hall b₁ hb₁)) (hall b₂ hb₂)⟩
  exact Nat.card_unique

/-- If `a` and `b` are inequivalent perfect unary forms and every perfect unary form is equivalent
to `a` or `b`, then `perfectUnaryClassCount K = 2`. -/
theorem perfectUnaryClassCount_eq_two_of_forall {K : Type*} [Field K] [NumberField K] {a b : K}
    (ha : IsPerfectUnary a) (hb : IsPerfectUnary b) (hne : ¬ UnaryHomothetyEquiv a b)
    (hall : ∀ c : K, IsPerfectUnary c → UnaryHomothetyEquiv c a ∨ UnaryHomothetyEquiv c b) :
    perfectUnaryClassCount K = 2 := by
  classical
  let e : Bool ≃ PerfectUnaryClass K :=
    { toFun := fun t ↦ cond t (PerfectUnaryClass.mk a ha) (PerfectUnaryClass.mk b hb)
      invFun := fun q ↦ decide (∃ c, ∃ hc : IsPerfectUnary c,
        q = PerfectUnaryClass.mk c hc ∧ UnaryHomothetyEquiv c a)
      left_inv := fun t ↦ by
        cases t
        · simp only [Bool.cond_false, decide_eq_false_iff_not]
          rintro ⟨c, hc, hbc, hca⟩
          exact hne (unaryHomothetyEquiv_symm
            (unaryHomothetyEquiv_trans ((PerfectUnaryClass.mk_eq_iff hb hc).mp hbc) hca))
        · simp only [Bool.cond_true, decide_eq_true_eq]
          exact ⟨a, ha, rfl, unaryHomothetyEquiv_refl a⟩
      right_inv := fun q ↦ by
        obtain ⟨c, hc, rfl⟩ := q.exists_rep
        dsimp only
        by_cases hca : ∃ c', ∃ hc' : IsPerfectUnary c',
            PerfectUnaryClass.mk c hc = PerfectUnaryClass.mk c' hc' ∧ UnaryHomothetyEquiv c' a
        · rw [decide_eq_true hca, Bool.cond_true, PerfectUnaryClass.mk_eq_iff]
          obtain ⟨c', hc', hcc', hc'a⟩ := hca
          exact unaryHomothetyEquiv_symm
            (unaryHomothetyEquiv_trans ((PerfectUnaryClass.mk_eq_iff hc hc').mp hcc') hc'a)
        · rw [decide_eq_false hca, Bool.cond_false, PerfectUnaryClass.mk_eq_iff]
          rcases hall c hc with hca' | hcb'
          · exact absurd ⟨c, hc, rfl, hca'⟩ hca
          · exact unaryHomothetyEquiv_symm hcb' }
  rw [perfectUnaryClassCount_def, ← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- If `m > k > 0` perfect unary forms are pairwise not homothety-equivalent, then
`perfectUnaryClassCount K ≠ k`. -/
theorem perfectUnaryClassCount_ne_of_pairwise_not_equiv {K : Type*} [Field K] [NumberField K]
    {m k : ℕ} (hk : k ≠ 0) (hkm : k < m) (f : Fin m → K) (hf : ∀ i, IsPerfectUnary (f i))
    (hne : Pairwise fun i j ↦ ¬ UnaryHomothetyEquiv (f i) (f j)) :
    perfectUnaryClassCount K ≠ k := by
  intro heq
  rw [perfectUnaryClassCount_def] at heq
  have hfin : Finite (PerfectUnaryClass K) := Nat.finite_of_card_ne_zero (heq ▸ hk)
  have hinj : Function.Injective (fun i : Fin m ↦ PerfectUnaryClass.mk (f i) (hf i)) := by
    intro i j hij
    by_contra hijne
    exact hne hijne ((PerfectUnaryClass.mk_eq_iff (hf i) (hf j)).mp hij)
  have hle : m ≤ Nat.card (PerfectUnaryClass K) := by
    simpa [Nat.card_fin] using Nat.card_le_card_of_injective _ hinj
  omega

private theorem unaryHomothetyEquiv_map_algEquiv {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] (e : K ≃ₐ[ℚ] L) {x y : K} (h : UnaryHomothetyEquiv x y) :
    UnaryHomothetyEquiv (e x) (e y) := by
  obtain ⟨q, u, hq, hxy⟩ := h
  let oe : (𝓞 K)ˣ ≃* (𝓞 L)ˣ :=
    Units.mapEquiv (RingOfIntegers.mapRingEquiv e.toRingEquiv).toMulEquiv
  refine ⟨q, oe u, hq, ?_⟩
  change e y = (q : L) * e x * (e ((u : 𝓞 K) : K)) ^ 2
  rw [hxy, map_mul, map_mul, map_pow, map_ratCast]

/-- The number of perfect unary classes is invariant under `ℚ`-algebra isomorphism
`K ≃ₐ[ℚ] L`. -/
theorem perfectUnaryClassCount_eq_of_algEquiv {K L : Type*} [Field K] [NumberField K] [Field L]
    [NumberField L] (e : K ≃ₐ[ℚ] L) :
    perfectUnaryClassCount K = perfectUnaryClassCount L := by
  let qEquiv : PerfectUnaryClass K ≃ PerfectUnaryClass L :=
    { toFun := Quotient.map (fun a ↦ ⟨e a.1, isPerfectUnary_map_algEquiv e a.2⟩)
        fun _ _ h ↦ unaryHomothetyEquiv_map_algEquiv e h
      invFun := Quotient.map (fun b ↦ ⟨e.symm b.1, isPerfectUnary_map_algEquiv e.symm b.2⟩)
        fun _ _ h ↦ unaryHomothetyEquiv_map_algEquiv e.symm h
      left_inv := Quotient.ind fun a ↦ Quotient.sound (by
        change UnaryHomothetyEquiv (e.symm (e a.1)) a.1
        rw [e.symm_apply_apply]; exact unaryHomothetyEquiv_refl _)
      right_inv := Quotient.ind fun b ↦ Quotient.sound (by
        change UnaryHomothetyEquiv (e (e.symm b.1)) b.1
        rw [e.apply_symm_apply]; exact unaryHomothetyEquiv_refl _) }
  exact Nat.card_congr qEquiv

/-- Over `ℚ`, there is a unique homothety class of perfect unary forms:
`perfectUnaryClassCount ℚ = 1`. -/
theorem perfectUnaryClassCount_rat : perfectUnaryClassCount ℚ = 1 := by
  refine perfectUnaryClassCount_eq_one_of_forall
    (isPerfectUnary_one_iff.mpr (Module.finrank_self ℚ)) fun b hb ↦ ?_
  have hbR : (0 : ℝ) < (b : ℝ) := hb.1.pos_of_ringHom_real (Rat.castHom ℝ)
  have hbq : 0 < b := by exact_mod_cast hbR
  exact ⟨b, 1, hbq, by simp⟩

section HomothetyAndConvex

variable {K : Type*} [Field K] [NumberField K]

/-- The homothety invariant $\mu(a)^{[K : \mathbb{Q}]} / \mathrm{Nm}_{K/\mathbb{Q}}(a)$ of a
unary form `a : K`. -/
noncomputable def homothetyInvariant (a : K) : ℚ :=
  unaryMin a ^ Module.finrank ℚ K / Algebra.norm ℚ a

/-- Definitional unfolding lemma for `homothetyInvariant`. -/
theorem homothetyInvariant_def (a : K) :
    homothetyInvariant a = unaryMin a ^ Module.finrank ℚ K / Algebra.norm ℚ a := (rfl)

/-- For a totally positive `a : K` in a totally real number field `K`,
`0 < homothetyInvariant a`. -/
theorem homothetyInvariant_pos [IsTotallyReal K] {a : K} (ha : IsTotallyPositive a) :
    0 < homothetyInvariant a := by
  obtain ⟨σ⟩ := IsTotallyReal.nonempty_ringHom_real (K := K)
  exact div_pos (pow_pos (unaryMin_pos ha) _)
    (norm_pos_of_isTotallyPositive (ha.ne_zero_of_ringHom_real σ) ha)

/-- `homothetyInvariant` is preserved by `UnaryHomothetyEquiv`. -/
theorem homothetyInvariant_eq_of_unaryHomothetyEquiv {a b : K} (h : UnaryHomothetyEquiv a b) :
    homothetyInvariant b = homothetyInvariant a := by
  obtain ⟨q, u, hq, rfl⟩ := h
  have hmin : unaryMin ((q : K) * a * ((u : 𝓞 K) : K) ^ 2) = q * unaryMin a := by
    rw [unaryMin_mul_unit_sq, unaryMin_ratCast_mul hq]
  have hu_norm : (Algebra.norm ℚ ((u : 𝓞 K) : K)) ^ 2 = 1 := by
    rcases Int.isUnit_iff.mp ((Units.isUnit u).map (Algebra.norm ℤ)) with h1 | hm1
    · rw [← Algebra.coe_norm_int, h1]; norm_num
    · rw [← Algebra.coe_norm_int, hm1]; norm_num
  have hnorm : Algebra.norm ℚ ((q : K) * a * ((u : 𝓞 K) : K) ^ 2) =
      q ^ Module.finrank ℚ K * Algebra.norm ℚ a := by
    rw [map_mul, map_mul, map_pow, hu_norm, mul_one, ← eq_ratCast (algebraMap ℚ K) q,
      Algebra.norm_algebraMap]
  rw [homothetyInvariant_def, homothetyInvariant_def, hmin, hnorm, mul_pow]
  exact mul_div_mul_left _ _ (pow_ne_zero _ hq.ne')

/-- If two totally positive forms `a, b : K` share the same minimum `m` and share at least one
minimal vector `x₀ ∈ minimalVectors a ∩ minimalVectors b`, then every strict rational convex
combination `((1 - lam : ℚ) : K) * a + (lam : K) * b` (`0 < lam < 1`) also has minimum `m`. -/
theorem unaryMin_convex_comb [IsTotallyReal K] {a b : K} (ha : IsTotallyPositive a)
    (hb : IsTotallyPositive b) {m : ℚ} (hma : unaryMin a = m) (hmb : unaryMin b = m)
    {x₀ : 𝓞 K} (hx₀ : x₀ ∈ minimalVectors a ∩ minimalVectors b) {lam : ℚ} (hlam₀ : 0 < lam)
    (hlam₁ : lam < 1) :
    unaryMin (((1 - lam : ℚ) : K) * a + (lam : K) * b) = m := by
  let c : K := ((1 - lam : ℚ) : K) * a + (lam : K) * b
  have hc : IsTotallyPositive c := isTotallyPositive_convex_comb ha hb hlam₀ hlam₁
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam₁
  have hx₀a : unaryTrace a (x₀ : K) = m := ((mem_minimalVectors_iff a x₀).mp hx₀.1).trans hma
  have hx₀b : unaryTrace b (x₀ : K) = m := ((mem_minimalVectors_iff b x₀).mp hx₀.2).trans hmb
  have hleast : IsLeast {q : ℚ | ∃ x : 𝓞 K, x ≠ 0 ∧ unaryTrace c (x : K) = q} m := by
    refine ⟨⟨x₀, ne_zero_of_mem_minimalVectors ha hx₀.1, by
        simp only [c, unaryTrace_add_left, unaryTrace_ratCast_mul_left, hx₀a, hx₀b]; ring⟩,
      fun q ⟨x, hxne, hq⟩ ↦ ?_⟩
    have ha_le : m ≤ unaryTrace a (x : K) := hma ▸ unaryMin_le ha hxne
    have hb_le : m ≤ unaryTrace b (x : K) := hmb ▸ unaryMin_le hb hxne
    rw [← hq]; simp only [c, unaryTrace_add_left, unaryTrace_ratCast_mul_left]
    calc m = (1 - lam) * m + lam * m := by ring
      _ ≤ (1 - lam) * unaryTrace a (x : K) + lam * unaryTrace b (x : K) :=
          add_le_add (mul_le_mul_of_nonneg_left ha_le h1lam.le)
            (mul_le_mul_of_nonneg_left hb_le hlam₀.le)
  exact (unaryMin_isLeast hc).unique hleast

/-- Under the hypotheses of `unaryMin_convex_comb`, the minimal vectors of every strict rational
convex combination equal `minimalVectors a ∩ minimalVectors b`. -/
theorem minimalVectors_convex_comb [IsTotallyReal K] {a b : K} (ha : IsTotallyPositive a)
    (hb : IsTotallyPositive b) {m : ℚ} (hma : unaryMin a = m) (hmb : unaryMin b = m)
    {x₀ : 𝓞 K} (hx₀ : x₀ ∈ minimalVectors a ∩ minimalVectors b) {lam : ℚ} (hlam₀ : 0 < lam)
    (hlam₁ : lam < 1) :
    minimalVectors (((1 - lam : ℚ) : K) * a + (lam : K) * b) =
      minimalVectors a ∩ minimalVectors b := by
  let c : K := ((1 - lam : ℚ) : K) * a + (lam : K) * b
  have hc : IsTotallyPositive c := isTotallyPositive_convex_comb ha hb hlam₀ hlam₁
  have hmc : unaryMin c = m := unaryMin_convex_comb ha hb hma hmb hx₀ hlam₀ hlam₁
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam₁
  ext x; rw [mem_minimalVectors_iff, hmc, Set.mem_inter_iff, mem_minimalVectors_iff,
    mem_minimalVectors_iff, hma, hmb]
  constructor
  · intro hcx
    have hxne : x ≠ 0 :=
      ne_zero_of_mem_minimalVectors hc (by rw [mem_minimalVectors_iff, hmc]; exact hcx)
    have hcx' : (1 - lam) * unaryTrace a (x : K) + lam * unaryTrace b (x : K) = m := by
      simpa only [c, unaryTrace_add_left, unaryTrace_ratCast_mul_left] using hcx
    have hterm1 := mul_nonneg h1lam.le (sub_nonneg.mpr (hma ▸ unaryMin_le ha hxne))
    have hterm2 := mul_nonneg hlam₀.le (sub_nonneg.mpr (hmb ▸ unaryMin_le hb hxne))
    have h1z : (1 - lam) * (unaryTrace a (x : K) - m) = 0 := by linarith
    have h2z : lam * (unaryTrace b (x : K) - m) = 0 := by linarith
    refine ⟨sub_eq_zero.mp ((mul_eq_zero.mp h1z).resolve_left h1lam.ne'),
      sub_eq_zero.mp ((mul_eq_zero.mp h2z).resolve_left hlam₀.ne')⟩
  · rintro ⟨hax, hbx⟩
    have : (1 - lam) * m + lam * m = m := by ring
    simpa only [c, unaryTrace_add_left, unaryTrace_ratCast_mul_left, hax, hbx]

end HomothetyAndConvex

end PerfectUnaryForms

end Papers.arxiv_2207_06385
