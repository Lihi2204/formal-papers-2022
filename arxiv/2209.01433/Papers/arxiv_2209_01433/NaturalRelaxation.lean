module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andres Gomez, Weijun Xie, "A note on
   quadratic constraints with indicator variables: Convex hull description and perspective
   relaxation", arXiv:2209.01433, https://arxiv.org/abs/2209.01433. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.TrustRegion.PolyhedralFace
public import Papers.arxiv_2209_01433.Projection

import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Natural Convex Relaxation and Equivalence with the Perspective Relaxation

Formalizes Section 4.2 of Gómez and Xie (`arXiv:2209.01433`), proving the continuous projection
reduction for $C(\bm{\alpha})$, edge optimality and the $(4/5, 5/4)$ approximation guarantees of
Proposition 4 (with sharpness witnesses), the exact equality $\bar C = R_{\mathrm{persp}}$ of
Proposition 5, and Remark 2 showing that the big-M inequalities are not implied by
$R_{\mathrm{persp}}$. All results are proved under standard Lean axioms.

## Main declarations

- **Continuous relaxation reduction (`\eqref{eq:opt_relax}` ↔ `\eqref{eq:convex}`)**:
  `isLeast_linObj_natRelaxSet_iff`, `convex_natRelaxSet`,
  `exists_isLeast_discreteObj_convexHull`.
- **Proposition 4 (`prop:relax`)**:
  `IsPolytopeEdge`, `prop_relax_face_le_one`, `prop_relax_edge`, `prop_relax_approx`,
  `prop_relax`, `prop_relax_sharpness`.
- **Proposition 5 (`prop:perspective`)**:
  `natRelax_forall_iff_bddAbove_and_extDiv`, `interNatRelaxSet_eq_perspRelaxSet`,
  `convex_perspRelaxSet`, `isCompact_perspRelaxSet`.
- **Remark 2 (big-M gap)**:
  `remark_bigM_not_implied_by_perspRelax`.

## Source correspondence

- `main.tex` (`arXiv:2209.01433`):
  Section 4.2, lines 264–322 (`\eqref{eq:opt_relax}`, Proposition 4 / `prop:relax`,
  `\eqref{eq:convex}`, Proposition 5 / `prop:perspective`, `\eqref{eq:constrainedform3.5}`,
  and Remark 2).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_01433

open scoped InnerProductSpace BigOperators

/-! ### Continuous relaxation reduction and convexity -/

/-- Equivalence between linear optimization over the natural relaxation $C(\bm{a})$ and minimizing
the reduced objective $\mathrm{discreteObj}(\bm{a}, \bm{c}, \bm{z})$ over $\mathrm{conv}(Z)$. -/
theorem isLeast_linObj_natRelaxSet_iff {n : ℕ} {Z : Set (Euc n)} (hZ : Z ⊆ binaryCube n)
    (a c : Euc n) (v : ℝ) :
    IsLeast (linObj a c '' natRelaxSet Z a) v ↔
      IsLeast (discreteObj a c '' convexHull ℝ Z) v := by
  constructor
  · rintro ⟨⟨⟨x, z⟩, hxz, rfl⟩, hlb⟩
    rcases mem_natRelaxSet_iff.mp hxz with ⟨hz, habs⟩
    have hz_unit : z ∈ unitCube n := convexHull_subset_unitCube hZ hz
    have hopt := optPolyVec_abs_sum_and_obj a c hz_unit
    have hle1 : discreteObj a c z ≤ linObj a c (x, z) :=
      discreteObj_le_linObj_of_abs_sum_le a c habs
    have hle2 : linObj a c (x, z) ≤ discreteObj a c z :=
      hlb ⟨(optPolyVec a z, z), mem_natRelaxSet_iff.mpr ⟨hz, hopt.1⟩, hopt.2⟩
    have heq : linObj a c (x, z) = discreteObj a c z := le_antisymm hle2 hle1
    refine ⟨⟨z, hz, heq.symm⟩, ?_⟩
    rintro _ ⟨z', hz', rfl⟩
    have hopt' := optPolyVec_abs_sum_and_obj a c (convexHull_subset_unitCube hZ hz')
    exact hlb ⟨(optPolyVec a z', z'), mem_natRelaxSet_iff.mpr ⟨hz', hopt'.1⟩, hopt'.2⟩
  · rintro ⟨⟨z, hz, rfl⟩, hlb⟩
    have hopt := optPolyVec_abs_sum_and_obj a c (convexHull_subset_unitCube hZ hz)
    refine ⟨⟨(optPolyVec a z, z), mem_natRelaxSet_iff.mpr ⟨hz, hopt.1⟩, hopt.2⟩, ?_⟩
    rintro _ ⟨⟨x', z'⟩, hxz', rfl⟩
    rcases mem_natRelaxSet_iff.mp hxz' with ⟨hz', habs'⟩
    exact (hlb ⟨z', hz', rfl⟩).trans (discreteObj_le_linObj_of_abs_sum_le a c habs')

private lemma weighted_sqrt_le_sqrt_weighted {t₁ t₂ s₁ s₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂)
    (ht : t₁ + t₂ = 1) (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) :
    t₁ * Real.sqrt s₁ + t₂ * Real.sqrt s₂ ≤ Real.sqrt (t₁ * s₁ + t₂ * s₂) := by
  have hnn : 0 ≤ t₁ * Real.sqrt s₁ + t₂ * Real.sqrt s₂ := by positivity
  rw [← Real.sqrt_sq hnn]
  refine Real.sqrt_le_sqrt ?_
  have hsq1 : (Real.sqrt s₁) ^ 2 = s₁ := Real.sq_sqrt hs₁
  have hsq2 : (Real.sqrt s₂) ^ 2 = s₂ := Real.sq_sqrt hs₂
  have hdiff : (t₁ * s₁ + t₂ * s₂) - (t₁ * Real.sqrt s₁ + t₂ * Real.sqrt s₂) ^ 2 =
      t₁ * t₂ * (Real.sqrt s₁ - Real.sqrt s₂) ^ 2 := by
    calc (t₁ * s₁ + t₂ * s₂) - (t₁ * Real.sqrt s₁ + t₂ * Real.sqrt s₂) ^ 2
        = (t₁ + t₂) * (t₁ * (Real.sqrt s₁) ^ 2 + t₂ * (Real.sqrt s₂) ^ 2) -
            (t₁ * Real.sqrt s₁ + t₂ * Real.sqrt s₂) ^ 2 := by rw [ht, one_mul, hsq1, hsq2]
      _ = t₁ * t₂ * (Real.sqrt s₁ - Real.sqrt s₂) ^ 2 := by ring
  nlinarith [sq_nonneg (Real.sqrt s₁ - Real.sqrt s₂), mul_nonneg ht₁ ht₂]

/-- Convexity of the natural relaxation $C(\bm{\alpha})$ for any binary set
$Z \subseteq \{0, 1\}^n$. -/
theorem convex_natRelaxSet {n : ℕ} {Z : Set (Euc n)} (hZ : Z ⊆ binaryCube n) (α : Euc n) :
    Convex ℝ (natRelaxSet Z α) := by
  rintro ⟨x₁, z₁⟩ h₁ ⟨x₂, z₂⟩ h₂ t₁ t₂ ht₁ ht₂ ht
  rcases mem_natRelaxSet_iff.mp h₁ with ⟨hz₁, habs₁⟩
  rcases mem_natRelaxSet_iff.mp h₂ with ⟨hz₂, habs₂⟩
  rw [Prod.smul_mk, Prod.smul_mk, Prod.mk_add_mk, mem_natRelaxSet_iff]
  refine ⟨convex_convexHull ℝ Z hz₁ hz₂ ht₁ ht₂ ht, ?_⟩
  set S₁ := ∑ i : Fin n, (α i) ^ 2 * z₁ i
  set S₂ := ∑ i : Fin n, (α i) ^ 2 * z₂ i
  have hS₁ : 0 ≤ S₁ := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (sq_nonneg _) ((mem_unitCube_iff.mp (convexHull_subset_unitCube hZ hz₁) i).1)
  have hS₂ : 0 ≤ S₂ := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (sq_nonneg _) ((mem_unitCube_iff.mp (convexHull_subset_unitCube hZ hz₂) i).1)
  have hlin : ∑ i : Fin n, (α i) ^ 2 * (t₁ • z₁ + t₂ • z₂) i = t₁ * S₁ + t₂ * S₂ := by
    simp only [S₁, S₂, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (α i) ^ 2 * (t₁ * z₁ i + t₂ * z₂ i) = t₁ * ((α i) ^ 2 * z₁ i) + t₂ * ((α i) ^ 2 * z₂ i)
    ring
  rw [hlin]
  have htri : ∑ i : Fin n, |α i * (t₁ • x₁ + t₂ • x₂) i| ≤
      t₁ * (∑ i : Fin n, |α i * x₁ i|) + t₂ * (∑ i : Fin n, |α i * x₂ i|) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have heq : α i * (t₁ • x₁ + t₂ • x₂) i = t₁ * (α i * x₁ i) + t₂ * (α i * x₂ i) := by
      change α i * (t₁ * x₁ i + t₂ * x₂ i) = t₁ * (α i * x₁ i) + t₂ * (α i * x₂ i)
      ring
    rw [heq]
    calc |t₁ * (α i * x₁ i) + t₂ * (α i * x₂ i)|
        ≤ |t₁ * (α i * x₁ i)| + |t₂ * (α i * x₂ i)| := abs_add_le _ _
      _ = t₁ * |α i * x₁ i| + t₂ * |α i * x₂ i| := by
          rw [abs_mul t₁, abs_mul t₂, abs_of_nonneg ht₁, abs_of_nonneg ht₂]
  calc ∑ i : Fin n, |α i * (t₁ • x₁ + t₂ • x₂) i|
      ≤ t₁ * (∑ i : Fin n, |α i * x₁ i|) + t₂ * (∑ i : Fin n, |α i * x₂ i|) := htri
    _ ≤ t₁ * Real.sqrt S₁ + t₂ * Real.sqrt S₂ :=
        add_le_add (mul_le_mul_of_nonneg_left habs₁ ht₁) (mul_le_mul_of_nonneg_left habs₂ ht₂)
    _ ≤ Real.sqrt (t₁ * S₁ + t₂ * S₂) := weighted_sqrt_le_sqrt_weighted ht₁ ht₂ ht hS₁ hS₂

private lemma continuous_sum_univ {α : Type*} [TopologicalSpace α] {ι : Type*} [Fintype ι]
    (f : ι → α → ℝ) (hf : ∀ i, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i : ι, f i x) := by
  classical
  have h : ∀ s : Finset ι, Continuous (fun x ↦ ∑ i ∈ s, f i x) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a).add ih
  exact h Finset.univ

private lemma continuous_discreteObj {n : ℕ} (a c : Euc n) : Continuous (discreteObj a c) := by
  have hfun : discreteObj a c = fun z : Euc n ↦
      (∑ i : Fin n, c i * z i) - Real.sqrt (∑ i : Fin n, (a i) ^ 2 * z i) := by
    funext z; exact discreteObj_def a c z
  rw [hfun]
  have h1 : Continuous (fun z : Euc n ↦ ∑ i : Fin n, c i * z i) :=
    continuous_sum_univ _ fun i ↦
      continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i)
  have h2 : Continuous (fun z : Euc n ↦ Real.sqrt (∑ i : Fin n, (a i) ^ 2 * z i)) :=
    Real.continuous_sqrt.comp <| continuous_sum_univ _ fun i ↦
      continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i)
  exact h1.sub h2

/-- Attainment of the minimum of `discreteObj a c` on $\mathrm{conv}(Z)$ for nonempty
$Z \subseteq \{0, 1\}^n$. -/
theorem exists_isLeast_discreteObj_convexHull {n : ℕ} {Z : Set (Euc n)} (hZ : Z ⊆ binaryCube n)
    (hZne : Z.Nonempty) (a c : Euc n) :
    ∃ v : ℝ, IsLeast (discreteObj a c '' convexHull ℝ Z) v := by
  have hcomp : IsCompact (convexHull ℝ Z) := isCompact_convexHull_of_subset_binaryCube hZ
  have hne : (convexHull ℝ Z).Nonempty := hZne.mono (subset_convexHull ℝ Z)
  obtain ⟨z0, hz0, hmin⟩ := hcomp.exists_isMinOn hne (continuous_discreteObj a c).continuousOn
  refine ⟨discreteObj a c z0, ⟨z0, hz0, rfl⟩, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact hmin hz

/-! ### Minimal faces, edges of polytopes, and edge optimality -/

/-- An edge of a convex set $Q \subseteq \mathbb{R}^n$: a $1$-dimensional face of $Q$. -/
def IsPolytopeEdge {n : ℕ} (Q E : Set (Euc n)) : Prop :=
  Optimization.IsFace Q E ∧ Module.finrank ℝ (vectorSpan ℝ E) = 1

lemma isPolytopeEdge_def {n : ℕ} (Q E : Set (Euc n)) :
    IsPolytopeEdge Q E =
      (Optimization.IsFace Q E ∧ Module.finrank ℝ (vectorSpan ℝ E) = 1) := by rfl

@[simp, grind =]
lemma isPolytopeEdge_iff {n : ℕ} {Q E : Set (Euc n)} :
    IsPolytopeEdge Q E ↔ Optimization.IsFace Q E ∧ Module.finrank ℝ (vectorSpan ℝ E) = 1 := by rfl

/-- Minimal face of a convex set $Q$ containing $z_0$: all points $u \in Q$ that can be reflected
slightly past $z_0$ inside $Q$. -/
private def minFace {n : ℕ} (Q : Set (Euc n)) (z₀ : Euc n) : Set (Euc n) :=
  {u ∈ Q | ∃ ε : ℝ, 0 < ε ∧ z₀ + ε • (z₀ - u) ∈ Q}

private lemma self_mem_minFace {n : ℕ} {Q : Set (Euc n)} {z₀ : Euc n} (hz₀ : z₀ ∈ Q) :
    z₀ ∈ minFace Q z₀ :=
  ⟨hz₀, 1, one_pos, by simp [hz₀]⟩

private lemma minFace_shrink {n : ℕ} {Q : Set (Euc n)} (hQ : Convex ℝ Q) {z₀ u : Euc n}
    (hz₀ : z₀ ∈ Q) {ε ε' : ℝ} (hε' : 0 < ε') (hle : ε' ≤ ε) (hmem : z₀ + ε • (z₀ - u) ∈ Q) :
    z₀ + ε' • (z₀ - u) ∈ Q := by
  have hε : 0 < ε := hε'.trans_le hle
  have ht0 : 0 ≤ ε' / ε := div_nonneg hε'.le hε.le
  have ht1 : ε' / ε ≤ 1 := (div_le_one hε).mpr hle
  have hcomb := hQ hz₀ hmem (sub_nonneg.mpr ht1) ht0 (by ring)
  convert hcomb using 1
  have hε0 : ε ≠ 0 := ne_of_gt hε
  ext i
  change z₀ i + ε' * (z₀ i - u i) = (1 - ε' / ε) * z₀ i + (ε' / ε) * (z₀ i + ε * (z₀ i - u i))
  field_simp [hε0]
  ring

private lemma isFace_minFace {n : ℕ} {Q : Set (Euc n)} (hQ : Convex ℝ Q) {z₀ : Euc n}
    (hz₀ : z₀ ∈ Q) : Optimization.IsFace Q (minFace Q z₀) := by
  rw [Optimization.isFace_iff]
  refine ⟨⟨z₀, self_mem_minFace hz₀⟩, fun _ hu ↦ hu.1, ?_, ?_⟩
  · rintro u ⟨huQ, ε₁, hε₁, hq₁⟩ v ⟨hvQ, ε₂, hε₂, hq₂⟩ a b ha hb hab
    refine ⟨hQ huQ hvQ ha hb hab, min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩
    set ε := min ε₁ ε₂
    have hε : 0 < ε := lt_min hε₁ hε₂
    have h1 : z₀ + ε • (z₀ - u) ∈ Q := minFace_shrink hQ hz₀ hε (min_le_left _ _) hq₁
    have h2 : z₀ + ε • (z₀ - v) ∈ Q := minFace_shrink hQ hz₀ hε (min_le_right _ _) hq₂
    have hcomb := hQ h1 h2 ha hb hab
    convert hcomb using 1
    ext i
    change z₀ i + ε * (z₀ i - (a * u i + b * v i)) =
      a * (z₀ i + ε * (z₀ i - u i)) + b * (z₀ i + ε * (z₀ i - v i))
    have : (a + b) * z₀ i = z₀ i := by rw [hab, one_mul]
    nlinarith
  · intro x hx y hy t ht hmem
    have hstep : ∀ {p q : Euc n} {s : ℝ}, p ∈ Q → q ∈ Q → s ∈ Set.Ioo (0 : ℝ) 1 →
        (1 - s) • p + s • q ∈ minFace Q z₀ → p ∈ minFace Q z₀ := by
      rintro p q s hp hq ⟨hs0, hs1⟩ ⟨-, ε, hε, hw⟩
      refine ⟨hp, (ε * (1 - s)) / (1 + ε * s), by positivity, ?_⟩
      have hden : 0 < 1 + ε * s := by positivity
      have ha : 0 ≤ 1 / (1 + ε * s) := by positivity
      have hb : 0 ≤ (ε * s) / (1 + ε * s) := by positivity
      have hab : 1 / (1 + ε * s) + (ε * s) / (1 + ε * s) = 1 := by
        rw [← add_div, div_self (ne_of_gt hden)]
      have hcomb := hQ hw hq ha hb hab
      convert hcomb using 1
      have hden0 : 1 + ε * s ≠ 0 := ne_of_gt hden
      ext i
      change z₀ i + ε * (1 - s) / (1 + ε * s) * (z₀ i - p i) =
        1 / (1 + ε * s) * (z₀ i + ε * (z₀ i - ((1 - s) * p i + s * q i))) +
          ε * s / (1 + ε * s) * q i
      field_simp [hden0]
      ring
    refine ⟨hstep hx hy ht hmem, ?_⟩
    have ht' : 1 - t ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hmem' : (1 - (1 - t)) • y + (1 - t) • x ∈ minFace Q z₀ := by
      convert hmem using 1
      ext i
      change (1 - (1 - t)) * y i + (1 - t) * x i = (1 - t) * x i + t * y i
      ring
    exact hstep hy hx ht' hmem'

private lemma minFace_mem_reflect_self {n : ℕ} {Q : Set (Euc n)} {z₀ u : Euc n} {ε : ℝ}
    (hu : u ∈ Q) (hε : 0 < ε) (hp : z₀ + ε • (z₀ - u) ∈ Q) :
    z₀ + ε • (z₀ - u) ∈ minFace Q z₀ := by
  refine ⟨hp, 1 / ε, by positivity, ?_⟩
  convert hu using 1
  have hε0 : ε ≠ 0 := ne_of_gt hε
  ext i
  change z₀ i + 1 / ε * (z₀ i - (z₀ i + ε * (z₀ i - u i))) = u i
  field_simp [hε0]
  ring

private lemma exists_pos_pm_mem_minFace {n : ℕ} {Q : Set (Euc n)} (hQ : Convex ℝ Q) {z₀ : Euc n}
    (hz₀ : z₀ ∈ Q) {v : Euc n} (hv : v ∈ vectorSpan ℝ (minFace Q z₀)) :
    ∃ δ : ℝ, 0 < δ ∧ z₀ + δ • v ∈ minFace Q z₀ ∧ z₀ - δ • v ∈ minFace Q z₀ := by
  have hFconv : Convex ℝ (minFace Q z₀) := (isFace_minFace hQ hz₀).convex
  have hz₀F : z₀ ∈ minFace Q z₀ := self_mem_minFace hz₀
  let S : Submodule ℝ (Euc n) :=
    { carrier := {w : Euc n | ∃ δ : ℝ, 0 < δ ∧ z₀ + δ • w ∈ minFace Q z₀ ∧
        z₀ - δ • w ∈ minFace Q z₀}
      zero_mem' := ⟨1, one_pos, by simp [hz₀F], by simp [hz₀F]⟩
      add_mem' := by
        rintro w₁ w₂ ⟨δ₁, hδ₁, hp₁, hm₁⟩ ⟨δ₂, hδ₂, hp₂, hm₂⟩
        set δ := min δ₁ δ₂
        have hδ : 0 < δ := lt_min hδ₁ hδ₂
        have hshrink : ∀ {w : Euc n} {d : ℝ}, 0 < d → δ ≤ d →
            z₀ + d • w ∈ minFace Q z₀ → z₀ + δ • w ∈ minFace Q z₀ := by
          intro w d hd hle hmem
          have h1 := hFconv hz₀F hmem (sub_nonneg.mpr ((div_le_one hd).mpr hle))
            (div_nonneg hδ.le hd.le) (by ring)
          convert h1 using 1
          have hd0 : d ≠ 0 := ne_of_gt hd
          ext i
          change z₀ i + δ * w i = (1 - δ / d) * z₀ i + δ / d * (z₀ i + d * w i)
          field_simp [hd0]
          ring
        have hp₁' : z₀ + δ • w₁ ∈ minFace Q z₀ := hshrink hδ₁ (min_le_left _ _) hp₁
        have hp₂' : z₀ + δ • w₂ ∈ minFace Q z₀ := hshrink hδ₂ (min_le_right _ _) hp₂
        have hm₁' : z₀ + δ • (-w₁) ∈ minFace Q z₀ := by
          refine hshrink hδ₁ (min_le_left _ _) ?_
          simpa [smul_neg, sub_eq_add_neg] using hm₁
        have hm₂' : z₀ + δ • (-w₂) ∈ minFace Q z₀ := by
          refine hshrink hδ₂ (min_le_right _ _) ?_
          simpa [smul_neg, sub_eq_add_neg] using hm₂
        refine ⟨δ / 2, by positivity, ?_, ?_⟩
        · have hcomb := hFconv hp₁' hp₂' (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
          convert hcomb using 1
          ext i
          change z₀ i + δ / 2 * (w₁ i + w₂ i) =
            1 / 2 * (z₀ i + δ * w₁ i) + 1 / 2 * (z₀ i + δ * w₂ i)
          ring
        · have hcomb := hFconv hm₁' hm₂' (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
          convert hcomb using 1
          ext i
          change z₀ i - δ / 2 * (w₁ i + w₂ i) =
            1 / 2 * (z₀ i + δ * (-w₁ i)) + 1 / 2 * (z₀ i + δ * (-w₂ i))
          ring
      smul_mem' := by
        rintro a w ⟨δ, hδ, hp, hm⟩
        by_cases ha : a = 0
        · subst ha
          exact ⟨1, one_pos, by simp [hz₀F], by simp [hz₀F]⟩
        · refine ⟨δ / |a|, div_pos hδ (abs_pos.mpr ha), ?_, ?_⟩
          · rcases lt_or_gt_of_ne ha with hneg | hpos
            · convert hm using 1
              have hne : a ≠ 0 := ha
              ext i
              change z₀ i + δ / |a| * (a * w i) = z₀ i - δ * w i
              rw [abs_of_neg hneg]
              field_simp [hne]
              ring
            · convert hp using 1
              have hne : a ≠ 0 := ha
              ext i
              change z₀ i + δ / |a| * (a * w i) = z₀ i + δ * w i
              rw [abs_of_pos hpos]
              field_simp [hne]
          · rcases lt_or_gt_of_ne ha with hneg | hpos
            · convert hp using 1
              have hne : a ≠ 0 := ha
              ext i
              change z₀ i - δ / |a| * (a * w i) = z₀ i + δ * w i
              rw [abs_of_neg hneg]
              field_simp [hne]
              ring
            · convert hm using 1
              have hne : a ≠ 0 := ha
              ext i
              change z₀ i - δ / |a| * (a * w i) = z₀ i - δ * w i
              rw [abs_of_pos hpos]
              field_simp [hne] }
  have hsub_u : ∀ u ∈ minFace Q z₀, u - z₀ ∈ S := by
    rintro u hu
    rcases hu with ⟨huQ, ε, hε, hpQ⟩
    have hpF : z₀ + ε • (z₀ - u) ∈ minFace Q z₀ := minFace_mem_reflect_self huQ hε hpQ
    set δ := min 1 ε
    have hδ : 0 < δ := lt_min one_pos hε
    refine ⟨δ, hδ, ?_, ?_⟩
    · have hcomb := hFconv hz₀F ⟨huQ, ε, hε, hpQ⟩ (sub_nonneg.mpr (min_le_left 1 ε)) hδ.le
        (by ring)
      convert hcomb using 1
      ext i
      change z₀ i + δ * (u i - z₀ i) = (1 - δ) * z₀ i + δ * u i
      ring
    · have hcomb := hFconv hz₀F hpF
        (sub_nonneg.mpr ((div_le_one hε).mpr (min_le_right 1 ε))) (div_nonneg hδ.le hε.le)
        (by ring)
      convert hcomb using 1
      have hε0 : ε ≠ 0 := ne_of_gt hε
      ext i
      change z₀ i - δ * (u i - z₀ i) = (1 - δ / ε) * z₀ i + δ / ε * (z₀ i + ε * (z₀ i - u i))
      field_simp [hε0]
      ring
  have hle : vectorSpan ℝ (minFace Q z₀) ≤ S := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨u, hu, w, hw, rfl⟩
    dsimp only
    have h1 : u -ᵥ w = (u - z₀) - (w - z₀) := by simp [vsub_eq_sub]
    rw [h1]
    exact S.sub_mem (hsub_u u hu) (hsub_u w hw)
  exact hle hv

private lemma finrank_minFace_le_one_of_extremePoint_slice {n : ℕ} {Q : Set (Euc n)}
    (hQ : Convex ℝ Q) (w : Euc n) (t : ℝ) {z₀ : Euc n}
    (hz₀ : z₀ ∈ (Q ∩ {z : Euc n | ⟪w, z⟫_ℝ = t}).extremePoints ℝ) :
    Module.finrank ℝ (vectorSpan ℝ (minFace Q z₀)) ≤ 1 := by
  have hz₀Q : z₀ ∈ Q := hz₀.1.1
  have hz₀t : ⟪w, z₀⟫_ℝ = t := hz₀.1.2
  by_contra hgt
  set V := vectorSpan ℝ (minFace Q z₀)
  have hge2 : 2 ≤ Module.finrank ℝ V := by omega
  let L : V →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ ⟪w, (v : Euc n)⟫_ℝ
      map_add' := fun u v ↦ by simp [inner_add_right]
      map_smul' := fun r u ↦ by simp [inner_smul_right] }
  have hrk := LinearMap.finrank_range_add_finrank_ker L
  have hrange : Module.finrank ℝ (LinearMap.range L) ≤ 1 := by
    simpa [Module.finrank_self] using Submodule.finrank_le (LinearMap.range L)
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker L) := by omega
  have hker_ne : LinearMap.ker L ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    exact lt_irrefl 0 hker_pos
  obtain ⟨v, hvker, hvne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hv_ne0 : (v : Euc n) ≠ 0 := fun h ↦ hvne (Subtype.ext h)
  have hinner0 : ⟪w, (v : Euc n)⟫_ℝ = 0 := hvker
  obtain ⟨δ, hδ, hplus, hminus⟩ := exists_pos_pm_mem_minFace hQ hz₀Q v.2
  have hplus_slice : z₀ + δ • (v : Euc n) ∈ Q ∩ {z : Euc n | ⟪w, z⟫_ℝ = t} := by
    refine ⟨hplus.1, ?_⟩
    rw [Set.mem_ofPred_eq, inner_add_right, inner_smul_right, hz₀t, hinner0, mul_zero, add_zero]
  have hminus_slice : z₀ - δ • (v : Euc n) ∈ Q ∩ {z : Euc n | ⟪w, z⟫_ℝ = t} := by
    refine ⟨hminus.1, ?_⟩
    rw [Set.mem_ofPred_eq, inner_sub_right, inner_smul_right, hz₀t, hinner0, mul_zero, sub_zero]
  have hopen : z₀ ∈ openSegment ℝ (z₀ + δ • (v : Euc n)) (z₀ - δ • (v : Euc n)) := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext i
    change 1 / 2 * (z₀ i + δ * (v : Euc n) i) + 1 / 2 * (z₀ i - δ * (v : Euc n) i) = z₀ i
    ring
  have heq : z₀ + δ • (v : Euc n) = z₀ := hz₀.2 hplus_slice hminus_slice hopen
  have hsmul0 : δ • (v : Euc n) = 0 := by simpa using congrArg (· - z₀) heq
  rcases smul_eq_zero.mp hsmul0 with hδ0 | hv0
  · exact (ne_of_gt hδ) hδ0
  · exact hv_ne0 hv0

private lemma isFace_extremePoints_subset {n : ℕ} {Q F : Set (Euc n)}
    (hF : Optimization.IsFace Q F) : F.extremePoints ℝ ⊆ Q.extremePoints ℝ := by
  intro x hx
  refine ⟨hF.subset hx.1, ?_⟩
  intro a ha b hb hopen
  rcases hopen with ⟨t₁, t₂, ht₁, ht₂, hsum, hcomb⟩
  have ht₂_ioo : t₂ ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht₂, by linarith⟩
  have h1t : 1 - t₂ = t₁ := by linarith
  have hmem : (1 - t₂) • a + t₂ • b ∈ F := by rw [h1t, hcomb]; exact hx.1
  have habF := hF.mem_endpoints ha hb ht₂_ioo hmem
  exact hx.2 habF.1 habF.2 ⟨t₁, t₂, ht₁, ht₂, hsum, hcomb⟩

private lemma isFace_eq_convexHull_inter {n : ℕ} {Z F : Set (Euc n)}
    (hF : Optimization.IsFace (convexHull ℝ Z) F) :
    F = convexHull ℝ (F ∩ Z) := by
  classical
  refine Set.Subset.antisymm ?_ (convexHull_min Set.inter_subset_left hF.convex)
  intro x hx
  have hxQ : x ∈ convexHull ℝ Z := hF.subset hx
  rw [convexHull_eq] at hxQ
  rcases hxQ with ⟨ι, s, w, z, hw0, hw1, hzZ, rfl⟩
  let s' := s.filter (fun i ↦ 0 < w i)
  have hs'_sum : ∑ i ∈ s', w i = 1 := by
    rw [← hw1]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hni ↦ ?_
    have hle : w i ≤ 0 := not_lt.mp fun hpos ↦ hni (Finset.mem_filter.mpr ⟨hi, hpos⟩)
    exact le_antisymm hle (hw0 i hi)
  have hs'_eq : s'.centerMass w z = s.centerMass w z := by
    rw [Finset.centerMass_eq_of_sum_1 _ _ hs'_sum, Finset.centerMass_eq_of_sum_1 _ _ hw1]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hni ↦ ?_
    have hle : w i ≤ 0 := not_lt.mp fun hpos ↦ hni (Finset.mem_filter.mpr ⟨hi, hpos⟩)
    have hw_zero : w i = 0 := le_antisymm hle (hw0 i hi)
    simp [hw_zero]
  have hz_mem_F : ∀ i ∈ s', z i ∈ F := by
    intro i hi
    have hi_s : i ∈ s := (Finset.mem_filter.mp hi).1
    have hwi_pos : 0 < w i := (Finset.mem_filter.mp hi).2
    by_cases hwi1 : w i = 1
    · have hrest0 : ∀ j ∈ s'.erase i, w j = 0 := by
        intro j hj
        have hposj : 0 < w j := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2
        have hsum_erase : ∑ k ∈ s'.erase i, w k = 0 := by
          have := Finset.add_sum_erase s' w hi
          linarith
        have hle0 : w j ≤ ∑ k ∈ s'.erase i, w k :=
          Finset.single_le_sum (fun k hk ↦ hw0 k (Finset.mem_filter.mp
            (Finset.mem_of_mem_erase hk)).1) hj
        linarith
      have hxeq : s'.centerMass w z = z i := by
        rw [Finset.centerMass_eq_of_sum_1 _ _ hs'_sum, ← Finset.add_sum_erase _ _ hi]
        have hsum0 : ∑ k ∈ s'.erase i, w k • z k = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by rw [hrest0 k hk, zero_smul]
        rw [hsum0, add_zero, hwi1, one_smul]
      rw [← hxeq, hs'_eq]
      exact hx
    · have hwi_le1 : w i ≤ 1 := by
        rw [← hs'_sum]
        exact Finset.single_le_sum
          (fun k hk ↦ hw0 k (Finset.mem_filter.mp hk).1) hi
      have hwi_lt1 : w i < 1 := lt_of_le_of_ne hwi_le1 hwi1
      have h1m_pos : 0 < 1 - w i := sub_pos.mpr hwi_lt1
      have hsum_er : ∑ k ∈ s'.erase i, w k = 1 - w i := by
        have := Finset.add_sum_erase s' w hi
        linarith
      let w' : ι → ℝ := fun k ↦ w k / (1 - w i)
      have hw'0 : ∀ k ∈ s'.erase i, 0 ≤ w' k := fun k hk ↦
        div_nonneg (hw0 k (Finset.mem_filter.mp (Finset.mem_of_mem_erase hk)).1) h1m_pos.le
      have hw'1 : ∑ k ∈ s'.erase i, w' k = 1 := by
        simp only [w', ← Finset.sum_div, hsum_er, div_self (ne_of_gt h1m_pos)]
      let y := (s'.erase i).centerMass w' z
      have hyQ : y ∈ convexHull ℝ Z := by
        rw [convexHull_eq]
        exact ⟨ι, s'.erase i, w', z, hw'0, hw'1,
          fun k hk ↦ hzZ k (Finset.mem_filter.mp (Finset.mem_of_mem_erase hk)).1, rfl⟩
      have hdecomp : (1 - w i) • y + w i • z i = s.centerMass w z := by
        simp only [y]
        rw [← hs'_eq, Finset.centerMass_eq_of_sum_1 _ _ hs'_sum,
          Finset.centerMass_eq_of_sum_1 _ _ hw'1, Finset.smul_sum, ← Finset.add_sum_erase _ _ hi,
          add_comm]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [w', smul_smul, mul_div_cancel₀ _ (ne_of_gt h1m_pos)]
      have hmem_comb : (1 - w i) • y + w i • z i ∈ F := by rw [hdecomp]; exact hx
      exact (hF.mem_endpoints hyQ (subset_convexHull ℝ Z (hzZ i hi_s))
        ⟨hwi_pos, hwi_lt1⟩ hmem_comb).2
  rw [← hs'_eq, convexHull_eq]
  exact ⟨ι, s', w, z, fun i hi ↦ (Finset.mem_filter.mp hi).2.le, hs'_sum,
    fun i hi ↦ ⟨hz_mem_F i hi, hzZ i (Finset.mem_filter.mp hi).1⟩, rfl⟩

private lemma eq_of_pos_comb_ge {t₁ t₂ a b m : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂)
    (hsum : t₁ + t₂ = 1) (ha : m ≤ a) (hb : m ≤ b) (hcomb : t₁ * a + t₂ * b = m) :
    a = m ∧ b = m := by
  have h1 : t₁ * m ≤ t₁ * a := mul_le_mul_of_nonneg_left ha ht₁.le
  have h2 : t₂ * m ≤ t₂ * b := mul_le_mul_of_nonneg_left hb ht₂.le
  have hm : t₁ * m + t₂ * m = m := by linear_combination m * hsum
  have h1eq : t₁ * a = t₁ * m := by linarith
  have h2eq : t₂ * b = t₂ * m := by linarith
  exact ⟨mul_left_cancel₀ (ne_of_gt ht₁) h1eq, mul_left_cancel₀ (ne_of_gt ht₂) h2eq⟩

private lemma face_finrank_zero_eq_singleton {n : ℕ} {Z F : Set (Euc n)}
    (hF : Optimization.IsFace (convexHull ℝ Z) F)
    (hdim : Module.finrank ℝ (vectorSpan ℝ F) = 0) :
    ∃ z₀ ∈ Z ∩ (convexHull ℝ Z).extremePoints ℝ, F = {z₀} := by
  obtain ⟨z₀, hz₀⟩ := hF.nonempty
  have hbot : vectorSpan ℝ F = ⊥ := Submodule.finrank_eq_zero.mp hdim
  have hFeq : F = {z₀} := by
    ext y
    constructor
    · intro hy
      have hsub : y -ᵥ z₀ ∈ vectorSpan ℝ F := vsub_mem_vectorSpan ℝ hy hz₀
      rw [hbot, Submodule.mem_bot, vsub_eq_zero_iff_eq] at hsub
      exact hsub
    · rintro rfl; exact hz₀
  have hz₀_ext : z₀ ∈ (convexHull ℝ Z).extremePoints ℝ := by
    have hz₀F_ext : z₀ ∈ F.extremePoints ℝ := by
      rw [hFeq, extremePoints_singleton]
      rfl
    exact isFace_extremePoints_subset hF hz₀F_ext
  have hz₀Z : z₀ ∈ Z := extremePoints_convexHull_subset hz₀_ext
  exact ⟨z₀, ⟨hz₀Z, hz₀_ext⟩, hFeq⟩

private lemma face_finrank_one_eq_segment {n : ℕ} {Z F : Set (Euc n)} (hZfin : Z.Finite)
    (hF : Optimization.IsFace (convexHull ℝ Z) F)
    (hdim : Module.finrank ℝ (vectorSpan ℝ F) = 1) :
    ∃ z₁ ∈ Z ∩ (convexHull ℝ Z).extremePoints ℝ,
      ∃ z₂ ∈ Z ∩ (convexHull ℝ Z).extremePoints ℝ, z₁ ≠ z₂ ∧ F = segment ℝ z₁ z₂ := by
  obtain ⟨z₀, hz₀⟩ := hF.nonempty
  have hne_bot : vectorSpan ℝ F ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at hdim; omega
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  have hspan_eq : Submodule.span ℝ ({v} : Set (Euc n)) = vectorSpan ℝ F := by
    refine Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv_mem)) ?_
    rw [hdim, finrank_span_singleton hv_ne]
  have hF_comp : IsCompact F := by
    rw [isFace_eq_convexHull_inter hF]
    exact (hZfin.subset Set.inter_subset_right).isCompact.convexHull
  have hv_sq_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv_ne)
  let φ : Euc n → ℝ := fun y ↦ ⟪v, y - z₀⟫_ℝ / ‖v‖ ^ 2
  have hφ_cont : Continuous φ :=
    ((continuous_const.inner (continuous_id.sub continuous_const)).div_const _)
  have hφ_coord : ∀ y ∈ F, y = z₀ + φ y • v := by
    intro y hy
    have hdiff : y - z₀ ∈ Submodule.span ℝ ({v} : Set (Euc n)) := by
      rw [hspan_eq]; exact vsub_mem_vectorSpan ℝ hy hz₀
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hdiff
    have hφy : φ y = t := by
      simp only [φ, ← ht, inner_smul_right, real_inner_self_eq_norm_sq]
      exact mul_div_cancel_right₀ t (ne_of_gt hv_sq_pos)
    rw [hφy, ht]
    abel
  obtain ⟨z₁, hz₁, hmin⟩ := hF_comp.exists_isMinOn hF.nonempty hφ_cont.continuousOn
  obtain ⟨z₂, hz₂, hmax⟩ := hF_comp.exists_isMaxOn hF.nonempty hφ_cont.continuousOn
  have hlt : φ z₁ < φ z₂ := by
    have hle : φ z₁ ≤ φ z₂ := hmin hz₂
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hF_sub : F ⊆ {z₁} := fun y hy ↦ by
      have hφy : φ y = φ z₁ := le_antisymm (heq ▸ hmax hy) (hmin hy)
      rw [Set.mem_singleton_iff, hφ_coord y hy, hφ_coord z₁ hz₁, hφy]
    have hle_bot : vectorSpan ℝ F ≤ ⊥ := by
      calc vectorSpan ℝ F ≤ vectorSpan ℝ ({z₁} : Set (Euc n)) := vectorSpan_mono ℝ hF_sub
        _ = ⊥ := vectorSpan_singleton ℝ z₁
    exact hne_bot (le_bot_iff.mp hle_bot)
  have hne : z₁ ≠ z₂ := fun heq ↦ (ne_of_lt hlt) (congrArg φ heq)
  have hFeq : F = segment ℝ z₁ z₂ := by
    refine Set.Subset.antisymm ?_ (hF.convex.segment_subset hz₁ hz₂)
    intro y hy
    have hden : 0 < φ z₂ - φ z₁ := sub_pos.mpr hlt
    let s : ℝ := (φ y - φ z₁) / (φ z₂ - φ z₁)
    have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr (hmin hy)) hden.le
    have hs1 : s ≤ 1 := (div_le_one hden).mpr (sub_le_sub_right (hmax hy) _)
    refine ⟨1 - s, s, sub_nonneg.mpr hs1, hs0, by ring, ?_⟩
    rw [hφ_coord z₁ hz₁, hφ_coord z₂ hz₂, hφ_coord y hy]
    have hcomb_φ : (1 - s) * φ z₁ + s * φ z₂ = φ y := by
      simp only [s]
      field_simp [ne_of_gt hden]
      ring
    ext i
    change (1 - s) * (z₀ i + φ z₁ * v i) + s * (z₀ i + φ z₂ * v i) = z₀ i + φ y * v i
    calc (1 - s) * (z₀ i + φ z₁ * v i) + s * (z₀ i + φ z₂ * v i)
        = z₀ i + ((1 - s) * φ z₁ + s * φ z₂) * v i := by ring
      _ = z₀ i + φ y * v i := by rw [hcomb_φ]
  have hφ_aff : ∀ (t₁ t₂ : ℝ) (a b : Euc n), t₁ + t₂ = 1 →
      φ (t₁ • a + t₂ • b) = t₁ * φ a + t₂ * φ b := by
    intro t₁ t₂ a b hsum
    have hsub : t₁ • a + t₂ • b - z₀ = t₁ • (a - z₀) + t₂ • (b - z₀) := by
      ext i
      change t₁ * a i + t₂ * b i - z₀ i = t₁ * (a i - z₀ i) + t₂ * (b i - z₀ i)
      have : (t₁ + t₂) * z₀ i = z₀ i := by rw [hsum, one_mul]
      linarith
    simp only [φ, hsub, inner_add_right, inner_smul_right]
    ring
  have hz₁_extF : z₁ ∈ F.extremePoints ℝ := by
    refine ⟨hz₁, ?_⟩
    rintro a ha b hb ⟨t₁, t₂, ht₁, ht₂, hsum, hcomb⟩
    have hφcomb : t₁ * φ a + t₂ * φ b = φ z₁ := by
      rw [← hφ_aff t₁ t₂ a b hsum, hcomb]
    have hφa := (eq_of_pos_comb_ge ht₁ ht₂ hsum (hmin ha) (hmin hb) hφcomb).1
    rw [hφ_coord a ha, hφ_coord z₁ hz₁, hφa]
  have hz₂_extF : z₂ ∈ F.extremePoints ℝ := by
    refine ⟨hz₂, ?_⟩
    rintro a ha b hb ⟨t₁, t₂, ht₁, ht₂, hsum, hcomb⟩
    have hφcomb : t₁ * (-φ a) + t₂ * (-φ b) = -φ z₂ := by
      have := hφ_aff t₁ t₂ a b hsum
      rw [hcomb] at this
      linarith
    have hφa := (eq_of_pos_comb_ge ht₁ ht₂ hsum (neg_le_neg (hmax ha))
      (neg_le_neg (hmax hb)) hφcomb).1
    rw [hφ_coord a ha, hφ_coord z₂ hz₂, neg_inj.mp hφa]
  have hz₁_ext := isFace_extremePoints_subset hF hz₁_extF
  have hz₂_ext := isFace_extremePoints_subset hF hz₂_extF
  exact ⟨z₁, ⟨extremePoints_convexHull_subset hz₁_ext, hz₁_ext⟩,
    z₂, ⟨extremePoints_convexHull_subset hz₂_ext, hz₂_ext⟩, hne, hFeq⟩

private lemma exists_edge_containing_vertex {n : ℕ} {Z : Set (Euc n)} (hZfin : Z.Finite)
    (hZnt : Z.Nontrivial) {z₀ : Euc n} (hz₀ : z₀ ∈ (convexHull ℝ Z).extremePoints ℝ) :
    ∃ E : Set (Euc n), ∃ z₂ ∈ Z ∩ (convexHull ℝ Z).extremePoints ℝ,
      z₂ ≠ z₀ ∧ IsPolytopeEdge (convexHull ℝ Z) E ∧ z₀ ∈ E ∧ E = segment ℝ z₀ z₂ := by
  classical
  set Q := convexHull ℝ Z
  have hz₀Z : z₀ ∈ Z := extremePoints_convexHull_subset hz₀
  set Z' := Z \ {z₀}
  have hZ'fin : Z'.Finite := hZfin.subset Set.sdiff_subset
  have hZ'ne : Z'.Nonempty := by
    obtain ⟨u, hu, v, hv, huv⟩ := hZnt
    by_cases h : u = z₀
    · exact ⟨v, hv, fun h' ↦ huv (h.trans h'.symm)⟩
    · exact ⟨u, hu, h⟩
  set K := convexHull ℝ Z'
  have hK_comp : IsCompact K := hZ'fin.isCompact.convexHull
  have hz₀_not_K : z₀ ∉ K := by
    intro hmem
    have hface_sing : Optimization.IsFace Q {z₀} := by
      rw [Optimization.isFace_iff]
      refine ⟨Set.singleton_nonempty z₀, Set.singleton_subset_iff.mpr hz₀.1, convex_singleton z₀,
        ?_⟩
      intro x hx y hy t ht hcomb
      have hcomb_eq : (1 - t) • x + t • y = z₀ := Set.mem_singleton_iff.mp hcomb
      have hopen1 : z₀ ∈ openSegment ℝ x y :=
        ⟨1 - t, t, sub_pos.mpr ht.2, ht.1, by ring, hcomb_eq⟩
      have hopen2 : z₀ ∈ openSegment ℝ y x :=
        ⟨t, 1 - t, ht.1, sub_pos.mpr ht.2, by ring, by rw [add_comm]; exact hcomb_eq⟩
      exact ⟨hz₀.2 hx hy hopen1, hz₀.2 hy hx hopen2⟩
    have hKsubQ : K ⊆ Q := convexHull_mono Set.sdiff_subset
    have hface_K : Optimization.IsFace K ({z₀} ∩ K) := by
      rw [Optimization.isFace_iff]
      refine ⟨⟨z₀, rfl, hmem⟩, Set.inter_subset_right,
        (convex_singleton z₀).inter (convex_convexHull ℝ Z'), ?_⟩
      intro x hx y hy t ht hcomb
      have hxy := hface_sing.mem_endpoints (hKsubQ hx) (hKsubQ hy) ht hcomb.1
      exact ⟨⟨hxy.1, hx⟩, ⟨hxy.2, hy⟩⟩
    have hEq := isFace_eq_convexHull_inter hface_K
    have hinter_empty : ({z₀} ∩ K) ∩ Z' = ∅ := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false,
        Z', Set.mem_sdiff]
      rintro ⟨⟨rfl, -⟩, -, hne⟩
      exact hne rfl
    rw [hinter_empty, convexHull_empty] at hEq
    have : z₀ ∈ (∅ : Set (Euc n)) := hEq ▸ ⟨rfl, hmem⟩
    exact this
  obtain ⟨f, u, hf0, hfK⟩ :=
    geometric_hahn_banach_point_closed (convex_convexHull ℝ Z') hK_comp.isClosed hz₀_not_K
  let c₀ : Euc n := (InnerProductSpace.toDual ℝ (Euc n)).symm f
  have hc₀ : ∀ x : Euc n, ⟪c₀, x⟫_ℝ = f x := fun x ↦ by
    change InnerProductSpace.toDual ℝ (Euc n) c₀ x = f x
    simp [c₀]
  have hlt_Z' : ∀ z ∈ Z', ⟪c₀, z₀⟫_ℝ < ⟪c₀, z⟫_ℝ := fun z hz ↦ by
    rw [hc₀, hc₀]
    exact hf0.trans (hfK z (subset_convexHull ℝ Z' hz))
  let sZ' : Finset (Euc n) := hZ'fin.toFinset
  have hsZ'_ne : sZ'.Nonempty := by
    obtain ⟨w, hw⟩ := hZ'ne
    exact ⟨w, hZ'fin.mem_toFinset.mpr hw⟩
  let m : ℝ := sZ'.inf' hsZ'_ne (fun z ↦ ⟪c₀, z⟫_ℝ - ⟪c₀, z₀⟫_ℝ)
  have hm_pos : 0 < m := by
    rw [Finset.lt_inf'_iff]
    intro z hz
    exact sub_pos.mpr (hlt_Z' z (hZ'fin.mem_toFinset.mp hz))
  have hm_le : ∀ z ∈ Z', ⟪c₀, z₀⟫_ℝ + m ≤ ⟪c₀, z⟫_ℝ := fun z hz ↦ by
    have hle : m ≤ ⟪c₀, z⟫_ℝ - ⟪c₀, z₀⟫_ℝ := Finset.inf'_le _ (hZ'fin.mem_toFinset.mpr hz)
    linarith
  set t : ℝ := ⟪c₀, z₀⟫_ℝ + m / 2 with ht_def
  let H : Set (Euc n) := Q ∩ {z : Euc n | ⟪c₀, z⟫_ℝ = t}
  have hH_comp : IsCompact H :=
    (hZfin.isCompact.convexHull).inter_right
      (isClosed_eq (continuous_const.inner continuous_id) continuous_const)
  have hH_ne : H.Nonempty := by
    obtain ⟨z_o, hz_o⟩ := hZ'ne
    have hdiff_pos : 0 < ⟪c₀, z_o⟫_ℝ - ⟪c₀, z₀⟫_ℝ := sub_pos.mpr (hlt_Z' z_o hz_o)
    let lam : ℝ := (m / 2) / (⟪c₀, z_o⟫_ℝ - ⟪c₀, z₀⟫_ℝ)
    have hlam0 : 0 ≤ lam := by positivity
    have hlam1 : lam ≤ 1 := (div_le_one hdiff_pos).mpr (by linarith [hm_le z_o hz_o])
    refine ⟨(1 - lam) • z₀ + lam • z_o,
      convex_convexHull ℝ Z hz₀.1 (subset_convexHull ℝ Z hz_o.1) (sub_nonneg.mpr hlam1) hlam0
        (by ring), ?_⟩
    rw [Set.mem_ofPred_eq, inner_add_right, inner_smul_right, inner_smul_right, ht_def]
    simp only [lam]
    have hne0 : ⟪c₀, z_o⟫_ℝ - ⟪c₀, z₀⟫_ℝ ≠ 0 := ne_of_gt hdiff_pos
    field_simp [hne0]
    ring
  obtain ⟨y, hy⟩ := hH_comp.extremePoints_nonempty hH_ne
  have hyQ : y ∈ Q := hy.1.1
  have hyt : ⟪c₀, y⟫_ℝ = ⟪c₀, z₀⟫_ℝ + m / 2 := hy.1.2
  have hdim_le : Module.finrank ℝ (vectorSpan ℝ (minFace Q y)) ≤ 1 :=
    finrank_minFace_le_one_of_extremePoint_slice (convex_convexHull ℝ Z) c₀ t hy
  have hface_y : Optimization.IsFace Q (minFace Q y) :=
    isFace_minFace (convex_convexHull ℝ Z) hyQ
  have hdim_ne0 : Module.finrank ℝ (vectorSpan ℝ (minFace Q y)) ≠ 0 := by
    intro h0
    obtain ⟨w, hw, hEq⟩ := face_finrank_zero_eq_singleton hface_y h0
    have hyw : y = w := Set.mem_singleton_iff.mp (hEq ▸ self_mem_minFace hyQ)
    have hyZ : y ∈ Z := hyw ▸ hw.1
    by_cases hyeq : y = z₀
    · rw [hyeq] at hyt
      linarith
    · have := hm_le y ⟨hyZ, hyeq⟩
      linarith
  have hdim1 : Module.finrank ℝ (vectorSpan ℝ (minFace Q y)) = 1 := by omega
  obtain ⟨z₁, hz₁, z₂, hz₂, hne12, hseg⟩ := face_finrank_one_eq_segment hZfin hface_y hdim1
  have hy_seg : y ∈ segment ℝ z₁ z₂ := hseg ▸ self_mem_minFace hyQ
  rcases hy_seg with ⟨a, b, ha, hb, hab, hy_eq⟩
  have hcomb_c : a * ⟪c₀, z₁⟫_ℝ + b * ⟪c₀, z₂⟫_ℝ = ⟪c₀, z₀⟫_ℝ + m / 2 := by
    have := congrArg (fun v : Euc n ↦ ⟪c₀, v⟫_ℝ) hy_eq
    simpa [inner_add_right, inner_smul_right, hyt] using this
  have hnot_both : ¬ (z₁ ∈ Z' ∧ z₂ ∈ Z') := by
    rintro ⟨h1, h2⟩
    have hle1 := mul_le_mul_of_nonneg_left (hm_le z₁ h1) ha
    have hle2 := mul_le_mul_of_nonneg_left (hm_le z₂ h2) hb
    have hmul : (a + b) * (⟪c₀, z₀⟫_ℝ + m) = ⟪c₀, z₀⟫_ℝ + m := by rw [hab, one_mul]
    linarith
  by_cases hz1 : z₁ = z₀
  · subst hz1
    exact ⟨minFace Q y, z₂, hz₂, hne12.symm, ⟨hface_y, hdim1⟩, hseg ▸ left_mem_segment ℝ z₁ z₂,
      hseg⟩
  · have hz2 : z₂ = z₀ := by
      by_contra hne2
      exact hnot_both ⟨⟨hz₁.1, hz1⟩, ⟨hz₂.1, hne2⟩⟩
    subst hz2
    have hseg' : minFace Q y = segment ℝ z₂ z₁ := by rw [hseg, segment_symm]
    exact ⟨minFace Q y, z₁, hz₁, hne12, ⟨hface_y, hdim1⟩, hseg' ▸ left_mem_segment ℝ z₂ z₁, hseg'⟩

private lemma exists_optimal_minFace_le_one {n : ℕ} {Z : Set (Euc n)} (hZ : Z ⊆ binaryCube n)
    (hZne : Z.Nonempty) (a c : Euc n) :
    ∃ xBar zBar : Euc n,
      zBar ∈ convexHull ℝ Z ∧
      (xBar, zBar) ∈ natRelaxSet Z a ∧
      IsLeast (linObj a c '' natRelaxSet Z a) (linObj a c (xBar, zBar)) ∧
      Optimization.IsFace (convexHull ℝ Z) (minFace (convexHull ℝ Z) zBar) ∧
      Module.finrank ℝ (vectorSpan ℝ (minFace (convexHull ℝ Z) zBar)) ≤ 1 := by
  set Q := convexHull ℝ Z
  have hQcomp : IsCompact Q := isCompact_convexHull_of_subset_binaryCube hZ
  obtain ⟨v, ⟨zStar, hzStarQ, hzv⟩, hmin_v⟩ := exists_isLeast_discreteObj_convexHull hZ hZne a c
  let w : Euc n := WithLp.toLp 2 (fun i : Fin n ↦ (a i) ^ 2)
  have hw_inner : ∀ z : Euc n, ⟪w, z⟫_ℝ = ∑ i : Fin n, (a i) ^ 2 * z i := fun z ↦ by
    rw [inner_eq_sum]
  let t : ℝ := ⟪w, zStar⟫_ℝ
  let H : Set (Euc n) := Q ∩ {z : Euc n | ⟪w, z⟫_ℝ = t}
  let Fmin : Set (Euc n) := H ∩ {z : Euc n | ⟪c, z⟫_ℝ = ⟪c, zStar⟫_ℝ}
  have hH_comp : IsCompact H :=
    hQcomp.inter_right (isClosed_eq (continuous_const.inner continuous_id) continuous_const)
  have hFmin_comp : IsCompact Fmin :=
    hH_comp.inter_right (isClosed_eq (continuous_const.inner continuous_id) continuous_const)
  obtain ⟨zBar, hzBar_ext_Fmin⟩ := hFmin_comp.extremePoints_nonempty ⟨zStar, ⟨hzStarQ, rfl⟩, rfl⟩
  have hzBar_H : zBar ∈ H := hzBar_ext_Fmin.1.1
  have hzBar_c : ⟪c, zBar⟫_ℝ = ⟪c, zStar⟫_ℝ := hzBar_ext_Fmin.1.2
  have hc_ge : ∀ z ∈ H, ⟪c, zStar⟫_ℝ ≤ ⟪c, z⟫_ℝ := by
    intro z hz
    have hle : v ≤ discreteObj a c z := hmin_v ⟨z, hz.1, rfl⟩
    rw [← hzv, discreteObj_def, discreteObj_def, ← inner_eq_sum, ← inner_eq_sum,
      ← hw_inner zStar, ← hw_inner z, hz.2] at hle
    linarith
  have hzBar_ext_H : zBar ∈ H.extremePoints ℝ := by
    refine ⟨hzBar_H, ?_⟩
    rintro u hu u' hu' ⟨t₁, t₂, ht₁, ht₂, hsum, hcomb⟩
    have hinner_comb : t₁ * ⟪c, u⟫_ℝ + t₂ * ⟪c, u'⟫_ℝ = ⟪c, zStar⟫_ℝ := by
      have := congrArg (fun x : Euc n ↦ ⟪c, x⟫_ℝ) hcomb
      simpa [inner_add_right, inner_smul_right, hzBar_c] using this
    have ⟨hu_c, hu'_c⟩ := eq_of_pos_comb_ge ht₁ ht₂ hsum (hc_ge u hu) (hc_ge u' hu') hinner_comb
    exact hzBar_ext_Fmin.2 ⟨hu, hu_c⟩ ⟨hu', hu'_c⟩ ⟨t₁, t₂, ht₁, ht₂, hsum, hcomb⟩
  have hdim_le : Module.finrank ℝ (vectorSpan ℝ (minFace Q zBar)) ≤ 1 :=
    finrank_minFace_le_one_of_extremePoint_slice (convex_convexHull ℝ Z) w t hzBar_ext_H
  have hface_zBar : Optimization.IsFace Q (minFace Q zBar) :=
    isFace_minFace (convex_convexHull ℝ Z) hzBar_H.1
  have hzBar_obj : discreteObj a c zBar = v := by
    rw [← hzv, discreteObj_def, discreteObj_def, ← inner_eq_sum, ← inner_eq_sum,
      ← hw_inner zBar, ← hw_inner zStar, hzBar_H.2, hzBar_c]
  let xBar := optPolyVec a zBar
  have hopt := optPolyVec_abs_sum_and_obj a c (convexHull_subset_unitCube hZ hzBar_H.1)
  have hxBar_mem : (xBar, zBar) ∈ natRelaxSet Z a := mem_natRelaxSet_iff.mpr ⟨hzBar_H.1, hopt.1⟩
  have hxBar_least : IsLeast (linObj a c '' natRelaxSet Z a) (linObj a c (xBar, zBar)) := by
    rw [hopt.2, hzBar_obj, isLeast_linObj_natRelaxSet_iff hZ]
    exact ⟨⟨zStar, hzStarQ, hzv⟩, hmin_v⟩
  exact ⟨xBar, zBar, hzBar_H.1, hxBar_mem, hxBar_least, hface_zBar, hdim_le⟩

/-- Optimal continuous solution on a face of dimension at most $1$ for any nonempty binary set
$Z \subseteq \{0, 1\}^n$ (allowing the degenerate singleton case $z_1 = z_2 = \bar z$). -/
theorem prop_relax_face_le_one {n : ℕ} {Z : Set (Euc n)} (hZ : Z ⊆ binaryCube n)
    (hZne : Z.Nonempty) (a c : Euc n) :
    ∃ (xBar zBar : Euc n) (z₁ z₂ : Euc n),
      z₁ ∈ Z ∩ (convexHull ℝ Z).extremePoints ℝ ∧
      z₂ ∈ Z ∩ (convexHull ℝ Z).extremePoints ℝ ∧
      (xBar, zBar) ∈ natRelaxSet Z a ∧
      IsLeast (linObj a c '' natRelaxSet Z a) (linObj a c (xBar, zBar)) ∧
      zBar ∈ segment ℝ z₁ z₂ := by
  have hZfin : Z.Finite := (finite_binaryCube n).subset hZ
  obtain ⟨xBar, zBar, hzBarQ, hxBar_mem, hxBar_least, hface_zBar, hdim_le⟩ :=
    exists_optimal_minFace_le_one hZ hZne a c
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hdim_le with h0 | h1
  · obtain ⟨z₀, hz₀, hEq⟩ := face_finrank_zero_eq_singleton hface_zBar h0
    have hzBar_eq : zBar = z₀ := Set.mem_singleton_iff.mp (hEq ▸ self_mem_minFace hzBarQ)
    exact ⟨xBar, zBar, z₀, z₀, hz₀, hz₀, hxBar_mem, hxBar_least,
      hzBar_eq ▸ left_mem_segment ℝ z₀ z₀⟩
  · obtain ⟨z₁, hz₁, z₂, hz₂, -, hseg⟩ := face_finrank_one_eq_segment hZfin hface_zBar h1
    exact ⟨xBar, zBar, z₁, z₂, hz₁, hz₂, hxBar_mem, hxBar_least,
      hseg ▸ self_mem_minFace hzBarQ⟩

/-- Edge optimality: when $Z \subseteq \{0, 1\}^n$ has at least two points, there exists an optimal
solution $(\bar{\bm{x}}, \bar{\bm{z}}) \in C(\bm{a})$ of the natural relaxation such that
$\bar{\bm{z}}$ lies on an edge $E = [\bm{z}_1, \bm{z}_2]$ of $\mathrm{conv}(Z)$. -/
theorem prop_relax_edge {n : ℕ} {Z : Set (Euc n)} (hZ : Z ⊆ binaryCube n)
    (hZnt : Z.Nontrivial) (a c : Euc n) :
    ∃ (xBar zBar : Euc n) (E : Set (Euc n)) (z₁ z₂ : Euc n),
      z₁ ∈ Z ∩ (convexHull ℝ Z).extremePoints ℝ ∧
      z₂ ∈ Z ∩ (convexHull ℝ Z).extremePoints ℝ ∧
      z₁ ≠ z₂ ∧
      (xBar, zBar) ∈ natRelaxSet Z a ∧
      IsLeast (linObj a c '' natRelaxSet Z a) (linObj a c (xBar, zBar)) ∧
      IsPolytopeEdge (convexHull ℝ Z) E ∧
      E = segment ℝ z₁ z₂ ∧
      zBar ∈ E := by
  have hZfin : Z.Finite := (finite_binaryCube n).subset hZ
  obtain ⟨xBar, zBar, hzBarQ, hxBar_mem, hxBar_least, hface_zBar, hdim_le⟩ :=
    exists_optimal_minFace_le_one hZ hZnt.nonempty a c
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hdim_le with h0 | h1
  · obtain ⟨z₀, hz₀, hEq⟩ := face_finrank_zero_eq_singleton hface_zBar h0
    have hzBar_eq : zBar = z₀ := Set.mem_singleton_iff.mp (hEq ▸ self_mem_minFace hzBarQ)
    obtain ⟨E, z₂, hz₂, hne2, hEdge, hz₀E, hEseg⟩ :=
      exists_edge_containing_vertex hZfin hZnt hz₀.2
    exact ⟨xBar, zBar, E, z₀, z₂, hz₀, hz₂, hne2.symm, hxBar_mem, hxBar_least, hEdge, hEseg,
      hzBar_eq ▸ hz₀E⟩
  · obtain ⟨z₁, hz₁, z₂, hz₂, hne12, hseg⟩ := face_finrank_one_eq_segment hZfin hface_zBar h1
    exact ⟨xBar, zBar, minFace (convexHull ℝ Z) zBar, z₁, z₂, hz₁, hz₂, hne12, hxBar_mem,
      hxBar_least, ⟨hface_zBar, h1⟩, hseg, self_mem_minFace hzBarQ⟩

/-! ### Approximation bounds $(4/5, 5/4)$ and sharpness -/

private lemma sqrt_convex_comb_le_quarter {s₁ s₂ lam : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    Real.sqrt ((1 - lam) * s₁ ^ 2 + lam * s₂ ^ 2) ≤
      (1 - lam) * s₁ + lam * s₂ + (1 / 4 : ℝ) * max s₁ s₂ := by
  have hcase : ∀ {a b t : ℝ}, 0 ≤ a → a ≤ b → 0 ≤ t → t ≤ 1 →
      Real.sqrt ((1 - t) * a ^ 2 + t * b ^ 2) ≤ (1 - t) * a + t * b + (1 / 4 : ℝ) * b := by
    intro a b t ha hab ht0 ht1
    have hrhs_nn : 0 ≤ (1 - t) * a + t * b + (1 / 4 : ℝ) * b := by
      have hb : 0 ≤ b := ha.trans hab
      nlinarith
    rw [← Real.sqrt_sq hrhs_nn]
    refine Real.sqrt_le_sqrt ?_
    have hident : ((1 - t) * a + t * b + (1 / 4 : ℝ) * b) ^ 2 - ((1 - t) * a ^ 2 + t * b ^ 2) =
        (t - 1 / 4) ^ 2 * b ^ 2 + (1 - t) * a * ((2 * t + 1 / 2) * b - t * a) := by ring
    have hterm1 : 0 ≤ (t - 1 / 4) ^ 2 * b ^ 2 := by positivity
    have hterm2 : 0 ≤ (1 - t) * a * ((2 * t + 1 / 2) * b - t * a) := by
      have h1 : 0 ≤ (1 - t) * a := mul_nonneg (sub_nonneg.mpr ht1) ha
      have h2 : 0 ≤ (2 * t + 1 / 2) * b - t * a := by
        have hb : 0 ≤ b := ha.trans hab
        nlinarith
      exact mul_nonneg h1 h2
    linarith
  rcases le_total s₁ s₂ with hle | hle
  · rw [max_eq_right hle]
    exact hcase hs₁ hle hlam0 hlam1
  · rw [max_eq_left hle]
    have h := hcase hs₂ hle (sub_nonneg.mpr hlam1) (by linarith)
    convert h using 2 <;> ring

private lemma five_fourths_min_le_discreteObj_segment {n : ℕ} {Z : Set (Euc n)}
    (hZ : Z ⊆ binaryCube n) (a c : Euc n) (hc : ∀ z ∈ Z, ⟪c, z⟫_ℝ ≤ 0)
    {z₁ z₂ zBar : Euc n} (hz₁ : z₁ ∈ Z) (hz₂ : z₂ ∈ Z) (hseg : zBar ∈ segment ℝ z₁ z₂) :
    (5 / 4 : ℝ) * min (discreteObj a c z₁) (discreteObj a c z₂) ≤ discreteObj a c zBar := by
  rcases hseg with ⟨t₁, t₂, ht₁, ht₂, hsum, rfl⟩
  have ht1_eq : t₁ = 1 - t₂ := by linarith
  subst ht1_eq
  set u₁ := -⟪c, z₁⟫_ℝ
  set u₂ := -⟪c, z₂⟫_ℝ
  have hu₁ : 0 ≤ u₁ := neg_nonneg.mpr (hc z₁ hz₁)
  have hu₂ : 0 ≤ u₂ := neg_nonneg.mpr (hc z₂ hz₂)
  set S₁ := ∑ i : Fin n, (a i) ^ 2 * z₁ i
  set S₂ := ∑ i : Fin n, (a i) ^ 2 * z₂ i
  have hS₁ : 0 ≤ S₁ := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (sq_nonneg _) (binary_coord_props (hZ hz₁) i).1
  have hS₂ : 0 ≤ S₂ := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (sq_nonneg _) (binary_coord_props (hZ hz₂) i).1
  set s₁ := Real.sqrt S₁
  set s₂ := Real.sqrt S₂
  have hs₁ : 0 ≤ s₁ := Real.sqrt_nonneg _
  have hs₂ : 0 ≤ s₂ := Real.sqrt_nonneg _
  set M := -min (discreteObj a c z₁) (discreteObj a c z₂)
  have hobj1 : discreteObj a c z₁ = -(u₁ + s₁) := by
    rw [discreteObj_def, ← inner_eq_sum]; ring
  have hobj2 : discreteObj a c z₂ = -(u₂ + s₂) := by
    rw [discreteObj_def, ← inner_eq_sum]; ring
  have hu1_le : u₁ + s₁ ≤ M := by
    have : min (discreteObj a c z₁) (discreteObj a c z₂) ≤ discreteObj a c z₁ := min_le_left _ _
    linarith
  have hu2_le : u₂ + s₂ ≤ M := by
    have : min (discreteObj a c z₁) (discreteObj a c z₂) ≤ discreteObj a c z₂ := min_le_right _ _
    linarith
  have hmax_le : max s₁ s₂ ≤ M := max_le (by linarith) (by linarith)
  have hcz : ∑ i : Fin n, c i * ((1 - t₂) • z₁ + t₂ • z₂) i = -((1 - t₂) * u₁ + t₂ * u₂) := by
    rw [← inner_eq_sum, inner_add_right, inner_smul_right, inner_smul_right]
    simp only [u₁, u₂]
    ring
  have haz : ∑ i : Fin n, (a i) ^ 2 * ((1 - t₂) • z₁ + t₂ • z₂) i =
      (1 - t₂) * s₁ ^ 2 + t₂ * s₂ ^ 2 := by
    rw [Real.sq_sqrt hS₁, Real.sq_sqrt hS₂]
    simp only [S₁, S₂, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (a i) ^ 2 * ((1 - t₂) * z₁ i + t₂ * z₂ i) =
      (1 - t₂) * ((a i) ^ 2 * z₁ i) + t₂ * ((a i) ^ 2 * z₂ i)
    ring
  have hsqrt_le := sqrt_convex_comb_le_quarter hs₁ hs₂ ht₂ (by linarith)
  rw [discreteObj_def a c ((1 - t₂) • z₁ + t₂ • z₂), hcz, haz]
  have hlin_u : (1 - t₂) * u₁ + t₂ * u₂ ≤ M - ((1 - t₂) * s₁ + t₂ * s₂) := by nlinarith
  linarith

/-- Constant-factor approximation bounds: when $\bm{c}'\bm{z} \le 0$ for all $\bm{z} \in Z$, the
optimal natural relaxation value $\bar\zeta$, optimal mixed-integer value $\zeta^*$, and rounded
edge value $\zeta_r = \min(f(\bm{z}_1), f(\bm{z}_2))$ satisfy
$\bar\zeta \le \zeta^* \le \zeta_r \le 0$, $(5/4)\zeta_r \le \bar\zeta$, and
$(4/5)\bar\zeta \ge \zeta^* \ge (5/4)\zeta_r$. -/
theorem prop_relax_approx {n : ℕ} {Z : Set (Euc n)} (hZ : Z ⊆ binaryCube n)
    (a c : Euc n) (hc : ∀ z ∈ Z, ⟪c, z⟫_ℝ ≤ 0)
    {zetaBar zetaStar : ℝ}
    (hBar : IsLeast (linObj a c '' natRelaxSet Z a) zetaBar)
    (hStar : IsLeast (linObj a c '' indicatorQuadSet Z) zetaStar)
    {z₁ z₂ zBar : Euc n} (hz₁ : z₁ ∈ Z) (hz₂ : z₂ ∈ Z) (hseg : zBar ∈ segment ℝ z₁ z₂)
    (hzBar_opt : discreteObj a c zBar = zetaBar) :
    let zetaR := min (discreteObj a c z₁) (discreteObj a c z₂)
    (zetaBar ≤ zetaStar ∧ zetaStar ≤ zetaR ∧ zetaR ≤ 0) ∧
      (5 / 4 : ℝ) * zetaR ≤ zetaBar ∧
      ((4 / 5 : ℝ) * zetaBar ≥ zetaStar ∧ zetaStar ≥ (5 / 4 : ℝ) * zetaR) := by
  intro zetaR
  have hBar_conv : IsLeast (discreteObj a c '' convexHull ℝ Z) zetaBar :=
    (isLeast_linObj_natRelaxSet_iff hZ a c zetaBar).mp hBar
  have hStar_disc : IsLeast (discreteObj a c '' Z) zetaStar :=
    (isLeast_linObj_indicatorQuadSet_iff hZ a c zetaStar).mp hStar
  have hBar_le_Star : zetaBar ≤ zetaStar := by
    obtain ⟨z, hz, rfl⟩ := hStar_disc.1
    exact hBar_conv.2 ⟨z, subset_convexHull ℝ Z hz, rfl⟩
  have hStar_le_R : zetaStar ≤ zetaR :=
    le_min (hStar_disc.2 ⟨z₁, hz₁, rfl⟩) (hStar_disc.2 ⟨z₂, hz₂, rfl⟩)
  have hR_nonpos : zetaR ≤ 0 := by
    refine (min_le_left _ _).trans ?_
    rw [discreteObj_def, ← inner_eq_sum]
    linarith [hc z₁ hz₁, Real.sqrt_nonneg (∑ i : Fin n, (a i) ^ 2 * z₁ i)]
  have hfive : (5 / 4 : ℝ) * zetaR ≤ zetaBar := by
    rw [← hzBar_opt]
    exact five_fourths_min_le_discreteObj_segment hZ a c hc hz₁ hz₂ hseg
  refine ⟨⟨hBar_le_Star, hStar_le_R, hR_nonpos⟩, hfive, ⟨by linarith, by linarith⟩⟩

/-- Combined edge optimality and approximation guarantee: for any nontrivial binary set
$Z \subseteq \{0, 1\}^n$ with $\bm{c}'\bm{z} \le 0$ for all $\bm{z} \in Z$, there exist an optimal
relaxation solution $(\bar{\bm{x}}, \bar{\bm{z}}) \in C(\bm{a})$ on an edge
$E = [\bm{z}_1, \bm{z}_2]$ of $\mathrm{conv}(Z)$ and an optimal mixed-integer value $\zeta^*$
satisfying $(4/5)\bar\zeta \ge \zeta^* \ge (5/4)\zeta_r$. -/
theorem prop_relax {n : ℕ} {Z : Set (Euc n)} (hZ : Z ⊆ binaryCube n)
    (hZnt : Z.Nontrivial) (a c : Euc n) (hc : ∀ z ∈ Z, ⟪c, z⟫_ℝ ≤ 0) :
    ∃ (xBar zBar : Euc n) (E : Set (Euc n)) (z₁ z₂ : Euc n) (zetaStar : ℝ),
      z₁ ∈ Z ∩ (convexHull ℝ Z).extremePoints ℝ ∧
      z₂ ∈ Z ∩ (convexHull ℝ Z).extremePoints ℝ ∧
      z₁ ≠ z₂ ∧
      (xBar, zBar) ∈ natRelaxSet Z a ∧
      IsLeast (linObj a c '' natRelaxSet Z a) (linObj a c (xBar, zBar)) ∧
      IsLeast (linObj a c '' indicatorQuadSet Z) zetaStar ∧
      IsPolytopeEdge (convexHull ℝ Z) E ∧
      E = segment ℝ z₁ z₂ ∧
      zBar ∈ E ∧
      let zetaBar := linObj a c (xBar, zBar)
      let zetaR := min (discreteObj a c z₁) (discreteObj a c z₂)
      (4 / 5 : ℝ) * zetaBar ≥ zetaStar ∧ zetaStar ≥ (5 / 4 : ℝ) * zetaR := by
  obtain ⟨xBar, zBar, E, z₁, z₂, hz₁, hz₂, hne, hmem, hBar, hEdge, hEseg, hzBarE⟩ :=
    prop_relax_edge hZ hZnt a c
  have hZfin : Z.Finite := (finite_binaryCube n).subset hZ
  obtain ⟨zOpt, hzOpt, hmin_Z⟩ :=
    hZfin.isCompact.exists_isMinOn hZnt.nonempty (continuous_discreteObj a c).continuousOn
  have hStar : IsLeast (linObj a c '' indicatorQuadSet Z) (discreteObj a c zOpt) := by
    rw [isLeast_linObj_indicatorQuadSet_iff hZ]
    refine ⟨⟨zOpt, hzOpt, rfl⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hmin_Z hz
  have hzBar_opt : discreteObj a c zBar = linObj a c (xBar, zBar) := by
    have hBar_conv := (isLeast_linObj_natRelaxSet_iff hZ a c _).mp hBar
    rcases mem_natRelaxSet_iff.mp hmem with ⟨hzBarQ, habs⟩
    exact le_antisymm (discreteObj_le_linObj_of_abs_sum_le a c habs)
      (hBar_conv.2 ⟨zBar, hzBarQ, rfl⟩)
  have happrox := prop_relax_approx hZ a c hc hBar hStar hz₁.1 hz₂.1 (hEseg ▸ hzBarE) hzBar_opt
  exact ⟨xBar, zBar, E, z₁, z₂, discreteObj a c zOpt, hz₁, hz₂, hne, hmem, hBar, hStar,
    hEdge, hEseg, hzBarE, happrox.2.2⟩

/-- Sharpness witness for the $4/5$ and $5/4$ approximation constants on $n = 2$: for
$Z = \{(1, 0), (0, 1)\}$, $\bm{a} = (0, 1)$, $\bm{c} = (-1, 0)$, the optimal relaxation value is
$\bar\zeta = -5/4$ attained at $\bar{\bm{z}} = (3/4, 1/4)$, while $\zeta^* = \zeta_r = -1$, so
$(4/5)\bar\zeta = \zeta^*$ and $\bar\zeta = (5/4)\zeta_r$. -/
theorem prop_relax_sharpness :
    ∃ (Z : Set (Euc 2)) (a c z₁ z₂ zBar : Euc 2),
      Z ⊆ binaryCube 2 ∧ Z.Nontrivial ∧ (∀ z ∈ Z, ⟪c, z⟫_ℝ ≤ 0) ∧
      z₁ ∈ Z ∧ z₂ ∈ Z ∧ z₁ ≠ z₂ ∧ zBar ∈ segment ℝ z₁ z₂ ∧
      IsLeast (linObj a c '' natRelaxSet Z a) (-(5 / 4 : ℝ)) ∧
      IsLeast (linObj a c '' indicatorQuadSet Z) (-1 : ℝ) ∧
      discreteObj a c zBar = -(5 / 4 : ℝ) ∧
      min (discreteObj a c z₁) (discreteObj a c z₂) = (-1 : ℝ) ∧
      (4 / 5 : ℝ) * (-(5 / 4 : ℝ)) = (-1 : ℝ) ∧
      -(5 / 4 : ℝ) = (5 / 4 : ℝ) * (-1 : ℝ) := by
  let z₁ : Euc 2 := WithLp.toLp 2 ![(1 : ℝ), 0]
  let z₂ : Euc 2 := WithLp.toLp 2 ![(0 : ℝ), 1]
  let Z : Set (Euc 2) := {z₁, z₂}
  let a : Euc 2 := WithLp.toLp 2 ![(0 : ℝ), 1]
  let c : Euc 2 := WithLp.toLp 2 ![(-1 : ℝ), 0]
  let zBar : Euc 2 := WithLp.toLp 2 ![(3 / 4 : ℝ), 1 / 4]
  have hz₁_bin : z₁ ∈ binaryCube 2 := by rw [mem_binaryCube_iff]; intro i; fin_cases i <;> simp [z₁]
  have hz₂_bin : z₂ ∈ binaryCube 2 := by rw [mem_binaryCube_iff]; intro i; fin_cases i <;> simp [z₂]
  have hZ : Z ⊆ binaryCube 2 := by
    intro z hz
    rcases hz with rfl | rfl
    · exact hz₁_bin
    · exact hz₂_bin
  have hne : z₁ ≠ z₂ := fun h ↦ by
    have h0 := congrArg (fun v : Euc 2 ↦ v 0) h
    norm_num [z₁, z₂] at h0
  have hc : ∀ z ∈ Z, ⟪c, z⟫_ℝ ≤ 0 := by
    intro z hz
    rcases hz with rfl | rfl
    · rw [inner_eq_sum, Fin.sum_univ_two]; norm_num [c, z₁]
    · rw [inner_eq_sum, Fin.sum_univ_two]; norm_num [c, z₂]
  have hzBar_seg : zBar ∈ segment ℝ z₁ z₂ := by
    refine ⟨3 / 4, 1 / 4, by norm_num, by norm_num, by norm_num, ?_⟩
    ext i
    fin_cases i <;> norm_num [z₁, z₂, zBar]
  have hobj1 : discreteObj a c z₁ = -1 := by
    rw [discreteObj_def, Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num [a, c, z₁]
  have hobj2 : discreteObj a c z₂ = -1 := by
    rw [discreteObj_def, Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num [a, c, z₂]
  have hobjBar : discreteObj a c zBar = -(5 / 4 : ℝ) := by
    rw [discreteObj_def, Fin.sum_univ_two, Fin.sum_univ_two]
    have hsqrt : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num [a, c, zBar, hsqrt]
  have hconv_eq : convexHull ℝ Z = segment ℝ z₁ z₂ := convexHull_pair z₁ z₂
  have hBar : IsLeast (linObj a c '' natRelaxSet Z a) (-(5 / 4 : ℝ)) := by
    rw [isLeast_linObj_natRelaxSet_iff hZ]
    refine ⟨⟨zBar, hconv_eq ▸ hzBar_seg, hobjBar⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    rw [hconv_eq] at hz
    rcases hz with ⟨t₁, t₂, ht₁, ht₂, hsum, rfl⟩
    rw [discreteObj_def, Fin.sum_univ_two, Fin.sum_univ_two]
    have hc_val : c 0 * (t₁ • z₁ + t₂ • z₂) 0 + c 1 * (t₁ • z₁ + t₂ • z₂) 1 = -t₁ := by
      change (-1) * (t₁ * 1 + t₂ * 0) + 0 * (t₁ * 0 + t₂ * 1) = -t₁; ring
    have ha_val : (a 0) ^ 2 * (t₁ • z₁ + t₂ • z₂) 0 + (a 1) ^ 2 * (t₁ • z₁ + t₂ • z₂) 1 = t₂ := by
      change 0 ^ 2 * (t₁ * 1 + t₂ * 0) + 1 ^ 2 * (t₁ * 0 + t₂ * 1) = t₂; ring
    rw [hc_val, ha_val]
    have hsq : Real.sqrt t₂ ^ 2 = t₂ := Real.sq_sqrt ht₂
    nlinarith [sq_nonneg (Real.sqrt t₂ - 1 / 2)]
  have hStar : IsLeast (linObj a c '' indicatorQuadSet Z) (-1 : ℝ) := by
    rw [isLeast_linObj_indicatorQuadSet_iff hZ]
    refine ⟨⟨z₁, Set.mem_insert _ _, hobj1⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    rcases hz with rfl | rfl
    · rw [hobj1]
    · rw [hobj2]
  exact ⟨Z, a, c, z₁, z₂, zBar, hZ, ⟨z₁, Set.mem_insert _ _, z₂, Set.mem_insert_of_mem _ rfl, hne⟩,
    hc, Set.mem_insert _ _, Set.mem_insert_of_mem _ rfl, hne, hzBar_seg, hBar, hStar,
    hobjBar, by rw [hobj1, hobj2, min_self], by norm_num, by norm_num⟩

/-! ### Proposition 5: Equivalence $\bar C = R_{\mathrm{persp}}$ -/

/-- Boundedness and perspective-constraint characterization for any $\bm{x} \in \mathbb{R}^n$ and
$\bm{z} \in [0, 1]^n$: nonpositivity of $\sum_i |\alpha_i x_i| - \sqrt{\sum_i \alpha_i^2 z_i}$ for
all $\bm{\alpha} \in \mathbb{R}^n$ is equivalent both to boundedness above of its range and to
$\sum_i x_i^2 / z_i \le 1$ under the extended-division convention. -/
theorem natRelax_forall_iff_bddAbove_and_extDiv {n : ℕ} (x : Euc n) {z : Euc n}
    (hz : z ∈ unitCube n) :
    ((∀ α : Euc n,
        ∑ i : Fin n, |α i * x i| - Real.sqrt (∑ i : Fin n, (α i) ^ 2 * z i) ≤ 0) ↔
      BddAbove (Set.range (fun α : Euc n ↦
        ∑ i : Fin n, |α i * x i| - Real.sqrt (∑ i : Fin n, (α i) ^ 2 * z i)))) ∧
    ((∀ α : Euc n,
        ∑ i : Fin n, |α i * x i| - Real.sqrt (∑ i : Fin n, (α i) ^ 2 * z i) ≤ 0) ↔
      (∑ i : Fin n, extDiv ((x i) ^ 2) (z i)) ≤ (1 : EReal)) := by
  let f : Euc n → ℝ := fun α ↦
    ∑ i : Fin n, |α i * x i| - Real.sqrt (∑ i : Fin n, (α i) ^ 2 * z i)
  have hf_hom : ∀ (κ : ℝ) (α : Euc n), 0 ≤ κ → f (κ • α) = κ * f α := by
    intro κ α hκ
    simp only [f]
    have h1 : ∑ i : Fin n, |(κ • α) i * x i| = κ * ∑ i : Fin n, |α i * x i| := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change |κ * α i * x i| = κ * |α i * x i|
      rw [mul_assoc, abs_mul, abs_of_nonneg hκ]
    have h2 : ∑ i : Fin n, ((κ • α) i) ^ 2 * z i = κ ^ 2 * ∑ i : Fin n, (α i) ^ 2 * z i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change (κ * α i) ^ 2 * z i = κ ^ 2 * ((α i) ^ 2 * z i)
      ring
    rw [h1, h2, Real.sqrt_mul (sq_nonneg κ), Real.sqrt_sq hκ]
    ring
  have h1 : (∀ α : Euc n, f α ≤ 0) ↔ BddAbove (Set.range f) := by
    constructor
    · intro hle
      exact ⟨0, by rintro _ ⟨α, rfl⟩; exact hle α⟩
    · rintro ⟨M, hM⟩ α
      by_contra hpos
      push Not at hpos
      let κ : ℝ := max 0 (M / f α + 1)
      have hκ_nn : 0 ≤ κ := le_max_left _ _
      have hκ_gt : M / f α < κ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
      have hMlt : M < κ * f α := by
        have := mul_lt_mul_of_pos_right hκ_gt hpos
        rwa [div_mul_cancel₀ M (ne_of_gt hpos)] at this
      have hleM : f (κ • α) ≤ M := hM ⟨κ • α, rfl⟩
      rw [hf_hom κ α hκ_nn] at hleM
      linarith
  have h2 : (∀ α : Euc n, f α ≤ 0) ↔ (∑ i : Fin n, extDiv ((x i) ^ 2) (z i)) ≤ (1 : EReal) := by
    rw [← EReal.coe_one, sum_extDiv_sq_le_coe_iff (fun i ↦ (mem_unitCube_iff.mp hz i).1) 1]
    constructor
    · intro hle
      have hzero : ∀ i : Fin n, z i = 0 → x i = 0 := by
        intro i hzi
        let e : Euc n := WithLp.toLp 2 (fun j : Fin n ↦ if j = i then (1 : ℝ) else 0)
        have hfe := hle e
        have hsum1 : ∑ j : Fin n, |e j * x j| = |x i| := by
          have : ∀ j : Fin n, |e j * x j| = if j = i then |x i| else 0 := fun j ↦ by
            by_cases h : j = i
            · subst h; simp [e]
            · simp [e, h]
          simp [this]
        have hsum2 : ∑ j : Fin n, (e j) ^ 2 * z j = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          by_cases h : j = i
          · subst h; simp [e, hzi]
          · simp [e, h]
        simp only [f, hsum1, hsum2, Real.sqrt_zero, sub_zero] at hfe
        exact abs_nonpos_iff.mp hfe
      refine ⟨hzero, ?_⟩
      let α : Euc n := WithLp.toLp 2 (fun i : Fin n ↦ x i / z i)
      have hfa := hle α
      set S := ∑ i : Fin n, (x i) ^ 2 / z i
      have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ ↦
        div_nonneg (sq_nonneg _) (mem_unitCube_iff.mp hz i).1
      have hsum1 : ∑ i : Fin n, |α i * x i| = S := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change |(x i / z i) * x i| = (x i) ^ 2 / z i
        have hnn : 0 ≤ (x i) ^ 2 / z i := div_nonneg (sq_nonneg _) (mem_unitCube_iff.mp hz i).1
        have heq : (x i / z i) * x i = (x i) ^ 2 / z i := by ring
        rw [heq, abs_of_nonneg hnn]
      have hsum2 : ∑ i : Fin n, (α i) ^ 2 * z i = S := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change (x i / z i) ^ 2 * z i = (x i) ^ 2 / z i
        by_cases hzi : z i = 0
        · simp [hzi]
        · field_simp [hzi]
      simp only [f, hsum1, hsum2, sub_nonpos] at hfa
      have hsq : S ^ 2 ≤ S := by
        have h1 := mul_self_le_mul_self hS_nn hfa
        rwa [← sq, ← sq, Real.sq_sqrt hS_nn] at h1
      nlinarith
    · rintro ⟨hzero, hsum_le⟩ α
      simp only [f, sub_nonpos]
      have hrewrite : ∑ i : Fin n, |α i * x i| =
          ∑ i : Fin n, (|α i| * Real.sqrt (z i)) * (|x i| / Real.sqrt (z i)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hzi : z i = 0
        · simp [hzi, hzero i hzi]
        · have hzpos : 0 < z i :=
            lt_of_le_of_ne (mem_unitCube_iff.mp hz i).1 (Ne.symm hzi)
          have hsqpos : Real.sqrt (z i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hzpos)
          rw [abs_mul]
          field_simp [hsqpos]
      rw [hrewrite]
      calc ∑ i : Fin n, (|α i| * Real.sqrt (z i)) * (|x i| / Real.sqrt (z i))
          ≤ Real.sqrt (∑ i : Fin n, (|α i| * Real.sqrt (z i)) ^ 2) *
              Real.sqrt (∑ i : Fin n, (|x i| / Real.sqrt (z i)) ^ 2) :=
            Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _
        _ = Real.sqrt (∑ i : Fin n, (α i) ^ 2 * z i) *
              Real.sqrt (∑ i : Fin n, (x i) ^ 2 / z i) := by
            congr 2
            · refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [mul_pow, sq_abs, Real.sq_sqrt (mem_unitCube_iff.mp hz i).1]
            · refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [div_pow, sq_abs, Real.sq_sqrt (mem_unitCube_iff.mp hz i).1]
        _ ≤ Real.sqrt (∑ i : Fin n, (α i) ^ 2 * z i) * 1 := by
            gcongr
            exact Real.sqrt_le_one.mpr hsum_le
        _ = Real.sqrt (∑ i : Fin n, (α i) ^ 2 * z i) := mul_one _
  exact ⟨h1, h2⟩

/-- Equivalence of the intersection of natural relaxations $\bar C$ and the perspective relaxation
$R_{\mathrm{persp}}$. -/
theorem interNatRelaxSet_eq_perspRelaxSet {n : ℕ} {Z : Set (Euc n)} (hZ : Z ⊆ binaryCube n) :
    interNatRelaxSet Z = perspRelaxSet Z := by
  ext ⟨x, z⟩
  simp only [mem_interNatRelaxSet_iff, mem_natRelaxSet_iff, mem_perspRelaxSet_iff]
  constructor
  · intro hall
    have hz : z ∈ convexHull ℝ Z := (hall 0).1
    refine ⟨hz, ?_⟩
    rw [← (natRelax_forall_iff_bddAbove_and_extDiv x (convexHull_subset_unitCube hZ hz)).2]
    intro α
    linarith [(hall α).2]
  · rintro ⟨hz, hdiv⟩ α
    refine ⟨hz, ?_⟩
    have hall :=
      (natRelax_forall_iff_bddAbove_and_extDiv x (convexHull_subset_unitCube hZ hz)).2.mpr hdiv
    linarith [hall α]

/-- Convexity of the perspective relaxation $R_{\mathrm{persp}}$ for any
$Z \subseteq \{0, 1\}^n$. -/
theorem convex_perspRelaxSet {n : ℕ} {Z : Set (Euc n)} (hZ : Z ⊆ binaryCube n) :
    Convex ℝ (perspRelaxSet Z) := by
  rw [← interNatRelaxSet_eq_perspRelaxSet hZ, interNatRelaxSet_def]
  exact convex_iInter fun α ↦ convex_natRelaxSet hZ α

/-- Compactness of the perspective relaxation $R_{\mathrm{persp}}$ for any
$Z \subseteq \{0, 1\}^n$. -/
theorem isCompact_perspRelaxSet {n : ℕ} {Z : Set (Euc n)} (hZ : Z ⊆ binaryCube n) :
    IsCompact (perspRelaxSet Z) := by
  have hQcomp : IsCompact (convexHull ℝ Z) := isCompact_convexHull_of_subset_binaryCube hZ
  have hsub : perspRelaxSet Z ⊆ Metric.closedBall (0 : Euc n) 1 ×ˢ convexHull ℝ Z := by
    rintro ⟨x, z⟩ hxz
    rcases mem_perspRelaxSet_iff.mp hxz with ⟨hz, hdiv⟩
    have hz_unit := convexHull_subset_unitCube hZ hz
    rw [← EReal.coe_one,
      sum_extDiv_sq_le_coe_iff (fun i ↦ (mem_unitCube_iff.mp hz_unit i).1) 1] at hdiv
    refine ⟨Metric.mem_closedBall.mpr ?_, hz⟩
    rw [dist_zero_right]
    have hnorm_sq : ‖x‖ ^ 2 ≤ 1 := by
      rw [norm_sq_eq_sum]
      refine (Finset.sum_le_sum fun i _ ↦ ?_).trans hdiv.2
      by_cases hzi : z i = 0
      · simp [hzi, hdiv.1 i hzi]
      · have hzpos : 0 < z i :=
          lt_of_le_of_ne (mem_unitCube_iff.mp hz_unit i).1 (Ne.symm hzi)
        have hzle1 : z i ≤ 1 := (mem_unitCube_iff.mp hz_unit i).2
        exact (le_div_iff₀ hzpos).mpr (by nlinarith [sq_nonneg (x i)])
    nlinarith [norm_nonneg x]
  have hclosed : IsClosed (perspRelaxSet Z) := by
    rw [← interNatRelaxSet_eq_perspRelaxSet hZ, interNatRelaxSet_def]
    refine isClosed_iInter fun α ↦ ?_
    have heq : natRelaxSet Z α = {p : Euc n × Euc n | p.2 ∈ convexHull ℝ Z} ∩
        {p : Euc n × Euc n |
          ∑ i : Fin n, |α i * p.1 i| ≤ Real.sqrt (∑ i : Fin n, (α i) ^ 2 * p.2 i)} := by
      ext ⟨x, z⟩; simp [mem_natRelaxSet_iff]
    rw [heq]
    refine (hQcomp.isClosed.preimage continuous_snd).inter (isClosed_le ?_ ?_)
    · exact continuous_sum_univ _ fun i ↦
        (continuous_const.mul
          ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).comp continuous_fst)).abs
    · exact Real.continuous_sqrt.comp <| continuous_sum_univ _ fun i ↦
        continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).comp continuous_snd)
  exact ((isCompact_closedBall (0 : Euc n) 1).prod hQcomp).of_isClosed_subset hclosed hsub

/-! ### Remark 2: Big-M constraints are not implied by $R_{\mathrm{persp}}$ -/

/-- The big-M constraints $|x_i| \le z_i$ are not implied by $\bar C = R_{\mathrm{persp}}$: for
$n = 1$ and $Z = \{0, 1\}$, the point $(x, z) = (1/2, 1/4)$ belongs to $R_{\mathrm{persp}}$ and
$\bar C$ while violating $|x_0| \le z_0$ and lying outside $\mathrm{conv}(X)$. -/
theorem remark_bigM_not_implied_by_perspRelax :
    (∃ x z : Euc 1,
      (x, z) ∈ perspRelaxSet (binaryCube 1) ∧
      (x, z) ∈ interNatRelaxSet (binaryCube 1) ∧
      z 0 < |x 0| ∧
      (x, z) ∉ convexHull ℝ (indicatorQuadSet (binaryCube 1))) ∧
    perspRelaxSet (binaryCube 1) ≠ convexHull ℝ (indicatorQuadSet (binaryCube 1)) := by
  let x : Euc 1 := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 2 : ℝ))
  let z : Euc 1 := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 4 : ℝ))
  have hz_conv : z ∈ convexHull ℝ (binaryCube 1) := by
    have h0 : (0 : Euc 1) ∈ binaryCube 1 := by rw [mem_binaryCube_iff]; intro _; exact Or.inl rfl
    have h1 : onesVec 1 ∈ binaryCube 1 := by
      rw [mem_binaryCube_iff]; intro i; exact Or.inr (onesVec_apply 1 i)
    have hcomb := convex_convexHull ℝ (binaryCube 1) (subset_convexHull ℝ _ h0)
      (subset_convexHull ℝ _ h1) (by norm_num : (0 : ℝ) ≤ 3 / 4)
      (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
    convert hcomb using 1
    ext i
    fin_cases i
    simp [z, onesVec_apply]
  have hx_persp : (x, z) ∈ perspRelaxSet (binaryCube 1) := by
    rw [mem_perspRelaxSet_iff]
    refine ⟨hz_conv, ?_⟩
    rw [← EReal.coe_one, sum_extDiv_sq_le_coe_iff (fun i ↦ by fin_cases i; norm_num [z]) 1]
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · fin_cases i; norm_num [z] at hi
    · rw [Fin.sum_univ_one]; norm_num [x, z]
  have hx_inter : (x, z) ∈ interNatRelaxSet (binaryCube 1) := by
    rwa [interNatRelaxSet_eq_perspRelaxSet (Set.Subset.refl _)]
  have hviol : z 0 < |x 0| := by norm_num [x, z]
  have hx_not_hull : (x, z) ∉ convexHull ℝ (indicatorQuadSet (binaryCube 1)) := by
    let S : Set (Euc 1 × Euc 1) := {p | |p.1 0| ≤ p.2 0}
    have hS_conv : Convex ℝ S := by
      rintro ⟨u₁, w₁⟩ h₁ ⟨u₂, w₂⟩ h₂ t₁ t₂ ht₁ ht₂ _
      change |t₁ * u₁ 0 + t₂ * u₂ 0| ≤ t₁ * w₁ 0 + t₂ * w₂ 0
      calc |t₁ * u₁ 0 + t₂ * u₂ 0|
          ≤ |t₁ * u₁ 0| + |t₂ * u₂ 0| := abs_add_le _ _
        _ = t₁ * |u₁ 0| + t₂ * |u₂ 0| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ht₁, abs_of_nonneg ht₂]
        _ ≤ t₁ * w₁ 0 + t₂ * w₂ 0 :=
            add_le_add (mul_le_mul_of_nonneg_left h₁ ht₁) (mul_le_mul_of_nonneg_left h₂ ht₂)
    have hsub : indicatorQuadSet (binaryCube 1) ⊆ S := by
      intro p hp
      rw [indicatorQuadSet_eq_bigM (Set.Subset.refl _)] at hp
      exact hp.2.2 0
    have hhull_sub : convexHull ℝ (indicatorQuadSet (binaryCube 1)) ⊆ S :=
      convexHull_min hsub hS_conv
    intro hmem
    exact not_le_of_gt hviol (hhull_sub hmem)
  refine ⟨⟨x, z, hx_persp, hx_inter, hviol, hx_not_hull⟩, fun heq ↦ hx_not_hull (heq ▸ hx_persp)⟩

end Papers.arxiv_2209_01433
