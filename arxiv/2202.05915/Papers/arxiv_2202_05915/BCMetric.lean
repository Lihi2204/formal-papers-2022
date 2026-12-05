module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josh Thompson, Davin Hemmila, "Collapsing
   Maps and Quasi-Isometries", arXiv:2202.05915, https://arxiv.org/abs/2202.05915. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.BMetricSpace.Basic
public import PaperLib.Topology.MetricSpace.QuasiIsometry
public import PaperLib.Topology.MetricSpace.RegularSemimetric
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Tactic

/-!
# Quasi-Isometries and $(b, c)$-Metric Spaces

This module formalizes Section 1.1 (and the generalized $(a, b, c)$-metric setting of Section 3)
of Thompson and Hemmila, *Collapsing Maps and Quasi-Isometries* (`arXiv:2202.05915`):

1. **Quasi-isometries on general distance functions**: `IsDistQuasiIsometricEmbedding`,
   `IsDistQuasiIsometry`, and `IsSurjDistQuasiIsometry`, bridged to
   `Metric.IsQuasiIsometricEmbedding` and `Metric.IsQuasiIsometry` on pseudometric spaces, together
   with `Int.floor : ℝ → ℤ` as a $(1, 1)$-quasi-isometry (`isQuasiIsometry_floor`,
   `isSurjDistQuasiIsometry_floor`).
2. **$(b, c)$-Metric spaces**: `IsBCMetric`, extending `Metric.IsSemimetric` with the relaxed
   triangle inequality $d(x, z) \le b (d(x, y) + d(y, z)) + c$ ($b \ge 1$, $c \ge 0$), bridged
   to `BMetric.IsBMetric` at $c = 0$ and `MetricSpace` at $(1, 0)$, with Euclidean spaces as
   $(1, 0)$-metric spaces (`isBCMetric_euclidean`).
3. **Preservation under surjective quasi-isometries**: `isBCMetric_target_of_surjDistQuasiIsometry`
   shows that a surjective $(K, C)$-quasi-isometry from a $(b, c)$-metric space onto a semimetric
   space induces a $(b K^2, 2 b C K^2 + K c + C)$-metric structure (specializing at $c = C = 0$ to
   $b$-metrics in `isBMetric_target_of_surjDistQuasiIsometry_zero`), along with an explicit
   counterexample (`not_isBCMetric_of_isQuasiIsometry_semimetric`) showing why surjectivity cannot
   be weakened to coarse surjectivity when the target is only a semimetric space.
4. **Generalized $(a, b, c)$-metrics**: `IsGeneralizedABCMetric`, `IsQuadraticQuasiIsometry`,
   and `isGeneralizedABCMetric_target_of_surj`.

## Main declarations

- `IsDistQuasiIsometricEmbedding`, `IsDistQuasiIsometry`, `IsSurjDistQuasiIsometry`.
- `isQuasiIsometry_floor`, `isSurjDistQuasiIsometry_floor`.
- `IsBCMetric`, `isBCMetric_b_zero_iff`, `isBCMetric_dist`, `isBCMetric_euclidean`.
- `isBCMetric_target_of_surjDistQuasiIsometry`, `isBMetric_target_of_surjDistQuasiIsometry_zero`,
  `not_isBCMetric_of_isQuasiIsometry_semimetric`.
- `IsGeneralizedABCMetric`, `IsQuadraticQuasiIsometry`, `isGeneralizedABCMetric_target_of_surj`.
-/

@[expose] public section

namespace Papers.arxiv_2202_05915

/-! ### Quasi-Isometries on General Distance Functions -/

section DistQuasiIsometry

variable {X Y : Type*}

/-- A map $f : X \to Y$ between spaces equipped with real-valued distance functions $d_X$ and $d_Y$
is a $(K, C)$-quasi-isometric embedding if $K \ge 1$, $C \ge 0$, and
$K^{-1} d_X(x, y) - C \le d_Y(f(x), f(y)) \le K d_X(x, y) + C$ for all $x, y \in X$. -/
def IsDistQuasiIsometricEmbedding (K C : ℝ) (dX : X → X → ℝ) (dY : Y → Y → ℝ)
    (f : X → Y) : Prop :=
  1 ≤ K ∧ 0 ≤ C ∧
    ∀ x y : X, K⁻¹ * dX x y - C ≤ dY (f x) (f y) ∧ dY (f x) (f y) ≤ K * dX x y + C

/-- Definitional unfolding of `IsDistQuasiIsometricEmbedding`. -/
lemma isDistQuasiIsometricEmbedding_def (K C : ℝ) (dX : X → X → ℝ) (dY : Y → Y → ℝ) (f : X → Y) :
    IsDistQuasiIsometricEmbedding K C dX dY f =
      (1 ≤ K ∧ 0 ≤ C ∧
        ∀ x y : X, K⁻¹ * dX x y - C ≤ dY (f x) (f y) ∧ dY (f x) (f y) ≤ K * dX x y + C) :=
  rfl

/-- Logical characterization of `IsDistQuasiIsometricEmbedding`. -/
@[simp, grind =]
lemma isDistQuasiIsometricEmbedding_iff {K C : ℝ} {dX : X → X → ℝ} {dY : Y → Y → ℝ}
    {f : X → Y} :
    IsDistQuasiIsometricEmbedding K C dX dY f ↔
      1 ≤ K ∧ 0 ≤ C ∧
        ∀ x y : X, K⁻¹ * dX x y - C ≤ dY (f x) (f y) ∧ dY (f x) (f y) ≤ K * dX x y + C :=
  Iff.rfl

/-- A $(K, C)$-quasi-isometry between general distance spaces $(X, d_X)$ and $(Y, d_Y)$: a
$(K, C)$-quasi-isometric embedding whose image is $C$-coarsely dense in $Y$. -/
def IsDistQuasiIsometry (K C : ℝ) (dX : X → X → ℝ) (dY : Y → Y → ℝ) (f : X → Y) : Prop :=
  IsDistQuasiIsometricEmbedding K C dX dY f ∧ ∀ y : Y, ∃ x : X, dY (f x) y ≤ C

/-- Definitional unfolding of `IsDistQuasiIsometry`. -/
lemma isDistQuasiIsometry_def (K C : ℝ) (dX : X → X → ℝ) (dY : Y → Y → ℝ) (f : X → Y) :
    IsDistQuasiIsometry K C dX dY f =
      (IsDistQuasiIsometricEmbedding K C dX dY f ∧ ∀ y : Y, ∃ x : X, dY (f x) y ≤ C) :=
  rfl

/-- Logical characterization of `IsDistQuasiIsometry`. -/
@[simp, grind =]
lemma isDistQuasiIsometry_iff {K C : ℝ} {dX : X → X → ℝ} {dY : Y → Y → ℝ} {f : X → Y} :
    IsDistQuasiIsometry K C dX dY f ↔
      IsDistQuasiIsometricEmbedding K C dX dY f ∧ ∀ y : Y, ∃ x : X, dY (f x) y ≤ C :=
  Iff.rfl

/-- A surjective $(K, C)$-quasi-isometry between general distance spaces $(X, d_X)$ and
$(Y, d_Y)$. -/
def IsSurjDistQuasiIsometry (K C : ℝ) (dX : X → X → ℝ) (dY : Y → Y → ℝ) (f : X → Y) : Prop :=
  IsDistQuasiIsometricEmbedding K C dX dY f ∧ Function.Surjective f

/-- Definitional unfolding of `IsSurjDistQuasiIsometry`. -/
lemma isSurjDistQuasiIsometry_def (K C : ℝ) (dX : X → X → ℝ) (dY : Y → Y → ℝ) (f : X → Y) :
    IsSurjDistQuasiIsometry K C dX dY f =
      (IsDistQuasiIsometricEmbedding K C dX dY f ∧ Function.Surjective f) :=
  rfl

/-- Logical characterization of `IsSurjDistQuasiIsometry`. -/
@[simp, grind =]
lemma isSurjDistQuasiIsometry_iff {K C : ℝ} {dX : X → X → ℝ} {dY : Y → Y → ℝ} {f : X → Y} :
    IsSurjDistQuasiIsometry K C dX dY f ↔
      IsDistQuasiIsometricEmbedding K C dX dY f ∧ Function.Surjective f :=
  Iff.rfl

/-- Every surjective $(K, C)$-quasi-isometry into a semimetric space is a $(K, C)$-quasi-isometry
in the coarse-density sense. -/
theorem IsSurjDistQuasiIsometry.isDistQuasiIsometry {K C : ℝ} {dX : X → X → ℝ} {dY : Y → Y → ℝ}
    {f : X → Y} (hf : IsSurjDistQuasiIsometry K C dX dY f) (hdY : Metric.IsSemimetric dY) :
    IsDistQuasiIsometry K C dX dY f := by
  refine ⟨hf.1, fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hf.2 y
  exact ⟨x, by rw [(Metric.isSemimetric_iff.mp hdY).2.1 (f x) (f x) |>.mpr rfl]; exact hf.1.2.1⟩

/-- Bridge from `IsDistQuasiIsometricEmbedding` on pseudometric spaces to
`Metric.IsQuasiIsometricEmbedding`. -/
theorem isDistQuasiIsometricEmbedding_dist_iff [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {K C : ℝ} {f : X → Y} :
    IsDistQuasiIsometricEmbedding K C dist dist f ↔ Metric.IsQuasiIsometricEmbedding K C f :=
  Iff.rfl

/-- Bridge from `IsDistQuasiIsometry` on pseudometric spaces to `Metric.IsQuasiIsometry`. -/
theorem isDistQuasiIsometry_dist_iff [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {K C : ℝ} {f : X → Y} :
    IsDistQuasiIsometry K C dist dist f ↔ Metric.IsQuasiIsometry K C f :=
  Iff.rfl

/-- The floor map $x \mapsto \lfloor x \rfloor$ from $\mathbb{R}$ to $\mathbb{Z}$ is a
$(1, 1)$-quasi-isometry (with $K = 1$ and $C = 1$). -/
theorem isQuasiIsometry_floor : Metric.IsQuasiIsometry 1 1 (Int.floor : ℝ → ℤ) := by
  refine ⟨⟨le_rfl, zero_le_one, fun x y ↦ ?_⟩, fun n ↦ ⟨(n : ℝ), by simp⟩⟩
  rw [inv_one, one_mul, Int.dist_eq, Real.dist_eq]
  have hx0 : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
  have hx1 : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
  have hy0 : (⌊y⌋ : ℝ) ≤ y := Int.floor_le y
  have hy1 : y < (⌊y⌋ : ℝ) + 1 := Int.lt_floor_add_one y
  have h1 : |(x - y) - ((⌊x⌋ : ℝ) - (⌊y⌋ : ℝ))| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  have habs1 : |x - y| - |(⌊x⌋ : ℝ) - (⌊y⌋ : ℝ)| ≤ 1 :=
    (abs_sub_abs_le_abs_sub (x - y) ((⌊x⌋ : ℝ) - (⌊y⌋ : ℝ))).trans h1
  have habs2 : |(⌊x⌋ : ℝ) - (⌊y⌋ : ℝ)| - |x - y| ≤ 1 :=
    (abs_sub_abs_le_abs_sub ((⌊x⌋ : ℝ) - (⌊y⌋ : ℝ)) (x - y)).trans (by rwa [abs_sub_comm])
  exact ⟨by exact_mod_cast (by linarith : |x - y| - 1 ≤ |(⌊x⌋ : ℝ) - (⌊y⌋ : ℝ)|),
    by exact_mod_cast (by linarith : |(⌊x⌋ : ℝ) - (⌊y⌋ : ℝ)| ≤ |x - y| + 1)⟩

/-- The floor map $x \mapsto \lfloor x \rfloor : \mathbb{R} \to \mathbb{Z}$ is a surjective
$(1, 1)$-quasi-isometry. -/
theorem isSurjDistQuasiIsometry_floor :
    IsSurjDistQuasiIsometry 1 1 dist dist (Int.floor : ℝ → ℤ) :=
  ⟨isQuasiIsometry_floor.1, fun n ↦ ⟨(n : ℝ), Int.floor_intCast n⟩⟩

end DistQuasiIsometry

/-! ### $(b, c)$-Metric Spaces and Quasi-Isometry Preservation -/

section BCMetric

variable {X : Type*}

/-- A $(b, c)$-metric on $X$ ($b \ge 1$, $c \ge 0$) is a semimetric $d : X \to X \to \mathbb{R}$
satisfying the relaxed triangle inequality $d(x, z) \le b (d(x, y) + d(y, z)) + c$ for all
$x, y, z \in X$. -/
def IsBCMetric (b c : ℝ) (d : X → X → ℝ) : Prop :=
  1 ≤ b ∧ 0 ≤ c ∧ Metric.IsSemimetric d ∧
    ∀ x y z : X, d x z ≤ b * (d x y + d y z) + c

/-- Definitional unfolding of `IsBCMetric`. -/
lemma isBCMetric_def (b c : ℝ) (d : X → X → ℝ) :
    IsBCMetric b c d =
      (1 ≤ b ∧ 0 ≤ c ∧ Metric.IsSemimetric d ∧
        ∀ x y z : X, d x z ≤ b * (d x y + d y z) + c) :=
  rfl

/-- Logical characterization of `IsBCMetric`. -/
@[simp, grind =]
lemma isBCMetric_iff {b c : ℝ} {d : X → X → ℝ} :
    IsBCMetric b c d ↔
      1 ≤ b ∧ 0 ≤ c ∧ Metric.IsSemimetric d ∧
        ∀ x y z : X, d x z ≤ b * (d x y + d y z) + c :=
  Iff.rfl

lemma IsBCMetric.one_le {b c : ℝ} {d : X → X → ℝ} (hd : IsBCMetric b c d) : 1 ≤ b := hd.1
lemma IsBCMetric.b_pos {b c : ℝ} {d : X → X → ℝ} (hd : IsBCMetric b c d) : 0 < b :=
  zero_lt_one.trans_le hd.1
lemma IsBCMetric.c_nonneg {b c : ℝ} {d : X → X → ℝ} (hd : IsBCMetric b c d) : 0 ≤ c := hd.2.1
lemma IsBCMetric.isSemimetric {b c : ℝ} {d : X → X → ℝ} (hd : IsBCMetric b c d) :
    Metric.IsSemimetric d := hd.2.2.1
lemma IsBCMetric.nonneg {b c : ℝ} {d : X → X → ℝ} (hd : IsBCMetric b c d) (x y : X) :
    0 ≤ d x y := (Metric.isSemimetric_iff.mp hd.isSemimetric).1 x y
lemma IsBCMetric.eq_zero_iff {b c : ℝ} {d : X → X → ℝ} (hd : IsBCMetric b c d) {x y : X} :
    d x y = 0 ↔ x = y := (Metric.isSemimetric_iff.mp hd.isSemimetric).2.1 x y
lemma IsBCMetric.self {b c : ℝ} {d : X → X → ℝ} (hd : IsBCMetric b c d) (x : X) :
    d x x = 0 := hd.eq_zero_iff.mpr rfl
lemma IsBCMetric.symm {b c : ℝ} {d : X → X → ℝ} (hd : IsBCMetric b c d) (x y : X) :
    d x y = d y x := (Metric.isSemimetric_iff.mp hd.isSemimetric).2.2 x y
lemma IsBCMetric.triangle {b c : ℝ} {d : X → X → ℝ} (hd : IsBCMetric b c d) (x y z : X) :
    d x z ≤ b * (d x y + d y z) + c := hd.2.2.2 x y z

/-- Monotonicity of $(b, c)$-metrics in both parameters $b$ and $c$. -/
theorem IsBCMetric.mono {b b' c c' : ℝ} {d : X → X → ℝ} (hd : IsBCMetric b c d)
    (hb : b ≤ b') (hc : c ≤ c') : IsBCMetric b' c' d := by
  refine ⟨hd.one_le.trans hb, hd.c_nonneg.trans hc, hd.isSemimetric, fun x y z ↦ ?_⟩
  have hsum : 0 ≤ d x y + d y z := add_nonneg (hd.nonneg x y) (hd.nonneg y z)
  calc
    d x z ≤ b * (d x y + d y z) + c := hd.triangle x y z
    _ ≤ b' * (d x y + d y z) + c' := add_le_add (mul_le_mul_of_nonneg_right hb hsum) hc

/-- A $(b, 0)$-metric is precisely a Bakhtin–Czerwik $b$-metric (`BMetric.IsBMetric`). -/
theorem isBCMetric_b_zero_iff {b : ℝ} {d : X → X → ℝ} :
    IsBCMetric b 0 d ↔ BMetric.IsBMetric b d := by
  simp only [isBCMetric_iff, Metric.isSemimetric_iff, BMetric.isBMetric_iff, le_refl, true_and,
    add_zero]
  constructor
  · rintro ⟨hb, ⟨hnn, heq, hsymm⟩, htri⟩
    exact ⟨hb, hnn, heq, hsymm, fun x y z ↦ htri x z y⟩
  · rintro ⟨hb, hnn, heq, hsymm, htri⟩
    exact ⟨hb, ⟨hnn, heq, hsymm⟩, fun x y z ↦ htri x z y⟩

/-- Every metric space $(X, \mathrm{dist})$ is a $(1, 0)$-metric space. -/
theorem isBCMetric_dist [MetricSpace X] : IsBCMetric 1 0 (dist : X → X → ℝ) :=
  isBCMetric_b_zero_iff.mpr BMetric.isBMetric_dist

/-- Euclidean space $\mathbb{R}^n$ is a $(1, 0)$-metric space (in particular the Euclidean plane
$\mathbb{R}^2$ for $n = 2$). -/
theorem isBCMetric_euclidean (n : ℕ) :
    IsBCMetric 1 0 (dist : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) :=
  isBCMetric_dist

/-- **Preservation of $(b, c)$-metrics under surjective quasi-isometries**: if $f : X \to Y$ is a
surjective $(K, C)$-quasi-isometry from a $(b, c)$-metric space $(X, d_X)$ onto a semimetric space
$(Y, d_Y)$, then $(Y, d_Y)$ is a $(b', c')$-metric space with $b' = b K^2$ and
$c' = 2 b C K^2 + K c + C$. -/
theorem isBCMetric_target_of_surjDistQuasiIsometry {Y : Type*} {b c K C : ℝ}
    {dX : X → X → ℝ} {dY : Y → Y → ℝ} {f : X → Y}
    (hdX : IsBCMetric b c dX) (hdY : Metric.IsSemimetric dY)
    (hf : IsSurjDistQuasiIsometry K C dX dY f) :
    IsBCMetric (b * K ^ 2) (2 * b * C * K ^ 2 + K * c + C) dY := by
  obtain ⟨⟨hK1, hC0, hqi⟩, hsurj⟩ := hf
  have hKpos : 0 < K := zero_lt_one.trans_le hK1
  have hK2 : 1 ≤ K ^ 2 := by nlinarith
  have hb1 : 1 ≤ b := hdX.one_le
  have hb0 : 0 ≤ b := hdX.b_pos.le
  have hc0 : 0 ≤ c := hdX.c_nonneg
  refine ⟨by nlinarith, by positivity, hdY, fun u v w ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hsurj u
  obtain ⟨y, rfl⟩ := hsurj v
  obtain ⟨z, rfl⟩ := hsurj w
  have h1 : dY (f x) (f z) ≤ K * dX x z + C := (hqi x z).2
  have h2_raw : K⁻¹ * dX x y - C ≤ dY (f x) (f y) := (hqi x y).1
  have h3_raw : K⁻¹ * dX y z - C ≤ dY (f y) (f z) := (hqi y z).1
  have h4 : dX x z ≤ b * (dX x y + dX y z) + c := hdX.triangle x y z
  have h2 : dX x y ≤ K * dY (f x) (f y) + K * C := by
    have hmul : K * (K⁻¹ * dX x y - C) ≤ K * dY (f x) (f y) :=
      mul_le_mul_of_nonneg_left h2_raw hKpos.le
    have hsimp : K * (K⁻¹ * dX x y - C) = dX x y - K * C := by
      rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hKpos.ne', one_mul]
    linarith
  have h3 : dX y z ≤ K * dY (f y) (f z) + K * C := by
    have hmul : K * (K⁻¹ * dX y z - C) ≤ K * dY (f y) (f z) :=
      mul_le_mul_of_nonneg_left h3_raw hKpos.le
    have hsimp : K * (K⁻¹ * dX y z - C) = dX y z - K * C := by
      rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hKpos.ne', one_mul]
    linarith
  have h5 : K * dX x z + C ≤ K * b * (dX x y + dX y z) + K * c + C := by
    have hmul := mul_le_mul_of_nonneg_left h4 hKpos.le
    linarith
  have hsum : dX x y + dX y z ≤ K * (dY (f x) (f y) + dY (f y) (f z)) + 2 * K * C := by
    linarith
  have h6 : K * b * (dX x y + dX y z) ≤
      b * K ^ 2 * (dY (f x) (f y) + dY (f y) (f z)) + 2 * b * C * K ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hsum (mul_nonneg hKpos.le hb0)
    have hid1 : K * b * (K * (dY (f x) (f y) + dY (f y) (f z)) + 2 * K * C) =
        b * K ^ 2 * (dY (f x) (f y) + dY (f y) (f z)) + 2 * b * C * K ^ 2 := by ring
    linarith
  linarith

/-- Specialization of `isBCMetric_target_of_surjDistQuasiIsometry` to $c = 0$ and $C = 0$: a
surjective $(K, 0)$-quasi-isometry from a $b$-metric space onto a semimetric space induces a
$(b K^2)$-metric structure. -/
theorem isBMetric_target_of_surjDistQuasiIsometry_zero {Y : Type*} {b K : ℝ}
    {dX : X → X → ℝ} {dY : Y → Y → ℝ} {f : X → Y}
    (hdX : BMetric.IsBMetric b dX) (hdY : Metric.IsSemimetric dY)
    (hf : IsSurjDistQuasiIsometry K 0 dX dY f) :
    BMetric.IsBMetric (b * K ^ 2) dY := by
  have hbc := isBCMetric_target_of_surjDistQuasiIsometry
    (isBCMetric_b_zero_iff.mpr hdX) hdY hf
  have hc0 : 2 * b * 0 * K ^ 2 + K * 0 + 0 = 0 := by ring
  rw [hc0] at hbc
  exact isBCMetric_b_zero_iff.mp hbc

end BCMetric

/-! ### Counterexample for Non-Surjective Quasi-Isometries into Semimetric Spaces -/

section NonSurjectiveCounterexample

/-- Auxiliary semimetric on `ℕ × Bool` that agrees with Euclidean distance on `ℕ × {false}` and
keeps `(n, true)` at distance `1` from `(n, false)`, while assigning cubic distance `(n + 1)^3`
between `(0, false)` and `(n, true)`. -/
private def spikeSemimetric (u v : ℕ × Bool) : ℝ :=
  if u.2 = v.2 then |(u.1 : ℝ) - (v.1 : ℝ)|
  else if u.1 = 0 ∧ u.2 = false ∧ v.2 = true then ((v.1 : ℝ) + 1) ^ 3
  else if v.1 = 0 ∧ v.2 = false ∧ u.2 = true then ((u.1 : ℝ) + 1) ^ 3
  else |(u.1 : ℝ) - (v.1 : ℝ)| + 1

private lemma spikeSemimetric_isSemimetric : Metric.IsSemimetric spikeSemimetric := by
  rw [Metric.isSemimetric_iff]
  refine ⟨fun u v ↦ ?_, fun u v ↦ ?_, fun u v ↦ ?_⟩
  · dsimp only [spikeSemimetric]
    split_ifs <;> positivity
  · constructor
    · intro h
      rcases u with ⟨m, a⟩
      rcases v with ⟨n, b⟩
      dsimp only [spikeSemimetric] at h
      split_ifs at h with hab h1 h2
      · subst hab
        have hmn : (m : ℝ) = (n : ℝ) := sub_eq_zero.mp (abs_eq_zero.mp h)
        exact Prod.ext (Nat.cast_injective hmn) rfl
      · exfalso
        have hpos : (0 : ℝ) < ((n : ℝ) + 1) ^ 3 := by positivity
        linarith
      · exfalso
        have hpos : (0 : ℝ) < ((m : ℝ) + 1) ^ 3 := by positivity
        linarith
      · exfalso
        have hpos : (0 : ℝ) < |(m : ℝ) - (n : ℝ)| + 1 := by positivity
        linarith
    · rintro rfl
      simp [spikeSemimetric]
  · rcases u with ⟨m, a⟩
    rcases v with ⟨n, b⟩
    dsimp only [spikeSemimetric]
    cases a <;> cases b <;> simp [abs_sub_comm]

/-- **Counterexample to unguarded Lemma 1.1**: even with standard $1$-coarse surjectivity
($\forall y, \exists x, d_Y(f(x), y) \le 1$), a $(1, 1)$-quasi-isometry $f : \mathbb{N} \to Y$ from
the $(1, 0)$-metric space $\mathbb{N}$ into a semimetric space $(Y, d_Y)$ need not make $Y$ a
$(b', c')$-metric space for any $b', c' \in \mathbb{R}$. -/
theorem not_isBCMetric_of_isQuasiIsometry_semimetric :
    ∃ (Y : Type) (dY : Y → Y → ℝ) (f : ℕ → Y),
      Metric.IsSemimetric dY ∧
      IsDistQuasiIsometry 1 1 dist dY f ∧
      ∀ b' c' : ℝ, ¬ IsBCMetric b' c' dY := by
  refine ⟨ℕ × Bool, spikeSemimetric, fun n ↦ (n, false),
    spikeSemimetric_isSemimetric, ⟨⟨le_rfl, zero_le_one, fun m n ↦ ?_⟩, ?_⟩, ?_⟩
  · have hd : spikeSemimetric (m, false) (n, false) = dist m n := by
      simp [spikeSemimetric, Nat.dist_eq]
    rw [hd, inv_one, one_mul]
    exact ⟨by linarith [dist_nonneg (x := m) (y := n)], by linarith⟩
  · rintro ⟨n, b⟩
    refine ⟨n, ?_⟩
    cases b
    · simp [spikeSemimetric]
    · by_cases hn : n = 0
      · subst hn
        simp [spikeSemimetric]
      · simp [spikeSemimetric, hn]
  · intro b' c' hbc
    let N : ℕ := ⌈max b' 0 + max c' 0⌉₊ + 3
    have hN_ge : 3 ≤ N := Nat.le_add_left 3 _
    have hN_ne : N ≠ 0 := by omega
    have hN_real : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge
    have hb'_le : b' ≤ (N : ℝ) := by
      have h1 : b' ≤ max b' 0 + max c' 0 :=
        le_add_of_le_of_nonneg (le_max_left b' 0) (le_max_right c' 0)
      have h2 : max b' 0 + max c' 0 ≤ (⌈max b' 0 + max c' 0⌉₊ : ℝ) := Nat.le_ceil _
      push_cast [N]
      linarith
    have hc'_le : c' ≤ (N : ℝ) := by
      have h1 : c' ≤ max b' 0 + max c' 0 :=
        le_add_of_nonneg_of_le (le_max_right b' 0) (le_max_left c' 0)
      have h2 : max b' 0 + max c' 0 ≤ (⌈max b' 0 + max c' 0⌉₊ : ℝ) := Nat.le_ceil _
      push_cast [N]
      linarith
    have htri := hbc.triangle (0, false) (N, false) (N, true)
    have h1 : spikeSemimetric (0, false) (N, true) = ((N : ℝ) + 1) ^ 3 := by
      simp [spikeSemimetric]
    have h2 : spikeSemimetric (0, false) (N, false) = (N : ℝ) := by
      simp [spikeSemimetric, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N)]
    have h3 : spikeSemimetric (N, false) (N, true) = 1 := by
      simp [spikeSemimetric, hN_ne]
    rw [h1, h2, h3] at htri
    have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by linarith
    have hsq : (4 : ℝ) * ((N : ℝ) + 1) ≤ ((N : ℝ) + 1) ^ 2 := by nlinarith
    have hcube : (4 : ℝ) * ((N : ℝ) + 1) ≤ ((N : ℝ) + 1) ^ 3 := by nlinarith
    have hbmul : b' * ((N : ℝ) + 1) ≤ (N : ℝ) * ((N : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right hb'_le hN1_pos.le
    have hquad_N : (N : ℝ) * ((N : ℝ) + 1) + (N : ℝ) + 2 ≤ ((N : ℝ) + 1) ^ 3 := by nlinarith
    linarith

end NonSurjectiveCounterexample

/-! ### Generalized $(a, b, c)$-Metrics and Quadratic Quasi-Isometries (Section 3) -/

section GeneralizedABCMetric

variable {X Y : Type*}

/-- A generalized $(a, b, c)$-metric on $X$ ($a \ge 0$, $b \ge 1$, $c \ge 0$) is a semimetric
$d : X \to X \to \mathbb{R}$ satisfying
$d(x, z) \le a (d(x, y)^2 + d(y, z)^2) + b (d(x, y) + d(y, z)) + c$. -/
def IsGeneralizedABCMetric (a b c : ℝ) (d : X → X → ℝ) : Prop :=
  0 ≤ a ∧ 1 ≤ b ∧ 0 ≤ c ∧ Metric.IsSemimetric d ∧
    ∀ x y z : X, d x z ≤ a * (d x y ^ 2 + d y z ^ 2) + b * (d x y + d y z) + c

/-- Definitional unfolding of `IsGeneralizedABCMetric`. -/
lemma isGeneralizedABCMetric_def (a b c : ℝ) (d : X → X → ℝ) :
    IsGeneralizedABCMetric a b c d =
      (0 ≤ a ∧ 1 ≤ b ∧ 0 ≤ c ∧ Metric.IsSemimetric d ∧
        ∀ x y z : X, d x z ≤ a * (d x y ^ 2 + d y z ^ 2) + b * (d x y + d y z) + c) :=
  rfl

/-- Logical characterization of `IsGeneralizedABCMetric`. -/
@[simp, grind =]
lemma isGeneralizedABCMetric_iff {a b c : ℝ} {d : X → X → ℝ} :
    IsGeneralizedABCMetric a b c d ↔
      0 ≤ a ∧ 1 ≤ b ∧ 0 ≤ c ∧ Metric.IsSemimetric d ∧
        ∀ x y z : X, d x z ≤ a * (d x y ^ 2 + d y z ^ 2) + b * (d x y + d y z) + c :=
  Iff.rfl

/-- A quadratic $(Q, K, C)$-quasi-isometry ($Q \ge 0$, $K \ge 1$, $C \ge 0$) between $(X, d_X)$ and
$(Y, d_Y)$:
$Q^{-1} d_X(x, y)^2 + K^{-1} d_X(x, y) - C \le d_Y(f(x), f(y)) \le Q d_X(x, y)^2 + K d_X(x, y) + C$,
matching Example 3.1 (where $Q = 0$ recovers a standard $(K, C)$-quasi-isometry via Lean's
$0^{-1} = 0$). -/
def IsQuadraticQuasiIsometry (Q K C : ℝ) (dX : X → X → ℝ) (dY : Y → Y → ℝ) (f : X → Y) : Prop :=
  0 ≤ Q ∧ 1 ≤ K ∧ 0 ≤ C ∧
    ∀ x y : X,
      Q⁻¹ * dX x y ^ 2 + K⁻¹ * dX x y - C ≤ dY (f x) (f y) ∧
        dY (f x) (f y) ≤ Q * dX x y ^ 2 + K * dX x y + C

/-- Definitional unfolding of `IsQuadraticQuasiIsometry`. -/
lemma isQuadraticQuasiIsometry_def (Q K C : ℝ) (dX : X → X → ℝ) (dY : Y → Y → ℝ) (f : X → Y) :
    IsQuadraticQuasiIsometry Q K C dX dY f =
      (0 ≤ Q ∧ 1 ≤ K ∧ 0 ≤ C ∧
        ∀ x y : X,
          Q⁻¹ * dX x y ^ 2 + K⁻¹ * dX x y - C ≤ dY (f x) (f y) ∧
            dY (f x) (f y) ≤ Q * dX x y ^ 2 + K * dX x y + C) :=
  rfl

/-- Logical characterization of `IsQuadraticQuasiIsometry`. -/
@[simp, grind =]
lemma isQuadraticQuasiIsometry_iff {Q K C : ℝ} {dX : X → X → ℝ} {dY : Y → Y → ℝ}
    {f : X → Y} :
    IsQuadraticQuasiIsometry Q K C dX dY f ↔
      0 ≤ Q ∧ 1 ≤ K ∧ 0 ≤ C ∧
        ∀ x y : X,
          Q⁻¹ * dX x y ^ 2 + K⁻¹ * dX x y - C ≤ dY (f x) (f y) ∧
            dY (f x) (f y) ≤ Q * dX x y ^ 2 + K * dX x y + C :=
  Iff.rfl

/-- A surjective quadratic $(Q, K, C)$-quasi-isometry from a $(b, c)$-metric space $(X, d_X)$ onto a
semimetric space $(Y, d_Y)$ induces a generalized $(a', b', c')$-metric structure on $Y$ with
$a' = 2 Q b^2 K^2$, $b' = b K^2 + 4 Q b^2 C K^2 + 2 Q b c K$, and
$c' = Q (2 b K C + c)^2 + 2 b C K^2 + K c + C$. -/
theorem isGeneralizedABCMetric_target_of_surj {b c Q K C : ℝ}
    {dX : X → X → ℝ} {dY : Y → Y → ℝ} {f : X → Y}
    (hdX : IsBCMetric b c dX) (hdY : Metric.IsSemimetric dY)
    (hf : IsQuadraticQuasiIsometry Q K C dX dY f) (hsurj : Function.Surjective f) :
    IsGeneralizedABCMetric (2 * Q * b ^ 2 * K ^ 2)
      (b * K ^ 2 + 4 * Q * b ^ 2 * C * K ^ 2 + 2 * Q * b * c * K)
      (Q * (2 * b * K * C + c) ^ 2 + 2 * b * C * K ^ 2 + K * c + C) dY := by
  obtain ⟨hQ0, hK1, hC0, hqqi⟩ := hf
  have hKpos : 0 < K := zero_lt_one.trans_le hK1
  have hK2 : 1 ≤ K ^ 2 := by nlinarith
  have hb1 : 1 ≤ b := hdX.one_le
  have hb0 : 0 ≤ b := hdX.b_pos.le
  have hc0 : 0 ≤ c := hdX.c_nonneg
  have hbK2 : 1 ≤ b * K ^ 2 := by nlinarith
  have hrest_nn : 0 ≤ 4 * Q * b ^ 2 * C * K ^ 2 + 2 * Q * b * c * K := by positivity
  refine ⟨by positivity, by linarith, by positivity, hdY, fun u v w ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hsurj u
  obtain ⟨y, rfl⟩ := hsurj v
  obtain ⟨z, rfl⟩ := hsurj w
  have hd_xy : dX x y ≤ K * dY (f x) (f y) + K * C := by
    have hlo := (hqqi x y).1
    have hq_nn : 0 ≤ Q⁻¹ * dX x y ^ 2 := by positivity
    have hmul : K * (K⁻¹ * dX x y - C) ≤ K * dY (f x) (f y) :=
      mul_le_mul_of_nonneg_left (by linarith) hKpos.le
    have hsimp : K * (K⁻¹ * dX x y - C) = dX x y - K * C := by
      rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hKpos.ne', one_mul]
    linarith
  have hd_yz : dX y z ≤ K * dY (f y) (f z) + K * C := by
    have hlo := (hqqi y z).1
    have hq_nn : 0 ≤ Q⁻¹ * dX y z ^ 2 := by positivity
    have hmul : K * (K⁻¹ * dX y z - C) ≤ K * dY (f y) (f z) :=
      mul_le_mul_of_nonneg_left (by linarith) hKpos.le
    have hsimp : K * (K⁻¹ * dX y z - C) = dX y z - K * C := by
      rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hKpos.ne', one_mul]
    linarith
  have htri : dX x z ≤ b * (dX x y + dX y z) + c := hdX.triangle x y z
  have hS : dX x y + dX y z ≤ K * (dY (f x) (f y) + dY (f y) (f z)) + 2 * K * C := by linarith
  have htri_y : dX x z ≤ b * K * (dY (f x) (f y) + dY (f y) (f z)) + (2 * b * K * C + c) := by
    have hmul := mul_le_mul_of_nonneg_left hS hb0
    linarith
  have htri_sq : dX x z ^ 2 ≤
      (b * K * (dY (f x) (f y) + dY (f y) (f z)) + (2 * b * K * C + c)) ^ 2 :=
    pow_le_pow_left₀ (hdX.nonneg x z) htri_y 2
  have hsum_sq : (dY (f x) (f y) + dY (f y) (f z)) ^ 2 ≤
      2 * (dY (f x) (f y) ^ 2 + dY (f y) (f z) ^ 2) := by
    have : 0 ≤ (dY (f x) (f y) - dY (f y) (f z)) ^ 2 := sq_nonneg _
    linarith
  have h_expanded : dX x z ^ 2 ≤
      2 * b ^ 2 * K ^ 2 * (dY (f x) (f y) ^ 2 + dY (f y) (f z) ^ 2) +
        (4 * b ^ 2 * C * K ^ 2 + 2 * b * c * K) * (dY (f x) (f y) + dY (f y) (f z)) +
        (2 * b * K * C + c) ^ 2 := by
    have h_mid :
        (b * K * (dY (f x) (f y) + dY (f y) (f z)) + (2 * b * K * C + c)) ^ 2 =
          b ^ 2 * K ^ 2 * (dY (f x) (f y) + dY (f y) (f z)) ^ 2 +
            (4 * b ^ 2 * C * K ^ 2 + 2 * b * c * K) * (dY (f x) (f y) + dY (f y) (f z)) +
            (2 * b * K * C + c) ^ 2 := by ring
    have h_quad :
        b ^ 2 * K ^ 2 * (dY (f x) (f y) + dY (f y) (f z)) ^ 2 ≤
          2 * b ^ 2 * K ^ 2 * (dY (f x) (f y) ^ 2 + dY (f y) (f z) ^ 2) := by
      have hmul := mul_le_mul_of_nonneg_left hsum_sq (by positivity : 0 ≤ b ^ 2 * K ^ 2)
      linarith
    linarith
  have hQ_bound : Q * dX x z ^ 2 ≤
      2 * Q * b ^ 2 * K ^ 2 * (dY (f x) (f y) ^ 2 + dY (f y) (f z) ^ 2) +
        (4 * Q * b ^ 2 * C * K ^ 2 + 2 * Q * b * c * K) * (dY (f x) (f y) + dY (f y) (f z)) +
        Q * (2 * b * K * C + c) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left h_expanded hQ0
    linarith
  have hK_bound : K * dX x z ≤
      b * K ^ 2 * (dY (f x) (f y) + dY (f y) (f z)) + 2 * b * C * K ^ 2 + K * c := by
    have hmul := mul_le_mul_of_nonneg_left htri_y hKpos.le
    linarith
  have hhi := (hqqi x z).2
  linarith

end GeneralizedABCMetric

end Papers.arxiv_2202_05915
