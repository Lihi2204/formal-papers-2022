module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Eduardo Osorio Acevedo, Henry Mauricio
   Sánchez Sanabria, "Pointed Gromov-Hausdorff Topological Stability for non-compact metric
   spaces", arXiv:2204.06649, https://arxiv.org/abs/2204.06649. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.GromovHausdorff
public import Mathlib.Topology.MetricSpace.ProperSpace
public import PaperLib.Topology.Homeomorph.Conjugacy

/-!
# Metric and Pointed Gromov–Hausdorff Definitions

This module formalizes the metric, Gromov–Hausdorff, pointed Gromov–Hausdorff, map-convergence,
conjugacy, and global/pointed `C^0`-Gromov–Hausdorff definitions from Sections 2–3 of
`arXiv:2204.06649v1` (*Pointed Gromov-Hausdorff Topological Stability for non-compact metric
spaces* by Henry Mauricio Sánchez Sanabria and Luis Eduardo Osorio Acevedo) on canonical
`Mathlib` metric carriers under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2204.06649».epsTube`, `Papers.«arxiv-2204.06649».intrinsicGHDist`,
  `Papers.«arxiv-2204.06649».IsAlphaClose`, `Papers.«arxiv-2204.06649».distortion`,
  `Papers.«arxiv-2204.06649».distortionOn`, `Papers.«arxiv-2204.06649».IsGHApprox`,
  `Papers.«arxiv-2204.06649».ghApproxDist`: open `ε`-tubes, intrinsic Gromov–Hausdorff distance,
  `α`-closeness, map distortion, compact `ε`-Gromov–Hausdorff approximations, and
  approximation-based Gromov–Hausdorff distance.
- `Papers.«arxiv-2204.06649».IsPointedGHApprox`,
  `Papers.«arxiv-2204.06649».pointedGHApproxDist`,
  `Papers.«arxiv-2204.06649».ArePointedIsometric`,
  `Papers.«arxiv-2204.06649».TendstoPointedGHApprox`,
  `Papers.«arxiv-2204.06649».IsMultiPointedGHApprox`,
  `Papers.«arxiv-2204.06649».IsLipschitzCoLipschitz`: pointed and multi-pointed
  `ε`-Gromov–Hausdorff approximations, pointed Gromov–Hausdorff distance and convergence, pointed
  isometry, and `C`-Lipschitz co-Lipschitz maps.
- `Papers.«arxiv-2204.06649».TendstoPointViaApprox`,
  `Papers.«arxiv-2204.06649».TendstoMapPointedGH`,
  `Papers.«arxiv-2204.06649».IsEquicontinuousFamily`,
  `Papers.«arxiv-2204.06649».AreIsometricallyConjugate`,
  `Papers.«arxiv-2204.06649».ArePointedIsometricallyConjugate`,
  `Papers.«arxiv-2204.06649».IsLocallyIsometricOn`,
  `Papers.«arxiv-2204.06649».IsLocallyHomeomorphicOn`,
  `Papers.«arxiv-2204.06649».IsLocallyIsometricLiteral`,
  `Papers.«arxiv-2204.06649».IsLocallyHomeomorphicLiteral`: pointed Gromov–Hausdorff convergence
  of points and maps, equicontinuous families, and global/local conjugacies.
- `Papers.«arxiv-2204.06649».c0Dist`, `Papers.«arxiv-2204.06649».c0GHDist`,
  `Papers.«arxiv-2204.06649».IsTwoPointedGHApprox`, `Papers.«arxiv-2204.06649».localC0Dist`,
  `Papers.«arxiv-2204.06649».IsPointedC0GHAdmissible`,
  `Papers.«arxiv-2204.06649».pointedC0GHEDist`, `Papers.«arxiv-2204.06649».pointedC0GHDist`:
  compact and pointed `C^0`-Gromov–Hausdorff distances.

## Source correspondence

- `pGHstable1.tex` (`arXiv:2204.06649v1`), Section 2 (L154–660)
  and Section 3 (L838–865).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2204_06649

open Set Filter Function Metric GromovHausdorff
open scoped Topology ENNReal

universe u v w

/-! ### Section 2.1: Open tubes, Hausdorff & Gromov–Hausdorff distances, and distortion -/

/-- Open `ε`-tube `N_ε(A) = {z ∈ Z : infDist z A < ε} = ⋃ a ∈ A, ball a ε` around `A : Set Z`,
matching `Metric.thickening ε A`. -/
abbrev epsTube {Z : Type*} [PseudoMetricSpace Z] (ε : ℝ) (A : Set Z) : Set Z :=
  Metric.thickening ε A

/-- Characterization of the open `ε`-tube as the union of open `ε`-balls centered at `A`. -/
theorem epsTube_eq_biUnion_ball {Z : Type*} [PseudoMetricSpace Z] (ε : ℝ) (A : Set Z) :
    epsTube ε A = ⋃ a ∈ A, Metric.ball a ε :=
  Metric.thickening_eq_biUnion_ball

/-- Intrinsic Gromov–Hausdorff distance `d̂_GH(X, Y)` between metric spaces `X : Type u` and
`Y : Type v`, defined as the infimum of `Metric.hausdorffDist (range φ) (range ψ)` over all
metric spaces `Z : Type (max u v)` and isometric embeddings `φ : X → Z`, `ψ : Y → Z`. -/
def intrinsicGHDist (X : Type u) (Y : Type v) [MetricSpace X] [MetricSpace Y] : ℝ :=
  sInf {r : ℝ | ∃ (Z : Type (max u v)) (_ : MetricSpace Z) (φ : X → Z) (ψ : Y → Z),
    Isometry φ ∧ Isometry ψ ∧ r = Metric.hausdorffDist (range φ) (range ψ)}

/-- Unfolding lemma for `intrinsicGHDist`. -/
theorem intrinsicGHDist_def (X : Type u) (Y : Type v) [MetricSpace X] [MetricSpace Y] :
    intrinsicGHDist X Y =
      sInf {r : ℝ | ∃ (Z : Type (max u v)) (_ : MetricSpace Z) (φ : X → Z) (ψ : Y → Z),
        Isometry φ ∧ Isometry ψ ∧ r = Metric.hausdorffDist (range φ) (range ψ)} := rfl

/-- Two maps `φ ψ : X → Y` into a pseudometric space are `α`-close if `dist (φ x) (ψ x) ≤ α` for
every `x : X`. -/
def IsAlphaClose {X Y : Type*} [PseudoMetricSpace Y] (α : ℝ) (φ ψ : X → Y) : Prop :=
  ∀ x : X, dist (φ x) (ψ x) ≤ α

@[simp, grind =]
theorem isAlphaClose_iff {X Y : Type*} [PseudoMetricSpace Y] {α : ℝ} {φ ψ : X → Y} :
    IsAlphaClose α φ ψ ↔ ∀ x : X, dist (φ x) (ψ x) ≤ α := Iff.rfl

/-- Extended-nonnegative-real distortion of `i : X → Y` restricted to `U : Set X`. -/
def edistortionOn {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (i : X → Y) (U : Set X) : ℝ≥0∞ :=
  ⨆ x₁ ∈ U, ⨆ x₂ ∈ U, ENNReal.ofReal |dist (i x₁) (i x₂) - dist x₁ x₂|

/-- Unfolding lemma for `edistortionOn`. -/
theorem edistortionOn_def {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (i : X → Y) (U : Set X) :
    edistortionOn i U =
      ⨆ x₁ ∈ U, ⨆ x₂ ∈ U, ENNReal.ofReal |dist (i x₁) (i x₂) - dist x₁ x₂| := rfl

/-- Pairwise distance-distortion bound extracted from `edistortionOn i U ≤ ENNReal.ofReal c`. -/
theorem abs_dist_sub_le_of_edistortionOn_le {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {i : X → Y} {U : Set X} {c : ℝ} (hc : 0 ≤ c)
    (h : edistortionOn i U ≤ ENNReal.ofReal c) {x₁ x₂ : X} (hx₁ : x₁ ∈ U) (hx₂ : x₂ ∈ U) :
    |dist (i x₁) (i x₂) - dist x₁ x₂| ≤ c := by
  have hle : ENNReal.ofReal |dist (i x₁) (i x₂) - dist x₁ x₂| ≤ ENNReal.ofReal c :=
    (le_biSup (fun z ↦ ENNReal.ofReal |dist (i x₁) (i z) - dist x₁ z|) hx₂).trans
      ((le_biSup (fun w ↦ ⨆ z ∈ U, ENNReal.ofReal |dist (i w) (i z) - dist w z|) hx₁).trans h)
  exact (ENNReal.ofReal_le_ofReal_iff hc).mp hle

/-- Monotonicity of `edistortionOn` with respect to subset inclusion. -/
theorem edistortionOn_mono {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (i : X → Y) {U V : Set X} (hUV : U ⊆ V) : edistortionOn i U ≤ edistortionOn i V :=
  iSup₂_le fun x₁ hx₁ ↦ iSup₂_le fun _ hx₂ ↦
    (le_biSup (fun z ↦ ENNReal.ofReal |dist (i x₁) (i z) - dist x₁ z|) (hUV hx₂)).trans
      (le_biSup (fun w ↦ ⨆ z ∈ V, ENNReal.ofReal |dist (i w) (i z) - dist w z|) (hUV hx₁))

/-- Upper bound criterion for `edistortionOn i U ≤ ENNReal.ofReal c`. -/
theorem edistortionOn_le_of_forall {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {i : X → Y} {U : Set X} {c : ℝ}
    (h : ∀ x₁ ∈ U, ∀ x₂ ∈ U, |dist (i x₁) (i x₂) - dist x₁ x₂| ≤ c) :
    edistortionOn i U ≤ ENNReal.ofReal c :=
  iSup₂_le fun x₁ hx₁ ↦ iSup₂_le fun x₂ hx₂ ↦ ENNReal.ofReal_le_ofReal (h x₁ hx₁ x₂ hx₂)

/-- Extended-nonnegative-real global distortion `dis(i)` of `i : X → Y` on `univ`. -/
def edistortion {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] (i : X → Y) : ℝ≥0∞ :=
  edistortionOn i univ

/-- Real-valued distortion `dis(i)|_U` of `i : X → Y` restricted to `U : Set X`. -/
def distortionOn {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (i : X → Y) (U : Set X) : ℝ :=
  (edistortionOn i U).toReal

/-- Real-valued global distortion `dis(i)` of `i : X → Y`. -/
def distortion {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] (i : X → Y) : ℝ :=
  (edistortion i).toReal

/-- Pairwise distance-distortion bound extracted from `edistortion i ≤ ENNReal.ofReal c`. -/
theorem abs_dist_sub_le_of_edistortion_le {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {i : X → Y} {c : ℝ} (hc : 0 ≤ c)
    (h : edistortion i ≤ ENNReal.ofReal c) (x₁ x₂ : X) :
    |dist (i x₁) (i x₂) - dist x₁ x₂| ≤ c :=
  abs_dist_sub_le_of_edistortionOn_le hc h (mem_univ x₁) (mem_univ x₂)

/-- A map `i : X → Y` is an `ε`-Gromov–Hausdorff approximation (`i ∈ App_ε(X, Y)`) if `0 < ε`,
`edistortion i < ENNReal.ofReal ε`, and `epsTube ε (range i) = univ` (`N_ε(i(X)) = Y`). -/
def IsGHApprox {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (ε : ℝ) (i : X → Y) : Prop :=
  0 < ε ∧ edistortion i < ENNReal.ofReal ε ∧ epsTube ε (range i) = univ

@[simp, grind =]
theorem isGHApprox_iff {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {ε : ℝ} {i : X → Y} :
    IsGHApprox ε i ↔
      0 < ε ∧ edistortion i < ENNReal.ofReal ε ∧ epsTube ε (range i) = univ := Iff.rfl

/-- Approximation-based Gromov–Hausdorff distance `d_GH(X, Y) = inf {ε > 0 : ∃ i ∈ App_ε(X, Y),
∃ j ∈ App_ε(Y, X)}`. -/
def ghApproxDist (X Y : Type*) [PseudoMetricSpace X] [PseudoMetricSpace Y] : ℝ :=
  sInf {ε : ℝ | 0 < ε ∧ (∃ i : X → Y, IsGHApprox ε i) ∧ (∃ j : Y → X, IsGHApprox ε j)}

/-- Unfolding lemma for `ghApproxDist`. -/
theorem ghApproxDist_def (X Y : Type*) [PseudoMetricSpace X] [PseudoMetricSpace Y] :
    ghApproxDist X Y =
      sInf {ε : ℝ | 0 < ε ∧ (∃ i : X → Y, IsGHApprox ε i) ∧ (∃ j : Y → X, IsGHApprox ε j)} := rfl

/-! ### Section 2.2: Pointed and multi-pointed Gromov–Hausdorff approximations -/

/-- A map `i : X → Y` is an `ε`-pointed Gromov–Hausdorff approximation
(`i ∈ Appr_ε((X, x), (Y, y))`) if `0 < ε`, `i x = y`, the distortion of `i` on `ball x (1 / ε)`
is strictly less than `ε`, and `ball y (1 / ε - ε) ⊆ epsTube ε (i '' ball x (1 / ε))`. -/
def IsPointedGHApprox {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (ε : ℝ) (x : X) (y : Y) (i : X → Y) : Prop :=
  0 < ε ∧ i x = y ∧
    edistortionOn i (Metric.ball x (1 / ε)) < ENNReal.ofReal ε ∧
    Metric.ball y (1 / ε - ε) ⊆ epsTube ε (i '' Metric.ball x (1 / ε))

@[simp, grind =]
theorem isPointedGHApprox_iff {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {ε : ℝ} {x : X} {y : Y} {i : X → Y} :
    IsPointedGHApprox ε x y i ↔
      0 < ε ∧ i x = y ∧
        edistortionOn i (Metric.ball x (1 / ε)) < ENNReal.ofReal ε ∧
        Metric.ball y (1 / ε - ε) ⊆ epsTube ε (i '' Metric.ball x (1 / ε)) := Iff.rfl

/-- Ball-inclusion consequence `i '' ball x r ⊆ ball y (r + ε)` for `r ≤ 1 / ε` and
`i ∈ Appr_ε((X, x), (Y, y))`. -/
theorem IsPointedGHApprox.image_ball_subset {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {ε r : ℝ} {x : X} {y : Y} {i : X → Y}
    (hi : IsPointedGHApprox ε x y i) (hr : r ≤ 1 / ε) :
    i '' Metric.ball x r ⊆ Metric.ball y (r + ε) := by
  rcases hi with ⟨hε, hix, hdis, -⟩
  rintro _ ⟨p, hp, rfl⟩
  have hp' : p ∈ Metric.ball x (1 / ε) := Metric.ball_subset_ball hr hp
  have hx' : x ∈ Metric.ball x (1 / ε) := Metric.mem_ball_self (one_div_pos.mpr hε)
  have hd := abs_dist_sub_le_of_edistortionOn_le hε.le hdis.le hp' hx'
  rw [hix] at hd
  rw [Metric.mem_ball] at hp ⊢
  linarith [(abs_le.mp hd).2]

/-- Pointed Gromov–Hausdorff distance `d^p_GH((X, x), (Y, y))` via pointed approximations. -/
def pointedGHApproxDist {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (x : X) (y : Y) : ℝ :=
  sInf {ε : ℝ | 0 < ε ∧ (∃ i : X → Y, IsPointedGHApprox ε x y i) ∧
    (∃ j : Y → X, IsPointedGHApprox ε y x j)}

/-- Unfolding lemma for `pointedGHApproxDist`. -/
theorem pointedGHApproxDist_def {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (x : X) (y : Y) :
    pointedGHApproxDist x y =
      sInf {ε : ℝ | 0 < ε ∧ (∃ i : X → Y, IsPointedGHApprox ε x y i) ∧
        (∃ j : Y → X, IsPointedGHApprox ε y x j)} := rfl

/-- Two pointed pseudometric spaces `(X, x)` and `(Y, y)` are isometric if there exists a
surjective isometry `h : X ≃ᵢ Y` mapping `x` to `y`. -/
def ArePointedIsometric {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (x : X) (y : Y) : Prop :=
  ∃ h : X ≃ᵢ Y, h x = y

@[simp, grind =]
theorem arePointedIsometric_iff {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {x : X} {y : Y} :
    ArePointedIsometric x y ↔ ∃ h : X ≃ᵢ Y, h x = y := Iff.rfl

/-- Convergence `(X_k, x_k) → (X, x)` in the pointed Gromov–Hausdorff approximation distance:
`Tendsto (fun k ↦ pointedGHApproxDist (xSeq k) x) atTop (𝓝 0)`. -/
def TendstoPointedGHApprox {Xk : ℕ → Type*} {X : Type*} [∀ k, PseudoMetricSpace (Xk k)]
    [PseudoMetricSpace X] (xSeq : ∀ k, Xk k) (x : X) : Prop :=
  Tendsto (fun k ↦ pointedGHApproxDist (xSeq k) x) atTop (𝓝 0)

@[simp, grind =]
theorem tendstoPointedGHApprox_iff {Xk : ℕ → Type*} {X : Type*} [∀ k, PseudoMetricSpace (Xk k)]
    [PseudoMetricSpace X] {xSeq : ∀ k, Xk k} {x : X} :
    TendstoPointedGHApprox xSeq x ↔
      Tendsto (fun k ↦ pointedGHApproxDist (xSeq k) x) atTop (𝓝 0) := Iff.rfl

/-- Multi-pointed `ε`-Gromov–Hausdorff approximation `i ∈ Appr_ε((X, x_1..x_k), (Y, y_1..y_k))`
indexed by `Fin k`: `0 < ε` and `IsPointedGHApprox ε (xs n) (ys n) i` for every `n : Fin k`. -/
def IsMultiPointedGHApprox {k : ℕ} {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (ε : ℝ) (xs : Fin k → X) (ys : Fin k → Y) (i : X → Y) : Prop :=
  0 < ε ∧ ∀ n : Fin k,
    i (xs n) = ys n ∧
    edistortionOn i (Metric.ball (xs n) (1 / ε)) < ENNReal.ofReal ε ∧
    Metric.ball (ys n) (1 / ε - ε) ⊆ epsTube ε (i '' Metric.ball (xs n) (1 / ε))

@[simp, grind =]
theorem isMultiPointedGHApprox_iff {k : ℕ} {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {ε : ℝ} {xs : Fin k → X} {ys : Fin k → Y} {i : X → Y} :
    IsMultiPointedGHApprox ε xs ys i ↔
      0 < ε ∧ ∀ n : Fin k,
        i (xs n) = ys n ∧
        edistortionOn i (Metric.ball (xs n) (1 / ε)) < ENNReal.ofReal ε ∧
        Metric.ball (ys n) (1 / ε - ε) ⊆ epsTube ε (i '' Metric.ball (xs n) (1 / ε)) := Iff.rfl

/-- A map `f : X → Y` between pseudometric spaces is `C`-Lipschitz and co-Lipschitz (`C`-LcL) if
`0 < C` and `ball (f x) (C⁻¹ * r) ⊆ f '' ball x r ⊆ ball (f x) (C * r)` for all `x : X` and
`r > 0`. -/
def IsLipschitzCoLipschitz {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (C : ℝ) (f : X → Y) : Prop :=
  0 < C ∧ ∀ x : X, ∀ r > 0,
    Metric.ball (f x) (C⁻¹ * r) ⊆ f '' Metric.ball x r ∧
      f '' Metric.ball x r ⊆ Metric.ball (f x) (C * r)

@[simp, grind =]
theorem isLipschitzCoLipschitz_iff {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {C : ℝ} {f : X → Y} :
    IsLipschitzCoLipschitz C f ↔
      0 < C ∧ ∀ x : X, ∀ r > 0,
        Metric.ball (f x) (C⁻¹ * r) ⊆ f '' Metric.ball x r ∧
          f '' Metric.ball x r ⊆ Metric.ball (f x) (C * r) := Iff.rfl

/-! ### Section 2.3–2.4: Convergence of maps and global/local conjugacies -/

/-- Point convergence `p_k → p` along pointed Gromov–Hausdorff approximations `i_k : X_k → X`:
`Tendsto (fun k ↦ dist (iSeq k (pSeq k)) p) atTop (𝓝 0)`. -/
def TendstoPointViaApprox {Xk : ℕ → Type*} {X : Type*} [PseudoMetricSpace X]
    (iSeq : ∀ k, Xk k → X) (pSeq : ∀ k, Xk k) (p : X) : Prop :=
  Tendsto (fun k ↦ dist (iSeq k (pSeq k)) p) atTop (𝓝 0)

@[simp, grind =]
theorem tendstoPointViaApprox_iff {Xk : ℕ → Type*} {X : Type*} [PseudoMetricSpace X]
    {iSeq : ∀ k, Xk k → X} {pSeq : ∀ k, Xk k} {p : X} :
    TendstoPointViaApprox iSeq pSeq p ↔
      Tendsto (fun k ↦ dist (iSeq k (pSeq k)) p) atTop (𝓝 0) := Iff.rfl

/-- Subsequential pointed Gromov–Hausdorff convergence of a sequence of maps `f_k : X_k → Y_k` to
`f : X → Y` with respect to approximating sequences `i_k : X_k → X` and `j_k : Y_k → Y`. -/
def TendstoMapPointedGH {Xk Yk : ℕ → Type*} {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (iSeq : ∀ k, Xk k → X) (jSeq : ∀ k, Yk k → Y)
    (fSeq : ∀ k, Xk k → Yk k) (f : X → Y) : Prop :=
  ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ∀ (pSeq : ∀ j, Xk (φ j)) (p : X),
      Tendsto (fun j ↦ dist (iSeq (φ j) (pSeq j)) p) atTop (𝓝 0) →
        Tendsto (fun j ↦ dist (jSeq (φ j) (fSeq (φ j) (pSeq j))) (f p)) atTop (𝓝 0)

/-- Uniform equicontinuity of an indexed family of maps `f_i : X_i → Y_i` across varying metric
spaces: for every `ε > 0` there exists `δ > 0` such that `dist x y < δ` implies
`dist (f_i x) (f_i y) < ε` for all `i` and `x, y ∈ X_i`. -/
def IsEquicontinuousFamily {ι : Type*} {Xi Yi : ι → Type*} [∀ i, PseudoMetricSpace (Xi i)]
    [∀ i, PseudoMetricSpace (Yi i)] (f : ∀ i, Xi i → Yi i) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ (i : ι) (x y : Xi i), dist x y < δ → dist (f i x) (f i y) < ε

@[simp, grind =]
theorem isEquicontinuousFamily_iff {ι : Type*} {Xi Yi : ι → Type*}
    [∀ i, PseudoMetricSpace (Xi i)] [∀ i, PseudoMetricSpace (Yi i)] {f : ∀ i, Xi i → Yi i} :
    IsEquicontinuousFamily f ↔
      ∀ ε > 0, ∃ δ > 0, ∀ (i : ι) (x y : Xi i), dist x y < δ → dist (f i x) (f i y) < ε := Iff.rfl

/-- Global isometric conjugacy between self-maps `f : X → X` and `g : Y → Y`: existence of a
surjective isometry `h : X ≃ᵢ Y` with `Semiconj h f g`. -/
def AreIsometricallyConjugate {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → X) (g : Y → Y) : Prop :=
  ∃ h : X ≃ᵢ Y, Function.Semiconj h f g

@[simp, grind =]
theorem areIsometricallyConjugate_iff {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → X} {g : Y → Y} :
    AreIsometricallyConjugate f g ↔ ∃ h : X ≃ᵢ Y, Function.Semiconj h f g := Iff.rfl

/-- Pointed isometric conjugacy between pointed dynamical triples `(X, x, f)` and `(Y, y, g)`:
existence of a surjective isometry `h : X ≃ᵢ Y` with `h x = y` and `Semiconj h f g`. -/
def ArePointedIsometricallyConjugate {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (x : X) (f : X → X) (y : Y) (g : Y → Y) : Prop :=
  ∃ h : X ≃ᵢ Y, h x = y ∧ Function.Semiconj h f g

@[simp, grind =]
theorem arePointedIsometricallyConjugate_iff {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {x : X} {f : X → X} {y : Y} {g : Y → Y} :
    ArePointedIsometricallyConjugate x f y g ↔
      ∃ h : X ≃ᵢ Y, h x = y ∧ Function.Semiconj h f g := Iff.rfl

/-- Local isometric conjugacy of `f|_U` to `g|_V`: existence of a surjective isometry
`h : ↥(U ∪ f '' U) ≃ᵢ ↥(V ∪ g '' V)` mapping `U` onto `V` and intertwining `f` and `g` on `U`. -/
def IsLocallyIsometricOn {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → X) (g : Y → Y) (U : Set X) (V : Set Y) : Prop :=
  ∃ h : ↥(U ∪ f '' U) ≃ᵢ ↥(V ∪ g '' V),
    Subtype.val '' (h '' {p | p.1 ∈ U}) = V ∧
      ∀ x (hx : x ∈ U),
        (h ⟨f x, Or.inr ⟨x, hx, rfl⟩⟩ : Y) = g (h ⟨x, Or.inl hx⟩ : Y)

/-- Local homeomorphic conjugacy of `f|_U` to `g|_V`: existence of a homeomorphism
`h : ↥(U ∪ f '' U) ≃ₜ ↥(V ∪ g '' V)` mapping `U` onto `V` and intertwining `f` and `g` on `U`. -/
def IsLocallyHomeomorphicOn {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → X) (g : Y → Y) (U : Set X) (V : Set Y) : Prop :=
  ∃ h : ↥(U ∪ f '' U) ≃ₜ ↥(V ∪ g '' V),
    Subtype.val '' (h '' {p | p.1 ∈ U}) = V ∧
      ∀ x (hx : x ∈ U),
        (h ⟨f x, Or.inr ⟨x, hx, rfl⟩⟩ : Y) = g (h ⟨x, Or.inl hx⟩ : Y)

/-- Universal-open-set local isometry predicate quantifying over all open subsets `U ⊆ X` and
`V ⊆ Y`. -/
def IsLocallyIsometricLiteral {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → X) (g : Y → Y) : Prop :=
  ∀ (U : Set X) (V : Set Y), IsOpen U → IsOpen V → IsLocallyIsometricOn f g U V

/-- Universal-open-set local homeomorphism predicate quantifying over all open subsets `U ⊆ X`
and `V ⊆ Y`. -/
def IsLocallyHomeomorphicLiteral {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → X) (g : Y → Y) : Prop :=
  ∀ (U : Set X) (V : Set Y), IsOpen U → IsOpen V → IsLocallyHomeomorphicOn f g U V

/-! ### Section 2.5 & Section 3: Compact and pointed `C^0`-Gromov–Hausdorff distances -/

/-- Extended-nonnegative-real `C^0`-distance `sup_{x ∈ X} edist (f x) (g x)` between `f, g : X → Y`.
-/
def ec0Dist {X Y : Type*} [PseudoMetricSpace Y] (f g : X → Y) : ℝ≥0∞ :=
  ⨆ x : X, edist (f x) (g x)

/-- Real-valued `C^0`-distance `d_{C^0}(f, g) = sup_{x ∈ X} dist (f x) (g x)`. -/
def c0Dist {X Y : Type*} [PseudoMetricSpace Y] (f g : X → Y) : ℝ :=
  (ec0Dist f g).toReal

/-- Pointwise distance bound extracted from `ec0Dist f g ≤ ENNReal.ofReal c`. -/
theorem dist_le_of_ec0Dist_le {X Y : Type*} [PseudoMetricSpace Y] {f g : X → Y} {c : ℝ}
    (hc : 0 ≤ c) (h : ec0Dist f g ≤ ENNReal.ofReal c) (x : X) :
    dist (f x) (g x) ≤ c := by
  have hle : edist (f x) (g x) ≤ ENNReal.ofReal c := (le_iSup (fun z ↦ edist (f z) (g z)) x).trans h
  rw [edist_dist] at hle
  exact (ENNReal.ofReal_le_ofReal_iff hc).mp hle

/-- Upper bound criterion for `ec0Dist f g ≤ ENNReal.ofReal c`. -/
theorem ec0Dist_le_of_forall {X Y : Type*} [PseudoMetricSpace Y] {f g : X → Y} {c : ℝ}
    (h : ∀ x : X, dist (f x) (g x) ≤ c) : ec0Dist f g ≤ ENNReal.ofReal c :=
  iSup_le fun x ↦ by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (h x)

/-- Compact `C^0`-Gromov–Hausdorff distance `d_{GH^0}(f, g)` of Arbieto–Morales between self-maps
`f : X → X` and `g : Y → Y`. -/
def c0GHDist {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → X) (g : Y → Y) : ℝ :=
  sInf {ε : ℝ | 0 < ε ∧ ∃ (i : X → Y) (j : Y → X),
    IsGHApprox ε i ∧ IsGHApprox ε j ∧
    ec0Dist (g ∘ i) (i ∘ f) < ENNReal.ofReal ε ∧
    ec0Dist (j ∘ g) (f ∘ j) < ENNReal.ofReal ε}

/-- Unfolding lemma for `c0GHDist`. -/
theorem c0GHDist_def {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (f : X → X) (g : Y → Y) :
    c0GHDist f g =
      sInf {ε : ℝ | 0 < ε ∧ ∃ (i : X → Y) (j : Y → X),
        IsGHApprox ε i ∧ IsGHApprox ε j ∧
        ec0Dist (g ∘ i) (i ∘ f) < ENNReal.ofReal ε ∧
        ec0Dist (j ∘ g) (f ∘ j) < ENNReal.ofReal ε} := rfl

/-- Two-pointed `ε`-Gromov–Hausdorff approximation `i ∈ App_ε((X, x₁, x₂), (Y, y₁, y₂))`:
specialization of `IsMultiPointedGHApprox` to `![x₁, x₂]` and `![y₁, y₂]`. -/
def IsTwoPointedGHApprox {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (ε : ℝ) (x₁ x₂ : X) (y₁ y₂ : Y) (i : X → Y) : Prop :=
  IsMultiPointedGHApprox ε ![x₁, x₂] ![y₁, y₂] i

/-- Explicit conjunction characterization of `IsTwoPointedGHApprox`. -/
theorem isTwoPointedGHApprox_iff {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {ε : ℝ} {x₁ x₂ : X} {y₁ y₂ : Y} {i : X → Y} :
    IsTwoPointedGHApprox ε x₁ x₂ y₁ y₂ i ↔
      IsPointedGHApprox ε x₁ y₁ i ∧ IsPointedGHApprox ε x₂ y₂ i := by
  simp only [IsTwoPointedGHApprox, isMultiPointedGHApprox_iff, Fin.forall_fin_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, isPointedGHApprox_iff]
  tauto

/-- Extended-nonnegative-real local `C^0` supremum on `ball x (1 / ε)`:
`sup_{q ∈ ball x (1 / ε)} edist (u q) (v q)`. -/
def elocalC0Dist {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (ε : ℝ) (x : X) (u v : X → Y) : ℝ≥0∞ :=
  ⨆ q ∈ Metric.ball x (1 / ε), edist (u q) (v q)

/-- Real-valued local `C^0` supremum `d_{0, ε, p}(u, v)` on `ball x (1 / ε)`. -/
def localC0Dist {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (ε : ℝ) (x : X) (u v : X → Y) : ℝ :=
  (elocalC0Dist ε x u v).toReal

/-- Pointwise bound on `ball x (1 / ε)` extracted from `elocalC0Dist ε x u v ≤ ENNReal.ofReal c`. -/
theorem dist_le_of_elocalC0Dist_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {ε : ℝ} {x : X} {u v : X → Y} {c : ℝ} (hc : 0 ≤ c)
    (h : elocalC0Dist ε x u v ≤ ENNReal.ofReal c) {q : X} (hq : q ∈ Metric.ball x (1 / ε)) :
    dist (u q) (v q) ≤ c := by
  have hle : edist (u q) (v q) ≤ ENNReal.ofReal c :=
    (le_biSup (fun z ↦ edist (u z) (v z)) hq).trans h
  rw [edist_dist] at hle
  exact (ENNReal.ofReal_le_ofReal_iff hc).mp hle

/-- Upper bound criterion for `elocalC0Dist ε x u v ≤ ENNReal.ofReal c`. -/
theorem elocalC0Dist_le_of_forall {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {ε : ℝ} {x : X} {u v : X → Y} {c : ℝ}
    (h : ∀ q ∈ Metric.ball x (1 / ε), dist (u q) (v q) ≤ c) :
    elocalC0Dist ε x u v ≤ ENNReal.ofReal c :=
  iSup₂_le fun q hq ↦ by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (h q hq)

/-- Scale-`ε` admissibility predicate defining the set of scales in the pointed
`C^0`-Gromov–Hausdorff distance between `(X, x, f)` and `(Y, y, g)`. -/
def IsPointedC0GHAdmissible {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (ε : ℝ) (x : X) (f : X → X) (y : Y) (g : Y → Y) : Prop :=
  0 < ε ∧ ∃ (i : X → Y) (j : Y → X),
    IsTwoPointedGHApprox ε x (f x) y (g y) i ∧
    IsTwoPointedGHApprox ε y (g y) x (f x) j ∧
    elocalC0Dist ε x (i ∘ f) (g ∘ i) < ENNReal.ofReal ε ∧
    elocalC0Dist ε y (j ∘ g) (f ∘ j) < ENNReal.ofReal ε

@[simp, grind =]
theorem isPointedC0GHAdmissible_iff {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {ε : ℝ} {x : X} {f : X → X} {y : Y} {g : Y → Y} :
    IsPointedC0GHAdmissible ε x f y g ↔
      0 < ε ∧ ∃ (i : X → Y) (j : Y → X),
        IsTwoPointedGHApprox ε x (f x) y (g y) i ∧
        IsTwoPointedGHApprox ε y (g y) x (f x) j ∧
        elocalC0Dist ε x (i ∘ f) (g ∘ i) < ENNReal.ofReal ε ∧
        elocalC0Dist ε y (j ∘ g) (f ∘ j) < ENNReal.ofReal ε := Iff.rfl

/-- Extended-nonnegative-real pointed `C^0`-Gromov–Hausdorff distance, taking value `⊤` precisely
when no scale `ε > 0` satisfies `IsPointedC0GHAdmissible ε x f y g`. -/
def pointedC0GHEDist {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (x : X) (f : X → X) (y : Y) (g : Y → Y) : ℝ≥0∞ :=
  ⨅ (ε : ℝ) (_ : IsPointedC0GHAdmissible ε x f y g), ENNReal.ofReal ε

/-- Real-valued pointed `C^0`-Gromov–Hausdorff distance `d^p_{GH^0}((X, x, f), (Y, y, g))`. -/
def pointedC0GHDist {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (x : X) (f : X → X) (y : Y) (g : Y → Y) : ℝ :=
  sInf {ε : ℝ | IsPointedC0GHAdmissible ε x f y g}

/-- Unfolding lemma for `pointedC0GHDist`. -/
theorem pointedC0GHDist_def {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (x : X) (f : X → X) (y : Y) (g : Y → Y) :
    pointedC0GHDist x f y g = sInf {ε : ℝ | IsPointedC0GHAdmissible ε x f y g} := rfl

end Papers.arxiv_2204_06649
