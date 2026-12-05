module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramanpreet Kaur, "Baker Domain for a
   transcendental skew-product", arXiv:2212.04426, https://arxiv.org/abs/2212.04426. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Geometry.Manifold.Instances.Projectivization
public import TauCeti.Geometry.RealAlgebraic.HermitianProjectorEmbedding

/-!
# Projective Compactification of $\mathbb{C}^2$ in $\mathbb{C}\mathbb{P}^2$

This module sets up the projective compactification of $\mathbb{C}^2$ inside the complex
projective plane $\mathbb{C}\mathbb{P}^2$ (`ℙ ℂ (Fin 3 → ℂ)`) needed for Section 1 of
Ramanpreet Kaur, *Baker domain for a transcendental skew-product* (`arXiv:2212.04426v1`), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_04426.instMetricSpaceCP2`: metric space structure on
  `ℙ ℂ (Fin 3 → ℂ)` induced by the Hermitian projector embedding, whose topology agrees
  definitionally with the quotient topology.
* `Papers.arxiv_2212_04426.embedCP2`: the canonical affine embedding `(z, w) ↦ [z : w : 1]`.
* `Papers.arxiv_2212_04426.lineAtInfty`, `Papers.arxiv_2212_04426.pointAtInfty`,
  `Papers.arxiv_2212_04426.oneOneZero`, `Papers.arxiv_2212_04426.twoOneZero`: the line at
  infinity `{[p : q : 0]}`, points at infinity `[p : q : 0]`, `[1 : 1 : 0]`, and `[2 : 1 : 0]`.
* `Papers.arxiv_2212_04426.tendsto_embedCP2_pointAtInfty_of_snd`,
  `Papers.arxiv_2212_04426.tendsto_embedCP2_pointAtInfty_of_fst`,
  `Papers.arxiv_2212_04426.tendsto_embedCP2_pointAtInfty_imp_snd`,
  `Papers.arxiv_2212_04426.tendsto_embedCP2_pointAtInfty_imp_fst`,
  `Papers.arxiv_2212_04426.tendsto_embedCP2_oneOneZero_imp`,
  `Papers.arxiv_2212_04426.tendsto_embedCP2_twoOneZero_imp`,
  `Papers.arxiv_2212_04426.tendstoLocallyUniformlyOn_embedCP2_pointAtInfty_of_snd`,
  `Papers.arxiv_2212_04426.tendstoLocallyUniformlyOn_embedCP2_oneOneZero`,
  `Papers.arxiv_2212_04426.tendstoUniformlyOn_coords_of_embedCP2_oneOneZero`:
  pointwise and locally uniform convergence criteria to the line at infinity in affine charts.

## Source correspondence

* `main.tex`, Section 1 (lines 41--74):
  compactification $\mathbb{C}\mathbb{P}^2 = \mathbb{C}^2 \cup L_\infty$, affine embedding
  $(z, w) \mapsto [z : w : 1]$, and chart convergence to points at infinity $[p : q : 0]$.
-/

public section
noncomputable section

open Filter Function Metric Set Topology
open scoped ContDiff Manifold LinearAlgebra.Projectivization

namespace Papers.arxiv_2212_04426

/-! ### Metric Structure and Coordinates on $\mathbb{C}\mathbb{P}^2$ -/

/-- Flattened Hermitian projector representation `ℙ ℂ (Fin 3 → ℂ) → (Fin 3 × Fin 3 → ℂ)` used to
induce a compatible metric structure on $\mathbb{C}\mathbb{P}^2$. -/
def hermProjFlat (x : ℙ ℂ (Fin 3 → ℂ)) : Fin 3 × Fin 3 → ℂ :=
  fun q ↦ Projectivization.hermitianProjector x q.1 q.2

/-- `hermProjFlat` is a topological embedding of `ℙ ℂ (Fin 3 → ℂ)`. -/
theorem isEmbedding_hermProjFlat : Topology.IsEmbedding hermProjFlat := by
  have hcont : Continuous hermProjFlat :=
    continuous_pi fun q ↦
      ((continuous_apply q.2).comp (continuous_apply q.1)).comp
        Projectivization.continuous_hermitianProjector
  have hinj : Function.Injective hermProjFlat := fun x y h ↦
    Projectivization.hermitianProjector_injective <|
      Matrix.ext fun i j ↦ congrFun h (i, j)
  exact (hcont.isClosedEmbedding hinj).isEmbedding

/-- Compatible metric space structure on `ℙ ℂ (Fin 3 → ℂ)` whose induced topology equals the
projectivization quotient topology definitionally. -/
scoped instance instMetricSpaceCP2 : MetricSpace (ℙ ℂ (Fin 3 → ℂ)) :=
  isEmbedding_hermProjFlat.comapMetricSpace hermProjFlat

/-- Standard affine embedding $\mathbb{C}^2 \hookrightarrow \mathbb{C}\mathbb{P}^2$,
$(z, w) \mapsto [z : w : 1]$. -/
def embedCP2 (p : ℂ × ℂ) : ℙ ℂ (Fin 3 → ℂ) :=
  Projectivization.mk ℂ ![p.1, p.2, 1] (by intro h; exact one_ne_zero (congrFun h 2))

/-- Definitional formula for `embedCP2`. -/
theorem embedCP2_def (p : ℂ × ℂ) :
    embedCP2 p =
      Projectivization.mk ℂ ![p.1, p.2, 1] (by intro h; exact one_ne_zero (congrFun h 2)) := by
  rfl

/-- `embedCP2` coincides with the inverse of the standard affine chart at coordinate `2`. -/
theorem embedCP2_eq_affineChart_symm (p : ℂ × ℂ) :
    embedCP2 p = (Projectivization.affineChart (K := ℂ) (2 : Fin 3)).symm ![p.1, p.2] := by
  rw [embedCP2_def, Projectivization.affineChart_symm_apply]
  congr 1
  ext i
  fin_cases i <;> rfl

/-- Every image point `embedCP2 p` lies in the affine chart `affineOpen 2`. -/
@[simp]
theorem embedCP2_mem_affineOpen_two (p : ℂ × ℂ) :
    embedCP2 p ∈ Projectivization.affineOpen (K := ℂ) (2 : Fin 3) := by
  simp [embedCP2_def]

/-- Applying `affineChart 2` to `embedCP2 (z, w)` recovers `![z, w]`. -/
@[simp]
theorem affineChart_two_embedCP2 (p : ℂ × ℂ) :
    Projectivization.affineChart (K := ℂ) (2 : Fin 3) (embedCP2 p) = ![p.1, p.2] := by
  rw [embedCP2_eq_affineChart_symm]
  exact (Projectivization.affineChart (K := ℂ) (2 : Fin 3)).right_inv (by simp)

/-- The affine embedding `embedCP2 : ℂ × ℂ → ℙ ℂ (Fin 3 → ℂ)` is injective. -/
theorem injective_embedCP2 : Function.Injective embedCP2 := fun p q hpq ↦ by
  have hc := congrArg (Projectivization.affineChart (K := ℂ) (2 : Fin 3)) hpq
  rw [affineChart_two_embedCP2, affineChart_two_embedCP2] at hc
  exact Prod.ext (congrFun hc 0) (congrFun hc 1)

/-- The affine embedding `embedCP2 : ℂ × ℂ → ℙ ℂ (Fin 3 → ℂ)` is continuous. -/
theorem continuous_embedCP2 : Continuous embedCP2 := by
  have hpair : Continuous (fun p : ℂ × ℂ ↦ ![p.1, p.2]) :=
    continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_fst; exact continuous_snd]
  have hcomp : embedCP2 = (Projectivization.affineChart (K := ℂ) (2 : Fin 3)).symm ∘
      fun p : ℂ × ℂ ↦ ![p.1, p.2] := funext embedCP2_eq_affineChart_symm
  rw [hcomp]
  exact (Projectivization.continuous_affineChart_symm (2 : Fin 3)).comp hpair

/-- The affine embedding `embedCP2 : ℂ × ℂ → ℙ ℂ (Fin 3 → ℂ)` is holomorphically smooth
(`ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, Fin 2 → ℂ) ∞`). -/
theorem contMDiff_embedCP2 :
    ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, Fin 2 → ℂ) ∞ embedCP2 := by
  have hpair : ContDiff ℂ ∞ (fun p : ℂ × ℂ ↦ ![p.1, p.2]) :=
    contDiff_pi.mpr fun i ↦ by fin_cases i <;> [exact contDiff_fst; exact contDiff_snd]
  have hcomp : embedCP2 = (Projectivization.affineChart (K := ℂ) (2 : Fin 3)).symm ∘
      fun p : ℂ × ℂ ↦ ![p.1, p.2] := funext embedCP2_eq_affineChart_symm
  rw [hcomp]
  exact (Projectivization.contMDiff_affineChart_symm (𝕜 := ℂ) (2 : Fin 3) ∞).comp hpair.contMDiff

/-- The line at infinity $L_\infty = \mathbb{C}\mathbb{P}^2 \setminus \mathbb{C}^2 =
\{[p : q : 0]\}$ in $\mathbb{C}\mathbb{P}^2$. -/
def lineAtInfty : Set (ℙ ℂ (Fin 3 → ℂ)) :=
  (Projectivization.affineOpen (K := ℂ) (2 : Fin 3))ᶜ

/-- Definitional formula for `lineAtInfty`. -/
theorem lineAtInfty_def : lineAtInfty = (Projectivization.affineOpen (K := ℂ) (2 : Fin 3))ᶜ := by
  rfl

/-- Membership in `lineAtInfty` characterizes points outside `affineOpen 2`. -/
theorem mem_lineAtInfty_iff (x : ℙ ℂ (Fin 3 → ℂ)) :
    x ∈ lineAtInfty ↔ x ∉ Projectivization.affineOpen (K := ℂ) (2 : Fin 3) := by
  rfl

/-- Homogeneous coordinate characterization of `lineAtInfty`:
`[v₀ : v₁ : v₂] ∈ lineAtInfty ↔ v₂ = 0`. -/
@[simp]
theorem mk_mem_lineAtInfty_iff (v : Fin 3 → ℂ) (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv ∈ lineAtInfty ↔ v 2 = 0 := by
  simp [lineAtInfty]

/-- The line at infinity is closed in `ℙ ℂ (Fin 3 → ℂ)`. -/
theorem isClosed_lineAtInfty : IsClosed lineAtInfty :=
  (Projectivization.isOpen_affineOpen (K := ℂ) (2 : Fin 3)).isClosed_compl

/-- No affine point `embedCP2 p` lies on `lineAtInfty`. -/
@[simp]
theorem embedCP2_notMem_lineAtInfty (p : ℂ × ℂ) : embedCP2 p ∉ lineAtInfty := by
  simp [lineAtInfty]

/-- Homogeneous point $[p : q : 0]$ on the line at infinity for $(p, q) \ne (0, 0)$. -/
def pointAtInfty (p q : ℂ) (hpq : p ≠ 0 ∨ q ≠ 0) : ℙ ℂ (Fin 3 → ℂ) :=
  Projectivization.mk ℂ ![p, q, 0]
    (by intro h; rcases hpq with hp | hq <;> [exact hp (congrFun h 0); exact hq (congrFun h 1)])

/-- Proof-irrelevant congruence for `pointAtInfty`. -/
theorem pointAtInfty_proof_irrel (p q : ℂ) (h₁ h₂ : p ≠ 0 ∨ q ≠ 0) :
    pointAtInfty p q h₁ = pointAtInfty p q h₂ := by
  rfl

/-- Every `pointAtInfty p q hpq` lies in `lineAtInfty`. -/
@[simp]
theorem pointAtInfty_mem_lineAtInfty (p q : ℂ) (hpq : p ≠ 0 ∨ q ≠ 0) :
    pointAtInfty p q hpq ∈ lineAtInfty := by
  simp [pointAtInfty]

/-- Every point of `lineAtInfty` has the form `pointAtInfty p q hpq`. -/
theorem exists_eq_pointAtInfty {x : ℙ ℂ (Fin 3 → ℂ)} (hx : x ∈ lineAtInfty) :
    ∃ (p q : ℂ) (hpq : p ≠ 0 ∨ q ≠ 0), x = pointAtInfty p q hpq := by
  induction x using Projectivization.ind with | h v hv =>
  have hv2 : v 2 = 0 := (mk_mem_lineAtInfty_iff v hv).mp hx
  have hpq : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hv
    ext i
    fin_cases i <;> simp [h.1, h.2, hv2]
  refine ⟨v 0, v 1, hpq, ?_⟩
  dsimp [pointAtInfty]
  congr 1
  ext i
  fin_cases i <;> simp [hv2]

/-- The point $[1 : 1 : 0]$ on the line at infinity (limit of the Baker domain in Theorem 1). -/
def oneOneZero : ℙ ℂ (Fin 3 → ℂ) :=
  pointAtInfty 1 1 (Or.inl one_ne_zero)

/-- Definitional formula for `oneOneZero`. -/
theorem oneOneZero_def : oneOneZero = pointAtInfty 1 1 (Or.inl one_ne_zero) := by
  rfl

/-- Alternative `pointAtInfty` proof witness for `oneOneZero`. -/
theorem oneOneZero_eq_pointAtInfty (hpq : (1 : ℂ) ≠ 0 ∨ (1 : ℂ) ≠ 0) :
    oneOneZero = pointAtInfty 1 1 hpq := by
  rfl

/-- The point $[2 : 1 : 0]$ on the line at infinity. -/
def twoOneZero : ℙ ℂ (Fin 3 → ℂ) :=
  pointAtInfty 2 1 (Or.inl two_ne_zero)

/-- Definitional formula for `twoOneZero`. -/
theorem twoOneZero_def : twoOneZero = pointAtInfty 2 1 (Or.inl two_ne_zero) := by
  rfl

/-- Alternative `pointAtInfty` proof witness for `twoOneZero`. -/
theorem twoOneZero_eq_pointAtInfty (hpq : (2 : ℂ) ≠ 0 ∨ (1 : ℂ) ≠ 0) :
    twoOneZero = pointAtInfty 2 1 hpq := by
  rfl

/-- `[1 : 1 : 0]` lies on `lineAtInfty`. -/
@[simp]
theorem oneOneZero_mem_lineAtInfty : oneOneZero ∈ lineAtInfty :=
  pointAtInfty_mem_lineAtInfty 1 1 (Or.inl one_ne_zero)

/-- `[2 : 1 : 0]` lies on `lineAtInfty`. -/
@[simp]
theorem twoOneZero_mem_lineAtInfty : twoOneZero ∈ lineAtInfty :=
  pointAtInfty_mem_lineAtInfty 2 1 (Or.inl two_ne_zero)

/-- The points $[1 : 1 : 0]$ and $[2 : 1 : 0]$ at infinity are distinct. -/
theorem oneOneZero_ne_twoOneZero : oneOneZero ≠ twoOneZero := by
  intro h
  have hc := congrFun (congrArg (Projectivization.affineChart (K := ℂ) (1 : Fin 3)) h) 0
  simp [oneOneZero, twoOneZero, pointAtInfty] at hc

/-! ### Affine-Chart Coordinate Formulas and Convergence to `lineAtInfty` -/

/-- Left-inverse property of `Projectivization.affineChart i` on `Projectivization.affineOpen i`. -/
theorem affineChart_left_inv_of_mem_affineOpen (i : Fin 3) {x : ℙ ℂ (Fin 3 → ℂ)}
    (hx : x ∈ Projectivization.affineOpen (K := ℂ) i) :
    (Projectivization.affineChart (K := ℂ) i).symm
      (Projectivization.affineChart (K := ℂ) i x) = x :=
  (Projectivization.affineChart (K := ℂ) i).left_inv
    (by rwa [Projectivization.affineChart_source])

private lemma embedCP2_mem_affineOpen_zero_iff (u : ℂ × ℂ) :
    embedCP2 u ∈ Projectivization.affineOpen (K := ℂ) (0 : Fin 3) ↔ u.1 ≠ 0 := by
  rw [embedCP2_def, Projectivization.mk_mem_affineOpen_iff]
  rfl

private lemma embedCP2_mem_affineOpen_one_iff (u : ℂ × ℂ) :
    embedCP2 u ∈ Projectivization.affineOpen (K := ℂ) (1 : Fin 3) ↔ u.2 ≠ 0 := by
  rw [embedCP2_def, Projectivization.mk_mem_affineOpen_iff]
  rfl

private lemma pointAtInfty_mem_affineOpen_zero_iff (p q : ℂ) (hpq : p ≠ 0 ∨ q ≠ 0) :
    pointAtInfty p q hpq ∈ Projectivization.affineOpen (K := ℂ) (0 : Fin 3) ↔ p ≠ 0 := by
  rw [pointAtInfty, Projectivization.mk_mem_affineOpen_iff]
  rfl

private lemma pointAtInfty_mem_affineOpen_one_iff (p q : ℂ) (hpq : p ≠ 0 ∨ q ≠ 0) :
    pointAtInfty p q hpq ∈ Projectivization.affineOpen (K := ℂ) (1 : Fin 3) ↔ q ≠ 0 := by
  rw [pointAtInfty, Projectivization.mk_mem_affineOpen_iff]
  rfl

private lemma affineChart_zero_embedCP2 (u : ℂ × ℂ) :
    Projectivization.affineChart (K := ℂ) (0 : Fin 3) (embedCP2 u) = ![u.2 / u.1, u.1⁻¹] := by
  rw [embedCP2_def, Projectivization.affineChart_mk]
  ext j
  fin_cases j <;> simp

private lemma affineChart_one_embedCP2 (u : ℂ × ℂ) :
    Projectivization.affineChart (K := ℂ) (1 : Fin 3) (embedCP2 u) = ![u.1 / u.2, u.2⁻¹] := by
  rw [embedCP2_def, Projectivization.affineChart_mk]
  ext j
  fin_cases j <;> simp

private lemma affineChart_zero_pointAtInfty (p q : ℂ) (hpq : p ≠ 0 ∨ q ≠ 0) :
    Projectivization.affineChart (K := ℂ) (0 : Fin 3) (pointAtInfty p q hpq) = ![q / p, 0] := by
  rw [pointAtInfty, Projectivization.affineChart_mk]
  ext j
  fin_cases j <;> simp

private lemma affineChart_one_pointAtInfty (p q : ℂ) (hpq : p ≠ 0 ∨ q ≠ 0) :
    Projectivization.affineChart (K := ℂ) (1 : Fin 3) (pointAtInfty p q hpq) = ![p / q, 0] := by
  rw [pointAtInfty, Projectivization.affineChart_mk]
  ext j
  fin_cases j <;> simp

private lemma tendsto_norm_atTop_of_tendsto_inv_zero {u : ℕ → ℂ}
    (hne : ∀ᶠ n in atTop, u n ≠ 0) (hinv : Tendsto (fun n ↦ (u n)⁻¹) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ‖u n‖) atTop atTop := by
  rw [Filter.tendsto_atTop]
  intro M
  let B : ℝ := max M 1
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hBinv : 0 < B⁻¹ := inv_pos.mpr hB
  filter_upwards [hne, (Metric.tendsto_nhds.mp hinv) B⁻¹ hBinv] with n hun hdist
  have hpos : 0 < ‖u n‖ := norm_pos_iff.mpr hun
  have hlt : ‖u n‖⁻¹ < B⁻¹ := by simpa [dist_zero_right] using hdist
  have hgt : B < ‖u n‖ := (inv_lt_inv₀ hpos hB).mp hlt
  exact (le_max_left M 1).trans hgt.le

/-- Pointwise convergence criterion to `pointAtInfty p q (.inr hq)` in the chart `w ≠ 0`: if
`u_n.2 ≠ 0` eventually, `u_n.1 / u_n.2 → p / q`, and `(u_n.2)⁻¹ → 0`, then
`embedCP2 (u_n) → [p : q : 0]`. -/
theorem tendsto_embedCP2_pointAtInfty_of_snd {u : ℕ → ℂ × ℂ} {p q : ℂ} (hq : q ≠ 0)
    (hne : ∀ᶠ n in atTop, (u n).2 ≠ 0)
    (hratio : Tendsto (fun n ↦ (u n).1 / (u n).2) atTop (𝓝 (p / q)))
    (hinv : Tendsto (fun n ↦ ((u n).2)⁻¹) atTop (𝓝 0)) :
    Tendsto (fun n ↦ embedCP2 (u n)) atTop (𝓝 (pointAtInfty p q (.inr hq))) := by
  have hvec : Tendsto (fun n ↦ ![(u n).1 / (u n).2, ((u n).2)⁻¹]) atTop (𝓝 ![p / q, 0]) :=
    tendsto_pi_nhds.mpr fun j ↦ by fin_cases j <;> simpa using ‹_›
  have hsymm :=
    ((Projectivization.continuous_affineChart_symm (K := ℂ) (1 : Fin 3)).tendsto ![p / q, 0]).comp
      hvec
  have hpt : (Projectivization.affineChart (K := ℂ) (1 : Fin 3)).symm ![p / q, 0] =
      pointAtInfty p q (.inr hq) := by
    rw [← affineChart_one_pointAtInfty p q (.inr hq)]
    exact affineChart_left_inv_of_mem_affineOpen 1
      ((pointAtInfty_mem_affineOpen_one_iff p q (.inr hq)).mpr hq)
  rw [hpt] at hsymm
  refine hsymm.congr' ?_
  filter_upwards [hne] with n hn
  dsimp only [Function.comp_apply]
  rw [← affineChart_one_embedCP2 (u n)]
  exact affineChart_left_inv_of_mem_affineOpen 1
    ((embedCP2_mem_affineOpen_one_iff (u n)).mpr hn)

/-- Pointwise convergence criterion to `pointAtInfty p q (.inl hp)` in the chart `z ≠ 0`: if
`u_n.1 ≠ 0` eventually, `u_n.2 / u_n.1 → q / p`, and `(u_n.1)⁻¹ → 0`, then
`embedCP2 (u_n) → [p : q : 0]`. -/
theorem tendsto_embedCP2_pointAtInfty_of_fst {u : ℕ → ℂ × ℂ} {p q : ℂ} (hp : p ≠ 0)
    (hne : ∀ᶠ n in atTop, (u n).1 ≠ 0)
    (hratio : Tendsto (fun n ↦ (u n).2 / (u n).1) atTop (𝓝 (q / p)))
    (hinv : Tendsto (fun n ↦ ((u n).1)⁻¹) atTop (𝓝 0)) :
    Tendsto (fun n ↦ embedCP2 (u n)) atTop (𝓝 (pointAtInfty p q (.inl hp))) := by
  have hvec : Tendsto (fun n ↦ ![(u n).2 / (u n).1, ((u n).1)⁻¹]) atTop (𝓝 ![q / p, 0]) :=
    tendsto_pi_nhds.mpr fun j ↦ by fin_cases j <;> simpa using ‹_›
  have hsymm :=
    ((Projectivization.continuous_affineChart_symm (K := ℂ) (0 : Fin 3)).tendsto ![q / p, 0]).comp
      hvec
  have hpt : (Projectivization.affineChart (K := ℂ) (0 : Fin 3)).symm ![q / p, 0] =
      pointAtInfty p q (.inl hp) := by
    rw [← affineChart_zero_pointAtInfty p q (.inl hp)]
    exact affineChart_left_inv_of_mem_affineOpen 0
      ((pointAtInfty_mem_affineOpen_zero_iff p q (.inl hp)).mpr hp)
  rw [hpt] at hsymm
  refine hsymm.congr' ?_
  filter_upwards [hne] with n hn
  dsimp only [Function.comp_apply]
  rw [← affineChart_zero_embedCP2 (u n)]
  exact affineChart_left_inv_of_mem_affineOpen 0
    ((embedCP2_mem_affineOpen_zero_iff (u n)).mpr hn)

/-- Converse pointwise convergence criterion at `pointAtInfty p q hpq` when `q ≠ 0`: if
`embedCP2 (u_n) → [p : q : 0]`, then eventually `u_n.2 ≠ 0`, `u_n.1 / u_n.2 → p / q`,
`(u_n.2)⁻¹ → 0`, and `‖u_n.2‖ → ∞`. -/
theorem tendsto_embedCP2_pointAtInfty_imp_snd {u : ℕ → ℂ × ℂ} {p q : ℂ} {hpq : p ≠ 0 ∨ q ≠ 0}
    (hq : q ≠ 0) (htend : Tendsto (fun n ↦ embedCP2 (u n)) atTop (𝓝 (pointAtInfty p q hpq))) :
    (∀ᶠ n in atTop, (u n).2 ≠ 0) ∧
      Tendsto (fun n ↦ (u n).1 / (u n).2) atTop (𝓝 (p / q)) ∧
      Tendsto (fun n ↦ ((u n).2)⁻¹) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ‖(u n).2‖) atTop atTop := by
  have hmem : pointAtInfty p q hpq ∈ Projectivization.affineOpen (K := ℂ) (1 : Fin 3) :=
    (pointAtInfty_mem_affineOpen_one_iff p q hpq).mpr hq
  have hopen : IsOpen (Projectivization.affineOpen (K := ℂ) (1 : Fin 3)) :=
    Projectivization.isOpen_affineOpen (1 : Fin 3)
  have hev : ∀ᶠ n in atTop, (u n).2 ≠ 0 := by
    filter_upwards [htend.eventually (hopen.mem_nhds hmem)] with n hn
    exact (embedCP2_mem_affineOpen_one_iff (u n)).mp hn
  have hchart : Tendsto
      (fun n ↦ Projectivization.affineChart (K := ℂ) (1 : Fin 3) (embedCP2 (u n))) atTop
      (𝓝 (Projectivization.affineChart (K := ℂ) (1 : Fin 3) (pointAtInfty p q hpq))) :=
    ((Projectivization.continuousOn_affineChart (K := ℂ) (1 : Fin 3)).continuousAt
      (hopen.mem_nhds hmem)).tendsto.comp htend
  simp only [affineChart_one_embedCP2, affineChart_one_pointAtInfty] at hchart
  have h0 : Tendsto (fun n ↦ (u n).1 / (u n).2) atTop (𝓝 (p / q)) :=
    (continuous_apply (0 : Fin 2)).tendsto _ |>.comp hchart
  have h1 : Tendsto (fun n ↦ ((u n).2)⁻¹) atTop (𝓝 0) :=
    (continuous_apply (1 : Fin 2)).tendsto _ |>.comp hchart
  exact ⟨hev, h0, h1, tendsto_norm_atTop_of_tendsto_inv_zero hev h1⟩

/-- Converse pointwise convergence criterion at `pointAtInfty p q hpq` when `p ≠ 0`: if
`embedCP2 (u_n) → [p : q : 0]`, then eventually `u_n.1 ≠ 0`, `u_n.2 / u_n.1 → q / p`,
`(u_n.1)⁻¹ → 0`, and `‖u_n.1‖ → ∞`. -/
theorem tendsto_embedCP2_pointAtInfty_imp_fst {u : ℕ → ℂ × ℂ} {p q : ℂ} {hpq : p ≠ 0 ∨ q ≠ 0}
    (hp : p ≠ 0) (htend : Tendsto (fun n ↦ embedCP2 (u n)) atTop (𝓝 (pointAtInfty p q hpq))) :
    (∀ᶠ n in atTop, (u n).1 ≠ 0) ∧
      Tendsto (fun n ↦ (u n).2 / (u n).1) atTop (𝓝 (q / p)) ∧
      Tendsto (fun n ↦ ((u n).1)⁻¹) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ‖(u n).1‖) atTop atTop := by
  have hmem : pointAtInfty p q hpq ∈ Projectivization.affineOpen (K := ℂ) (0 : Fin 3) :=
    (pointAtInfty_mem_affineOpen_zero_iff p q hpq).mpr hp
  have hopen : IsOpen (Projectivization.affineOpen (K := ℂ) (0 : Fin 3)) :=
    Projectivization.isOpen_affineOpen (0 : Fin 3)
  have hev : ∀ᶠ n in atTop, (u n).1 ≠ 0 := by
    filter_upwards [htend.eventually (hopen.mem_nhds hmem)] with n hn
    exact (embedCP2_mem_affineOpen_zero_iff (u n)).mp hn
  have hchart : Tendsto
      (fun n ↦ Projectivization.affineChart (K := ℂ) (0 : Fin 3) (embedCP2 (u n))) atTop
      (𝓝 (Projectivization.affineChart (K := ℂ) (0 : Fin 3) (pointAtInfty p q hpq))) :=
    ((Projectivization.continuousOn_affineChart (K := ℂ) (0 : Fin 3)).continuousAt
      (hopen.mem_nhds hmem)).tendsto.comp htend
  simp only [affineChart_zero_embedCP2, affineChart_zero_pointAtInfty] at hchart
  have h0 : Tendsto (fun n ↦ (u n).2 / (u n).1) atTop (𝓝 (q / p)) :=
    (continuous_apply (0 : Fin 2)).tendsto _ |>.comp hchart
  have h1 : Tendsto (fun n ↦ ((u n).1)⁻¹) atTop (𝓝 0) :=
    (continuous_apply (1 : Fin 2)).tendsto _ |>.comp hchart
  exact ⟨hev, h0, h1, tendsto_norm_atTop_of_tendsto_inv_zero hev h1⟩

/-- Coordinate consequences of pointwise convergence `embedCP2 (u_n) → oneOneZero`: both
coordinates are eventually nonzero, their ratios tend to `1`, and both norms tend to `∞`. -/
theorem tendsto_embedCP2_oneOneZero_imp {u : ℕ → ℂ × ℂ}
    (htend : Tendsto (fun n ↦ embedCP2 (u n)) atTop (𝓝 oneOneZero)) :
    (∀ᶠ n in atTop, (u n).1 ≠ 0 ∧ (u n).2 ≠ 0) ∧
      Tendsto (fun n ↦ (u n).1 / (u n).2) atTop (𝓝 1) ∧
      Tendsto (fun n ↦ (u n).2 / (u n).1) atTop (𝓝 1) ∧
      Tendsto (fun n ↦ ‖(u n).1‖) atTop atTop ∧
      Tendsto (fun n ↦ ‖(u n).2‖) atTop atTop := by
  obtain ⟨hne2, hr12, _, hn2⟩ :=
    tendsto_embedCP2_pointAtInfty_imp_snd (p := 1) (q := 1) one_ne_zero htend
  obtain ⟨hne1, hr21, _, hn1⟩ :=
    tendsto_embedCP2_pointAtInfty_imp_fst (p := 1) (q := 1) one_ne_zero htend
  simp only [div_one] at hr12 hr21
  exact ⟨hne1.and hne2, hr12, hr21, hn1, hn2⟩

/-- Coordinate consequences of pointwise convergence `embedCP2 (u_n) → twoOneZero`. -/
theorem tendsto_embedCP2_twoOneZero_imp {u : ℕ → ℂ × ℂ}
    (htend : Tendsto (fun n ↦ embedCP2 (u n)) atTop (𝓝 twoOneZero)) :
    (∀ᶠ n in atTop, (u n).1 ≠ 0 ∧ (u n).2 ≠ 0) ∧
      Tendsto (fun n ↦ (u n).1 / (u n).2) atTop (𝓝 2) ∧
      Tendsto (fun n ↦ (u n).2 / (u n).1) atTop (𝓝 (1 / 2 : ℂ)) ∧
      Tendsto (fun n ↦ ‖(u n).1‖) atTop atTop ∧
      Tendsto (fun n ↦ ‖(u n).2‖) atTop atTop := by
  obtain ⟨hne2, hr12, _, hn2⟩ :=
    tendsto_embedCP2_pointAtInfty_imp_snd (p := 2) (q := 1) one_ne_zero htend
  obtain ⟨hne1, hr21, _, hn1⟩ :=
    tendsto_embedCP2_pointAtInfty_imp_fst (p := 2) (q := 1) two_ne_zero htend
  simp only [div_one] at hr12
  exact ⟨hne1.and hne2, hr12, hr21, hn1, hn2⟩

/-- Locally uniform convergence criterion to `pointAtInfty p q (.inr hq)` on an open set
`U ⊆ ℂ × ℂ`. -/
theorem tendstoLocallyUniformlyOn_embedCP2_pointAtInfty_of_snd {g : ℕ → ℂ × ℂ → ℂ × ℂ}
    {U : Set (ℂ × ℂ)} (hU : IsOpen U) {p q : ℂ} (hq : q ≠ 0)
    (hne : ∀ K ⊆ U, IsCompact K → ∀ᶠ n in atTop, ∀ x ∈ K, (g n x).2 ≠ 0)
    (hratio : TendstoLocallyUniformlyOn (fun n x ↦ (g n x).1 / (g n x).2)
      (fun _ ↦ p / q) atTop U)
    (hinv : TendstoLocallyUniformlyOn (fun n x ↦ ((g n x).2)⁻¹) (fun _ ↦ (0 : ℂ)) atTop U) :
    TendstoLocallyUniformlyOn (fun n ↦ embedCP2 ∘ g n)
      (fun _ ↦ pointAtInfty p q (.inr hq)) atTop U := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU] at hratio hinv ⊢
  intro K hKU hK
  have hrK := hratio K hKU hK
  have hiK := hinv K hKU hK
  let Φ : ℕ → ℂ × ℂ → Fin 2 → ℂ := fun n x ↦ ![(g n x).1 / (g n x).2, ((g n x).2)⁻¹]
  let c : Fin 2 → ℂ := ![p / q, 0]
  have hΦ : TendstoUniformlyOn Φ (fun _ ↦ c) atTop K := by
    rw [Metric.tendstoUniformlyOn_iff] at hrK hiK ⊢
    intro ε hε
    filter_upwards [hrK ε hε, hiK ε hε] with n hnr hni x hx
    rw [dist_pi_lt_iff hε]
    intro j
    fin_cases j
    · simpa [Φ, c] using hnr x hx
    · simpa [Φ, c] using hni x hx
  let B : Set (Fin 2 → ℂ) := closedBall c 1
  have hB_cpt : IsCompact B := isCompact_closedBall c 1
  let ψ : (Fin 2 → ℂ) → ℙ ℂ (Fin 3 → ℂ) :=
    (Projectivization.affineChart (K := ℂ) (1 : Fin 3)).symm
  have hψ_cont : Continuous ψ :=
    Projectivization.continuous_affineChart_symm (K := ℂ) (1 : Fin 3)
  have huc : UniformContinuousOn ψ B :=
    hB_cpt.uniformContinuousOn_of_continuous hψ_cont.continuousOn
  have hpt : ψ c = pointAtInfty p q (.inr hq) := by
    have hc : c = ![p / q, 0] := rfl
    dsimp only [ψ]
    rw [hc, ← affineChart_one_pointAtInfty p q (.inr hq)]
    exact affineChart_left_inv_of_mem_affineOpen 1
      ((pointAtInfty_mem_affineOpen_one_iff p q (.inr hq)).mpr hq)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hΦ) (min δ 1) (lt_min hδ zero_lt_one),
    hne K hKU hK] with n hn_dist hn_ne x hx
  have hd : dist c (Φ n x) < min δ 1 := hn_dist x hx
  have hΦ_mem : Φ n x ∈ B := by
    rw [mem_closedBall, dist_comm]
    exact (hd.trans_le (min_le_right δ 1)).le
  have hc_mem : c ∈ B := mem_closedBall_self zero_le_one
  have heq : ψ (Φ n x) = embedCP2 (g n x) := by
    dsimp only [ψ, Φ]
    rw [← affineChart_one_embedCP2 (g n x)]
    exact affineChart_left_inv_of_mem_affineOpen 1
      ((embedCP2_mem_affineOpen_one_iff (g n x)).mpr (hn_ne x hx))
  have hdist_symm := hδ_uc c hc_mem (Φ n x) hΦ_mem (hd.trans_le (min_le_left δ 1))
  simpa [hpt, heq, Function.comp_apply] using hdist_symm

/-- Locally uniform convergence criterion to `oneOneZero` on an open set `U ⊆ ℂ × ℂ`. -/
theorem tendstoLocallyUniformlyOn_embedCP2_oneOneZero {g : ℕ → ℂ × ℂ → ℂ × ℂ}
    {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (hne : ∀ K ⊆ U, IsCompact K → ∀ᶠ n in atTop, ∀ x ∈ K, (g n x).2 ≠ 0)
    (hratio : TendstoLocallyUniformlyOn (fun n x ↦ (g n x).1 / (g n x).2)
      (fun _ ↦ (1 : ℂ)) atTop U)
    (hinv : TendstoLocallyUniformlyOn (fun n x ↦ ((g n x).2)⁻¹) (fun _ ↦ (0 : ℂ)) atTop U) :
    TendstoLocallyUniformlyOn (fun n ↦ embedCP2 ∘ g n) (fun _ ↦ oneOneZero) atTop U := by
  have h1 : (1 : ℂ) / 1 = 1 := div_one 1
  have hpt : pointAtInfty 1 1 (.inr one_ne_zero) = oneOneZero := by rfl
  rw [← hpt]
  exact tendstoLocallyUniformlyOn_embedCP2_pointAtInfty_of_snd hU one_ne_zero hne
    (by simpa [h1] using hratio) hinv

/-- Converse locally uniform convergence criterion at `oneOneZero` on compact subsets of an open
set `U ⊆ ℂ × ℂ`: both coordinates are eventually nonzero on `K`, their ratios converge uniformly to
`1` on `K`, and their reciprocals converge uniformly to `0` on `K`. -/
theorem tendstoUniformlyOn_coords_of_embedCP2_oneOneZero {g : ℕ → ℂ × ℂ → ℂ × ℂ}
    {U K : Set (ℂ × ℂ)} (hU : IsOpen U)
    (hconv : TendstoLocallyUniformlyOn (fun n ↦ embedCP2 ∘ g n) (fun _ ↦ oneOneZero) atTop U)
    (hKU : K ⊆ U) (hK : IsCompact K) :
    (∀ᶠ n in atTop, ∀ x ∈ K, (g n x).1 ≠ 0 ∧ (g n x).2 ≠ 0) ∧
      TendstoUniformlyOn (fun n x ↦ (g n x).1 / (g n x).2) (fun _ ↦ (1 : ℂ)) atTop K ∧
      TendstoUniformlyOn (fun n x ↦ (g n x).2 / (g n x).1) (fun _ ↦ (1 : ℂ)) atTop K ∧
      TendstoUniformlyOn (fun n x ↦ ((g n x).1)⁻¹) (fun _ ↦ (0 : ℂ)) atTop K ∧
      TendstoUniformlyOn (fun n x ↦ ((g n x).2)⁻¹) (fun _ ↦ (0 : ℂ)) atTop K := by
  have hunif : TendstoUniformlyOn (fun n ↦ embedCP2 ∘ g n) (fun _ ↦ oneOneZero) atTop K :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hconv K hKU hK
  let O : Set (ℙ ℂ (Fin 3 → ℂ)) :=
    Projectivization.affineOpen (K := ℂ) (0 : Fin 3) ∩
      Projectivization.affineOpen (K := ℂ) (1 : Fin 3)
  have hO : IsOpen O :=
    (Projectivization.isOpen_affineOpen (0 : Fin 3)).inter
      (Projectivization.isOpen_affineOpen (1 : Fin 3))
  have honeO : oneOneZero ∈ O :=
    ⟨(pointAtInfty_mem_affineOpen_zero_iff 1 1 _).mpr one_ne_zero,
      (pointAtInfty_mem_affineOpen_one_iff 1 1 _).mpr one_ne_zero⟩
  obtain ⟨r, hr, hballO⟩ := Metric.isOpen_iff.mp hO oneOneZero honeO
  let D : Set (ℙ ℂ (Fin 3 → ℂ)) := closedBall oneOneZero (r / 2)
  have hDO : D ⊆ O := (closedBall_subset_ball (half_lt_self hr)).trans hballO
  have hD_cpt : IsCompact D := isClosed_closedBall.isCompact
  have hevD : ∀ᶠ n in atTop, ∀ x ∈ K, embedCP2 (g n x) ∈ D := by
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hunif) (r / 2) (half_pos hr)] with n hn x hx
    rw [mem_closedBall, dist_comm]
    exact (hn x hx).le
  have hev_ne : ∀ᶠ n in atTop, ∀ x ∈ K, (g n x).1 ≠ 0 ∧ (g n x).2 ≠ 0 := by
    filter_upwards [hevD] with n hn x hx
    obtain ⟨h0, h1⟩ := hDO (hn x hx)
    exact ⟨(embedCP2_mem_affineOpen_zero_iff _).mp h0, (embedCP2_mem_affineOpen_one_iff _).mp h1⟩
  let φ1 : ℙ ℂ (Fin 3 → ℂ) → Fin 2 → ℂ := Projectivization.affineChart (K := ℂ) (1 : Fin 3)
  let φ0 : ℙ ℂ (Fin 3 → ℂ) → Fin 2 → ℂ := Projectivization.affineChart (K := ℂ) (0 : Fin 3)
  have huc1 : UniformContinuousOn φ1 D :=
    hD_cpt.uniformContinuousOn_of_continuous
      ((Projectivization.continuousOn_affineChart (1 : Fin 3)).mono
        (hDO.trans inter_subset_right))
  have huc0 : UniformContinuousOn φ0 D :=
    hD_cpt.uniformContinuousOn_of_continuous
      ((Projectivization.continuousOn_affineChart (0 : Fin 3)).mono
        (hDO.trans inter_subset_left))
  have hchart1 : TendstoUniformlyOn (fun n x ↦ φ1 (embedCP2 (g n x)))
      (fun _ ↦ φ1 oneOneZero) atTop K := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨δ, hδ, hδ1⟩ := Metric.uniformContinuousOn_iff.mp huc1 ε hε
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hunif) δ hδ, hevD] with n hn hnD x hx
    exact hδ1 oneOneZero (mem_closedBall_self (half_pos hr).le) _ (hnD x hx) (hn x hx)
  have hchart0 : TendstoUniformlyOn (fun n x ↦ φ0 (embedCP2 (g n x)))
      (fun _ ↦ φ0 oneOneZero) atTop K := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨δ, hδ, hδ0⟩ := Metric.uniformContinuousOn_iff.mp huc0 ε hε
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hunif) δ hδ, hevD] with n hn hnD x hx
    exact hδ0 oneOneZero (mem_closedBall_self (half_pos hr).le) _ (hnD x hx) (hn x hx)
  simp only [φ1, affineChart_one_embedCP2, oneOneZero, affineChart_one_pointAtInfty,
    div_one] at hchart1
  simp only [φ0, affineChart_zero_embedCP2, oneOneZero, affineChart_zero_pointAtInfty,
    div_one] at hchart0
  have hproj (Φ : ℕ → ℂ × ℂ → Fin 2 → ℂ) (v : Fin 2 → ℂ)
      (hΦ : TendstoUniformlyOn Φ (fun _ ↦ v) atTop K) (j : Fin 2) :
      TendstoUniformlyOn (fun n x ↦ Φ n x j) (fun _ ↦ v j) atTop K := by
    rw [Metric.tendstoUniformlyOn_iff] at hΦ ⊢
    intro ε hε
    filter_upwards [hΦ ε hε] with n hn x hx
    exact (dist_le_pi_dist _ _ j).trans_lt (hn x hx)
  exact ⟨hev_ne, hproj _ _ hchart1 0, hproj _ _ hchart0 0, hproj _ _ hchart0 1, hproj _ _ hchart1 1⟩

end Papers.arxiv_2212_04426
