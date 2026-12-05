module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilya Kuruzov, Mohammad Alkousa, Fedor
   Stonyakin, Alexander Gasnikov, "Gradient-Type Methods For Decentralized Optimization Problems
   With Polyak-{\L}ojasiewicz Condition Over Time-Varying Networks", arXiv:2210.03810 (v2),
   https://arxiv.org/abs/2210.03810. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_03810.Defs

/-!
# Primal Envelope Smoothness and Polyak–Łojasiewicz Theory for Two-Sided Saddle Problems

Formalizes the primal envelope `f(x) = sup_y φ(x, y)` of block-smooth saddle-point objectives
satisfying the two-sided Polyak–Łojasiewicz condition in full Hilbert-space generality (`Ex`, `Ey`
real inner product spaces with `[CompleteSpace Ey]`, without finite-dimensionality or argmax
uniqueness assumptions) under standard Lean axioms for Kuruzov–Alkousa–Stonyakin–Gasnikov
(`arXiv:2210.03810v2`).

## Main declarations

* `Papers.«arxiv-2210.03810».primalEnvelope`, `Papers.«arxiv-2210.03810».IsTwoSidedPL`:
  primal supremum envelope `f(x) = sup_y φ(x, y)`, two-sided Polyak–Łojasiewicz predicate, slice
  PL transfer to `-primalEnvelope φ x` and `sInf`, and dual optimal-set nonemptiness.
* `Papers.«arxiv-2210.03810».primalArgmax_infDist_le`,
  `Papers.«arxiv-2210.03810».gradX_eq_of_mem_primalArgmax`,
  `Papers.«arxiv-2210.03810».primalEnvelopeGrad`,
  `Papers.«arxiv-2210.03810».norm_gradX_sub_primalEnvelopeGrad_sq_le`,
  `Papers.«arxiv-2210.03810».hasFDerivAt_primalEnvelope`:
  `Lyx / μy`-Lipschitz metric stability of the dual argmax set `optSet`, invariance of `gx x y`
  across all dual maximizers `y`, canonical envelope gradient `primalEnvelopeGrad`, quantitative
  inexact-argmax gradient error bounds, and Danskin Fréchet differentiability of
  `primalEnvelope φ`.
* `Papers.«arxiv-2210.03810».hasLipschitzGrad_primalEnvelope`,
  `Papers.«arxiv-2210.03810».isPolyakLojasiewicz_primalEnvelope`,
  `Papers.«arxiv-2210.03810».primalEnvelope_sumSaddle_eq`,
  `Papers.«arxiv-2210.03810».hasLipschitzGrad_primalEnvelope_sumSaddle`:
  repaired `Lxx + Lxy * Lyx / μy`-smoothness and `μx`-Polyak–Łojasiewicz property of the primal
  envelope, plus specializations to the decentralized average saddle objective `sumSaddle`.
* `Papers.«arxiv-2210.03810».coupledQuadSaddle`,
  `Papers.«arxiv-2210.03810».not_hasLipschitzGrad_coupledQuadSaddle_unscaled`:
  concrete quadratic saddle witness on `ℝ × ℝ` disproving the unscaled smoothness constant
  `Lxx + Lxy / μy`.

## Source correspondence

Read against `main.tex` (Section 1 and Section 4, `arXiv:2210.03810v2`):

* `\label{base_x_problem}`: `primalEnvelope`, `primalEnvelope_sumSaddle_eq`.
* `\label{pl_cond_f}`, `\label{pl_cond_g}`: `IsTwoSidedPL`,
  `IsTwoSidedPL.isPolyakLojasiewicz_fst`, `IsTwoSidedPL.isPolyakLojasiewicz_neg_snd`,
  `IsTwoSidedPL.primalArgmax_nonempty`.
* Section 4 inexact inner-maximization gradient error, envelope smoothness, and primal PL
  analysis, and Theorems 4.2 / 4.5 (`\label{theorem:main_theorem_sp}`,
  `\label{theorem:main_theorem_sp_full}`): `primalArgmax_infDist_le`,
  `gradX_eq_of_mem_primalArgmax`, `primalEnvelopeGrad`,
  `norm_gradX_sub_primalEnvelopeGrad_le_infDist`, `norm_gradX_sub_primalEnvelopeGrad_sq_le`,
  `norm_gradX_sub_primalEnvelopeGrad_le`, `hasFDerivAt_primalEnvelope`,
  `hasLipschitzGrad_primalEnvelope`, `isPolyakLojasiewicz_primalEnvelope`,
  `hasLipschitzGrad_primalEnvelope_sumSaddle`.
* Note on primal envelope smoothness constant `L_x`: Section 4 and Theorems 4.2 and 4.5 state
  `L_x = L_{xx,g} + L_{xy,g} / μ_y`, omitting the cross-block factor `L_{yx,g}` from Lemma A.2
  of Yang et al. (2020). The true envelope gradient Lipschitz constant is
  `L_{xx,g} + L_{xy,g} * L_{yx,g} / μ_y` (`hasLipschitzGrad_primalEnvelope`,
  `hasLipschitzGrad_primalEnvelope_sumSaddle`), as witnessed by `coupledQuadSaddle` (`Lxx = 1`,
  `Lxy = 10`, `Lyx = 10`, `Lyy = 1`, `μx = μy = 1`, exact constant `101 > 11 = 1 + 10 / 1` in
  `not_hasLipschitzGrad_coupledQuadSaddle_unscaled`).
-/

public section

open Filter Metric Set Topology
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2210_03810

/-! ### 1. Primal Envelope and Two-Sided Polyak–Łojasiewicz API -/

section PrimalEnvelopeDefs

/-- Primal objective envelope `f(x) = sup_y φ(x, y)` of a saddle-point payoff `φ`. -/
noncomputable def primalEnvelope {Ex Ey : Type*} (φ : Ex → Ey → ℝ) (x : Ex) : ℝ :=
  sSup (Set.range (φ x))

/-- Defining formula for `primalEnvelope`. -/
theorem primalEnvelope_def {Ex Ey : Type*} (φ : Ex → Ey → ℝ) (x : Ex) :
    primalEnvelope φ x = sSup (Set.range (φ x)) := by rfl

/-- Constant payoffs evaluate to the same constant under `primalEnvelope` on nonempty dual
spaces. -/
@[simp] theorem primalEnvelope_const {Ex Ey : Type*} [Nonempty Ey] (c : ℝ) (x : Ex) :
    primalEnvelope (fun (_ : Ex) (_ : Ey) ↦ c) x = c := by
  rw [primalEnvelope_def, Set.range_const, csSup_singleton]

/-- Envelope `x`-gradient `∇f(x) = gx x y*(x)` evaluated at a dual maximizer `y*(x)` of `φ x ·`
when one exists, and `0` otherwise. -/
noncomputable def primalEnvelopeGrad {Ex Ey : Type*} [Zero Ex] (φ : Ex → Ey → ℝ)
    (gx : Ex → Ey → Ex) (x : Ex) : Ex :=
  @dite Ex (∃ y : Ey, φ x y = primalEnvelope φ x) (Classical.propDecidable _)
    (fun h ↦ gx x h.choose) (fun _ ↦ 0)

/-- Defining formula for `primalEnvelopeGrad`. -/
theorem primalEnvelopeGrad_def {Ex Ey : Type*} [Zero Ex] (φ : Ex → Ey → ℝ)
    (gx : Ex → Ey → Ex) (x : Ex) :
    primalEnvelopeGrad φ gx x =
      @dite Ex (∃ y : Ey, φ x y = primalEnvelope φ x) (Classical.propDecidable _)
        (fun h ↦ gx x h.choose) (fun _ ↦ 0) := by rfl

/-- Vanishing partial `x`-gradient produces a vanishing envelope gradient. -/
@[simp] theorem primalEnvelopeGrad_zero {Ex Ey : Type*} [Zero Ex] (φ : Ex → Ey → ℝ) (x : Ex) :
    primalEnvelopeGrad φ (fun _ _ ↦ (0 : Ex)) x = 0 := by
  rw [primalEnvelopeGrad_def]; split_ifs <;> rfl

/-- Two-sided Polyak–Łojasiewicz condition: every primal slice `x ↦ φ x y` satisfies the
`μx`-Polyak–Łojasiewicz inequality, and every negated dual slice `y ↦ -φ x y` satisfies the
`μy`-Polyak–Łojasiewicz inequality. -/
def IsTwoSidedPL {Ex Ey : Type*} [NormedAddCommGroup Ex] [NormedAddCommGroup Ey]
    (μx μy : ℝ) (φ : Ex → Ey → ℝ) (gx : Ex → Ey → Ex) (gy : Ex → Ey → Ey) : Prop :=
  (∀ y : Ey, ∃ m : ℝ, TauCeti.IsPolyakLojasiewicz μx m (fun x ↦ φ x y) (fun x ↦ gx x y)) ∧
    (∀ x : Ex, ∃ M : ℝ, TauCeti.IsPolyakLojasiewicz μy (-M) (fun y ↦ -φ x y) (fun y ↦ -gy x y))

/-- Defining formula for `IsTwoSidedPL`. -/
theorem isTwoSidedPL_def {Ex Ey : Type*} [NormedAddCommGroup Ex] [NormedAddCommGroup Ey]
    (μx μy : ℝ) (φ : Ex → Ey → ℝ) (gx : Ex → Ey → Ex) (gy : Ex → Ey → Ey) :
    IsTwoSidedPL μx μy φ gx gy =
      ((∀ y : Ey, ∃ m : ℝ, TauCeti.IsPolyakLojasiewicz μx m (fun x ↦ φ x y) (fun x ↦ gx x y)) ∧
        (∀ x : Ex, ∃ M : ℝ,
          TauCeti.IsPolyakLojasiewicz μy (-M) (fun y ↦ -φ x y) (fun y ↦ -gy x y))) := by rfl

/-- Logical characterization of `IsTwoSidedPL`. -/
@[simp, grind =] theorem isTwoSidedPL_iff {Ex Ey : Type*} [NormedAddCommGroup Ex]
    [NormedAddCommGroup Ey] {μx μy : ℝ} {φ : Ex → Ey → ℝ} {gx : Ex → Ey → Ex}
    {gy : Ex → Ey → Ey} :
    IsTwoSidedPL μx μy φ gx gy ↔
      (∀ y : Ey, ∃ m : ℝ, TauCeti.IsPolyakLojasiewicz μx m (fun x ↦ φ x y) (fun x ↦ gx x y)) ∧
        (∀ x : Ex, ∃ M : ℝ,
          TauCeti.IsPolyakLojasiewicz μy (-M) (fun y ↦ -φ x y) (fun y ↦ -gy x y)) := by rfl

end PrimalEnvelopeDefs

section TwoSidedPLAPI

private lemma sInf_range_eq_of_hasLipschitzGrad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L μ fStar : ℝ} {f : E → ℝ} {g : E → E}
    (hL : TauCeti.HasLipschitzGrad L f g) (hPL : TauCeti.IsPolyakLojasiewicz μ fStar f g) :
    sInf (Set.range f) = fStar := by
  have hbdd : BddBelow (Set.range f) := ⟨fStar, by rintro _ ⟨x, rfl⟩; exact hPL.le_apply x⟩
  refine le_antisymm ?_ (le_csInf (Set.range_nonempty f)
    (by rintro _ ⟨x, rfl⟩; exact hPL.le_apply x))
  rcases (hPL.sub_nonneg 0).eq_or_lt with h0 | hpos
  · exact (csInf_le hbdd ⟨0, rfl⟩).trans (by linarith)
  · let L' : ℝ := max L 1
    have hL'_pos : 0 < L' := lt_of_lt_of_le zero_lt_one (le_max_right L 1)
    have hL' : TauCeti.HasLipschitzGrad L' f g := hL.mono (le_max_left L 1)
    have hgd := fun k ↦ TauCeti.sub_le_one_sub_div_pow_mul_of_isPolyakLojasiewicz hL'_pos
      hL'.apply_le_add_inner_add_div_norm_sq hPL 0 k
    have h1c_nn : 0 ≤ 1 - μ / L' := by
      have h1 := (hgd 1).1.trans (hgd 1).2; rw [pow_one] at h1
      exact nonneg_of_mul_nonneg_left h1 hpos
    have hlim : Tendsto (fun k : ℕ ↦ (1 - μ / L') ^ k * (f 0 - fStar)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h1c_nn
        (sub_lt_self 1 (div_pos hPL.pos hL'_pos))).mul_const (f 0 - fStar)
    have hle : ∀ k : ℕ, sInf (Set.range f) - fStar ≤ (1 - μ / L') ^ k * (f 0 - fStar) :=
      fun k ↦ (sub_le_sub_right (csInf_le hbdd ⟨_, rfl⟩) fStar).trans (hgd k).2
    linarith [ge_of_tendsto hlim (Filter.Eventually.of_forall hle)]

section NormedTwoSidedPL
variable {Ex Ey : Type*} [NormedAddCommGroup Ex] [NormedAddCommGroup Ey]

/-- Strict positivity of the primal PL constant `μx` under `IsTwoSidedPL`. -/
theorem IsTwoSidedPL.mux_pos {μx μy : ℝ} {φ : Ex → Ey → ℝ} {gx : Ex → Ey → Ex}
    {gy : Ex → Ey → Ey} (h : IsTwoSidedPL μx μy φ gx gy) : 0 < μx := by
  obtain ⟨_, hm⟩ := (isTwoSidedPL_iff.1 h).1 0; exact hm.pos

/-- Strict positivity of the dual PL constant `μy` under `IsTwoSidedPL`. -/
theorem IsTwoSidedPL.muy_pos {μx μy : ℝ} {φ : Ex → Ey → ℝ} {gx : Ex → Ey → Ex}
    {gy : Ex → Ey → Ey} (h : IsTwoSidedPL μx μy φ gx gy) : 0 < μy := by
  obtain ⟨_, hM⟩ := (isTwoSidedPL_iff.1 h).2 0; exact hM.pos

/-- Under `IsTwoSidedPL`, every dual slice `Set.range (φ x)` is bounded above. -/
theorem IsTwoSidedPL.bddAbove_range_snd {μx μy : ℝ} {φ : Ex → Ey → ℝ} {gx : Ex → Ey → Ex}
    {gy : Ex → Ey → Ey} (h : IsTwoSidedPL μx μy φ gx gy) (x : Ex) :
    BddAbove (Set.range (φ x)) := by
  obtain ⟨M, hM⟩ := (isTwoSidedPL_iff.1 h).2 x
  exact ⟨M, by rintro _ ⟨y, rfl⟩; linarith [hM.le_apply y]⟩

/-- Every payoff value `φ x y` is bounded above by `primalEnvelope φ x` under `IsTwoSidedPL`. -/
theorem le_primalEnvelope {μx μy : ℝ} {φ : Ex → Ey → ℝ} {gx : Ex → Ey → Ex}
    {gy : Ex → Ey → Ey} (h : IsTwoSidedPL μx μy φ gx gy) (x : Ex) (y : Ey) :
    φ x y ≤ primalEnvelope φ x := by
  rw [primalEnvelope_def]; exact le_csSup (h.bddAbove_range_snd x) ⟨y, rfl⟩

/-- Any `yStar` attaining `φ x yStar = primalEnvelope φ x` is a global maximizer of `φ x`. -/
theorem isMaxOn_of_apply_eq_primalEnvelope {μx μy : ℝ} {φ : Ex → Ey → ℝ} {gx : Ex → Ey → Ex}
    {gy : Ex → Ey → Ey} (h : IsTwoSidedPL μx μy φ gx gy) {x : Ex} {yStar : Ey}
    (hy : φ x yStar = primalEnvelope φ x) : IsMaxOn (φ x) univ yStar :=
  fun y _ ↦ (le_primalEnvelope h x y).trans_eq hy.symm

/-- Under `IsTwoSidedPL`, the range of `primalEnvelope φ` is bounded below. -/
theorem bddBelow_range_primalEnvelope {μx μy : ℝ} {φ : Ex → Ey → ℝ} {gx : Ex → Ey → Ex}
    {gy : Ex → Ey → Ey} (h : IsTwoSidedPL μx μy φ gx gy) :
    BddBelow (Set.range (primalEnvelope φ)) := by
  obtain ⟨m, hm⟩ := (isTwoSidedPL_iff.1 h).1 0
  exact ⟨m, by rintro _ ⟨x, rfl⟩; exact (hm.le_apply x).trans (le_primalEnvelope h x 0)⟩

end NormedTwoSidedPL

section InnerProductTwoSidedPL
variable {Ex Ey : Type*} [NormedAddCommGroup Ex] [InnerProductSpace ℝ Ex]
  [NormedAddCommGroup Ey] [InnerProductSpace ℝ Ey]

/-- Under block smoothness and `IsTwoSidedPL`, every primal slice `x ↦ φ x y` satisfies the
`μx`-Polyak–Łojasiewicz condition with optimal value `sInf (Set.range fun x ↦ φ x y)`. -/
theorem IsTwoSidedPL.isPolyakLojasiewicz_fst {Lxx Lxy Lyx Lyy μx μy : ℝ}
    {φ : Ex → Ey → ℝ} {gx : Ex → Ey → Ex} {gy : Ex → Ey → Ey}
    (hPL : IsTwoSidedPL μx μy φ gx gy) (hS : IsBlockSmooth Lxx Lxy Lyx Lyy φ gx gy) (y : Ey) :
    TauCeti.IsPolyakLojasiewicz μx (sInf (Set.range fun x ↦ φ x y))
      (fun x ↦ φ x y) (fun x ↦ gx x y) := by
  obtain ⟨m, hm⟩ := (isTwoSidedPL_iff.1 hPL).1 y
  rwa [sInf_range_eq_of_hasLipschitzGrad (hS.hasLipschitzGrad_fst y) hm]

/-- Under block smoothness and `IsTwoSidedPL`, every negated dual slice `y ↦ -φ x y` satisfies the
`μy`-Polyak–Łojasiewicz condition with optimal value `-primalEnvelope φ x`. -/
theorem IsTwoSidedPL.isPolyakLojasiewicz_neg_snd {Lxx Lxy Lyx Lyy μx μy : ℝ}
    {φ : Ex → Ey → ℝ} {gx : Ex → Ey → Ex} {gy : Ex → Ey → Ey}
    (hPL : IsTwoSidedPL μx μy φ gx gy) (hS : IsBlockSmooth Lxx Lxy Lyx Lyy φ gx gy) (x : Ex) :
    TauCeti.IsPolyakLojasiewicz μy (-primalEnvelope φ x)
      (fun y ↦ -φ x y) (fun y ↦ -gy x y) := by
  obtain ⟨M, hM⟩ := (isTwoSidedPL_iff.1 hPL).2 x
  have hsInf := sInf_range_eq_of_hasLipschitzGrad (hS.hasLipschitzGrad_neg_snd x) hM
  have hrange : (Set.range fun y ↦ -φ x y) = -Set.range (φ x) := by
    ext z; simp [neg_eq_iff_eq_neg]
  rw [hrange, Real.sInf_neg, ← primalEnvelope_def] at hsInf; rwa [hsInf]

/-- Under block smoothness and `IsTwoSidedPL`, a dual point `y` attains `primalEnvelope φ x` if
and only if its partial `y`-gradient vanishes (`gy x y = 0`). -/
theorem apply_eq_primalEnvelope_iff_gradY_eq_zero {Lxx Lxy Lyx Lyy μx μy : ℝ}
    {φ : Ex → Ey → ℝ} {gx : Ex → Ey → Ex} {gy : Ex → Ey → Ey}
    (hS : IsBlockSmooth Lxx Lxy Lyx Lyy φ gx gy) (hPL : IsTwoSidedPL μx μy φ gx gy)
    (x : Ex) (y : Ey) : φ x y = primalEnvelope φ x ↔ gy x y = 0 := by
  have hiff := mem_optSet_iff_grad_eq_zero (hS.hasLipschitzGrad_neg_snd x)
    (hPL.isPolyakLojasiewicz_neg_snd hS x) y
  rwa [mem_optSet_iff, neg_inj, neg_eq_zero] at hiff

/-- Every dual maximizer `y` attaining `φ x y = primalEnvelope φ x` has `gy x y = 0`. -/
theorem gradY_eq_zero_of_eq_primalEnvelope {Lxx Lxy Lyx Lyy μx μy : ℝ}
    {φ : Ex → Ey → ℝ} {gx : Ex → Ey → Ex} {gy : Ex → Ey → Ey}
    (hS : IsBlockSmooth Lxx Lxy Lyx Lyy φ gx gy) (hPL : IsTwoSidedPL μx μy φ gx gy)
    {x : Ex} {y : Ey} (hy : φ x y = primalEnvelope φ x) : gy x y = 0 :=
  (apply_eq_primalEnvelope_iff_gradY_eq_zero hS hPL x y).1 hy

/-- Under block smoothness, `IsTwoSidedPL`, and completeness of `Ey`, the dual maximizer set
`optSet (fun y ↦ -φ x y) (-primalEnvelope φ x)` is nonempty for every `x : Ex`. -/
theorem IsTwoSidedPL.primalArgmax_nonempty [CompleteSpace Ey] {Lxx Lxy Lyx Lyy μx μy : ℝ}
    {φ : Ex → Ey → ℝ} {gx : Ex → Ey → Ex} {gy : Ex → Ey → Ey}
    (hPL : IsTwoSidedPL μx μy φ gx gy) (hS : IsBlockSmooth Lxx Lxy Lyx Lyy φ gx gy) (x : Ex) :
    (optSet (fun y ↦ -φ x y) (-primalEnvelope φ x)).Nonempty :=
  optSet_nonempty (hS.hasLipschitzGrad_neg_snd x) (hPL.isPolyakLojasiewicz_neg_snd hS x)

/-- Under block smoothness, `IsTwoSidedPL`, and completeness of `Ey`, the supremum
`primalEnvelope φ x` is attained by at least one `y : Ey`. -/
theorem IsTwoSidedPL.exists_eq_primalEnvelope [CompleteSpace Ey] {Lxx Lxy Lyx Lyy μx μy : ℝ}
    {φ : Ex → Ey → ℝ} {gx : Ex → Ey → Ex} {gy : Ex → Ey → Ey}
    (hPL : IsTwoSidedPL μx μy φ gx gy) (hS : IsBlockSmooth Lxx Lxy Lyx Lyy φ gx gy) (x : Ex) :
    ∃ y : Ey, φ x y = primalEnvelope φ x := by
  obtain ⟨y, hy⟩ := hPL.primalArgmax_nonempty hS x
  exact ⟨y, neg_inj.1 (mem_optSet_iff.1 hy)⟩

end InnerProductTwoSidedPL
end TwoSidedPLAPI

/-! ### 2. Dual Argmax Stability, Gradient Independence, and Danskin Differentiability -/

section DanskinEnvelope
variable {Ex Ey : Type*} [NormedAddCommGroup Ex] [InnerProductSpace ℝ Ex]
  [NormedAddCommGroup Ey] [InnerProductSpace ℝ Ey] [CompleteSpace Ey]

/-- **Lipschitz stability of the dual argmax set:** for any `y₁` attaining `primalEnvelope φ x₁`,
the metric distance from `y₁` to the dual optimal set at `x₂` is at most `(Lyx / μy) * ‖x₁ - x₂‖`.
Requires neither finite-dimensionality nor uniqueness of dual maximizers. -/
theorem primalArgmax_infDist_le {Lxx Lxy Lyx Lyy μx μy : ℝ}
    {φ : Ex → Ey → ℝ} {gx : Ex → Ey → Ex} {gy : Ex → Ey → Ey}
    (hS : IsBlockSmooth Lxx Lxy Lyx Lyy φ gx gy) (hPL : IsTwoSidedPL μx μy φ gx gy)
    {x₁ : Ex} (x₂ : Ex) {y₁ : Ey} (hy₁ : φ x₁ y₁ = primalEnvelope φ x₁) :
    Metric.infDist y₁ (optSet (fun y ↦ -φ x₂ y) (-primalEnvelope φ x₂)) ≤
      (Lyx / μy) * ‖x₁ - x₂‖ := by
  have hgy1 : gy x₁ y₁ = 0 := gradY_eq_zero_of_eq_primalEnvelope hS hPL hy₁
  have hS_iff := isBlockSmooth_iff.1 hS
  have hgy2 : ‖gy x₂ y₁‖ ≤ Lyx * ‖x₁ - x₂‖ := by
    have hlip := hS_iff.2.2.2.2.2.2.2 x₂ x₁ y₁ y₁
    rwa [hgy1, sub_zero, sub_self, norm_zero, mul_zero, add_zero, norm_sub_rev] at hlip
  have hPL2 := hPL.isPolyakLojasiewicz_neg_snd hS x₂
  have hμy : 0 < μy := hPL.muy_pos
  have hqg := infDist_optSet_sq_le (hS.hasLipschitzGrad_neg_snd x₂) hPL2 y₁
  have hpl_ineq := hPL2.two_mul_sub_le_norm_sq y₁; rw [norm_neg] at hpl_ineq
  have hgy_sq : ‖gy x₂ y₁‖ ^ 2 ≤ (Lyx * ‖x₁ - x₂‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hgy2 2
  have hsq : Metric.infDist y₁ (optSet (fun y ↦ -φ x₂ y) (-primalEnvelope φ x₂)) ^ 2 ≤
      ((Lyx / μy) * ‖x₁ - x₂‖) ^ 2 := by
    calc Metric.infDist y₁ (optSet (fun y ↦ -φ x₂ y) (-primalEnvelope φ x₂)) ^ 2
        ≤ (2 / μy) * (-φ x₂ y₁ - -primalEnvelope φ x₂) := hqg
      _ = (2 * μy * (-φ x₂ y₁ - -primalEnvelope φ x₂)) / (μy ^ 2) := by
          have := hμy.ne'; field_simp
      _ ≤ (Lyx * ‖x₁ - x₂‖) ^ 2 / (μy ^ 2) :=
          div_le_div_of_nonneg_right (hpl_ineq.trans hgy_sq) (sq_nonneg μy)
      _ = ((Lyx / μy) * ‖x₁ - x₂‖) ^ 2 := by rw [div_mul_eq_mul_div, div_pow]
  exact le_of_sq_le_sq hsq (mul_nonneg (div_nonneg hS_iff.2.2.1 hμy.le) (norm_nonneg _))

private lemma exists_eq_primalEnvelope_norm_sub_le {Lxx Lxy Lyx Lyy μx μy : ℝ}
    {φ : Ex → Ey → ℝ} {gx : Ex → Ey → Ex} {gy : Ex → Ey → Ey}
    (hS : IsBlockSmooth Lxx Lxy Lyx Lyy φ gx gy) (hPL : IsTwoSidedPL μx μy φ gx gy)
    (x : Ex) (y : Ey) {η : ℝ} (hη : 0 < η) :
    ∃ yStar : Ey, φ x yStar = primalEnvelope φ x ∧
      ‖y - yStar‖ ≤ Metric.infDist y (optSet (fun y' ↦ -φ x y') (-primalEnvelope φ x)) + η := by
  obtain ⟨yStar, hy_mem, hy_dist⟩ :=
    (Metric.infDist_lt_iff (hPL.primalArgmax_nonempty hS x)).1 (lt_add_of_pos_right _ hη)
  exact ⟨yStar, neg_inj.1 (mem_optSet_iff.1 hy_mem), by rw [← dist_eq_norm]; exact hy_dist.le⟩

omit [NormedAddCommGroup Ex] [InnerProductSpace ℝ Ex]
  [NormedAddCommGroup Ey] [InnerProductSpace ℝ Ey] [CompleteSpace Ey] in
private lemma mul_div_add_one_le {a δ : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ) :
    a * (δ / (a + 1)) ≤ δ := by
  calc a * (δ / (a + 1)) = δ * (a / (a + 1)) := by ring
    _ ≤ δ * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).2 (by linarith)) hδ.le
    _ = δ := mul_one δ

omit [CompleteSpace Ey] in
private lemma inner_sub_le_primalEnvelope_add_sub {Lxx Lxy Lyx Lyy μx μy : ℝ}
    {φ : Ex → Ey → ℝ} {gx : Ex → Ey → Ex} {gy : Ex → Ey → Ey}
    (hS : IsBlockSmooth Lxx Lxy Lyx Lyy φ gx gy) (hPL : IsTwoSidedPL μx μy φ gx gy)
    {x : Ex} (dx : Ex) {y₁ : Ey} (hy₁ : φ x y₁ = primalEnvelope φ x) :
    ⟪gx x y₁, dx⟫ - (Lxx / 2) * ‖dx‖ ^ 2 ≤ primalEnvelope φ (x + dx) - primalEnvelope φ x := by
  have hsand := (abs_le.1 ((hS.hasLipschitzGrad_fst y₁).abs_sub_sub_inner_le x (x + dx))).1
  rw [add_sub_cancel_left, hy₁] at hsand
  linarith [le_primalEnvelope hPL (x + dx) y₁]

private lemma primalEnvelope_add_sub_le {Lxx Lxy Lyx Lyy μx μy : ℝ}
    {φ : Ex → Ey → ℝ} {gx : Ex → Ey → Ex} {gy : Ex → Ey → Ey}
    (hS : IsBlockSmooth Lxx Lxy Lyx Lyy φ gx gy) (hPL : IsTwoSidedPL μx μy φ gx gy)
    {x : Ex} (dx : Ex) {y₂ : Ey} (hy₂ : φ x y₂ = primalEnvelope φ x) :
    primalEnvelope φ (x + dx) - primalEnvelope φ x ≤
      ⟪gx x y₂, dx⟫ + (Lxx / 2 + Lxy * Lyx / μy) * ‖dx‖ ^ 2 := by
  have hS_iff := isBlockSmooth_iff.1 hS
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let η : ℝ := δ / (Lxy * ‖dx‖ + 1)
  obtain ⟨w, hw_eq, hw_d⟩ := exists_eq_primalEnvelope_norm_sub_le hS hPL (x + dx) y₂
    (div_pos hδ (by have := hS_iff.2.1; positivity) : 0 < η)
  have hinf := primalArgmax_infDist_le hS hPL (x + dx) hy₂
  rw [show ‖x - (x + dx)‖ = ‖dx‖ by rw [sub_add_eq_sub_sub, sub_self, zero_sub, norm_neg]] at hinf
  have hw_norm : ‖w - y₂‖ ≤ (Lyx / μy) * ‖dx‖ + η := by rw [norm_sub_rev]; linarith
  have hstep2 := (hS.hasLipschitzGrad_fst w).apply_le_add_inner_add_div_norm_sq x (x + dx)
  rw [add_sub_cancel_left] at hstep2
  have hgx_lip : ‖gx x w - gx x y₂‖ ≤ Lxy * ‖w - y₂‖ := by
    simpa using hS_iff.2.2.2.2.2.2.1 x x w y₂
  have hcs := (real_inner_le_norm (gx x w - gx x y₂) dx).trans
    (mul_le_mul_of_nonneg_right (hgx_lip.trans
      (mul_le_mul_of_nonneg_left hw_norm hS_iff.2.1)) (norm_nonneg dx))
  rw [inner_sub_left] at hcs
  have hη_le : (Lxy * ‖dx‖) * η ≤ δ :=
    mul_div_add_one_le (mul_nonneg hS_iff.2.1 (norm_nonneg dx)) hδ
  have hexp : Lxy * (Lyx / μy * ‖dx‖ + η) * ‖dx‖ =
      (Lxy * Lyx / μy) * ‖dx‖ ^ 2 + (Lxy * ‖dx‖) * η := by ring
  linarith [le_primalEnvelope hPL x w]

/-- **Invariance of `gx` across the dual optimal set:** under `IsBlockSmooth` and `IsTwoSidedPL`,
any two dual maximizers `y₁, y₂` attaining `primalEnvelope φ x` yield the same `x`-gradient
`gx x y₁ = gx x y₂`. -/
theorem gradX_eq_of_mem_primalArgmax {Lxx Lxy Lyx Lyy μx μy : ℝ}
    {φ : Ex → Ey → ℝ} {gx : Ex → Ey → Ex} {gy : Ex → Ey → Ey}
    (hS : IsBlockSmooth Lxx Lxy Lyx Lyy φ gx gy) (hPL : IsTwoSidedPL μx μy φ gx gy)
    {x : Ex} {y₁ y₂ : Ey} (hy₁ : φ x y₁ = primalEnvelope φ x)
    (hy₂ : φ x y₂ = primalEnvelope φ x) : gx x y₁ = gx x y₂ := by
  let h : Ex := gx x y₁ - gx x y₂
  suffices hh : h = 0 from sub_eq_zero.1 hh
  by_contra hne
  have hnorm_pos : 0 < ‖h‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hne)
  have hS_iff := isBlockSmooth_iff.1 hS
  have hμy : 0 < μy := hPL.muy_pos
  let C : ℝ := Lxx + Lxy * Lyx / μy
  have hC_nn : 0 ≤ C := by
    have := hS_iff.1; have := hS_iff.2.1; have := hS_iff.2.2.1; positivity
  let t : ℝ := 1 / (C + 1)
  have ht_pos : 0 < t := by positivity
  have hlow := inner_sub_le_primalEnvelope_add_sub hS hPL (t • h) hy₁
  have hhigh := primalEnvelope_add_sub_le hS hPL (t • h) hy₂
  have hcomb : ⟪h, t • h⟫ ≤ C * ‖t • h‖ ^ 2 := by
    have hdiff : ⟪gx x y₁, t • h⟫ - ⟪gx x y₂, t • h⟫ = ⟪h, t • h⟫ :=
      (inner_sub_left _ _ _).symm
    dsimp [C]; linarith
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
    Real.norm_of_nonneg ht_pos.le, mul_pow] at hcomb
  have ht_le : t ≤ C * t ^ 2 := le_of_mul_le_mul_right (by linarith) hnorm_pos
  have h1_le : 1 ≤ C * t :=
    le_of_mul_le_mul_right (by simpa [sq, mul_assoc] using ht_le) ht_pos
  have hCt_lt : C * t < 1 := by dsimp [t]; rw [mul_one_div, div_lt_one (by positivity)]; linarith
  linarith

/-- Evaluation of `primalEnvelopeGrad` at any dual maximizer `y` of `φ x`. -/
theorem primalEnvelopeGrad_eq_of_eq {Lxx Lxy Lyx Lyy μx μy : ℝ}
    {φ : Ex → Ey → ℝ} {gx : Ex → Ey → Ex} {gy : Ex → Ey → Ey}
    (hS : IsBlockSmooth Lxx Lxy Lyx Lyy φ gx gy) (hPL : IsTwoSidedPL μx μy φ gx gy)
    {x : Ex} {y : Ey} (hy : φ x y = primalEnvelope φ x) :
    primalEnvelopeGrad φ gx x = gx x y := by
  rw [primalEnvelopeGrad_def]; split_ifs with hex
  · exact gradX_eq_of_mem_primalArgmax hS hPL hex.choose_spec hy
  · exact absurd ⟨y, hy⟩ hex

/-- **Inexact-argmax gradient error via metric distance:** for any `(x, y)`, the deviation of
`gx x y` from `primalEnvelopeGrad φ gx x` is at most `Lxy` times the metric distance from `y` to
the dual optimal set at `x`. -/
theorem norm_gradX_sub_primalEnvelopeGrad_le_infDist {Lxx Lxy Lyx Lyy μx μy : ℝ}
    {φ : Ex → Ey → ℝ} {gx : Ex → Ey → Ex} {gy : Ex → Ey → Ey}
    (hS : IsBlockSmooth Lxx Lxy Lyx Lyy φ gx gy) (hPL : IsTwoSidedPL μx μy φ gx gy)
    (x : Ex) (y : Ey) :
    ‖gx x y - primalEnvelopeGrad φ gx x‖ ≤
      Lxy * Metric.infDist y (optSet (fun y' ↦ -φ x y') (-primalEnvelope φ x)) := by
  have hS_iff := isBlockSmooth_iff.1 hS
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let η : ℝ := δ / (Lxy + 1)
  obtain ⟨yStar, hyStar, hd⟩ := exists_eq_primalEnvelope_norm_sub_le hS hPL x y
    (div_pos hδ (by have := hS_iff.2.1; positivity) : 0 < η)
  rw [primalEnvelopeGrad_eq_of_eq hS hPL hyStar]
  have hlip : ‖gx x y - gx x yStar‖ ≤ Lxy * ‖y - yStar‖ := by
    simpa using hS_iff.2.2.2.2.2.2.1 x x y yStar
  calc ‖gx x y - gx x yStar‖
      ≤ Lxy * (Metric.infDist y (optSet (fun y' ↦ -φ x y') (-primalEnvelope φ x)) + η) :=
        hlip.trans (mul_le_mul_of_nonneg_left hd hS_iff.2.1)
    _ = Lxy * Metric.infDist y (optSet (fun y' ↦ -φ x y') (-primalEnvelope φ x)) + Lxy * η := by
        ring
    _ ≤ Lxy * Metric.infDist y (optSet (fun y' ↦ -φ x y') (-primalEnvelope φ x)) + δ :=
        add_le_add_right (mul_div_add_one_le hS_iff.2.1 hδ) _

/-- **Squared inexact-argmax gradient error via dual suboptimality:** bounds
`‖gx x y - primalEnvelopeGrad φ gx x‖ ^ 2` by
`Lxy ^ 2 * ((2 / μy) * (primalEnvelope φ x - φ x y))`. -/
theorem norm_gradX_sub_primalEnvelopeGrad_sq_le {Lxx Lxy Lyx Lyy μx μy : ℝ}
    {φ : Ex → Ey → ℝ} {gx : Ex → Ey → Ex} {gy : Ex → Ey → Ey}
    (hS : IsBlockSmooth Lxx Lxy Lyx Lyy φ gx gy) (hPL : IsTwoSidedPL μx μy φ gx gy)
    (x : Ex) (y : Ey) :
    ‖gx x y - primalEnvelopeGrad φ gx x‖ ^ 2 ≤
      Lxy ^ 2 * ((2 / μy) * (primalEnvelope φ x - φ x y)) := by
  have h1 := pow_le_pow_left₀ (norm_nonneg _)
    (norm_gradX_sub_primalEnvelopeGrad_le_infDist hS hPL x y) 2
  have hqg := infDist_optSet_sq_le (hS.hasLipschitzGrad_neg_snd x)
    (hPL.isPolyakLojasiewicz_neg_snd hS x) y
  calc ‖gx x y - primalEnvelopeGrad φ gx x‖ ^ 2
      ≤ Lxy ^ 2 * Metric.infDist y (optSet (fun y' ↦ -φ x y') (-primalEnvelope φ x)) ^ 2 := by
        simpa [mul_pow] using h1
    _ ≤ Lxy ^ 2 * ((2 / μy) * (-φ x y - -primalEnvelope φ x)) :=
        mul_le_mul_of_nonneg_left hqg (sq_nonneg Lxy)
    _ = Lxy ^ 2 * ((2 / μy) * (primalEnvelope φ x - φ x y)) := by ring

/-- **Norm inexact-argmax gradient error via dual suboptimality:**
`‖gx x y - primalEnvelopeGrad φ gx x‖ ≤ Lxy * √((2 / μy) * (primalEnvelope φ x - φ x y))`. -/
theorem norm_gradX_sub_primalEnvelopeGrad_le {Lxx Lxy Lyx Lyy μx μy : ℝ}
    {φ : Ex → Ey → ℝ} {gx : Ex → Ey → Ex} {gy : Ex → Ey → Ey}
    (hS : IsBlockSmooth Lxx Lxy Lyx Lyy φ gx gy) (hPL : IsTwoSidedPL μx μy φ gx gy)
    (x : Ex) (y : Ey) :
    ‖gx x y - primalEnvelopeGrad φ gx x‖ ≤
      Lxy * Real.sqrt ((2 / μy) * (primalEnvelope φ x - φ x y)) := by
  have hS_iff := isBlockSmooth_iff.1 hS
  have hnn : 0 ≤ (2 / μy) * (primalEnvelope φ x - φ x y) :=
    mul_nonneg (div_nonneg zero_le_two hPL.muy_pos.le) (sub_nonneg.2 (le_primalEnvelope hPL x y))
  refine le_of_sq_le_sq ?_ (mul_nonneg hS_iff.2.1 (Real.sqrt_nonneg _))
  rw [mul_pow, Real.sq_sqrt hnn]
  exact norm_gradX_sub_primalEnvelopeGrad_sq_le hS hPL x y

/-- **Danskin Fréchet differentiability under two-sided PL:** `primalEnvelope φ` is Fréchet
differentiable at every `x : Ex` with gradient `primalEnvelopeGrad φ gx x`, without requiring
compactness, finite-dimensionality, or argmax uniqueness. -/
theorem hasFDerivAt_primalEnvelope {Lxx Lxy Lyx Lyy μx μy : ℝ}
    {φ : Ex → Ey → ℝ} {gx : Ex → Ey → Ex} {gy : Ex → Ey → Ey}
    (hS : IsBlockSmooth Lxx Lxy Lyx Lyy φ gx gy) (hPL : IsTwoSidedPL μx μy φ gx gy) (x : Ex) :
    HasFDerivAt (primalEnvelope φ) (innerSL ℝ (primalEnvelopeGrad φ gx x)) x := by
  obtain ⟨yStar, hyStar⟩ := hPL.exists_eq_primalEnvelope hS x
  have hgrad := primalEnvelopeGrad_eq_of_eq hS hPL hyStar
  have hS_iff := isBlockSmooth_iff.1 hS
  have hμy : 0 < μy := hPL.muy_pos
  let K : ℝ := Lxx / 2 + Lxy * Lyx / μy + 1
  have hK_pos : 0 < K := by
    have := hS_iff.1; have := hS_iff.2.1; have := hS_iff.2.2.1; positivity
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.isLittleO_iff.2 fun ε hε ↦ ?_
  filter_upwards [Metric.ball_mem_nhds (0 : Ex) (div_pos hε hK_pos)] with dx hdx
  rw [mem_ball_zero_iff] at hdx
  have hlow := inner_sub_le_primalEnvelope_add_sub hS hPL dx hyStar
  have hhigh := primalEnvelope_add_sub_le hS hPL dx hyStar
  rw [← hgrad] at hlow hhigh
  have hcross_nn : 0 ≤ (Lxy * Lyx / μy + 1) * ‖dx‖ ^ 2 := by
    have := hS_iff.2.1; have := hS_iff.2.2.1; positivity
  have habs : |primalEnvelope φ (x + dx) - primalEnvelope φ x -
      ⟪primalEnvelopeGrad φ gx x, dx⟫| ≤ K * ‖dx‖ ^ 2 := by
    refine abs_le.2 ⟨?_, ?_⟩ <;> dsimp [K] <;> linarith [sq_nonneg ‖dx‖]
  have hlt : K * ‖dx‖ ≤ ε := by simpa only [mul_comm] using ((lt_div_iff₀ hK_pos).1 hdx).le
  change |primalEnvelope φ (x + dx) - primalEnvelope φ x -
      ⟪primalEnvelopeGrad φ gx x, dx⟫| ≤ ε * ‖dx‖
  calc |primalEnvelope φ (x + dx) - primalEnvelope φ x - ⟪primalEnvelopeGrad φ gx x, dx⟫|
      ≤ (K * ‖dx‖) * ‖dx‖ := by simpa [sq, mul_assoc] using habs
    _ ≤ ε * ‖dx‖ := mul_le_mul_of_nonneg_right hlt (norm_nonneg dx)

end DanskinEnvelope

/-! ### 3. Repaired Envelope Smoothness, Primal PL Property, and `sumSaddle` Specialization -/

section EnvelopeSmoothnessAndPL
variable {Ex Ey : Type*} [NormedAddCommGroup Ex] [InnerProductSpace ℝ Ex]
  [NormedAddCommGroup Ey] [InnerProductSpace ℝ Ey] [CompleteSpace Ey]

/-- **Primal envelope smoothness:** under `IsBlockSmooth` and `IsTwoSidedPL`, the primal envelope
`primalEnvelope φ` has `(Lxx + Lxy * Lyx / μy)`-Lipschitz gradient `primalEnvelopeGrad φ gx`. -/
theorem hasLipschitzGrad_primalEnvelope {Lxx Lxy Lyx Lyy μx μy : ℝ}
    {φ : Ex → Ey → ℝ} {gx : Ex → Ey → Ex} {gy : Ex → Ey → Ey}
    (hS : IsBlockSmooth Lxx Lxy Lyx Lyy φ gx gy) (hPL : IsTwoSidedPL μx μy φ gx gy) :
    TauCeti.HasLipschitzGrad (Lxx + Lxy * Lyx / μy)
      (primalEnvelope φ) (primalEnvelopeGrad φ gx) := by
  have hS_iff := isBlockSmooth_iff.1 hS
  have hμy : 0 < μy := hPL.muy_pos
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨by have := hS_iff.1; have := hS_iff.2.1; have := hS_iff.2.2.1; positivity,
    hasFDerivAt_primalEnvelope hS hPL, fun x₁ x₂ ↦ le_of_forall_pos_le_add fun δ hδ ↦ ?_⟩
  obtain ⟨y₁, hy₁⟩ := hPL.exists_eq_primalEnvelope hS x₁
  let η : ℝ := δ / (Lxy + 1)
  obtain ⟨y₂, hy₂, hd⟩ := exists_eq_primalEnvelope_norm_sub_le hS hPL x₂ y₁
    (div_pos hδ (by have := hS_iff.2.1; positivity) : 0 < η)
  rw [primalEnvelopeGrad_eq_of_eq hS hPL hy₁, primalEnvelopeGrad_eq_of_eq hS hPL hy₂]
  have hy_norm : ‖y₁ - y₂‖ ≤ (Lyx / μy) * ‖x₁ - x₂‖ + η :=
    hd.trans (add_le_add_left (primalArgmax_infDist_le hS hPL x₂ hy₁) η)
  have hgx := (hS_iff.2.2.2.2.2.2.1 x₁ x₂ y₁ y₂).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hy_norm hS_iff.2.1) (Lxx * ‖x₁ - x₂‖))
  calc ‖gx x₁ y₁ - gx x₂ y₂‖
      ≤ Lxx * ‖x₁ - x₂‖ + Lxy * ((Lyx / μy) * ‖x₁ - x₂‖ + η) := by linarith
    _ = (Lxx + Lxy * Lyx / μy) * ‖x₁ - x₂‖ + Lxy * η := by ring
    _ ≤ (Lxx + Lxy * Lyx / μy) * ‖x₁ - x₂‖ + δ :=
        add_le_add_right (mul_div_add_one_le hS_iff.2.1 hδ) _

/-- **Primal envelope Polyak–Łojasiewicz property:** under `IsBlockSmooth` and `IsTwoSidedPL`,
`primalEnvelope φ` satisfies the `μx`-Polyak–Łojasiewicz condition with optimal value
`sInf (Set.range (primalEnvelope φ))` (without requiring `[CompleteSpace Ex]`). -/
theorem isPolyakLojasiewicz_primalEnvelope {Lxx Lxy Lyx Lyy μx μy : ℝ}
    {φ : Ex → Ey → ℝ} {gx : Ex → Ey → Ex} {gy : Ex → Ey → Ey}
    (hS : IsBlockSmooth Lxx Lxy Lyx Lyy φ gx gy) (hPL : IsTwoSidedPL μx μy φ gx gy) :
    TauCeti.IsPolyakLojasiewicz μx (sInf (Set.range (primalEnvelope φ)))
      (primalEnvelope φ) (primalEnvelopeGrad φ gx) := by
  rw [TauCeti.isPolyakLojasiewicz_iff]
  refine ⟨hPL.mux_pos, fun x ↦ ⟨csInf_le (bddBelow_range_primalEnvelope hPL) ⟨x, rfl⟩, ?_⟩⟩
  obtain ⟨yStar, hyStar⟩ := hPL.exists_eq_primalEnvelope hS x
  rw [primalEnvelopeGrad_eq_of_eq hS hPL hyStar]
  obtain ⟨m, hm⟩ := (isTwoSidedPL_iff.1 hPL).1 yStar
  have hm_le_sInf : m ≤ sInf (Set.range (primalEnvelope φ)) :=
    le_csInf (Set.range_nonempty (primalEnvelope φ)) (by
      rintro _ ⟨x', rfl⟩; exact (hm.le_apply x').trans (le_primalEnvelope hPL x' yStar))
  exact (mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg zero_le_two hPL.mux_pos.le)).trans
    (hm.two_mul_sub_le_norm_sq x)

omit [NormedAddCommGroup Ex] [InnerProductSpace ℝ Ex]
  [NormedAddCommGroup Ey] [InnerProductSpace ℝ Ey] [CompleteSpace Ey] in
/-- Whenever `yStar x` attains `primalEnvelope (sumSaddle φ) x` for every `x`, the primal envelope
of `sumSaddle φ` decomposes as the finite-sum objective `sumObj (fun i x ↦ φ i x (yStar x))`. -/
theorem primalEnvelope_sumSaddle_eq {n : ℕ} (φ : Fin n → Ex → Ey → ℝ) (yStar : Ex → Ey)
    (hy : ∀ x : Ex, sumSaddle φ x (yStar x) = primalEnvelope (sumSaddle φ) x) :
    primalEnvelope (sumSaddle φ) = sumObj (fun i x ↦ φ i x (yStar x)) := by
  ext x; rw [← hy x, sumSaddle_apply, sumObj_apply]

/-- **Decentralized average saddle envelope smoothness:** under `IsLocalBlockSmoothFamily` and
two-sided PL on `sumSaddle φ`, the primal envelope `primalEnvelope (sumSaddle φ)` has
`(globalLip Lxx + globalLip Lxy * globalLip Lyx / μy)`-Lipschitz gradient. -/
theorem hasLipschitzGrad_primalEnvelope_sumSaddle {n : ℕ}
    {Lxx Lxy Lyx Lyy : Fin n → ℝ} {μx μy : ℝ} {φ : Fin n → Ex → Ey → ℝ}
    {gx : Fin n → Ex → Ey → Ex} {gy : Fin n → Ex → Ey → Ey}
    (hS : IsLocalBlockSmoothFamily Lxx Lxy Lyx Lyy φ gx gy)
    (hPL : IsTwoSidedPL μx μy (sumSaddle φ) (sumGradX gx) (sumGradY gy)) :
    TauCeti.HasLipschitzGrad (globalLip Lxx + globalLip Lxy * globalLip Lyx / μy)
      (primalEnvelope (sumSaddle φ)) (primalEnvelopeGrad (sumSaddle φ) (sumGradX gx)) :=
  hasLipschitzGrad_primalEnvelope hS.isBlockSmooth_sumSaddle hPL

/-- **Decentralized average saddle envelope PL property:** under `IsLocalBlockSmoothFamily` and
two-sided PL on `sumSaddle φ`, `primalEnvelope (sumSaddle φ)` satisfies `μx`-PL. -/
theorem isPolyakLojasiewicz_primalEnvelope_sumSaddle {n : ℕ}
    {Lxx Lxy Lyx Lyy : Fin n → ℝ} {μx μy : ℝ} {φ : Fin n → Ex → Ey → ℝ}
    {gx : Fin n → Ex → Ey → Ex} {gy : Fin n → Ex → Ey → Ey}
    (hS : IsLocalBlockSmoothFamily Lxx Lxy Lyx Lyy φ gx gy)
    (hPL : IsTwoSidedPL μx μy (sumSaddle φ) (sumGradX gx) (sumGradY gy)) :
    TauCeti.IsPolyakLojasiewicz μx (sInf (Set.range (primalEnvelope (sumSaddle φ))))
      (primalEnvelope (sumSaddle φ)) (primalEnvelopeGrad (sumSaddle φ) (sumGradX gx)) :=
  isPolyakLojasiewicz_primalEnvelope hS.isBlockSmooth_sumSaddle hPL

end EnvelopeSmoothnessAndPL

/-! ### 4. Quadratic Witness Disproving Unscaled Envelope Smoothness (`Lxx + Lxy / μy`) -/

section CoupledQuadraticCounterexample

/-- Coupled quadratic saddle payoff `φ(x, y) = (1 / 2) * x^2 + 10 * x * y - (1 / 2) * y^2` on
`ℝ × ℝ` exhibiting cross-block amplification `Lxy * Lyx / μy = 100` in the primal envelope. -/
noncomputable def coupledQuadSaddle (x y : ℝ) : ℝ :=
  (1 / 2) * x ^ 2 + 10 * x * y - (1 / 2) * y ^ 2

/-- Defining formula for `coupledQuadSaddle`. -/
theorem coupledQuadSaddle_def (x y : ℝ) :
    coupledQuadSaddle x y = (1 / 2) * x ^ 2 + 10 * x * y - (1 / 2) * y ^ 2 := by rfl

/-- Evaluation of `coupledQuadSaddle`. -/
@[simp, grind =] theorem coupledQuadSaddle_apply (x y : ℝ) :
    coupledQuadSaddle x y = (1 / 2) * x ^ 2 + 10 * x * y - (1 / 2) * y ^ 2 := by rfl

/-- Partial `x`-gradient `gx(x, y) = x + 10 * y` of `coupledQuadSaddle`. -/
def coupledQuadGradX (x y : ℝ) : ℝ := x + 10 * y

/-- Defining formula for `coupledQuadGradX`. -/
theorem coupledQuadGradX_def (x y : ℝ) : coupledQuadGradX x y = x + 10 * y := by rfl

/-- Evaluation of `coupledQuadGradX`. -/
@[simp, grind =] theorem coupledQuadGradX_apply (x y : ℝ) :
    coupledQuadGradX x y = x + 10 * y := by rfl

/-- Partial `y`-gradient `gy(x, y) = 10 * x - y` of `coupledQuadSaddle`. -/
def coupledQuadGradY (x y : ℝ) : ℝ := 10 * x - y

/-- Defining formula for `coupledQuadGradY`. -/
theorem coupledQuadGradY_def (x y : ℝ) : coupledQuadGradY x y = 10 * x - y := by rfl

/-- Evaluation of `coupledQuadGradY`. -/
@[simp, grind =] theorem coupledQuadGradY_apply (x y : ℝ) :
    coupledQuadGradY x y = 10 * x - y := by rfl

private lemma hasFDerivAt_real_of_quad {f : ℝ → ℝ} {g x c : ℝ} (hc : 0 ≤ c)
    (hid : ∀ dx : ℝ, |f (x + dx) - f x - ⟪g, dx⟫| ≤ c * ‖dx‖ ^ 2) :
    HasFDerivAt f (innerSL ℝ g) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.isLittleO_iff.2 fun ε hε ↦ ?_
  have hc1 : 0 < c + 1 := by linarith
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (div_pos hε hc1)] with dx hdx
  rw [mem_ball_zero_iff] at hdx
  have hlt : (c + 1) * ‖dx‖ ≤ ε := by simpa only [mul_comm] using ((lt_div_iff₀ hc1).1 hdx).le
  change |f (x + dx) - f x - ⟪g, dx⟫| ≤ ε * ‖dx‖
  have hmid : c * ‖dx‖ ^ 2 ≤ ((c + 1) * ‖dx‖) * ‖dx‖ := by nlinarith [sq_nonneg ‖dx‖]
  exact (hid dx).trans (hmid.trans (mul_le_mul_of_nonneg_right hlt (norm_nonneg _)))

/-- `coupledQuadSaddle` satisfies `IsBlockSmooth 1 10 10 1` with gradients `coupledQuadGradX` and
`coupledQuadGradY`. -/
theorem isBlockSmooth_coupledQuadSaddle :
    IsBlockSmooth 1 10 10 1 coupledQuadSaddle coupledQuadGradX coupledQuadGradY := by
  rw [isBlockSmooth_iff]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    fun x y ↦ ?_, fun x y ↦ ?_, fun x₁ x₂ y₁ y₂ ↦ ?_, fun x₁ x₂ y₁ y₂ ↦ ?_⟩
  · refine hasFDerivAt_real_of_quad (c := 1 / 2) (by norm_num) fun dx ↦ ?_
    have h1 : coupledQuadSaddle (x + dx) y - coupledQuadSaddle x y -
        ⟪coupledQuadGradX x y, dx⟫ = (1 / 2) * dx ^ 2 := by simp [RCLike.inner_apply]; ring
    rw [h1, Real.norm_eq_abs, sq_abs, abs_of_nonneg (by positivity)]
  · refine hasFDerivAt_real_of_quad (c := 1 / 2) (by norm_num) fun dy ↦ ?_
    have h1 : coupledQuadSaddle x (y + dy) - coupledQuadSaddle x y -
        ⟪coupledQuadGradY x y, dy⟫ = -(1 / 2) * dy ^ 2 := by simp [RCLike.inner_apply]; ring
    have h2 : |-(1 / 2) * dy ^ 2| = (1 / 2) * dy ^ 2 := by
      rw [neg_mul, abs_neg, abs_of_nonneg (by positivity)]
    rw [h1, h2, Real.norm_eq_abs, sq_abs]
  · simp only [coupledQuadGradX_apply, Real.norm_eq_abs]
    calc |(x₁ + 10 * y₁) - (x₂ + 10 * y₂)| = |(x₁ - x₂) + 10 * (y₁ - y₂)| := by ring_nf
      _ ≤ |x₁ - x₂| + |10 * (y₁ - y₂)| := abs_add_le _ _
      _ = 1 * |x₁ - x₂| + 10 * |y₁ - y₂| := by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 10), one_mul]
  · simp only [coupledQuadGradY_apply, Real.norm_eq_abs]
    calc |(10 * x₁ - y₁) - (10 * x₂ - y₂)| = |10 * (x₁ - x₂) + -(y₁ - y₂)| := by ring_nf
      _ ≤ |10 * (x₁ - x₂)| + |-(y₁ - y₂)| := abs_add_le _ _
      _ = 10 * |x₁ - x₂| + 1 * |y₁ - y₂| := by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 10), abs_neg, one_mul]

/-- `coupledQuadSaddle` satisfies `IsTwoSidedPL 1 1` with primal and dual PL constants equal to
`1`. -/
theorem isTwoSidedPL_coupledQuadSaddle :
    IsTwoSidedPL 1 1 coupledQuadSaddle coupledQuadGradX coupledQuadGradY := by
  rw [isTwoSidedPL_iff]
  refine ⟨fun y ↦ ⟨-(101 / 2) * y ^ 2, ?_⟩, fun x ↦ ⟨(101 / 2) * x ^ 2, ?_⟩⟩
  · rw [TauCeti.isPolyakLojasiewicz_iff]
    refine ⟨zero_lt_one, fun x ↦ ?_⟩
    have hid : coupledQuadSaddle x y - (-(101 / 2) * y ^ 2) = (1 / 2) * (x + 10 * y) ^ 2 := by
      simp; ring
    exact ⟨by linarith [sq_nonneg (x + 10 * y)], by
      rw [hid, coupledQuadGradX_apply, Real.norm_eq_abs, sq_abs]; linarith⟩
  · rw [TauCeti.isPolyakLojasiewicz_iff]
    refine ⟨zero_lt_one, fun y ↦ ?_⟩
    have hid : -coupledQuadSaddle x y - -((101 / 2) * x ^ 2) = (1 / 2) * (10 * x - y) ^ 2 := by
      simp; ring
    exact ⟨by linarith [sq_nonneg (10 * x - y)], by
      rw [hid, coupledQuadGradY_apply, norm_neg, Real.norm_eq_abs, sq_abs]; linarith⟩

/-- Exact closed form `primalEnvelope coupledQuadSaddle x = (101 / 2) * x ^ 2`. -/
theorem primalEnvelope_coupledQuadSaddle (x : ℝ) :
    primalEnvelope coupledQuadSaddle x = (101 / 2) * x ^ 2 := by
  have hy : coupledQuadSaddle x (10 * x) = primalEnvelope coupledQuadSaddle x := by
    rw [apply_eq_primalEnvelope_iff_gradY_eq_zero isBlockSmooth_coupledQuadSaddle
      isTwoSidedPL_coupledQuadSaddle]; simp
  rw [← hy, coupledQuadSaddle_apply]; ring

/-- Exact closed form `primalEnvelopeGrad coupledQuadSaddle coupledQuadGradX x = 101 * x`. -/
theorem primalEnvelopeGrad_coupledQuadSaddle (x : ℝ) :
    primalEnvelopeGrad coupledQuadSaddle coupledQuadGradX x = 101 * x := by
  have hy : coupledQuadSaddle x (10 * x) = primalEnvelope coupledQuadSaddle x := by
    rw [primalEnvelope_coupledQuadSaddle, coupledQuadSaddle_apply]; ring
  rw [primalEnvelopeGrad_eq_of_eq isBlockSmooth_coupledQuadSaddle
    isTwoSidedPL_coupledQuadSaddle hy, coupledQuadGradX_apply]; ring

/-- The repaired smoothness bound `1 + 10 * 10 / 1 = 101` holds on `coupledQuadSaddle`. -/
theorem hasLipschitzGrad_coupledQuadSaddle_repaired :
    TauCeti.HasLipschitzGrad (1 + 10 * 10 / 1)
      (primalEnvelope coupledQuadSaddle)
      (primalEnvelopeGrad coupledQuadSaddle coupledQuadGradX) :=
  hasLipschitzGrad_primalEnvelope isBlockSmooth_coupledQuadSaddle isTwoSidedPL_coupledQuadSaddle

/-- **Counterexample to the unscaled constant `Lxx + Lxy / μy`:** for `coupledQuadSaddle`
(`Lxx = 1`, `Lxy = 10`, `Lyx = 10`, `Lyy = 1`, `μx = μy = 1`), the primal envelope does **not**
have `(1 + 10 / 1)`-Lipschitz gradient. -/
theorem not_hasLipschitzGrad_coupledQuadSaddle_unscaled :
    ¬ TauCeti.HasLipschitzGrad (1 + 10 / 1)
      (primalEnvelope coupledQuadSaddle)
      (primalEnvelopeGrad coupledQuadSaddle coupledQuadGradX) := by
  intro h; have hlip := h.lipschitz 1 0
  rw [primalEnvelopeGrad_coupledQuadSaddle, primalEnvelopeGrad_coupledQuadSaddle,
    Real.norm_eq_abs, Real.norm_eq_abs] at hlip
  norm_num at hlip

/-- Single-node `sumSaddle` lifting of `not_hasLipschitzGrad_coupledQuadSaddle_unscaled`:
satisfying `IsLocalBlockSmoothFamily` on `Fin 1`, the unscaled formula
`globalLip Lxx + globalLip Lxy / μy` fails for `primalEnvelope (sumSaddle ...)`. -/
theorem not_hasLipschitzGrad_sumSaddle_coupledQuad_unscaled :
    IsLocalBlockSmoothFamily (fun _ : Fin 1 ↦ 1) (fun _ ↦ 10) (fun _ ↦ 10) (fun _ ↦ 1)
        (fun _ ↦ coupledQuadSaddle) (fun _ ↦ coupledQuadGradX) (fun _ ↦ coupledQuadGradY) ∧
      IsTwoSidedPL 1 1 (sumSaddle fun _ : Fin 1 ↦ coupledQuadSaddle)
        (sumGradX fun _ : Fin 1 ↦ coupledQuadGradX)
        (sumGradY fun _ : Fin 1 ↦ coupledQuadGradY) ∧
      ¬ TauCeti.HasLipschitzGrad
        (globalLip (fun _ : Fin 1 ↦ 1) + globalLip (fun _ : Fin 1 ↦ 10) / 1)
        (primalEnvelope (sumSaddle fun _ : Fin 1 ↦ coupledQuadSaddle))
        (primalEnvelopeGrad (sumSaddle fun _ : Fin 1 ↦ coupledQuadSaddle)
          (sumGradX fun _ : Fin 1 ↦ coupledQuadGradX)) := by
  have hsum : sumSaddle (fun _ : Fin 1 ↦ coupledQuadSaddle) = coupledQuadSaddle := by ext; simp
  have hgx : sumGradX (fun _ : Fin 1 ↦ coupledQuadGradX) = coupledQuadGradX := by ext; simp
  have hgy : sumGradY (fun _ : Fin 1 ↦ coupledQuadGradY) = coupledQuadGradY := by ext; simp
  refine ⟨fun _ ↦ ⟨by norm_num, by norm_num, by norm_num, by norm_num,
      isBlockSmooth_coupledQuadSaddle⟩, ?_, ?_⟩
  · rw [hsum, hgx, hgy]; exact isTwoSidedPL_coupledQuadSaddle
  · rw [hsum, hgx]
    have hgl1 : globalLip (fun _ : Fin 1 ↦ (1 : ℝ)) = 1 := by simp
    have hgl10 : globalLip (fun _ : Fin 1 ↦ (10 : ℝ)) = 10 := by simp
    rw [hgl1, hgl10]; exact not_hasLipschitzGrad_coupledQuadSaddle_unscaled

end CoupledQuadraticCounterexample

end Papers.arxiv_2210_03810
