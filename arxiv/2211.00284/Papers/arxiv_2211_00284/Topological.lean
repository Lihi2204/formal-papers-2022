module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Saubhagyalaxmi Singh, "New Generalized Geometric Difference Sequence Spaces",
   arXiv:2211.00284 (v1), https://arxiv.org/abs/2211.00284. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Analysis.Calculus.Geometric.Field
public import PaperLib.Analysis.Calculus.Geometric.Difference
public import PaperLib.Analysis.ValleePoussin.Mean

/-!
# Generalized Geometric Difference Sequence Spaces, Linearity, and Strict Inclusions

This module formalizes Section 1 and the algebraic/inclusion theory of Section 2.1 of
Saubhagyalaxmi Singh, *"New Generalized Geometric Difference Sequence Spaces"*
(`arXiv:2211.00284v1`):

* Generalized geometric Cesàro and de la Vallée-Poussin `m`-th order difference sequence spaces
  $(C, 1)_G(\Delta_G^m)$, $[C, 1]_G(\Delta_G^m)$, $(V, \lambda)_G(\Delta_G^m)$, and
  $[V, \lambda]_G(\Delta_G^m)$ over $\mathbb{C}(G)$, together with bounded geometric difference
  sequences $\ell_\infty^G(\Delta_G^m)$.
* Linearity over $\mathbb{C}(G)$ (`geomCesaroSubmodule`, `geomStrongCesaroSubmodule`,
  `geomVpSubmodule`, `geomStrongVpSubmodule`).
* Strict inclusions $[C, 1]_G(\Delta_G^m) \subsetneq (C, 1)_G(\Delta_G^m)$ and
  $[V, \lambda]_G(\Delta_G^m) \subsetneq (V, \lambda)_G(\Delta_G^m)$.

## Main declarations

* `geomVpMean`, `geomVpAbsMean`: geometric vector and absolute de la Vallée-Poussin means in
  `ℂ(G)` and `ℝ(G)`.
* `MemGeomVp`, `MemGeomStrongVp`, `MemGeomCesaro`, `MemGeomStrongCesaro`, `MemGeomBoundedDiff`.
* `geomVpSubmodule`, `geomStrongVpSubmodule`, `geomCesaroSubmodule`, `geomStrongCesaroSubmodule`:
  `ℂ(G)`-linearity of all four spaces.
* `geomStrongCesaro_ssubset_geomCesaro`, `geomStrongVp_ssubset_geomVp`: strict inclusions.

## Source correspondence

* Section 1 (Eq. (1.1), lines 90–151): `MemGeomBoundedDiff`,
  `GeometricComplex.seqDiffIter_eq_sum_choose_geom`, `MemGeomCesaro`, `MemGeomStrongCesaro`,
  `MemGeomVp`, `MemGeomStrongVp`.
* Section 2.1, linearity (lines 166–185): `geomCesaroSubmodule`, `geomStrongCesaroSubmodule`,
  `geomVpSubmodule`, `geomStrongVpSubmodule`.
* Section 2.1, strict inclusions (lines 290–306): `geomStrongCesaro_ssubset_geomCesaro`,
  `geomStrongVp_ssubset_geomVp`.

## Formalization Notes

* Strictness of $[V, \lambda]_G(\Delta_G^m) \subsetneq (V, \lambda)_G(\Delta_G^m)$ (lines 293–294)
  uses the paper's standing generalized de la Vallée-Poussin weight assumption
  (`IsValleePoussinWeight lam`, lines 136–137); for $\lambda_k = 1$ identically, every block is a
  singleton and the two spaces coincide (`memGeomStrongVp_iff_memGeomVp_const_one`).
-/

public section

noncomputable section

open Filter Finset GeometricCalculus GeometricComplex
open scoped Topology

namespace Papers.arxiv_2211_00284

/-! ### Geometric Vector and Absolute de la Vallée-Poussin Means -/

/-- The `n`-th geometric vector de la Vallée-Poussin mean in `ℂ(G)`:
$(e \oslash e^{\lambda_n}) \odot \bigoplus_{i \in I_n} y_i =
e_G\bigl(\lambda_n^{-1} \sum_{i \in I_n} \log_G(y_i)\bigr)$. -/
@[expose] def geomVpMean (lam : ℕ → ℝ) (y : ℕ → GeometricComplex) (n : ℕ) : GeometricComplex :=
  ofComplex (vpMean lam (fun i ↦ (y i).toComplex) n)

/-- Definitional formula for `geomVpMean`. -/
theorem geomVpMean_def (lam : ℕ → ℝ) (y : ℕ → GeometricComplex) (n : ℕ) :
    geomVpMean lam y n = ofComplex (vpMean lam (fun i ↦ (y i).toComplex) n) := rfl

@[simp, grind =]
theorem toComplex_geomVpMean (lam : ℕ → ℝ) (y : ℕ → GeometricComplex) (n : ℕ) :
    (geomVpMean lam y n).toComplex = vpMean lam (fun i ↦ (y i).toComplex) n := rfl

/-- Direct geometric-field formula for `geomVpMean`:
`(1 / ofComplex (lam n)) * ∑ i ∈ vpBlock lam n, y i`. -/
theorem geomVpMean_eq_div_mul_sum {lam : ℕ → ℝ} (y : ℕ → GeometricComplex) {n : ℕ} :
    geomVpMean lam y n = (1 / ofComplex (lam n)) * ∑ i ∈ vpBlock lam n, y i := by
  apply toComplex_injective
  rw [toComplex_geomVpMean, vpMean_def, Complex.real_smul, Complex.ofReal_inv, toComplex_mul,
    one_div, toComplex_inv, toComplex_ofComplex]
  congr 1
  exact (map_sum ofComplexRingEquiv.symm.toRingHom y (vpBlock lam n)).symm

/-- The `n`-th geometric absolute de la Vallée-Poussin mean in `ℝ(G)`:
$(e \oslash e^{\lambda_n}) \odot \bigoplus_{i \in I_n} |y_i|^G =
\exp\bigl(\lambda_n^{-1} \sum_{i \in I_n} \|\log_G(y_i)\|\bigr)$. -/
@[expose] def geomVpAbsMean (lam : ℕ → ℝ) (y : ℕ → GeometricComplex) (n : ℕ) : GeometricReal :=
  GeometricReal.ofReal (vpAbsMean lam (fun i ↦ (y i).toComplex) n)

/-- Definitional formula for `geomVpAbsMean`. -/
theorem geomVpAbsMean_def (lam : ℕ → ℝ) (y : ℕ → GeometricComplex) (n : ℕ) :
    geomVpAbsMean lam y n = GeometricReal.ofReal (vpAbsMean lam (fun i ↦ (y i).toComplex) n) := rfl

@[simp, grind =]
theorem toReal_geomVpAbsMean (lam : ℕ → ℝ) (y : ℕ → GeometricComplex) (n : ℕ) :
    GeometricReal.toReal (geomVpAbsMean lam y n) = vpAbsMean lam (fun i ↦ (y i).toComplex) n :=
  GeometricReal.toReal_ofReal _

@[simp, grind =]
theorem val_geomVpAbsMean (lam : ℕ → ℝ) (y : ℕ → GeometricComplex) (n : ℕ) :
    (geomVpAbsMean lam y n).val = Real.exp (vpAbsMean lam (fun i ↦ (y i).toComplex) n) := rfl

/-! ### Generalized Geometric Difference Sequence Spaces -/

/-- Bounded `m`-th order geometric difference sequence space $\ell_\infty^G(\Delta_G^m)$:
$\sup_{k \in \mathbb{N}} |\Delta_G^m x_k|^G < \infty$. -/
@[expose] def MemGeomBoundedDiff (m : ℕ) (x : ℕ → GeometricComplex) : Prop :=
  BddAbove (Set.range fun k ↦ (gnorm (seqDiffIter m x k)).val)

/-- Characterization of `MemGeomBoundedDiff` in terms of boundedness of complex norms of
`Δ^m (toComplex ∘ x)`. -/
@[simp, grind =]
theorem memGeomBoundedDiff_iff_bddAbove_norm {m : ℕ} {x : ℕ → GeometricComplex} :
    MemGeomBoundedDiff m x ↔
      BddAbove (Set.range fun k ↦ ‖seqDiffIter m (fun i ↦ (x i).toComplex) k‖) := by
  constructor
  · rintro ⟨B, hB⟩
    have hB1 : 1 ≤ B := (one_le_val_gnorm (seqDiffIter m x 0)).trans (hB ⟨0, rfl⟩)
    have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
    refine ⟨Real.log B, ?_⟩
    rintro _ ⟨k, rfl⟩
    change ‖seqDiffIter m (fun i ↦ (x i).toComplex) k‖ ≤ Real.log B
    have hk : Real.exp ‖(seqDiffIter m x k).toComplex‖ ≤ B := hB ⟨k, rfl⟩
    rw [← toComplex_seqDiffIter]
    exact (Real.le_log_iff_exp_le hBpos).2 hk
  · rintro ⟨C, hC⟩
    refine ⟨Real.exp C, ?_⟩
    rintro _ ⟨k, rfl⟩
    change (gnorm (seqDiffIter m x k)).val ≤ Real.exp C
    rw [val_gnorm, toComplex_seqDiffIter, Real.exp_le_exp]
    exact hC ⟨k, rfl⟩

/-- Geometric `(V, λ)`-summability of `m`-th differences to `L ∈ ℂ(G)`. -/
@[expose] def GeomVpTendsto (lam : ℕ → ℝ) (m : ℕ) (x : ℕ → GeometricComplex)
    (L : GeometricComplex) : Prop :=
  Tendsto (fun n ↦ (gnorm (geomVpMean lam (fun i ↦ seqDiffIter m x i - L) n)).val) atTop (𝓝 1)

/-- Geometric strong `[V, λ]`-summability of `m`-th differences to `L ∈ ℂ(G)`. -/
@[expose] def GeomStrongVpTendsto (lam : ℕ → ℝ) (m : ℕ) (x : ℕ → GeometricComplex)
    (L : GeometricComplex) : Prop :=
  Tendsto (fun n ↦ (geomVpAbsMean lam (fun i ↦ seqDiffIter m x i - L) n).val) atTop (𝓝 1)

@[simp, grind =]
theorem geomVpTendsto_iff {lam : ℕ → ℝ} {m : ℕ} {x : ℕ → GeometricComplex}
    {L : GeometricComplex} :
    GeomVpTendsto lam m x L ↔
      Tendsto (vpMean lam fun i ↦ seqDiffIter m (fun j ↦ (x j).toComplex) i - L.toComplex)
        atTop (𝓝 0) := by
  unfold GeomVpTendsto
  have h1 : (Tendsto (fun n ↦ (gnorm (geomVpMean lam (fun i ↦ seqDiffIter m x i - L) n - 0)).val)
      atTop (𝓝 1)) ↔
      Tendsto (fun n ↦ geomVpMean lam (fun i ↦ seqDiffIter m x i - L) n) atTop (𝓝 0) :=
    tendsto_val_gnorm_sub_one_iff
  simp only [sub_zero] at h1
  rw [h1, tendsto_iff_toComplex]
  simp only [toComplex_geomVpMean, toComplex_sub, toComplex_seqDiffIter, toComplex_zero]

@[simp, grind =]
theorem geomStrongVpTendsto_iff {lam : ℕ → ℝ} {m : ℕ} {x : ℕ → GeometricComplex}
    {L : GeometricComplex} :
    GeomStrongVpTendsto lam m x L ↔
      MemVpZero lam (fun i ↦ seqDiffIter m (fun j ↦ (x j).toComplex) i - L.toComplex) := by
  unfold GeomStrongVpTendsto
  rw [memVpZero_iff]
  constructor
  · intro h
    have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp h
    simpa [Function.comp_def, val_geomVpAbsMean, Real.log_exp, Real.log_one,
      toComplex_seqDiffIter] using hlog
  · intro h
    have hexp := (Real.continuous_exp.tendsto 0).comp h
    simpa [Function.comp_def, val_geomVpAbsMean, Real.exp_zero,
      toComplex_seqDiffIter] using hexp

/-- Weak `(V, λ)_G(Δ_G^m)` difference sequence space. -/
@[expose] def MemGeomVp (lam : ℕ → ℝ) (m : ℕ) (x : ℕ → GeometricComplex) : Prop :=
  ∃ L : GeometricComplex, GeomVpTendsto lam m x L

/-- Strong `[V, λ]_G(Δ_G^m)` difference sequence space. -/
@[expose] def MemGeomStrongVp (lam : ℕ → ℝ) (m : ℕ) (x : ℕ → GeometricComplex) : Prop :=
  ∃ L : GeometricComplex, GeomStrongVpTendsto lam m x L

/-- Weak Cesàro `(C, 1)_G(Δ_G^m)` difference sequence space (`lam = cesaroWeight`). -/
@[expose] def MemGeomCesaro (m : ℕ) (x : ℕ → GeometricComplex) : Prop :=
  MemGeomVp cesaroWeight m x

/-- Strong Cesàro `[C, 1]_G(Δ_G^m)` difference sequence space (`lam = cesaroWeight`). -/
@[expose] def MemGeomStrongCesaro (m : ℕ) (x : ℕ → GeometricComplex) : Prop :=
  MemGeomStrongVp cesaroWeight m x

theorem memGeomVp_def (lam : ℕ → ℝ) (m : ℕ) (x : ℕ → GeometricComplex) :
    MemGeomVp lam m x ↔ ∃ L, GeomVpTendsto lam m x L := Iff.rfl

theorem memGeomStrongVp_def (lam : ℕ → ℝ) (m : ℕ) (x : ℕ → GeometricComplex) :
    MemGeomStrongVp lam m x ↔ ∃ L, GeomStrongVpTendsto lam m x L := Iff.rfl

theorem memGeomCesaro_def (m : ℕ) (x : ℕ → GeometricComplex) :
    MemGeomCesaro m x ↔ MemGeomVp cesaroWeight m x := Iff.rfl

theorem memGeomStrongCesaro_def (m : ℕ) (x : ℕ → GeometricComplex) :
    MemGeomStrongCesaro m x ↔ MemGeomStrongVp cesaroWeight m x := Iff.rfl

@[simp, grind =]
theorem memGeomStrongVp_iff_memVpConv {lam : ℕ → ℝ} {m : ℕ} {x : ℕ → GeometricComplex} :
    MemGeomStrongVp lam m x ↔
      MemVpConv lam (seqDiffIter m fun j ↦ (x j).toComplex) := by
  rw [MemGeomStrongVp, memVpConv_def]
  refine ⟨fun ⟨L, hL⟩ ↦ ⟨L.toComplex, geomStrongVpTendsto_iff.1 hL⟩,
    fun ⟨l, hl⟩ ↦ ⟨ofComplex l, geomStrongVpTendsto_iff.2 hl⟩⟩

/-! ### Linearity Over `ℂ(G)` -/

section Linearity

variable (lam : ℕ → ℝ) (m : ℕ)

/-- `(V, λ)_G(Δ_G^m)` contains `0_G`. -/
theorem MemGeomVp.zero : MemGeomVp lam m 0 := by
  refine ⟨0, ?_⟩
  rw [geomVpTendsto_iff]
  have h : (fun i ↦ seqDiffIter m (fun j ↦ ((0 : ℕ → GeometricComplex) j).toComplex) i -
      (0 : GeometricComplex).toComplex) = 0 := by
    ext i
    have h0 : (fun j : ℕ ↦ ((0 : ℕ → GeometricComplex) j).toComplex) = 0 := rfl
    rw [h0, seqDiffIter_zero_seq]
    simp
  rw [h, funext (vpMean_zero lam)]
  exact tendsto_const_nhds

/-- `(V, λ)_G(Δ_G^m)` is closed under geometric addition `⊕`. -/
theorem MemGeomVp.add {x y : ℕ → GeometricComplex} (hx : MemGeomVp lam m x)
    (hy : MemGeomVp lam m y) : MemGeomVp lam m (x + y) := by
  rcases hx with ⟨Lx, hLx⟩
  rcases hy with ⟨Ly, hLy⟩
  refine ⟨Lx + Ly, ?_⟩
  rw [geomVpTendsto_iff] at hLx hLy ⊢
  have heq : (fun i ↦ seqDiffIter m (fun j ↦ ((x + y) j).toComplex) i - (Lx + Ly).toComplex) =
      (fun i ↦ seqDiffIter m (fun j ↦ (x j).toComplex) i - Lx.toComplex) +
      (fun i ↦ seqDiffIter m (fun j ↦ (y j).toComplex) i - Ly.toComplex) := by
    ext i
    have h1 : (fun j ↦ ((x + y) j).toComplex) =
        (fun j ↦ (x j).toComplex) + (fun j ↦ (y j).toComplex) := rfl
    rw [h1, seqDiffIter_add]
    simp only [Pi.add_apply, toComplex_add]
    ring
  rw [heq]
  have hmean : vpMean lam
      ((fun i ↦ seqDiffIter m (fun j ↦ (x j).toComplex) i - Lx.toComplex) +
       (fun i ↦ seqDiffIter m (fun j ↦ (y j).toComplex) i - Ly.toComplex)) =
      fun n ↦ vpMean lam (fun i ↦ seqDiffIter m (fun j ↦ (x j).toComplex) i - Lx.toComplex) n +
        vpMean lam (fun i ↦ seqDiffIter m (fun j ↦ (y j).toComplex) i - Ly.toComplex) n := by
    ext n; exact vpMean_add _ _ n
  rw [hmean]
  simpa using hLx.add hLy

/-- `(V, λ)_G(Δ_G^m)` is closed under scalar multiplication `⊙` over `ℂ(G)`. -/
theorem MemGeomVp.smul (c : GeometricComplex) {x : ℕ → GeometricComplex}
    (hx : MemGeomVp lam m x) : MemGeomVp lam m (c • x) := by
  rcases hx with ⟨L, hL⟩
  refine ⟨c * L, ?_⟩
  rw [geomVpTendsto_iff] at hL ⊢
  have heq : (fun i ↦ seqDiffIter m (fun j ↦ ((c • x) j).toComplex) i - (c * L).toComplex) =
      c.toComplex • (fun i ↦ seqDiffIter m (fun j ↦ (x j).toComplex) i - L.toComplex) := by
    ext i
    have h1 : (fun j ↦ ((c • x) j).toComplex) = c.toComplex • (fun j ↦ (x j).toComplex) := rfl
    rw [h1, seqDiffIter_smul]
    simp only [Pi.smul_apply, smul_eq_mul, toComplex_mul, mul_sub]
  rw [heq]
  have hmean : vpMean lam
      (c.toComplex • fun i ↦ seqDiffIter m (fun j ↦ (x j).toComplex) i - L.toComplex) =
      fun n ↦ c.toComplex *
        vpMean lam (fun i ↦ seqDiffIter m (fun j ↦ (x j).toComplex) i - L.toComplex) n := by
    ext n
    simp only [vpMean_def, Complex.real_smul, Pi.smul_apply, smul_eq_mul, ← mul_sum]
    ring
  rw [hmean]
  simpa using tendsto_const_nhds.mul hL

/-- Bundled `ℂ(G)`-submodule `(V, λ)_G(Δ_G^m)`. -/
@[expose] def geomVpSubmodule : Submodule GeometricComplex (ℕ → GeometricComplex) where
  carrier := {x | MemGeomVp lam m x}
  zero_mem' := MemGeomVp.zero lam m
  add_mem' hx hy := hx.add lam m hy
  smul_mem' c _ hx := hx.smul lam m c

@[simp, grind =]
theorem mem_geomVpSubmodule_iff {x : ℕ → GeometricComplex} :
    x ∈ geomVpSubmodule lam m ↔ MemGeomVp lam m x := Iff.rfl

/-- `[V, λ]_G(Δ_G^m)` contains `0_G`. -/
theorem MemGeomStrongVp.zero : MemGeomStrongVp lam m 0 := by
  rw [memGeomStrongVp_iff_memVpConv, memVpConv_def]
  refine ⟨0, ?_⟩
  have h :
      (fun j ↦ seqDiffIter m (fun i ↦ ((0 : ℕ → GeometricComplex) i).toComplex) j - 0) = 0 := by
    ext j
    have h0 : (fun i : ℕ ↦ ((0 : ℕ → GeometricComplex) i).toComplex) = 0 := rfl
    rw [h0, seqDiffIter_zero_seq]
    simp
  rw [h]
  exact MemVpZero.zero lam

/-- `[V, λ]_G(Δ_G^m)` is closed under geometric addition `⊕` whenever `lam ≥ 0`. -/
theorem MemGeomStrongVp.add (hlam : ∀ n, 0 ≤ lam n) {x y : ℕ → GeometricComplex}
    (hx : MemGeomStrongVp lam m x) (hy : MemGeomStrongVp lam m y) :
    MemGeomStrongVp lam m (x + y) := by
  rcases hx with ⟨Lx, hLx⟩
  rcases hy with ⟨Ly, hLy⟩
  refine ⟨Lx + Ly, ?_⟩
  rw [geomStrongVpTendsto_iff, memVpZero_iff] at hLx hLy ⊢
  refine squeeze_zero (fun n ↦ vpAbsMean_nonneg (hlam n) _) (fun n ↦ ?_)
    (by simpa using hLx.add hLy)
  have heq : (fun i ↦ seqDiffIter m (fun j ↦ ((x + y) j).toComplex) i - (Lx + Ly).toComplex) =
      (fun i ↦ seqDiffIter m (fun j ↦ (x j).toComplex) i - Lx.toComplex) +
      (fun i ↦ seqDiffIter m (fun j ↦ (y j).toComplex) i - Ly.toComplex) := by
    ext i
    have h1 : (fun j ↦ ((x + y) j).toComplex) =
        (fun j ↦ (x j).toComplex) + (fun j ↦ (y j).toComplex) := rfl
    rw [h1, seqDiffIter_add]
    simp only [Pi.add_apply, toComplex_add]
    ring
  rw [heq]
  exact vpAbsMean_add_le (hlam n) _ _

/-- `[V, λ]_G(Δ_G^m)` is closed under scalar multiplication `⊙` over `ℂ(G)`. -/
theorem MemGeomStrongVp.smul (c : GeometricComplex) {x : ℕ → GeometricComplex}
    (hx : MemGeomStrongVp lam m x) : MemGeomStrongVp lam m (c • x) := by
  rcases hx with ⟨L, hL⟩
  refine ⟨c * L, ?_⟩
  rw [geomStrongVpTendsto_iff, memVpZero_iff] at hL ⊢
  have heq : (fun i ↦ seqDiffIter m (fun j ↦ ((c • x) j).toComplex) i - (c * L).toComplex) =
      c.toComplex • (fun i ↦ seqDiffIter m (fun j ↦ (x j).toComplex) i - L.toComplex) := by
    ext i
    have h1 : (fun j ↦ ((c • x) j).toComplex) = c.toComplex • (fun j ↦ (x j).toComplex) := rfl
    rw [h1, seqDiffIter_smul]
    simp only [Pi.smul_apply, smul_eq_mul, toComplex_mul, mul_sub]
  rw [heq]
  have hmean : vpAbsMean lam
      (c.toComplex • fun i ↦ seqDiffIter m (fun j ↦ (x j).toComplex) i - L.toComplex) =
      fun n ↦ ‖c.toComplex‖ *
        vpAbsMean lam (fun i ↦ seqDiffIter m (fun j ↦ (x j).toComplex) i - L.toComplex) n := by
    ext n; exact vpAbsMean_smul lam c.toComplex _ n
  rw [hmean]
  simpa using tendsto_const_nhds.mul hL

/-- Bundled `ℂ(G)`-submodule `[V, λ]_G(Δ_G^m)` for a generalized de la Vallée-Poussin weight
`lam`. -/
@[expose] def geomStrongVpSubmodule (hlam : IsValleePoussinWeight lam) :
    Submodule GeometricComplex (ℕ → GeometricComplex) where
  carrier := {x | MemGeomStrongVp lam m x}
  zero_mem' := MemGeomStrongVp.zero lam m
  add_mem' hx hy := hx.add lam m hlam.nonneg hy
  smul_mem' c _ hx := hx.smul lam m c

@[simp, grind =]
theorem mem_geomStrongVpSubmodule_iff (hlam : IsValleePoussinWeight lam)
    {x : ℕ → GeometricComplex} :
    x ∈ geomStrongVpSubmodule lam m hlam ↔ MemGeomStrongVp lam m x := Iff.rfl

/-- Bundled `ℂ(G)`-submodule `(C, 1)_G(Δ_G^m)`. -/
@[expose] def geomCesaroSubmodule : Submodule GeometricComplex (ℕ → GeometricComplex) :=
  geomVpSubmodule cesaroWeight m

@[simp, grind =]
theorem mem_geomCesaroSubmodule_iff {x : ℕ → GeometricComplex} :
    x ∈ geomCesaroSubmodule m ↔ MemGeomCesaro m x := Iff.rfl

/-- Bundled `ℂ(G)`-submodule `[C, 1]_G(Δ_G^m)`. -/
@[expose] def geomStrongCesaroSubmodule : Submodule GeometricComplex (ℕ → GeometricComplex) :=
  geomStrongVpSubmodule cesaroWeight m isValleePoussinWeight_cesaroWeight

@[simp, grind =]
theorem mem_geomStrongCesaroSubmodule_iff {x : ℕ → GeometricComplex} :
    x ∈ geomStrongCesaroSubmodule m ↔ MemGeomStrongCesaro m x := Iff.rfl

end Linearity

/-! ### Inclusions and Strictness Witnesses -/

/-- Inclusion `[V, λ]_G(Δ_G^m) ⊆ (V, λ)_G(Δ_G^m)` for `lam ≥ 0`. -/
theorem memGeomVp_of_memGeomStrongVp {lam : ℕ → ℝ} (hlam : ∀ n, 0 ≤ lam n) {m : ℕ}
    {x : ℕ → GeometricComplex} (hx : MemGeomStrongVp lam m x) : MemGeomVp lam m x := by
  rcases hx with ⟨L, hL⟩
  refine ⟨L, ?_⟩
  rw [geomStrongVpTendsto_iff, memVpZero_iff] at hL
  rw [geomVpTendsto_iff]
  exact tendsto_zero_iff_norm_tendsto_zero.2 <|
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ norm_vpMean_le_vpAbsMean (hlam n) _) hL

/-- Inclusion `[C, 1]_G(Δ_G^m) ⊆ (C, 1)_G(Δ_G^m)`. -/
theorem memGeomCesaro_of_memGeomStrongCesaro {m : ℕ} {x : ℕ → GeometricComplex}
    (hx : MemGeomStrongCesaro m x) : MemGeomCesaro m x :=
  memGeomVp_of_memGeomStrongVp isValleePoussinWeight_cesaroWeight.nonneg hx

/-- Right inverse `antiDiff m` of `seqDiffIter m`: given `y : ℕ → ℂ`, produces `z : ℕ → ℂ` with
`z 0 = ... = z (m - 1) = 0` and `seqDiffIter m z = y`. -/
@[expose] def antiDiff : ℕ → (ℕ → ℂ) → (ℕ → ℂ)
  | 0, y => y
  | m + 1, y =>
    let w := antiDiff m y
    fun n ↦ -∑ j ∈ Finset.range n, w j

@[simp]
theorem seqDiff_neg_partialSum (w : ℕ → ℂ) :
    seqDiff (fun n ↦ -∑ j ∈ Finset.range n, w j) = w := by
  ext n
  rw [seqDiff_apply, Finset.sum_range_succ]
  ring

@[simp, grind =]
theorem seqDiffIter_antiDiff (m : ℕ) (y : ℕ → ℂ) :
    seqDiffIter m (antiDiff m y) = y := by
  induction m generalizing y with
  | zero => rfl
  | succ m ih =>
    rw [seqDiffIter_succ_right, antiDiff, seqDiff_neg_partialSum, ih]

@[simp]
theorem antiDiff_apply_zero_of_lt {m i : ℕ} (hi : i < m) (y : ℕ → ℂ) :
    antiDiff m y i = 0 := by
  induction m generalizing i y with
  | zero => omega
  | succ m ih =>
    rcases i with _ | i
    · simp [antiDiff]
    · simp only [antiDiff]
      have h0 : ∑ j ∈ Finset.range (i + 1), antiDiff m y j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ ih (lt_of_lt_of_le (Finset.mem_range.1 hj) (by omega)) y
      rw [h0, neg_zero]

/-- Auxiliary alternating sequence `k ↦ (-1)^k` lifted via `antiDiff m` to `ℂ(G)`, separating
`(V, λ)_G(Δ_G^m)` from `[V, λ]_G(Δ_G^m)`. -/
@[expose] def altDiffWitness (m : ℕ) : ℕ → GeometricComplex :=
  fun k ↦ ofComplex (antiDiff m (fun j ↦ (-1 : ℂ) ^ j) k)

/-- For any generalized de la Vallée-Poussin weight `lam`, `altDiffWitness m` belongs to
`(V, λ)_G(Δ_G^m)` with geometric limit `0_G`. -/
theorem memGeomVp_altDiffWitness {lam : ℕ → ℝ} (hlam : IsValleePoussinWeight lam) (m : ℕ) :
    MemGeomVp lam m (altDiffWitness m) := by
  refine ⟨0, ?_⟩
  rw [geomVpTendsto_iff]
  have hd : seqDiffIter m (fun j ↦ ((altDiffWitness m) j).toComplex) = fun j ↦ (-1 : ℂ) ^ j :=
    seqDiffIter_antiDiff m _
  simp only [hd, toComplex_zero, sub_zero]
  refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
  refine squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun n ↦ show ‖vpMean lam (fun j : ℕ ↦ (-1 : ℂ) ^ j) n‖ ≤ (lam n)⁻¹ from ?_)
    (tendsto_inv_atTop_zero.comp hlam.tendsto_atTop)
  rw [vpMean_def, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (hlam.nonneg n))]
  suffices hsum : ‖∑ j ∈ vpBlock lam n, (-1 : ℂ) ^ j‖ ≤ 1 by
    exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 (hlam.nonneg n))).trans (mul_one _).le
  have hblock : vpBlock lam n = Finset.Ico (n + 1 - Nat.floor (lam n)) (n + 1) := by
    ext i
    rw [mem_vpBlock_iff, Finset.mem_Ico, Nat.lt_succ_iff, and_comm (b := i ≤ n)]
    refine and_congr_right fun hin ↦ ?_
    have hfl : Nat.floor (lam n) ≤ n + 1 :=
      Nat.floor_le_of_le (by exact_mod_cast hlam.le_add_one n)
    have hsub : n + 1 - Nat.floor (lam n) ≤ i ↔ n + 1 - i ≤ Nat.floor (lam n) := by omega
    rw [hsub, Nat.le_floor_iff (hlam.nonneg n), Nat.cast_sub (Nat.le_succ_of_le hin),
      Nat.cast_succ]
    constructor <;> intro h <;> linarith
  rw [hblock]
  set a := n + 1 - Nat.floor (lam n)
  set L := (n + 1) - a
  have hab : n + 1 = a + L := by
    have ha : a ≤ n + 1 := Nat.sub_le _ _
    omega
  rw [hab]
  have hshift : ∑ j ∈ Finset.Ico a (a + L), (-1 : ℂ) ^ j =
      (-1 : ℂ) ^ a * ∑ t ∈ Finset.range L, (-1 : ℂ) ^ t := by
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [pow_add]
  rw [hshift, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have hstep : ∀ r : ℕ, ‖∑ t ∈ Finset.range r, (-1 : ℂ) ^ t‖ ≤ 1 := by
    intro r
    induction r using Nat.strongRecOn with
    | ind r ihr =>
      rcases r with _ | _ | r
      · simp
      · simp
      · rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have hpair : (-1 : ℂ) ^ r + (-1 : ℂ) ^ (r + 1) = 0 := by
          rw [pow_succ]; ring
        rw [add_assoc, hpair, add_zero]
        exact ihr r (by omega)
  exact hstep L

/-- For any generalized de la Vallée-Poussin weight `lam`, `altDiffWitness m` does not belong to
`[V, λ]_G(Δ_G^m)`. -/
theorem not_memGeomStrongVp_altDiffWitness {lam : ℕ → ℝ} (hlam : IsValleePoussinWeight lam)
    (m : ℕ) : ¬ MemGeomStrongVp lam m (altDiffWitness m) := by
  rw [memGeomStrongVp_iff_memVpConv]
  have hd : seqDiffIter m (fun j ↦ ((altDiffWitness m) j).toComplex) = fun j ↦ (-1 : ℂ) ^ j :=
    seqDiffIter_antiDiff m _
  rw [hd, memVpConv_def]
  rintro ⟨L, hL⟩
  rw [memVpZero_iff] at hL
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlam.tendsto_atTop.eventually_ge_atTop 4)
  have hlow : ∀ n ≥ N, (1 : ℝ) / 3 ≤ vpAbsMean lam (fun j : ℕ ↦ (-1 : ℂ) ^ j - L) n := by
    intro n hn
    have hlam4 : 4 ≤ lam n := hN n hn
    have hblock : vpBlock lam n = Finset.Ico (n + 1 - Nat.floor (lam n)) (n + 1) := by
      ext i
      rw [mem_vpBlock_iff, Finset.mem_Ico, Nat.lt_succ_iff, and_comm (b := i ≤ n)]
      refine and_congr_right fun hin ↦ ?_
      have hfl : Nat.floor (lam n) ≤ n + 1 :=
        Nat.floor_le_of_le (by exact_mod_cast hlam.le_add_one n)
      have hsub : n + 1 - Nat.floor (lam n) ≤ i ↔ n + 1 - i ≤ Nat.floor (lam n) := by omega
      rw [hsub, Nat.le_floor_iff (hlam.nonneg n), Nat.cast_sub (Nat.le_succ_of_le hin),
        Nat.cast_succ]
      constructor <;> intro h <;> linarith
    set M := Nat.floor (lam n)
    have hM4 : 4 ≤ M := (Nat.le_floor_iff (hlam.nonneg n)).2 (by norm_num; linarith)
    set a := n + 1 - M
    have ha_le : a + M = n + 1 := by
      have : M ≤ n + 1 := Nat.floor_le_of_le (by exact_mod_cast hlam.le_add_one n)
      omega
    have hpair : ∀ j : ℕ, 2 ≤ ‖(-1 : ℂ) ^ j - L‖ + ‖(-1 : ℂ) ^ (j + 1) - L‖ := by
      intro j
      have hdiff : ((-1 : ℂ) ^ j - L) - ((-1 : ℂ) ^ (j + 1) - L) = 2 * (-1 : ℂ) ^ j := by
        rw [pow_succ]; ring
      have hn2 : ‖((-1 : ℂ) ^ j - L) - ((-1 : ℂ) ^ (j + 1) - L)‖ = 2 := by
        rw [hdiff, norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one, Complex.norm_two]
      linarith [norm_sub_le ((-1 : ℂ) ^ j - L) ((-1 : ℂ) ^ (j + 1) - L)]
    have hsum_pairs : ∀ q : ℕ, 2 * (q : ℝ) ≤
        ∑ t ∈ Finset.range (2 * q), ‖(-1 : ℂ) ^ (a + t) - L‖ := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        have h2 : 2 * (q + 1) = 2 * q + 2 := by omega
        rw [h2, Finset.sum_range_succ, Finset.sum_range_succ]
        have hp := hpair (a + 2 * q)
        have heq1 : a + (2 * q + 1) = a + 2 * q + 1 := by omega
        rw [heq1]
        push_cast
        linarith
    set q := M / 2
    have h2q_le : 2 * q ≤ M := Nat.mul_div_le M 2
    have hsum_ge : 2 * (q : ℝ) ≤ ∑ j ∈ vpBlock lam n, ‖(-1 : ℂ) ^ j - L‖ := by
      rw [hblock, ← ha_le, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
      exact (hsum_pairs q).trans <|
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h2q_le) fun _ _ _ ↦ norm_nonneg _
    have hq_ge : lam n / 3 ≤ 2 * (q : ℝ) := by
      have hMq : M ≤ 2 * q + 1 := by omega
      have hlt : lam n < (M : ℝ) + 1 := Nat.lt_floor_add_one (lam n)
      have hMqR : (M : ℝ) ≤ 2 * (q : ℝ) + 1 := by exact_mod_cast hMq
      have hq2 : 2 ≤ q := by omega
      have hq2R : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
      linarith
    rw [vpAbsMean_def]
    have hpos : 0 < lam n := hlam.pos n
    calc
      (1 : ℝ) / 3 = (lam n)⁻¹ * (lam n / 3) := by field_simp
      _ ≤ (lam n)⁻¹ * (2 * (q : ℝ)) :=
        mul_le_mul_of_nonneg_left hq_ge (inv_nonneg.2 hpos.le)
      _ ≤ (lam n)⁻¹ * ∑ j ∈ vpBlock lam n, ‖(-1 : ℂ) ^ j - L‖ :=
        mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.2 hpos.le)
  have hlim_ge : (1 : ℝ) / 3 ≤ 0 :=
    ge_of_tendsto hL (eventually_atTop.2 ⟨N, hlow⟩)
  linarith

/-- Strict inclusion `[V, λ]_G(Δ_G^m) ⊂neq (V, λ)_G(Δ_G^m)` for every generalized de la
Vallée-Poussin weight `lam` and order `m ∈ ℕ`. -/
theorem geomStrongVp_ssubset_geomVp {lam : ℕ → ℝ} (hlam : IsValleePoussinWeight lam) (m : ℕ) :
    {x | MemGeomStrongVp lam m x} ⊂ {x | MemGeomVp lam m x} := by
  refine Set.ssubset_iff_subset_ne.2 ⟨fun x hx ↦ memGeomVp_of_memGeomStrongVp hlam.nonneg hx, ?_⟩
  intro heq
  have hmem : altDiffWitness m ∈ {x | MemGeomVp lam m x} := memGeomVp_altDiffWitness hlam m
  rw [← heq] at hmem
  exact not_memGeomStrongVp_altDiffWitness hlam m hmem

/-- Strict inclusion `[C, 1]_G(Δ_G^m) ⊂neq (C, 1)_G(Δ_G^m)` for every `m ∈ ℕ`. -/
theorem geomStrongCesaro_ssubset_geomCesaro (m : ℕ) :
    {x | MemGeomStrongCesaro m x} ⊂ {x | MemGeomCesaro m x} :=
  geomStrongVp_ssubset_geomVp isValleePoussinWeight_cesaroWeight m

/-- Counterexample showing why strictness of `[V, λ]_G(Δ_G^m) ⊂ (V, λ)_G(Δ_G^m)` requires
`IsValleePoussinWeight lam`: for `lam ≡ 1`, every block is a singleton and the two spaces
coincide. -/
theorem memGeomStrongVp_iff_memGeomVp_const_one (m : ℕ) (x : ℕ → GeometricComplex) :
    MemGeomStrongVp (fun _ ↦ 1) m x ↔ MemGeomVp (fun _ ↦ 1) m x := by
  have hblock : ∀ n : ℕ, vpBlock (fun _ ↦ (1 : ℝ)) n = {n} := by
    intro n; ext j
    rw [mem_vpBlock_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      have hj : (n : ℝ) ≤ (j : ℝ) := by linarith
      have hjn : n ≤ j := by exact_mod_cast hj
      omega
    · rintro rfl; exact ⟨le_rfl, by linarith⟩
  constructor
  · exact memGeomVp_of_memGeomStrongVp (fun _ ↦ zero_le_one)
  · rintro ⟨L, hL⟩
    refine ⟨L, ?_⟩
    rw [geomVpTendsto_iff] at hL
    rw [geomStrongVpTendsto_iff, memVpZero_iff]
    have hnorm := tendsto_zero_iff_norm_tendsto_zero.1 hL
    convert hnorm using 1
    ext n
    simp [vpAbsMean_def, vpMean_def, hblock n]

end Papers.arxiv_2211_00284
