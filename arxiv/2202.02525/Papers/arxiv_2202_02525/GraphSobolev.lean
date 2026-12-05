module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanyang Hu, "Existence of solutions to a
   generalized self-dual Chern-Simons equation on finite graphs", arXiv:2202.02525v2,
   https://arxiv.org/abs/2202.02525v2. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_02525.GraphCalculus
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Discrete Sobolev Space $W^{1,2}(V)$, Compactness, and Linear Solvability

This module constructs the discrete Hilbert Sobolev space $W^{1,2}(V)$ on a connected
positive-weighted finite graph and establishes its precompactness (Lemma 2.1, `\label{21}`)
together with solvability of the linear Poisson and shifted-Laplacian equations needed in
Section 3 of `arXiv:2202.02525v2`:

- **Discrete Sobolev space `GraphSobolevSpace`**: real inner product and Hilbert space
  structure on `V → ℝ` with inner product
  $\langle u, v \rangle_{W^{1,2}} = \int_V (\Gamma(u, v) + u v)\,d\mu$
  whose induced norm equals `sobolevNorm G w μ u`, equipped with `FiniteDimensional ℝ`,
  `ProperSpace`, and `CompleteSpace`.
- **Lemma 2.1 (`\label{21}`)**: `sobolevSpace_precompact`, proving that every norm-bounded
  sequence in $W^{1,2}(V)$ has a convergent subsequence in $W^{1,2}(V)$.
- **Linear solvability (`\eqref{5}`, `\eqref{9}`)**: `exists_shiftedLaplacian_eq` solving
  $(\Delta - K)u = g$ for $K > 0$, `exists_graphLaplacian_eq_of_integral_zero` solving
  $\Delta u = f$ for zero-mean sources, and `exists_backgroundPotential` constructing $u_0$
  in `\eqref{5}`.

## Main declarations

- `GraphSobolevSpace`, `sobolevSpace_precompact`
- `exists_shiftedLaplacian_eq`, `exists_graphLaplacian_eq_of_integral_zero`,
  `exists_backgroundPotential`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2202.02525v2`):
- Section 2, $W^{1,2}(V)$ norm & Lemma 2.1 (`\label{21}`):
  `GraphSobolevSpace`, `sobolevSpace_precompact`
- Section 3, `\eqref{5}` & `\eqref{9}`:
  `exists_backgroundPotential`, `exists_shiftedLaplacian_eq`,
  `exists_graphLaplacian_eq_of_integral_zero`
-/

public section

open Finset Filter Topology

namespace Papers.arxiv_2202_02525

/-! ### 1. Discrete Sobolev Hilbert Space $W^{1,2}(V)$ and Precompactness (Lemma 2.1) -/

section SobolevSpace

/-- Carrier type for the discrete Sobolev space $W^{1,2}(V)$ on a connected positive-weighted
finite graph `(G, w, μ)`, equipped with the $W^{1,2}(V)$ inner product and norm. -/
@[ext]
structure GraphSobolevSpace {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : V → V → ℝ) (μ : V → ℝ) where
  /-- The underlying vertex function `V → ℝ`. -/
  toFun : V → ℝ

namespace GraphSobolevSpace

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w : V → V → ℝ} {μ : V → ℝ}

instance : Zero (GraphSobolevSpace G w μ) := ⟨⟨0⟩⟩
instance : Add (GraphSobolevSpace G w μ) := ⟨fun u v ↦ ⟨u.toFun + v.toFun⟩⟩
instance : Sub (GraphSobolevSpace G w μ) := ⟨fun u v ↦ ⟨u.toFun - v.toFun⟩⟩
instance : Neg (GraphSobolevSpace G w μ) := ⟨fun u ↦ ⟨-u.toFun⟩⟩
instance : SMul ℝ (GraphSobolevSpace G w μ) := ⟨fun c u ↦ ⟨c • u.toFun⟩⟩

@[simp] theorem zero_toFun : (0 : GraphSobolevSpace G w μ).toFun = 0 := rfl
@[simp] theorem add_toFun (u v : GraphSobolevSpace G w μ) :
    (u + v).toFun = u.toFun + v.toFun := rfl
@[simp] theorem sub_toFun (u v : GraphSobolevSpace G w μ) :
    (u - v).toFun = u.toFun - v.toFun := rfl
@[simp] theorem neg_toFun (u : GraphSobolevSpace G w μ) :
    (-u).toFun = -u.toFun := rfl
@[simp] theorem smul_toFun (c : ℝ) (u : GraphSobolevSpace G w μ) :
    (c • u).toFun = c • u.toFun := rfl

instance : AddCommGroup (GraphSobolevSpace G w μ) where
  add_assoc a b c := by ext x; exact add_assoc _ _ _
  zero_add a := by ext x; exact zero_add _
  add_zero a := by ext x; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext x; exact neg_add_cancel _
  add_comm a b := by ext x; exact add_comm _ _

instance : Module ℝ (GraphSobolevSpace G w μ) where
  one_smul a := by ext x; simp
  mul_smul c d a := by ext x; simp [mul_assoc]
  smul_zero c := by ext x; simp
  smul_add c a b := by ext x; simp [mul_add]
  add_smul c d a := by ext x; simp [add_mul]
  zero_smul a := by ext x; simp

/-- Linear equivalence between `GraphSobolevSpace G w μ` and `V → ℝ`. -/
def toFunLinearEquiv : GraphSobolevSpace G w μ ≃ₗ[ℝ] (V → ℝ) where
  toFun := toFun
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance : FiniteDimensional ℝ (GraphSobolevSpace G w μ) :=
  LinearEquiv.finiteDimensional toFunLinearEquiv.symm

/-- Pre-inner-product core defining the $W^{1,2}(V)$ inner product on `GraphSobolevSpace`. -/
@[instance_reducible]
noncomputable def innerCore (hG : IsPositiveWeightedGraph G w μ) :
    InnerProductSpace.Core ℝ (GraphSobolevSpace G w μ) where
  inner u v :=
    graphIntegral μ (carreDuChamp G w μ u.toFun v.toFun) +
      graphIntegral μ (fun x ↦ u.toFun x * v.toFun x)
  conj_inner_symm u v := by
    simp only [RCLike.conj_to_real, carreDuChamp_symm]
    congr 1
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  re_inner_nonneg u := by
    simp only [RCLike.re_to_real]
    have h1 := graphIntegral_nonneg hG (carreDuChamp_nonneg hG u.toFun)
    have h2 := graphIntegral_nonneg hG fun x ↦ mul_self_nonneg (u.toFun x)
    linarith
  definite u hu := by
    have h1 := graphIntegral_nonneg hG (carreDuChamp_nonneg hG u.toFun)
    have h2 := graphIntegral_nonneg hG fun x ↦ mul_self_nonneg (u.toFun x)
    have hsum0 : graphIntegral μ (fun x ↦ u.toFun x * u.toFun x) = 0 := by linarith
    ext x
    have hle : μ x * (u.toFun x * u.toFun x) ≤
        graphIntegral μ (fun z ↦ u.toFun z * u.toFun z) := by
      rw [graphIntegral_def]
      exact Finset.single_le_sum (fun z _ ↦ mul_nonneg (hG.2.2.2 z).le (mul_self_nonneg _))
        (Finset.mem_univ x)
    have hnonneg : 0 ≤ μ x * (u.toFun x * u.toFun x) :=
      mul_nonneg (hG.2.2.2 x).le (mul_self_nonneg _)
    have hmul0 : μ x * (u.toFun x * u.toFun x) = 0 := by linarith
    rcases mul_eq_zero.mp hmul0 with hμx | hux
    · exact absurd hμx (hG.2.2.2 x).ne'
    · exact mul_self_eq_zero.mp hux
  add_left u v z := by
    simp only [add_toFun, Pi.add_apply, carreDuChamp_add_left, graphIntegral_add]
    have hmul : graphIntegral μ (fun x ↦ (u.toFun x + v.toFun x) * z.toFun x) =
        graphIntegral μ (fun x ↦ u.toFun x * z.toFun x) +
          graphIntegral μ (fun x ↦ v.toFun x * z.toFun x) := by
      simp only [graphIntegral_def, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hmul]
    ring
  smul_left u v r := by
    simp only [smul_toFun, Pi.smul_apply, smul_eq_mul, carreDuChamp_smul_left, graphIntegral_smul,
      RCLike.conj_to_real]
    have hmul : graphIntegral μ (fun x ↦ r * u.toFun x * v.toFun x) =
        r * graphIntegral μ (fun x ↦ u.toFun x * v.toFun x) := by
      simp only [graphIntegral_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hmul]
    ring

noncomputable instance [hG : Fact (IsPositiveWeightedGraph G w μ)] :
    NormedAddCommGroup (GraphSobolevSpace G w μ) :=
  InnerProductSpace.Core.toNormedAddCommGroup (cd := innerCore hG.out)

noncomputable instance [hG : Fact (IsPositiveWeightedGraph G w μ)] :
    InnerProductSpace ℝ (GraphSobolevSpace G w μ) :=
  InnerProductSpace.ofCore (innerCore hG.out).toCore

/-- The norm on `GraphSobolevSpace G w μ` coincides with `sobolevNorm G w μ`. -/
@[simp] theorem norm_eq_sobolevNorm [hG : Fact (IsPositiveWeightedGraph G w μ)]
    (u : GraphSobolevSpace G w μ) :
    ‖u‖ = sobolevNorm G w μ u.toFun := by
  have hnorm : ‖u‖ = Real.sqrt (RCLike.re (inner ℝ u u)) := rfl
  have hinner : inner ℝ u u =
      graphIntegral μ (carreDuChamp G w μ u.toFun u.toFun) +
        graphIntegral μ (fun x ↦ u.toFun x * u.toFun x) := rfl
  rw [hnorm, hinner, sobolevNorm_def]
  simp only [RCLike.re_to_real]
  congr 1
  simp only [graphIntegral_def, gradNorm_sq hG.out, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ by ring

end GraphSobolevSpace

/-- **Lemma 2.1 (`\label{21}`) — Precompactness of $W^{1,2}(V)$.**
If `{u_j}` is a norm-bounded sequence in `GraphSobolevSpace G w μ`, then there exist
`u ∈ GraphSobolevSpace G w μ` and a strictly monotone subsequence `σ : ℕ → ℕ` such that
`u ∘ σ` converges to `u` in `GraphSobolevSpace G w μ`. -/
theorem sobolevSpace_precompact {V : Type*} [Fintype V] {G : SimpleGraph V}
    {w : V → V → ℝ} {μ : V → ℝ} [hG : Fact (IsPositiveWeightedGraph G w μ)]
    {u : ℕ → GraphSobolevSpace G w μ} {M : ℝ}
    (hbdd : ∀ j : ℕ, ‖u j‖ ≤ M) :
    ∃ (u_lim : GraphSobolevSpace G w μ) (σ : ℕ → ℕ),
      StrictMono σ ∧ Tendsto (u ∘ σ) atTop (𝓝 u_lim) := by
  have hM0 : 0 ≤ M := (norm_nonneg (u 0)).trans (hbdd 0)
  have hcomp : IsCompact (Metric.closedBall (0 : GraphSobolevSpace G w μ) M) :=
    isCompact_closedBall 0 M
  have hmem : ∀ j : ℕ, u j ∈ Metric.closedBall (0 : GraphSobolevSpace G w μ) M := by
    intro j
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hbdd j
  obtain ⟨u_lim, _, σ, hσ, hlim⟩ := hcomp.tendsto_subseq hmem
  exact ⟨u_lim, σ, hσ, hlim⟩

end SobolevSpace

/-! ### 2. Solvability of Linear Poisson and Shifted-Laplacian Equations -/

section LinearSolvability

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w : V → V → ℝ} {μ : V → ℝ}

private lemma gradNorm_sq_expand (hG : IsPositiveWeightedGraph G w μ) (u φ : V → ℝ) (t : ℝ) :
    graphIntegral μ (fun x ↦ gradNorm G w μ (u + t • φ) x ^ 2) =
      graphIntegral μ (fun x ↦ gradNorm G w μ u x ^ 2) +
        2 * t * graphIntegral μ (carreDuChamp G w μ u φ) +
        t ^ 2 * graphIntegral μ (fun x ↦ gradNorm G w μ φ x ^ 2) := by
  simp only [gradNorm_sq hG]
  have hsymm : carreDuChamp G w μ (u + t • φ) (u + t • φ) =
      carreDuChamp G w μ u u + (2 * t) • carreDuChamp G w μ u φ +
        (t ^ 2) • carreDuChamp G w μ φ φ := by
    ext x
    have h1 : carreDuChamp G w μ (u + t • φ) (u + t • φ) x =
        carreDuChamp G w μ u (u + t • φ) x + t * carreDuChamp G w μ φ (u + t • φ) x := by
      rw [carreDuChamp_add_left, carreDuChamp_smul_left]; rfl
    have h2 : carreDuChamp G w μ u (u + t • φ) x =
        carreDuChamp G w μ u u x + t * carreDuChamp G w μ u φ x := by
      rw [carreDuChamp_symm, carreDuChamp_add_left, carreDuChamp_smul_left,
        carreDuChamp_symm G w μ φ u]
      rfl
    have h3 : carreDuChamp G w μ φ (u + t • φ) x =
        carreDuChamp G w μ u φ x + t * carreDuChamp G w μ φ φ x := by
      rw [carreDuChamp_symm, carreDuChamp_add_left, carreDuChamp_smul_left]
      rfl
    rw [h1, h2, h3]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hsymm, graphIntegral_add, graphIntegral_add, graphIntegral_smul, graphIntegral_smul]

private lemma lin_coeff_eq_zero_of_quadratic_nonneg {A B : ℝ} (hB : 0 ≤ B)
    (hquad : ∀ t : ℝ, 0 ≤ A * t + B * t ^ 2) : A = 0 := by
  by_contra hA
  have hpos : 0 < 2 * B + 2 := by linarith
  have h := hquad (-A / (2 * B + 2))
  have hid : A * (-A / (2 * B + 2)) + B * (-A / (2 * B + 2)) ^ 2 =
      -(A ^ 2 * (B + 2)) / (2 * B + 2) ^ 2 := by
    field_simp
    ring
  rw [hid] at h
  have hnum : 0 < A ^ 2 * (B + 2) := mul_pos (sq_pos_of_ne_zero hA) (by linarith)
  have hden : 0 < (2 * B + 2) ^ 2 := sq_pos_of_pos hpos
  have hlt : -(A ^ 2 * (B + 2)) / (2 * B + 2) ^ 2 < 0 :=
    div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum) hden
  linarith

private lemma eq_zero_of_graphIntegral_sq_eq_zero (hG : IsPositiveWeightedGraph G w μ)
    {φ : V → ℝ} (h0 : graphIntegral μ (fun x ↦ φ x ^ 2) = 0) : φ = 0 := by
  ext x
  have hle : μ x * φ x ^ 2 ≤ graphIntegral μ (fun z ↦ φ z ^ 2) := by
    rw [graphIntegral_def]
    exact Finset.single_le_sum (fun z _ ↦ mul_nonneg (hG.2.2.2 z).le (sq_nonneg _))
      (Finset.mem_univ x)
  have hnonneg : 0 ≤ μ x * φ x ^ 2 := mul_nonneg (hG.2.2.2 x).le (sq_nonneg _)
  have hmul0 : μ x * φ x ^ 2 = 0 := by linarith
  rcases mul_eq_zero.mp hmul0 with hμx | hφx
  · exact absurd hμx (hG.2.2.2 x).ne'
  · exact sq_eq_zero_iff.mp hφx

/-- For any `K > 0` and any right-hand side `g : V → ℝ`, the shifted Laplacian equation
`(\Delta - K) u = g` has a solution `u : V → ℝ`. -/
theorem exists_shiftedLaplacian_eq (hG : IsPositiveWeightedGraph G w μ) {K : ℝ} (hK : 0 < K)
    (g : V → ℝ) :
    ∃ u : V → ℝ, ∀ x : V, graphLaplacian G w μ u x - K * u x = g x := by
  have : Nonempty V := hG.1.nonempty
  let E : (V → ℝ) → ℝ := fun u ↦
    (1 / 2 : ℝ) * graphIntegral μ (fun x ↦ gradNorm G w μ u x ^ 2) +
      (K / 2 : ℝ) * graphIntegral μ (fun x ↦ u x ^ 2) +
      graphIntegral μ (fun x ↦ g x * u x)
  have hE_expand : ∀ (u φ : V → ℝ) (t : ℝ),
      E (u + t • φ) - E u =
        graphIntegral μ (fun x ↦ (-graphLaplacian G w μ u x + K * u x + g x) * φ x) * t +
          ((1 / 2 : ℝ) * graphIntegral μ (fun x ↦ gradNorm G w μ φ x ^ 2) +
            (K / 2 : ℝ) * graphIntegral μ (fun x ↦ φ x ^ 2)) * t ^ 2 := by
    intro u φ t
    have hu_sq : graphIntegral μ (fun x ↦ (u + t • φ) x ^ 2) =
        graphIntegral μ (fun x ↦ u x ^ 2) +
          2 * t * graphIntegral μ (fun x ↦ u x * φ x) +
          t ^ 2 * graphIntegral μ (fun x ↦ φ x ^ 2) := by
      simp only [graphIntegral_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc ∑ x : V, μ x * (u x + t * φ x) ^ 2
          = ∑ x : V, (μ x * u x ^ 2 + 2 * t * (μ x * (u x * φ x)) + t ^ 2 * (μ x * φ x ^ 2)) :=
            Finset.sum_congr rfl fun x _ ↦ by ring
        _ = (∑ x : V, μ x * u x ^ 2) + 2 * t * (∑ x : V, μ x * (u x * φ x)) +
              t ^ 2 * (∑ x : V, μ x * φ x ^ 2) := by
            simp [Finset.sum_add_distrib, Finset.mul_sum]
    have hgu : graphIntegral μ (fun x ↦ g x * (u + t • φ) x) =
        graphIntegral μ (fun x ↦ g x * u x) + t * graphIntegral μ (fun x ↦ g x * φ x) := by
      simp only [graphIntegral_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc ∑ x : V, μ x * (g x * (u x + t * φ x))
          = ∑ x : V, (μ x * (g x * u x) + t * (μ x * (g x * φ x))) :=
            Finset.sum_congr rfl fun x _ ↦ by ring
        _ = (∑ x : V, μ x * (g x * u x)) + t * (∑ x : V, μ x * (g x * φ x)) := by
            simp [Finset.sum_add_distrib, Finset.mul_sum]
    have hibp := graphIntegral_carreDuChamp_eq_neg_graphIntegral_laplacian_mul hG u φ
    have hlin : graphIntegral μ (fun x ↦ (-graphLaplacian G w μ u x + K * u x + g x) * φ x) =
        -graphIntegral μ (fun x ↦ graphLaplacian G w μ u x * φ x) +
          K * graphIntegral μ (fun x ↦ u x * φ x) +
          graphIntegral μ (fun x ↦ g x * φ x) := by
      simp only [graphIntegral_def, Finset.mul_sum]
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    dsimp only [E]
    rw [gradNorm_sq_expand hG, hu_sq, hgu, hibp, hlin]
    ring
  have hE_cont : Continuous E := by
    simp only [E, graphIntegral_def, gradNorm_sq hG, carreDuChamp_def]
    fun_prop
  have hE_coerc : ∀ u : V → ℝ,
      (K / 4 : ℝ) * graphIntegral μ (fun x ↦ u x ^ 2) -
        (1 / K : ℝ) * graphIntegral μ (fun x ↦ g x ^ 2) ≤ E u := by
    intro u
    have hgrad0 : 0 ≤ graphIntegral μ (fun x ↦ gradNorm G w μ u x ^ 2) :=
      graphIntegral_nonneg hG fun x ↦ sq_nonneg _
    have hpt : ∀ x : V, (K / 4 : ℝ) * u x ^ 2 - (1 / K : ℝ) * g x ^ 2 ≤
        (K / 2 : ℝ) * u x ^ 2 + g x * u x := by
      intro x
      have hsq : 0 ≤ (K * u x + 2 * g x) ^ 2 := sq_nonneg _
      have hdiv : 0 ≤ (K * u x + 2 * g x) ^ 2 / (4 * K) := div_nonneg hsq (by positivity)
      have hid : (K / 2 : ℝ) * u x ^ 2 + g x * u x -
          ((K / 4 : ℝ) * u x ^ 2 - (1 / K : ℝ) * g x ^ 2) =
          (K * u x + 2 * g x) ^ 2 / (4 * K) := by
        field_simp
        ring
      linarith
    have hsum : (K / 4 : ℝ) * graphIntegral μ (fun x ↦ u x ^ 2) -
        (1 / K : ℝ) * graphIntegral μ (fun x ↦ g x ^ 2) ≤
        (K / 2 : ℝ) * graphIntegral μ (fun x ↦ u x ^ 2) + graphIntegral μ (fun x ↦ g x * u x) := by
      simp only [graphIntegral_def, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      have hmul := mul_le_mul_of_nonneg_left (hpt x) (hG.2.2.2 x).le
      linarith
    dsimp only [E]
    linarith
  obtain ⟨x_min, _, hμ_min⟩ := Finset.exists_min_image Finset.univ μ Finset.univ_nonempty
  have hμ_min_pos : 0 < μ x_min := hG.2.2.2 x_min
  let Bbound : ℝ := max 0 ((1 / K : ℝ) * graphIntegral μ (fun x ↦ g x ^ 2))
  let R : ℝ := Real.sqrt (4 * Bbound / (K * μ x_min)) + 1
  have hR_pos : 0 < R := by positivity
  have hcomp : IsCompact (Metric.closedBall (0 : V → ℝ) R) := isCompact_closedBall 0 R
  have hne : (Metric.closedBall (0 : V → ℝ) R).Nonempty := ⟨0, Metric.mem_closedBall_self hR_pos.le⟩
  obtain ⟨u₀, _, hu₀_min⟩ := hcomp.exists_isMinOn hne hE_cont.continuousOn
  have hE0 : E 0 = 0 := by
    simp [E, graphIntegral_def, gradNorm_def, carreDuChamp_def]
  have hu₀_global : ∀ u : V → ℝ, E u₀ ≤ E u := by
    intro u
    by_cases hu : u ∈ Metric.closedBall (0 : V → ℝ) R
    · exact hu₀_min hu
    · have hnot_le : ¬ ∀ x : V, ‖u x‖ ≤ R := by
        intro hall
        refine hu ?_
        rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR_pos.le]
        exact hall
      push Not at hnot_le
      obtain ⟨x₀, hx₀_gt⟩ := hnot_le
      have hR_sq : 4 * Bbound / (K * μ x_min) ≤ u x₀ ^ 2 := by
        have h1 : Real.sqrt (4 * Bbound / (K * μ x_min)) ≤ |u x₀| := by
          rw [← Real.norm_eq_abs]; linarith
        have h2 : Real.sqrt (4 * Bbound / (K * μ x_min)) ^ 2 ≤ |u x₀| ^ 2 :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
        rw [Real.sq_sqrt (div_nonneg (by positivity) (by positivity)), sq_abs] at h2
        exact h2
      have hint_ge : Bbound ≤ (K / 4 : ℝ) * graphIntegral μ (fun x ↦ u x ^ 2) := by
        have h1 : Bbound ≤ (K / 4 : ℝ) * (μ x_min * u x₀ ^ 2) := by
          rw [div_le_iff₀ (by positivity)] at hR_sq
          linarith
        have h2 : μ x_min * u x₀ ^ 2 ≤ μ x₀ * u x₀ ^ 2 :=
          mul_le_mul_of_nonneg_right (hμ_min x₀ (Finset.mem_univ x₀)) (sq_nonneg _)
        have h3 : μ x₀ * u x₀ ^ 2 ≤ graphIntegral μ (fun x ↦ u x ^ 2) := by
          rw [graphIntegral_def]
          exact Finset.single_le_sum (fun x _ ↦ mul_nonneg (hG.2.2.2 x).le (sq_nonneg _))
            (Finset.mem_univ x₀)
        nlinarith
      have hEu_nonneg : 0 ≤ E u := by
        have hB : (1 / K : ℝ) * graphIntegral μ (fun x ↦ g x ^ 2) ≤ Bbound := le_max_right _ _
        linarith [hE_coerc u]
      have hu₀_le0 : E u₀ ≤ 0 := hE0 ▸ hu₀_min (Metric.mem_closedBall_self hR_pos.le)
      linarith
  let res : V → ℝ := fun x ↦ -graphLaplacian G w μ u₀ x + K * u₀ x + g x
  have hres0 : graphIntegral μ (fun x ↦ res x ^ 2) = 0 := by
    refine lin_coeff_eq_zero_of_quadratic_nonneg
      (B := (1 / 2 : ℝ) * graphIntegral μ (fun x ↦ gradNorm G w μ res x ^ 2) +
        (K / 2 : ℝ) * graphIntegral μ (fun x ↦ res x ^ 2)) ?_ fun t ↦ ?_
    · have h1 := graphIntegral_nonneg hG fun x ↦ sq_nonneg (gradNorm G w μ res x)
      have h2 := graphIntegral_nonneg hG fun x ↦ sq_nonneg (res x)
      positivity
    · have hexp := hE_expand u₀ res t
      have hsq : graphIntegral μ (fun x ↦ (-graphLaplacian G w μ u₀ x + K * u₀ x + g x) * res x) =
          graphIntegral μ (fun x ↦ res x ^ 2) := by
        simp only [res, sq]
      rw [hsq] at hexp
      linarith [hu₀_global (u₀ + t • res)]
  have hres_eq0 : res = 0 := eq_zero_of_graphIntegral_sq_eq_zero hG hres0
  refine ⟨u₀, fun x ↦ ?_⟩
  have hx : res x = 0 := congrFun hres_eq0 x
  dsimp only [res] at hx
  linarith

/-- For any source `f : V → ℝ` with zero integral $\int_V f\,d\mu = 0$, the Poisson equation
$\Delta u = f$ admits a solution `u : V → ℝ` on a connected positive-weighted finite graph. -/
theorem exists_graphLaplacian_eq_of_integral_zero (hG : IsPositiveWeightedGraph G w μ)
    {f : V → ℝ} (hf : graphIntegral μ f = 0) :
    ∃ u : V → ℝ, graphLaplacian G w μ u = f := by
  have : Nonempty V := hG.1.nonempty
  obtain ⟨Cp, hCp, hpoin⟩ := poincare_inequality hG
  let E : (V → ℝ) → ℝ := fun u ↦
    (1 / 2 : ℝ) * graphIntegral μ (fun x ↦ gradNorm G w μ u x ^ 2) +
      graphIntegral μ (fun x ↦ f x * u x)
  have hE_expand : ∀ (u φ : V → ℝ) (t : ℝ),
      E (u + t • φ) - E u =
        graphIntegral μ (fun x ↦ (-graphLaplacian G w μ u x + f x) * φ x) * t +
          ((1 / 2 : ℝ) * graphIntegral μ (fun x ↦ gradNorm G w μ φ x ^ 2)) * t ^ 2 := by
    intro u φ t
    have hfu : graphIntegral μ (fun x ↦ f x * (u + t • φ) x) =
        graphIntegral μ (fun x ↦ f x * u x) + t * graphIntegral μ (fun x ↦ f x * φ x) := by
      simp only [graphIntegral_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc ∑ x : V, μ x * (f x * (u x + t * φ x))
          = ∑ x : V, (μ x * (f x * u x) + t * (μ x * (f x * φ x))) :=
            Finset.sum_congr rfl fun x _ ↦ by ring
        _ = (∑ x : V, μ x * (f x * u x)) + t * (∑ x : V, μ x * (f x * φ x)) := by
            simp [Finset.sum_add_distrib, Finset.mul_sum]
    have hibp := graphIntegral_carreDuChamp_eq_neg_graphIntegral_laplacian_mul hG u φ
    have hlin : graphIntegral μ (fun x ↦ (-graphLaplacian G w μ u x + f x) * φ x) =
        -graphIntegral μ (fun x ↦ graphLaplacian G w μ u x * φ x) +
          graphIntegral μ (fun x ↦ f x * φ x) := by
      simp only [graphIntegral_def]
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ by ring
    dsimp only [E]
    rw [gradNorm_sq_expand hG, hfu, hibp, hlin]
    ring
  have hE_cont : Continuous E := by
    simp only [E, graphIntegral_def, gradNorm_sq hG, carreDuChamp_def]
    fun_prop
  let κ : ℝ := 1 / (2 * Cp)
  have hκ_pos : 0 < κ := by positivity
  have hE_coerc : ∀ u : V → ℝ, graphIntegral μ u = 0 →
      (κ / 2 : ℝ) * graphIntegral μ (fun x ↦ u x ^ 2) -
        (1 / (2 * κ) : ℝ) * graphIntegral μ (fun x ↦ f x ^ 2) ≤ E u := by
    intro u hu0
    have hpoin_u := hpoin u hu0
    have hgrad_ge : κ * graphIntegral μ (fun x ↦ u x ^ 2) ≤
        (1 / 2 : ℝ) * graphIntegral μ (fun x ↦ gradNorm G w μ u x ^ 2) := by
      dsimp only [κ]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith
    have hpt : ∀ x : V, (κ / 2 : ℝ) * u x ^ 2 - (1 / (2 * κ) : ℝ) * f x ^ 2 ≤
        κ * u x ^ 2 + f x * u x := by
      intro x
      have hsq : 0 ≤ (κ * u x + f x) ^ 2 := sq_nonneg _
      have hdiv : 0 ≤ (κ * u x + f x) ^ 2 / (2 * κ) := div_nonneg hsq (by positivity)
      have hid : κ * u x ^ 2 + f x * u x -
          ((κ / 2 : ℝ) * u x ^ 2 - (1 / (2 * κ) : ℝ) * f x ^ 2) =
          (κ * u x + f x) ^ 2 / (2 * κ) := by
        field_simp
        ring
      linarith
    have hsum : (κ / 2 : ℝ) * graphIntegral μ (fun x ↦ u x ^ 2) -
        (1 / (2 * κ) : ℝ) * graphIntegral μ (fun x ↦ f x ^ 2) ≤
        κ * graphIntegral μ (fun x ↦ u x ^ 2) + graphIntegral μ (fun x ↦ f x * u x) := by
      simp only [graphIntegral_def, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ ↦ ?_
      have hmul := mul_le_mul_of_nonneg_left (hpt x) (hG.2.2.2 x).le
      linarith
    dsimp only [E]
    linarith
  obtain ⟨x_min, _, hμ_min⟩ := Finset.exists_min_image Finset.univ μ Finset.univ_nonempty
  have hμ_min_pos : 0 < μ x_min := hG.2.2.2 x_min
  let Bbound : ℝ := max 0 ((1 / (2 * κ) : ℝ) * graphIntegral μ (fun x ↦ f x ^ 2))
  let R : ℝ := Real.sqrt (2 * Bbound / (κ * μ x_min)) + 1
  have hR_pos : 0 < R := by positivity
  let S₀ : Set (V → ℝ) := {u : V → ℝ | graphIntegral μ u = 0}
  have hS₀_closed : IsClosed S₀ := by
    have hcont : Continuous (fun u : V → ℝ ↦ graphIntegral μ u) := by
      simp only [graphIntegral_def]
      fun_prop
    exact isClosed_eq hcont continuous_const
  let Kset : Set (V → ℝ) := S₀ ∩ Metric.closedBall 0 R
  have hK_comp : IsCompact Kset := (isCompact_closedBall 0 R).inter_left hS₀_closed
  have h0_mem : (0 : V → ℝ) ∈ Kset :=
    ⟨by simp [S₀, graphIntegral_def], Metric.mem_closedBall_self hR_pos.le⟩
  obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := hK_comp.exists_isMinOn ⟨0, h0_mem⟩ hE_cont.continuousOn
  have hE0 : E 0 = 0 := by
    simp [E, graphIntegral_def, gradNorm_def, carreDuChamp_def]
  have hu₀_S₀ : ∀ u ∈ S₀, E u₀ ≤ E u := by
    intro u huS₀
    by_cases hu : u ∈ Kset
    · exact hu₀_min hu
    · have hu_ball : u ∉ Metric.closedBall (0 : V → ℝ) R := fun hb ↦ hu ⟨huS₀, hb⟩
      have hnot_le : ¬ ∀ x : V, ‖u x‖ ≤ R := by
        intro hall
        refine hu_ball ?_
        rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR_pos.le]
        exact hall
      push Not at hnot_le
      obtain ⟨x₀, hx₀_gt⟩ := hnot_le
      have hR_sq : 2 * Bbound / (κ * μ x_min) ≤ u x₀ ^ 2 := by
        have h1 : Real.sqrt (2 * Bbound / (κ * μ x_min)) ≤ |u x₀| := by
          rw [← Real.norm_eq_abs]; linarith
        have h2 : Real.sqrt (2 * Bbound / (κ * μ x_min)) ^ 2 ≤ |u x₀| ^ 2 :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
        rw [Real.sq_sqrt (div_nonneg (by positivity) (by positivity)), sq_abs] at h2
        exact h2
      have hint_ge : Bbound ≤ (κ / 2 : ℝ) * graphIntegral μ (fun x ↦ u x ^ 2) := by
        have h1 : Bbound ≤ (κ / 2 : ℝ) * (μ x_min * u x₀ ^ 2) := by
          rw [div_le_iff₀ (by positivity)] at hR_sq
          linarith
        have h2 : μ x_min * u x₀ ^ 2 ≤ μ x₀ * u x₀ ^ 2 :=
          mul_le_mul_of_nonneg_right (hμ_min x₀ (Finset.mem_univ x₀)) (sq_nonneg _)
        have h3 : μ x₀ * u x₀ ^ 2 ≤ graphIntegral μ (fun x ↦ u x ^ 2) := by
          rw [graphIntegral_def]
          exact Finset.single_le_sum (fun x _ ↦ mul_nonneg (hG.2.2.2 x).le (sq_nonneg _))
            (Finset.mem_univ x₀)
        nlinarith
      have hEu_nonneg : 0 ≤ E u := by
        have hB : (1 / (2 * κ) : ℝ) * graphIntegral μ (fun x ↦ f x ^ 2) ≤ Bbound := le_max_right _ _
        linarith [hE_coerc u huS₀]
      have hu₀_le0 : E u₀ ≤ 0 := hE0 ▸ hu₀_min h0_mem
      linarith
  let res : V → ℝ := fun x ↦ -graphLaplacian G w μ u₀ x + f x
  have hres_S₀ : res ∈ S₀ := by
    change graphIntegral μ res = 0
    have h1 : res = -graphLaplacian G w μ u₀ + f := rfl
    rw [h1, graphIntegral_add]
    have hneg : graphIntegral μ (-graphLaplacian G w μ u₀) =
        -graphIntegral μ (graphLaplacian G w μ u₀) := by
      simp [graphIntegral_def]
    rw [hneg, graphIntegral_graphLaplacian_eq_zero hG, hf]
    ring
  have hres0 : graphIntegral μ (fun x ↦ res x ^ 2) = 0 := by
    refine lin_coeff_eq_zero_of_quadratic_nonneg
      (B := (1 / 2 : ℝ) * graphIntegral μ (fun x ↦ gradNorm G w μ res x ^ 2)) ?_ fun t ↦ ?_
    · have h1 := graphIntegral_nonneg hG fun x ↦ sq_nonneg (gradNorm G w μ res x)
      positivity
    · have hexp := hE_expand u₀ res t
      have hsq : graphIntegral μ (fun x ↦ (-graphLaplacian G w μ u₀ x + f x) * res x) =
          graphIntegral μ (fun x ↦ res x ^ 2) := by
        simp only [res, sq]
      rw [hsq] at hexp
      have hmem : u₀ + t • res ∈ S₀ := by
        change graphIntegral μ (u₀ + t • res) = 0
        rw [graphIntegral_add, graphIntegral_smul, hu₀_mem.1, hres_S₀]
        ring
      linarith [hu₀_S₀ (u₀ + t • res) hmem]
  have hres_eq0 : res = 0 := eq_zero_of_graphIntegral_sq_eq_zero hG hres0
  refine ⟨u₀, funext fun x ↦ ?_⟩
  have hx : res x = 0 := congrFun hres_eq0 x
  dsimp only [res] at hx
  linarith

/-- **Equation (3.1) (`\label{5}`) — Existence of Background Potential $u_0$.**
There exists `u₀ : V → ℝ` solving
$\Delta u_0 = -\frac{4\pi N}{\mathrm{Vol}(V)} + 4\pi \sum_{j=1}^N \delta_{p_j}$ on `V`. -/
theorem exists_backgroundPotential (hG : IsPositiveWeightedGraph G w μ) {N : ℕ} (p : Fin N → V) :
    ∃ u₀ : V → ℝ, ∀ x : V, graphLaplacian G w μ u₀ x =
      -(4 * Real.pi * N / graphVol μ) + 4 * Real.pi * ∑ s : Fin N, diracMass μ (p s) x := by
  have hvol_ne : graphVol μ ≠ 0 := (graphVol_pos hG).ne'
  let f : V → ℝ := fun x ↦
    -(4 * Real.pi * N / graphVol μ) + 4 * Real.pi * ∑ s : Fin N, diracMass μ (p s) x
  have hf0 : graphIntegral μ f = 0 := by
    have hsplit : f = (fun _ ↦ -(4 * Real.pi * N / graphVol μ)) +
        (4 * Real.pi) • (fun x ↦ ∑ s : Fin N, diracMass μ (p s) x) := rfl
    rw [hsplit, graphIntegral_add, graphIntegral_const, graphIntegral_smul,
      graphIntegral_sum_diracMass hG p]
    field_simp
    ring
  obtain ⟨u₀, hu₀⟩ := exists_graphLaplacian_eq_of_integral_zero hG hf0
  exact ⟨u₀, fun x ↦ congrFun hu₀ x⟩

end LinearSolvability

end Papers.arxiv_2202_02525
