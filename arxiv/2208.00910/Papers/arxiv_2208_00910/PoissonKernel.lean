module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrico Casadio Tarabusi, Massimo A.
   Picardello, "Spherical functions and spectrum of the Laplacian on semi-homogeneous trees",
   arXiv:2208.00910, https://arxiv.org/abs/2208.00910, DOI:
   https://doi.org/10.1007/s11118-025-10244-x. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.TreeHeatKernel.SemiHomogeneousBoundary
public import Papers.arxiv_2208_00910.GeneralizedHitting
public import Papers.arxiv_2208_00910.RadialWalk

import PaperLib.Combinatorics.SimpleGraph.SemiHomogeneousTree
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Semi-Homogeneous Poisson Kernel and Complex Powers

Formalization of Sections 3 and 4 of Casadio Tarabusi and Picardello
(`arXiv:2208.00910v2`) under standard Lean axioms:
1. **Boundary arcs, Poisson kernel & transform**: `dissymmetrizationFactor`, `poissonTransform`,
   `poissonTransform_eq_integral_kernel`, and `semiHomogeneousPoissonKernel_eq_div`.
2. **Complex powers `K^z`**: `poissonKernelPow`, neighbor Busemann split, homogeneous `K^z`
   eigenfunction law, exact even/odd multipliers and iff criterion, `z = 1/2` eigenfunction with
   eigenvalue `bandOuter`, and non-eigenfunction witnesses at `z = 2` and `z = i π / ln 𝔮`.

## Source correspondence

`ArxiV-Semihomogeneous_spectra_2022-12-18.tex`:
`lemma:measures_of_boundary_arcs_in_semihomogenous_trees`,
`eq:Poisson_transform_expressed_on_Omega`, `theo:Poisson_kernel_for_vertices,semihomogeneous`,
`rem:semihomogeneous_Poisson_kernel_on_horospheres`, and
`prop:semihomogeneous_K^z_is_not_eigenfunction`.
-/

public section

namespace Papers.arxiv_2208_00910

open SimpleGraph Filter Topology MeasureTheory

private lemma natSucc_cast_ne_zero (n : ℕ) : (n : ℂ) + 1 ≠ 0 := by
  exact_mod_cast Nat.succ_ne_zero n

private lemma natSucc_real_pos (n : ℕ) : (0 : ℝ) < (n : ℝ) + 1 := by positivity

private lemma ofReal_mul_cpow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (z : ℂ) :
    ((a * b : ℝ) : ℂ) ^ z = (a : ℂ) ^ z * (b : ℂ) ^ z := by
  have hab := mul_pos ha hb
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hab.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hb.ne'),
    ← Complex.ofReal_log hab.le, ← Complex.ofReal_log ha.le, ← Complex.ofReal_log hb.le,
    Real.log_mul ha.ne' hb.ne', Complex.ofReal_add, add_mul, Complex.exp_add]

private lemma ofReal_inv_cpow {a : ℝ} (ha : 0 < a) (z : ℂ) :
    ((a⁻¹ : ℝ) : ℂ) ^ z = (a : ℂ) ^ (-z) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (inv_pos.mpr ha).ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne'),
    ← Complex.ofReal_log (inv_pos.mpr ha).le, ← Complex.ofReal_log ha.le,
    Real.log_inv, Complex.ofReal_neg, neg_mul, mul_neg]

private lemma adj_even_dist_iff {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) (o : V)
    {x y : V} (hadj : G.Adj x y) : Even (G.dist o y) ↔ ¬ Even (G.dist o x) := by
  rcases hG.dist_eq_add_one_or_add_one_eq_of_adj o hadj with h | h <;>
    { simp only [h, Nat.even_iff]; omega }

/-! ### 1. Boundary Arcs, Poisson Kernel, and Poisson Transform (Section 3) -/

section PoissonTransformSection

/-- Dissymmetrization factor `c(q_+, q_-) = ((q_+ + 1)/(q_- + 1)) * √(q_- / q_+)`. -/
noncomputable def dissymmetrizationFactor (qPlus qMinus : ℕ) : ℝ :=
  (((qPlus : ℝ) + 1) / ((qMinus : ℝ) + 1)) * Real.sqrt ((qMinus : ℝ) / qPlus)

/-- Definitional unfolding of `dissymmetrizationFactor`. -/
theorem dissymmetrizationFactor_def (qPlus qMinus : ℕ) :
    dissymmetrizationFactor qPlus qMinus =
      (((qPlus : ℝ) + 1) / ((qMinus : ℝ) + 1)) * Real.sqrt ((qMinus : ℝ) / qPlus) := by rfl

/-- Strict positivity of `dissymmetrizationFactor` for `1 ≤ qPlus, 1 ≤ qMinus`. -/
theorem dissymmetrizationFactor_pos {qPlus qMinus : ℕ} (hp : 1 ≤ qPlus) (hm : 1 ≤ qMinus) :
    0 < dissymmetrizationFactor qPlus qMinus := by
  have : (0 : ℝ) < qPlus := Nat.cast_pos.mpr hp
  have : (0 : ℝ) < qMinus := Nat.cast_pos.mpr hm
  rw [dissymmetrizationFactor_def]; positivity

/-- Homogeneous normalization `dissymmetrizationFactor q q = 1` for `1 ≤ q`. -/
theorem dissymmetrizationFactor_self {q : ℕ} (hq : 1 ≤ q) :
    dissymmetrizationFactor q q = 1 := by
  rw [dissymmetrizationFactor_def, div_self (natSucc_real_pos q).ne',
    div_self (Nat.cast_ne_zero.mpr (by omega)), Real.sqrt_one, mul_one]

/-- Reciprocal swap symmetry `c(q_+, q_-) * c(q_-, q_+) = 1` for `1 ≤ qPlus, 1 ≤ qMinus`. -/
theorem dissymmetrizationFactor_mul_swap {qPlus qMinus : ℕ} (hp : 1 ≤ qPlus)
    (hm : 1 ≤ qMinus) :
    dissymmetrizationFactor qPlus qMinus * dissymmetrizationFactor qMinus qPlus = 1 := by
  have hqp : (0 : ℝ) < qPlus := Nat.cast_pos.mpr hp
  have hqm : (0 : ℝ) < qMinus := Nat.cast_pos.mpr hm
  rw [dissymmetrizationFactor_def, dissymmetrizationFactor_def, mul_mul_mul_comm,
    ← Real.sqrt_mul (by positivity), div_mul_div_cancel₀ hqp.ne', div_self hqm.ne', Real.sqrt_one]
  field_simp [(natSucc_real_pos qPlus).ne', (natSucc_real_pos qMinus).ne']

/-- Exact characterization `c(q_+, q_-) = 1 ↔ q_+ = q_-` for `1 ≤ qPlus, 1 ≤ qMinus`. -/
theorem dissymmetrizationFactor_eq_one_iff {qPlus qMinus : ℕ} (hp : 1 ≤ qPlus)
    (hm : 1 ≤ qMinus) : dissymmetrizationFactor qPlus qMinus = 1 ↔ qPlus = qMinus := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ dissymmetrizationFactor_self hp⟩
  have hc_sq : dissymmetrizationFactor qPlus qMinus ^ 2 = 1 := by rw [h, one_pow]
  have hqp : (0 : ℝ) < qPlus := Nat.cast_pos.mpr hp
  have hqm : (0 : ℝ) < qMinus := Nat.cast_pos.mpr hm
  rw [dissymmetrizationFactor_def, mul_pow, Real.sq_sqrt (by positivity), div_pow,
    div_mul_div_comm, div_eq_one_iff_eq (by positivity)] at hc_sq
  rcases mul_eq_zero.mp (by linarith :
      ((qPlus : ℝ) - qMinus) * ((qPlus : ℝ) * qMinus - 1) = 0) with hdiff | hprod
  · exact Nat.cast_injective (sub_eq_zero.mp hdiff)
  · by_contra hne
    have : (2 : ℝ) ≤ (qPlus : ℝ) * qMinus := by
      exact_mod_cast (by rcases lt_or_gt_of_ne hne with h1 | h1 <;> nlinarith : 2 ≤ qPlus * qMinus)
    linarith

/-- Strict contraction `𝔮⁻¹ < c(q_+, q_-) < 𝔮` whenever `1 ≤ qPlus, 1 ≤ qMinus, qPlus ≠ qMinus`.
-/
theorem inv_qmean_lt_dissymmetrizationFactor_and_lt_qmean {qPlus qMinus : ℕ} (hp : 1 ≤ qPlus)
    (hm : 1 ≤ qMinus) (hne : qPlus ≠ qMinus) :
    (qmean qPlus qMinus)⁻¹ < dissymmetrizationFactor qPlus qMinus ∧
      dissymmetrizationFactor qPlus qMinus < qmean qPlus qMinus := by
  have hmul : 1 < (qPlus : ℝ) * (qMinus : ℝ) := by
    exact_mod_cast (by rcases lt_or_gt_of_ne hne with h | h <;> nlinarith : 1 < qPlus * qMinus)
  have hlt : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → 1 < (a : ℝ) * b →
      dissymmetrizationFactor a b < qmean a b := fun a b ha hb hab ↦ by
    have ha0 : (0 : ℝ) < a := Nat.cast_pos.mpr ha
    have hb0 : (0 : ℝ) < b := Nat.cast_pos.mpr hb
    rw [dissymmetrizationFactor_def, qmean_def, Real.sqrt_div hb0.le, Real.sqrt_mul ha0.le,
      show (((a : ℝ) + 1) / ((b : ℝ) + 1)) * (Real.sqrt b / Real.sqrt a) =
          (((a : ℝ) + 1) / ((a : ℝ) * ((b : ℝ) + 1))) * (Real.sqrt a * Real.sqrt b) by
        field_simp; linarith [Real.mul_self_sqrt ha0.le]]
    refine mul_lt_of_lt_one_left (mul_pos (Real.sqrt_pos.mpr ha0) (Real.sqrt_pos.mpr hb0)) ?_
    rw [div_lt_one (by positivity)]; linarith
  refine ⟨?_, hlt qPlus qMinus hp hm hmul⟩
  have hswap := hlt qMinus qPlus hm hp (by linarith)
  rw [eq_inv_of_mul_eq_one_right (dissymmetrizationFactor_mul_swap hp hm),
    show qmean qMinus qPlus = qmean qPlus qMinus by simp [qmean_def, mul_comm]] at hswap
  exact inv_lt_of_inv_lt₀ (dissymmetrizationFactor_pos hp hm) hswap

/-- The Poisson transform `𝒫 f(v) = ∫_Ω f(ω) dν_v(ω)` on `TreeBoundary G`. -/
noncomputable def poissonTransform {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {o : V} {qPlus qMinus : ℕ} (_h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (f : TreeBoundary G → ℂ) (v : V) : ℂ :=
  ∫ ω, f ω ∂(semiHomogeneousMeasure G v)

/-- Definitional unfolding of `poissonTransform`. -/
theorem poissonTransform_def {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {o : V} {qPlus qMinus : ℕ} (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (f : TreeBoundary G → ℂ) (v : V) :
    poissonTransform h f v = ∫ ω, f ω ∂(semiHomogeneousMeasure G v) := by rfl

/-- Constant functions are preserved by `poissonTransform` when `1 ≤ qPlus, 1 ≤ qMinus`. -/
@[simp]
theorem poissonTransform_const {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {o : V} {qPlus qMinus : ℕ} (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hqPlus : 1 ≤ qPlus) (hqMinus : 1 ≤ qMinus) (c : ℂ) (v : V) :
    poissonTransform h (fun _ ↦ c) v = c := by
  have := nonempty_treeBoundary_of_isSemiHomogeneousTree h hqPlus hqMinus
  simp [poissonTransform_def]

/-- Poisson transform expressed as an integral against `ν_o` with `K(v, o, ω)`
(`eq:Poisson_transform_expressed_on_Omega`). -/
theorem poissonTransform_eq_integral_kernel {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {o : V} {qPlus qMinus : ℕ} (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hqPlus : 1 ≤ qPlus) (hqMinus : 1 ≤ qMinus) (f : TreeBoundary G → ℂ) (v : V) :
    poissonTransform h f v =
      ∫ ω, (semiHomogeneousPoissonKernel qPlus qMinus G o v ω : ℂ) * f ω
        ∂(semiHomogeneousMeasure G o) := by
  rw [poissonTransform_def, integral_map_semiHomogeneousPoissonKernel h hqPlus hqMinus v f]
  simp only [Complex.real_smul]

/-- Horosphere expression of `semiHomogeneousPoissonKernel` in terms of `dissymmetrizationFactor`
and `treeBusemann` (`rem:semihomogeneous_Poisson_kernel_on_horospheres`). -/
theorem semiHomogeneousPoissonKernel_eq_busemann (qPlus qMinus : ℕ) {V : Type*}
    (G : SimpleGraph V) (o v : V) (ω : TreeBoundary G) :
    semiHomogeneousPoissonKernel qPlus qMinus G o v ω =
      (if Even (G.dist o v) then 1 else dissymmetrizationFactor qPlus qMinus) *
        ((qPlus : ℝ) * qMinus) ^ ((treeBusemann G o ω v : ℝ) / 2) := by
  rw [semiHomogeneousPoissonKernel_def, dissymmetrizationFactor_def]; split_ifs <;> simp

/-- Even/odd `treeBusemann` representation of `semiHomogeneousPoissonKernel` using `qmean`. -/
theorem semiHomogeneousPoissonKernel_eq_qmean_rpow {qPlus qMinus : ℕ} (hp : 1 ≤ qPlus)
    (hm : 1 ≤ qMinus) {V : Type*} (G : SimpleGraph V) (o v : V) (ω : TreeBoundary G) :
    semiHomogeneousPoissonKernel qPlus qMinus G o v ω =
      (if Even (G.dist o v) then 1 else dissymmetrizationFactor qPlus qMinus) *
        (qmean qPlus qMinus) ^ (treeBusemann G o ω v : ℝ) := by
  rw [semiHomogeneousPoissonKernel_eq_busemann]; congr 1
  rw [← qmean_sq qPlus qMinus, ← Real.rpow_natCast (qmean qPlus qMinus) 2,
    ← Real.rpow_mul (qmean_pos hp hm).le]; congr 1; push_cast; ring

/-- Positivity of `semiHomogeneousMeasure G o (treePathArc G o v k)` when `1 < qPlus, 1 < qMinus`
and `k ≤ G.dist o v`. -/
theorem semiHomogeneousMeasure_treePathArc_ne_zero {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] {o : V} {qPlus qMinus : ℕ} (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hqPlus : 1 < qPlus) (hqMinus : 1 < qMinus) (v : V) {k : ℕ} (hk : k ≤ G.dist o v) :
    semiHomogeneousMeasure G o (treePathArc G o v k) ≠ 0 := by
  rw [semiHomogeneousMeasure_treePathArc h hqPlus.le hqMinus.le v hk]
  refine (ENNReal.ofReal_pos.mpr ?_).ne'
  have : (1 : ℝ) < qPlus := Nat.one_lt_cast.mpr hqPlus
  have : (1 : ℝ) < qMinus := Nat.one_lt_cast.mpr hqMinus
  have : 0 < Real.sqrt ((qPlus : ℝ) * qMinus) := by positivity
  dsimp only; split_ifs <;> positivity

/-- Radon–Nikodym quotient formula and explicit `k - |v|/2` power evaluation on `treePathArc`
(`theo:Poisson_kernel_for_vertices,semihomogeneous`). -/
theorem semiHomogeneousPoissonKernel_eq_div {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {o : V} {qPlus qMinus : ℕ} (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hqPlus : 1 ≤ qPlus) (hqMinus : 1 ≤ qMinus) (v : V) (k : ℕ) {ω : TreeBoundary G}
    (hω : ω ∈ treePathArc G o v k)
    (hne : semiHomogeneousMeasure G o (treePathArc G o v k) ≠ 0) :
    semiHomogeneousPoissonKernel qPlus qMinus G o v ω =
        (semiHomogeneousMeasure G v).real (treePathArc G o v k) /
          (semiHomogeneousMeasure G o).real (treePathArc G o v k) ∧
      semiHomogeneousPoissonKernel qPlus qMinus G o v ω =
        (if Even (G.dist o v) then 1 else dissymmetrizationFactor qPlus qMinus) *
          ((qPlus : ℝ) * qMinus) ^ ((k : ℝ) - (G.dist o v : ℝ) / 2) := by
  refine ⟨semiHomogeneousPoissonKernel_eq_div_measure h hqPlus hqMinus v k hω hne, ?_⟩
  rw [semiHomogeneousPoissonKernel_eq_busemann, treeBusemann_def,
    (mem_treePathArc_iff G o v k ω).mp hω]
  congr 2; push_cast; ring

end PoissonTransformSection

/-! ### 2. Complex Powers `K^z` and Eigenfunction Characterization (Section 4) -/

section PoissonKernelPowers

/-- Complex power `K(v, o, ω)^z` of the semi-homogeneous Poisson kernel. -/
noncomputable def poissonKernelPow (qPlus qMinus : ℕ) {V : Type*} (G : SimpleGraph V) (o : V)
    (z : ℂ) (v : V) (ω : TreeBoundary G) : ℂ :=
  (semiHomogeneousPoissonKernel qPlus qMinus G o v ω : ℂ) ^ z

/-- Definitional unfolding of `poissonKernelPow`. -/
theorem poissonKernelPow_def (qPlus qMinus : ℕ) {V : Type*} (G : SimpleGraph V) (o : V)
    (z : ℂ) (v : V) (ω : TreeBoundary G) :
    poissonKernelPow qPlus qMinus G o z v ω =
      (semiHomogeneousPoissonKernel qPlus qMinus G o v ω : ℂ) ^ z := by rfl

/-- Normalization `K(o, o, ω)^z = 1` at the root `o`. -/
@[simp]
theorem poissonKernelPow_at_root (qPlus qMinus : ℕ) {V : Type*} (G : SimpleGraph V) (o : V)
    (z : ℂ) (ω : TreeBoundary G) : poissonKernelPow qPlus qMinus G o z o ω = 1 := by
  simp [poissonKernelPow_def]

/-- Non-vanishing of `poissonKernelPow` whenever `1 ≤ qPlus, 1 ≤ qMinus`. -/
theorem poissonKernelPow_ne_zero {qPlus qMinus : ℕ} (hp : 1 ≤ qPlus) (hm : 1 ≤ qMinus)
    {V : Type*} (G : SimpleGraph V) (o : V) (z : ℂ) (v : V) (ω : TreeBoundary G) :
    poissonKernelPow qPlus qMinus G o z v ω ≠ 0 := by
  rw [poissonKernelPow_def, Complex.cpow_def_of_ne_zero
    (Complex.ofReal_ne_zero.mpr (semiHomogeneousPoissonKernel_pos hp hm G o v ω).ne')]
  exact Complex.exp_ne_zero _

/-- Even-parity eigenvalue multiplier `c^z (𝔮^z + q_+ 𝔮^{-z}) / (q_+ + 1)` of `μ_1 K^z`. -/
noncomputable def poissonKernelPowEvenMult (qPlus qMinus : ℕ) (z : ℂ) : ℂ :=
  (dissymmetrizationFactor qPlus qMinus : ℂ) ^ z *
    ((qmean qPlus qMinus : ℂ) ^ z + (qPlus : ℂ) * (qmean qPlus qMinus : ℂ) ^ (-z)) /
    ((qPlus : ℂ) + 1)

/-- Definitional unfolding of `poissonKernelPowEvenMult`. -/
theorem poissonKernelPowEvenMult_def (qPlus qMinus : ℕ) (z : ℂ) :
    poissonKernelPowEvenMult qPlus qMinus z =
      (dissymmetrizationFactor qPlus qMinus : ℂ) ^ z *
        ((qmean qPlus qMinus : ℂ) ^ z + (qPlus : ℂ) * (qmean qPlus qMinus : ℂ) ^ (-z)) /
        ((qPlus : ℂ) + 1) := by rfl

/-- Odd-parity eigenvalue multiplier `c^{-z} (𝔮^z + q_- 𝔮^{-z}) / (q_- + 1)` of `μ_1 K^z`. -/
noncomputable def poissonKernelPowOddMult (qPlus qMinus : ℕ) (z : ℂ) : ℂ :=
  (dissymmetrizationFactor qPlus qMinus : ℂ) ^ (-z) *
    ((qmean qPlus qMinus : ℂ) ^ z + (qMinus : ℂ) * (qmean qPlus qMinus : ℂ) ^ (-z)) /
    ((qMinus : ℂ) + 1)

/-- Definitional unfolding of `poissonKernelPowOddMult`. -/
theorem poissonKernelPowOddMult_def (qPlus qMinus : ℕ) (z : ℂ) :
    poissonKernelPowOddMult qPlus qMinus z =
      (dissymmetrizationFactor qPlus qMinus : ℂ) ^ (-z) *
        ((qmean qPlus qMinus : ℂ) ^ z + (qMinus : ℂ) * (qmean qPlus qMinus : ℂ) ^ (-z)) /
        ((qMinus : ℂ) + 1) := by rfl

private lemma laplacianAvg_busemann_split {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [G.LocallyFinite] {o : V} {qPlus qMinus : ℕ} (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (f : V → ℂ) (v : V) (ω : TreeBoundary G) :
    laplacianAvg G f v = (((h.degAt v + 1 : ℕ) : ℂ))⁻¹ *
        (f (rayFrom G v ω 1) + ∑ w ∈ (G.neighborFinset v).erase (rayFrom G v ω 1), f w) ∧
      treeBusemann G o ω (rayFrom G v ω 1) = treeBusemann G o ω v + 1 ∧
      G.Adj v (rayFrom G v ω 1) ∧
      (∀ w ∈ (G.neighborFinset v).erase (rayFrom G v ω 1),
        G.Adj v w ∧ treeBusemann G o ω w = treeBusemann G o ω v - 1) ∧
      ((G.neighborFinset v).erase (rayFrom G v ω 1)).card = h.degAt v := by
  have hadj₀ : G.Adj v (rayFrom G v ω 1) := by
    simpa [rayFrom_zero h.isTree v ω] using (rayFrom G v ω).adj 0
  have hw₀_mem : rayFrom G v ω 1 ∈ G.neighborFinset v := (mem_neighborFinset G v _).mpr hadj₀
  have hbus₀ : treeBusemann G o ω (rayFrom G v ω 1) = treeBusemann G o ω v + 1 := by
    rcases treeBusemann_adj_eq h.isTree o ω hadj₀ with ⟨_, hp⟩ | ⟨hne, _⟩
    exacts [hp, (hne rfl).elim]
  refine ⟨?_, hbus₀, hadj₀, fun w hw ↦ ?_, ?_⟩
  · rw [laplacianAvg_eq_degAt h, Finset.add_sum_erase _ f hw₀_mem]
  · obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hw
    have hadj : G.Adj v w := (mem_neighborFinset G v w).mp hmem
    rcases treeBusemann_adj_eq h.isTree o ω hadj with ⟨hy, _⟩ | ⟨_, hm⟩
    exacts [(hne hy).elim, ⟨hadj, hm⟩]
  · rw [Finset.card_erase_of_mem hw₀_mem, G.card_neighborFinset_eq_degree v,
      h.degree_eq_degAt_add_one v]; omega

private lemma poissonKernelPow_adj_ratio {qPlus qMinus : ℕ} (hp : 1 ≤ qPlus) (hm : 1 ≤ qMinus)
    {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) (o : V) {v w : V} (hadj : G.Adj v w)
    (ω : TreeBoundary G) (z : ℂ) :
    poissonKernelPow qPlus qMinus G o z w ω =
      (if Even (G.dist o v) then (dissymmetrizationFactor qPlus qMinus : ℂ) ^ z
       else (dissymmetrizationFactor qPlus qMinus : ℂ) ^ (-z)) *
      (if treeBusemann G o ω w = treeBusemann G o ω v + 1
       then (qmean qPlus qMinus : ℂ) ^ z else (qmean qPlus qMinus : ℂ) ^ (-z)) *
      poissonKernelPow qPlus qMinus G o z v ω := by
  have hc_pos := dissymmetrizationFactor_pos hp hm
  have hq_pos := qmean_pos hp hm
  have hkv_pos := semiHomogeneousPoissonKernel_pos hp hm G o v ω
  have hpar := adj_even_dist_iff hG o hadj
  obtain ⟨δ, hδ_int, hδ_ite⟩ : ∃ δ : ℤ, treeBusemann G o ω w = treeBusemann G o ω v + δ ∧
      (if treeBusemann G o ω w = treeBusemann G o ω v + 1 then (qmean qPlus qMinus : ℂ) ^ z
       else (qmean qPlus qMinus : ℂ) ^ (-z)) =
      ((qmean qPlus qMinus ^ (δ : ℝ) : ℝ) : ℂ) ^ z := by
    rcases treeBusemann_adj_eq hG o ω hadj with ⟨_, h1⟩ | ⟨_, h2⟩
    · refine ⟨1, h1, ?_⟩; rw [ite_eq_left h1]; push_cast; rw [Real.rpow_one]
    · refine ⟨-1, by omega, ?_⟩
      rw [ite_eq_right (by omega)]; push_cast; rw [Real.rpow_neg_one, ofReal_inv_cpow hq_pos]
  have hq_step : (qmean qPlus qMinus) ^ (treeBusemann G o ω w : ℝ) =
      (qmean qPlus qMinus) ^ (δ : ℝ) * (qmean qPlus qMinus) ^ (treeBusemann G o ω v : ℝ) := by
    rw [show (treeBusemann G o ω w : ℝ) = (δ : ℝ) + (treeBusemann G o ω v : ℝ) by
        exact_mod_cast (by omega : treeBusemann G o ω w = δ + treeBusemann G o ω v),
      Real.rpow_add hq_pos]
  have hδ_pos : 0 < (qmean qPlus qMinus) ^ (δ : ℝ) := Real.rpow_pos_of_pos hq_pos _
  rw [poissonKernelPow_def, poissonKernelPow_def, hδ_ite]
  by_cases hv : Even (G.dist o v)
  · rw [ite_eq_left hv, show semiHomogeneousPoissonKernel qPlus qMinus G o w ω =
        (dissymmetrizationFactor qPlus qMinus * (qmean qPlus qMinus) ^ (δ : ℝ)) *
          semiHomogeneousPoissonKernel qPlus qMinus G o v ω by
      rw [semiHomogeneousPoissonKernel_eq_qmean_rpow hp hm,
        semiHomogeneousPoissonKernel_eq_qmean_rpow hp hm, ite_eq_left hv,
        ite_eq_right (mt hpar.mp (not_not.mpr hv)), hq_step]; ring,
      ofReal_mul_cpow (mul_pos hc_pos hδ_pos) hkv_pos, ofReal_mul_cpow hc_pos hδ_pos]
  · rw [ite_eq_right hv, show semiHomogeneousPoissonKernel qPlus qMinus G o w ω =
        ((dissymmetrizationFactor qPlus qMinus)⁻¹ * (qmean qPlus qMinus) ^ (δ : ℝ)) *
          semiHomogeneousPoissonKernel qPlus qMinus G o v ω by
      rw [semiHomogeneousPoissonKernel_eq_qmean_rpow hp hm,
        semiHomogeneousPoissonKernel_eq_qmean_rpow hp hm, ite_eq_right hv,
        ite_eq_left (hpar.mpr hv), hq_step]; field_simp [hc_pos.ne'],
      ofReal_mul_cpow (mul_pos (inv_pos.mpr hc_pos) hδ_pos) hkv_pos,
      ofReal_mul_cpow (inv_pos.mpr hc_pos) hδ_pos, ofReal_inv_cpow hc_pos]

/-- Action of `laplacianAvg G` on `poissonKernelPow` at an even vertex `v`. -/
theorem laplacianAvg_poissonKernelPow_even {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {o v : V} {qPlus qMinus : ℕ} (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hp : 1 ≤ qPlus) (hm : 1 ≤ qMinus) (hv : Even (G.dist o v)) (z : ℂ) (ω : TreeBoundary G) :
    laplacianAvg G (fun u ↦ poissonKernelPow qPlus qMinus G o z u ω) v =
      poissonKernelPowEvenMult qPlus qMinus z * poissonKernelPow qPlus qMinus G o z v ω := by
  classical
  obtain ⟨hsplit, hbus₀, hadj₀, hother, hcard⟩ :=
    laplacianAvg_busemann_split h (fun u ↦ poissonKernelPow qPlus qMinus G o z u ω) v ω
  rw [h.degAt_of_even hv] at hcard; rw [hsplit, h.degAt_of_even hv]
  have hw₀ := poissonKernelPow_adj_ratio hp hm h.isTree o hadj₀ ω z
  rw [ite_eq_left hv, ite_eq_left hbus₀] at hw₀
  have hsum : ∀ w ∈ (G.neighborFinset v).erase (rayFrom G v ω 1),
      poissonKernelPow qPlus qMinus G o z w ω =
        (dissymmetrizationFactor qPlus qMinus : ℂ) ^ z * (qmean qPlus qMinus : ℂ) ^ (-z) *
          poissonKernelPow qPlus qMinus G o z v ω := fun w hw ↦ by
    obtain ⟨hadj, hb⟩ := hother w hw
    have hr := poissonKernelPow_adj_ratio hp hm h.isTree o hadj ω z
    rwa [ite_eq_left hv, ite_eq_right (by omega)] at hr
  rw [hw₀, Finset.sum_congr rfl hsum, Finset.sum_const, hcard, nsmul_eq_mul,
    poissonKernelPowEvenMult_def]
  push_cast; ring

/-- Action of `laplacianAvg G` on `poissonKernelPow` at an odd vertex `v`. -/
theorem laplacianAvg_poissonKernelPow_odd {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {o v : V} {qPlus qMinus : ℕ} (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hp : 1 ≤ qPlus) (hm : 1 ≤ qMinus) (hv : Odd (G.dist o v)) (z : ℂ) (ω : TreeBoundary G) :
    laplacianAvg G (fun u ↦ poissonKernelPow qPlus qMinus G o z u ω) v =
      poissonKernelPowOddMult qPlus qMinus z * poissonKernelPow qPlus qMinus G o z v ω := by
  classical
  obtain ⟨hsplit, hbus₀, hadj₀, hother, hcard⟩ :=
    laplacianAvg_busemann_split h (fun u ↦ poissonKernelPow qPlus qMinus G o z u ω) v ω
  have hne_ev : ¬ Even (G.dist o v) := Nat.not_even_iff_odd.mpr hv
  rw [h.degAt_of_odd hv] at hcard; rw [hsplit, h.degAt_of_odd hv]
  have hw₀ := poissonKernelPow_adj_ratio hp hm h.isTree o hadj₀ ω z
  rw [ite_eq_right hne_ev, ite_eq_left hbus₀] at hw₀
  have hsum : ∀ w ∈ (G.neighborFinset v).erase (rayFrom G v ω 1),
      poissonKernelPow qPlus qMinus G o z w ω =
        (dissymmetrizationFactor qPlus qMinus : ℂ) ^ (-z) * (qmean qPlus qMinus : ℂ) ^ (-z) *
          poissonKernelPow qPlus qMinus G o z v ω := fun w hw ↦ by
    obtain ⟨hadj, hb⟩ := hother w hw
    have hr := poissonKernelPow_adj_ratio hp hm h.isTree o hadj ω z
    rwa [ite_eq_right hne_ev, ite_eq_right (by omega)] at hr
  rw [hw₀, Finset.sum_congr rfl hsum, Finset.sum_const, hcard, nsmul_eq_mul,
    poissonKernelPowOddMult_def]
  push_cast; ring

/-- Homogeneous specialization: for `qPlus = qMinus = q` (`1 ≤ q`), `K^z` is a `γ(z)`-eigenfunction
of `laplacianAvg G` for every `z : ℂ` and `ω : TreeBoundary G`
(`prop:semihomogeneous_K^z_is_not_eigenfunction`). -/
theorem laplacianAvg_poissonKernelPow_hom {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {o : V} {q : ℕ} (h : G.IsSemiHomogeneousTree o q q) (hq : 1 ≤ q) (z : ℂ)
    (v : V) (ω : TreeBoundary G) :
    laplacianAvg G (fun u ↦ poissonKernelPow q q G o z u ω) v =
      homEigenvalueMap q z * poissonKernelPow q q G o z v ω := by
  have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Nat.cast_pos.mpr hq).ne'
  have h1sub : (q : ℂ) * (q : ℂ) ^ (-z) = (q : ℂ) ^ (1 - z) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ hq0, Complex.cpow_one]
  rcases Nat.even_or_odd (G.dist o v) with hv | hv
  · rw [laplacianAvg_poissonKernelPow_even h hq hq hv z ω]
    simp [poissonKernelPowEvenMult_def, dissymmetrizationFactor_self hq, qmean_diag, h1sub,
      homEigenvalueMap_def]
  · rw [laplacianAvg_poissonKernelPow_odd h hq hq hv z ω]
    simp [poissonKernelPowOddMult_def, dissymmetrizationFactor_self hq, qmean_diag, h1sub,
      homEigenvalueMap_def]

/-- Exact characterization of when `v ↦ K(v, o, ω)^z` is a `γ`-eigenfunction of `laplacianAvg G`.
-/
theorem poissonKernelPow_isEigenfunction_iff {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {o : V} {qPlus qMinus : ℕ} (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hp : 1 ≤ qPlus) (hm : 1 ≤ qMinus) (z γ : ℂ) (ω : TreeBoundary G) :
    (∀ v : V, laplacianAvg G (fun u ↦ poissonKernelPow qPlus qMinus G o z u ω) v =
        γ * poissonKernelPow qPlus qMinus G o z v ω) ↔
      γ = poissonKernelPowEvenMult qPlus qMinus z ∧
        γ = poissonKernelPowOddMult qPlus qMinus z := by
  constructor
  · intro heig
    have ho := heig o
    rw [laplacianAvg_poissonKernelPow_even h hp hm (by simp) z ω] at ho
    have h1 := mul_right_cancel₀ (poissonKernelPow_ne_zero hp hm G o z o ω) ho.symm
    have h1v := heig (rayFrom G o ω 1)
    rw [laplacianAvg_poissonKernelPow_odd h hp hm
      (by rw [dist_rayFrom h.isTree o ω 1]; exact odd_one) z ω] at h1v
    exact ⟨h1, mul_right_cancel₀ (poissonKernelPow_ne_zero hp hm G o z _ ω) h1v.symm⟩
  · rintro ⟨rfl, hodd⟩ v
    rcases Nat.even_or_odd (G.dist o v) with hv | hv
    · exact laplacianAvg_poissonKernelPow_even h hp hm hv z ω
    · rw [hodd]; exact laplacianAvg_poissonKernelPow_odd h hp hm hv z ω

/-- `v ↦ K(v, o, ω)^z` is an eigenfunction iff `evenMult = oddMult`. -/
theorem exists_isEigenfunction_poissonKernelPow_iff {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] {o : V} {qPlus qMinus : ℕ} (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hp : 1 ≤ qPlus) (hm : 1 ≤ qMinus) (z : ℂ) (ω : TreeBoundary G) :
    (∃ γ : ℂ, ∀ v : V, laplacianAvg G (fun u ↦ poissonKernelPow qPlus qMinus G o z u ω) v =
        γ * poissonKernelPow qPlus qMinus G o z v ω) ↔
      poissonKernelPowEvenMult qPlus qMinus z = poissonKernelPowOddMult qPlus qMinus z := by
  simp only [poissonKernelPow_isEigenfunction_iff h hp hm z _ ω]
  exact ⟨fun ⟨_, h1, h2⟩ ↦ h1.symm.trans h2, fun heq ↦ ⟨_, rfl, heq⟩⟩

/-- At `z = 0`, `poissonKernelPow ... 0` is the constant `1`-eigenfunction. -/
theorem poissonKernelPow_zero_isEigenfunction {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {o : V} {qPlus qMinus : ℕ} (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hp : 1 ≤ qPlus) (hm : 1 ≤ qMinus) (v : V) (ω : TreeBoundary G) :
    laplacianAvg G (fun u ↦ poissonKernelPow qPlus qMinus G o 0 u ω) v =
      1 * poissonKernelPow qPlus qMinus G o 0 v ω := by
  have hev : poissonKernelPowEvenMult qPlus qMinus 0 = 1 := by
    rw [poissonKernelPowEvenMult_def]; simp; field_simp [natSucc_cast_ne_zero qPlus]; ring
  have hod : poissonKernelPowOddMult qPlus qMinus 0 = 1 := by
    rw [poissonKernelPowOddMult_def]; simp; field_simp [natSucc_cast_ne_zero qMinus]; ring
  exact (poissonKernelPow_isEigenfunction_iff h hp hm 0 1 ω).mpr ⟨hev.symm, hod.symm⟩ v

private lemma poissonKernelPowEvenMult_one {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    poissonKernelPowEvenMult a b 1 = 1 := by
  have ha0 : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hb0 : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hreal : dissymmetrizationFactor a b * (qmean a b + (a : ℝ) * (qmean a b)⁻¹) /
      ((a : ℝ) + 1) = 1 := by
    rw [dissymmetrizationFactor_def, qmean_def, Real.sqrt_div hb0.le, Real.sqrt_mul ha0.le]
    field_simp [(Real.sqrt_pos.mpr ha0).ne', (Real.sqrt_pos.mpr hb0).ne',
      (natSucc_real_pos a).ne', (natSucc_real_pos b).ne']
    nlinarith [Real.sq_sqrt ha0.le, Real.sq_sqrt hb0.le]
  rw [poissonKernelPowEvenMult_def, Complex.cpow_one, Complex.cpow_one, Complex.cpow_neg_one]
  exact_mod_cast hreal

private lemma poissonKernelPowOddMult_eq_swap {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (z : ℂ) :
    poissonKernelPowOddMult a b z = poissonKernelPowEvenMult b a z := by
  rw [poissonKernelPowOddMult_def, poissonKernelPowEvenMult_def,
    eq_inv_of_mul_eq_one_right (dissymmetrizationFactor_mul_swap hb ha),
    ofReal_inv_cpow (dissymmetrizationFactor_pos hb ha),
    show qmean a b = qmean b a by simp [qmean_def, mul_comm]]
  simp

/-- At `z = 1`, `K(·, o, ω)` is harmonic (`1`-eigenfunction of `laplacianAvg G`). -/
theorem poissonKernelPow_one_isEigenfunction {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {o : V} {qPlus qMinus : ℕ} (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hp : 1 ≤ qPlus) (hm : 1 ≤ qMinus) (v : V) (ω : TreeBoundary G) :
    laplacianAvg G (fun u ↦ poissonKernelPow qPlus qMinus G o 1 u ω) v =
      1 * poissonKernelPow qPlus qMinus G o 1 v ω := by
  have hod : poissonKernelPowOddMult qPlus qMinus 1 = 1 := by
    rw [poissonKernelPowOddMult_eq_swap hp hm, poissonKernelPowEvenMult_one hm hp]
  exact (poissonKernelPow_isEigenfunction_iff h hp hm 1 1 ω).mpr
    ⟨(poissonKernelPowEvenMult_one hp hm).symm, hod.symm⟩ v

/-- At `z = 1/2`, `K(·, o, ω)^{1/2}` is ALWAYS an eigenfunction of `laplacianAvg G` with
eigenvalue `bandOuter qPlus qMinus` (refuting the uniqueness claim in
`prop:semihomogeneous_K^z_is_not_eigenfunction` for strictly semi-homogeneous trees). -/
theorem poissonKernelPow_half_isEigenfunction {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {o : V} {qPlus qMinus : ℕ} (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hp : 1 ≤ qPlus) (hm : 1 ≤ qMinus) (v : V) (ω : TreeBoundary G) :
    laplacianAvg G (fun u ↦ poissonKernelPow qPlus qMinus G o (1 / 2 : ℂ) u ω) v =
      (bandOuter qPlus qMinus : ℂ) * poissonKernelPow qPlus qMinus G o (1 / 2 : ℂ) v ω := by
  have half_eval : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
      poissonKernelPowEvenMult a b (1 / 2 : ℂ) = (bandOuter a b : ℂ) := fun a b ha hb ↦ by
    have ha0 : (0 : ℝ) < a := Nat.cast_pos.mpr ha
    have hb0 : (0 : ℝ) < b := Nat.cast_pos.mpr hb
    have hc_pos := dissymmetrizationFactor_pos ha hb
    have hq_pos := qmean_pos ha hb
    have hr : ∀ x : ℝ, 0 ≤ x → (x : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt x : ℂ) := fun x hx ↦ by
      rw [Real.sqrt_eq_rpow, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
        Complex.ofReal_cpow hx]
    have hri : ∀ x : ℝ, 0 < x → (x : ℂ) ^ (-(1 / 2 : ℂ)) = ((Real.sqrt x)⁻¹ : ℂ) := fun x hx ↦ by
      rw [Complex.cpow_neg, hr x hx.le, ← Complex.ofReal_inv]
    rw [poissonKernelPowEvenMult_def, hr _ hc_pos.le, hr _ hq_pos.le, hri _ hq_pos]
    have hc_q : dissymmetrizationFactor a b =
        ((a : ℝ) + 1) / ((a : ℝ) * ((b : ℝ) + 1)) * qmean a b := by
      rw [dissymmetrizationFactor_def, qmean_def, Real.sqrt_div hb0.le, Real.sqrt_mul ha0.le]
      field_simp [(Real.sqrt_pos.mpr ha0).ne', (natSucc_real_pos b).ne']
      rw [Real.sq_sqrt ha0.le]
    have hreal : Real.sqrt (dissymmetrizationFactor a b) *
        (Real.sqrt (qmean a b) + (a : ℝ) * (Real.sqrt (qmean a b))⁻¹) / ((a : ℝ) + 1) =
        bandOuter a b := by
      refine (sq_eq_sq₀ (by positivity) (bandOuter_pos (Or.inl ha)).le).mp ?_
      rw [div_pow, mul_pow, Real.sq_sqrt hc_pos.le, hc_q, bandOuter_sq,
        show (Real.sqrt (qmean a b) + (a : ℝ) * (Real.sqrt (qmean a b))⁻¹) ^ 2 =
            ((qmean a b + (a : ℝ)) ^ 2) / qmean a b by
          field_simp [(Real.sqrt_pos.mpr hq_pos).ne']; rw [Real.sq_sqrt hq_pos.le]; ring]
      field_simp [hq_pos.ne', ha0.ne', (natSucc_real_pos a).ne', (natSucc_real_pos b).ne']
      rw [show (qmean a b + (a : ℝ)) ^ 2 = (a : ℝ) * (Real.sqrt a + Real.sqrt b) ^ 2 by
        rw [qmean_def, Real.sqrt_mul ha0.le]; ring_nf
        rw [Real.sq_sqrt ha0.le, Real.sq_sqrt hb0.le]; ring]
    exact_mod_cast hreal
  have hod : poissonKernelPowOddMult qPlus qMinus (1 / 2 : ℂ) = (bandOuter qPlus qMinus : ℂ) := by
    rw [poissonKernelPowOddMult_eq_swap hp hm, half_eval qMinus qPlus hm hp]
    congr 1; rw [bandOuter_def, bandOuter_def, add_comm, mul_comm]
  exact (poissonKernelPow_isEigenfunction_iff h hp hm (1 / 2 : ℂ) (bandOuter qPlus qMinus) ω).mpr
    ⟨(half_eval qPlus qMinus hp hm).symm, hod.symm⟩ v

/-- For every strictly semi-homogeneous tree (`qPlus ≠ qMinus`), `K^2` is never an eigenfunction of
`laplacianAvg G`. -/
theorem poissonKernelPow_two_not_isEigenfunction {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] {o : V} {qPlus qMinus : ℕ} (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hp : 1 ≤ qPlus) (hm : 1 ≤ qMinus) (hne : qPlus ≠ qMinus) (ω : TreeBoundary G) :
    ¬ ∃ γ : ℂ, ∀ v : V, laplacianAvg G (fun u ↦ poissonKernelPow qPlus qMinus G o 2 u ω) v =
      γ * poissonKernelPow qPlus qMinus G o 2 v ω := by
  rw [exists_isEigenfunction_poissonKernelPow_iff h hp hm 2 ω]
  have h2ev : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → poissonKernelPowEvenMult a b (2 : ℂ) =
      ((((a : ℝ) + 1) * ((a : ℝ) * (b : ℝ) ^ 2 + 1)) /
        ((a : ℝ) * ((b : ℝ) + 1) ^ 2) : ℝ) := fun a b ha hb ↦ by
    have ha0 : (0 : ℝ) < a := Nat.cast_pos.mpr ha
    have hb0 : (0 : ℝ) < b := Nat.cast_pos.mpr hb
    rw [poissonKernelPowEvenMult_def, Complex.cpow_neg, Complex.cpow_ofNat]
    exact_mod_cast (show dissymmetrizationFactor a b ^ 2 *
        (qmean a b ^ 2 + (a : ℝ) * (qmean a b ^ 2)⁻¹) / ((a : ℝ) + 1) =
        (((a : ℝ) + 1) * ((a : ℝ) * (b : ℝ) ^ 2 + 1)) / ((a : ℝ) * ((b : ℝ) + 1) ^ 2) by
      rw [dissymmetrizationFactor_def, mul_pow, Real.sq_sqrt (by positivity), qmean_sq]
      field_simp [ha0.ne', hb0.ne', (natSucc_real_pos a).ne', (natSucc_real_pos b).ne'])
  intro heq
  rw [poissonKernelPowOddMult_eq_swap hp hm, h2ev qPlus qMinus hp hm,
    h2ev qMinus qPlus hm hp] at heq
  have hp0 : (0 : ℝ) < qPlus := Nat.cast_pos.mpr hp
  have hm0 : (0 : ℝ) < qMinus := Nat.cast_pos.mpr hm
  have hreal := Complex.ofReal_injective heq
  rw [div_eq_div_iff (by positivity) (by positivity)] at hreal
  rcases mul_eq_zero.mp (by linarith :
      ((qPlus : ℝ) - qMinus) * (1 - (qPlus : ℝ) * qMinus) ^ 3 = 0) with hdiff | hcub
  · exact hne (Nat.cast_injective (sub_eq_zero.mp hdiff))
  · have : (2 : ℝ) ≤ (qPlus : ℝ) * qMinus := by
      exact_mod_cast (by rcases lt_or_gt_of_ne hne with h1 | h1 <;> nlinarith : 2 ≤ qPlus * qMinus)
    linarith [eq_zero_of_pow_eq_zero hcub]

/-- For every strictly semi-homogeneous tree (`qPlus ≠ qMinus`), the `k = 1` exponent
`z = i π / ln 𝔮` in `prop:semihomogeneous_K^z_is_not_eigenfunction` is NOT an eigenfunction of
`laplacianAvg G` (refuting the converse direction in the source statement). -/
theorem poissonKernelPow_imag_pi_not_isEigenfunction {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] {o : V} {qPlus qMinus : ℕ} (h : G.IsSemiHomogeneousTree o qPlus qMinus)
    (hp : 1 ≤ qPlus) (hm : 1 ≤ qMinus) (hne : qPlus ≠ qMinus) (ω : TreeBoundary G) :
    let z : ℂ := Complex.I * Real.pi / Real.log (qmean qPlus qMinus)
    ¬ ∃ γ : ℂ, ∀ v : V, laplacianAvg G (fun u ↦ poissonKernelPow qPlus qMinus G o z u ω) v =
      γ * poissonKernelPow qPlus qMinus G o z v ω := by
  intro z
  rw [exists_isEigenfunction_poissonKernelPow_iff h hp hm z ω]
  have hq_pos := qmean_pos hp hm
  have h2 : (1 : ℝ) < (qPlus : ℝ) * qMinus := by
    exact_mod_cast (by rcases lt_or_gt_of_ne hne with h1 | h1 <;> nlinarith : 1 < qPlus * qMinus)
  have hlog_pos : 0 < Real.log (qmean qPlus qMinus) :=
    Real.log_pos (by simpa [qmean_def] using Real.sqrt_lt_sqrt zero_le_one h2)
  have hqz : (qmean qPlus qMinus : ℂ) ^ z = -1 := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hq_pos.ne'),
      ← Complex.ofReal_log hq_pos.le,
      show (Real.log (qmean qPlus qMinus) : ℂ) * z = Real.pi * Complex.I by
        simp [z]; field_simp [Complex.ofReal_ne_zero.mpr hlog_pos.ne'],
      Complex.exp_pi_mul_I]
  have hqnz : (qmean qPlus qMinus : ℂ) ^ (-z) = -1 := by rw [Complex.cpow_neg, hqz]; norm_num
  have hev : poissonKernelPowEvenMult qPlus qMinus z =
      -(dissymmetrizationFactor qPlus qMinus : ℂ) ^ z := by
    rw [poissonKernelPowEvenMult_def, hqz, hqnz]; field_simp [natSucc_cast_ne_zero qPlus]; ring
  have hod : poissonKernelPowOddMult qPlus qMinus z =
      -(dissymmetrizationFactor qPlus qMinus : ℂ) ^ (-z) := by
    rw [poissonKernelPowOddMult_def, hqz, hqnz]; field_simp [natSucc_cast_ne_zero qMinus]; ring
  intro heq; rw [hev, hod, neg_inj] at heq
  have hc_pos := dissymmetrizationFactor_pos hp hm
  have hc0 : (dissymmetrizationFactor qPlus qMinus : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hc_pos.ne'
  have h2z : (dissymmetrizationFactor qPlus qMinus : ℂ) ^ (2 * z) = 1 := by
    rw [two_mul, Complex.cpow_add _ _ hc0]
    nth_rw 2 [heq]
    rw [Complex.cpow_neg, mul_inv_cancel₀
      (by rw [Complex.cpow_def_of_ne_zero hc0]; exact Complex.exp_ne_zero _)]
  rw [Complex.cpow_def_of_ne_zero hc0, ← Complex.ofReal_log hc_pos.le,
    Complex.exp_eq_one_iff] at h2z
  obtain ⟨k, hk⟩ := h2z
  have hk' : ((2 * Real.log (dissymmetrizationFactor qPlus qMinus) * Real.pi /
      Real.log (qmean qPlus qMinus) : ℝ) : ℂ) * Complex.I =
      ((k : ℝ) * (2 * Real.pi) : ℝ) * Complex.I := by
    calc _ = (Real.log (dissymmetrizationFactor qPlus qMinus) : ℂ) * (2 * z) := by
          simp only [z]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hlog_pos.ne']
      _ = _ := by rw [hk]; push_cast; ring
  have him := congrArg Complex.im hk'
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_one, mul_zero, add_zero] at him
  have hrat : Real.log (dissymmetrizationFactor qPlus qMinus) / Real.log (qmean qPlus qMinus) =
      (k : ℝ) := by
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    field_simp [hlog_pos.ne'] at him ⊢; nlinarith
  obtain ⟨hinv, hlt⟩ := inv_qmean_lt_dissymmetrizationFactor_and_lt_qmean hp hm hne
  have hneg_lt : -Real.log (qmean qPlus qMinus) <
      Real.log (dissymmetrizationFactor qPlus qMinus) := by
    rw [← Real.log_inv]; exact Real.log_lt_log (inv_pos.mpr hq_pos) hinv
  have hk0 : k = 0 := by
    have : (-1 : ℝ) < (k : ℝ) := by rw [← hrat, lt_div_iff₀ hlog_pos]; linarith
    have : (k : ℝ) < 1 := by rw [← hrat, div_lt_one hlog_pos]; exact Real.log_lt_log hc_pos hlt
    have : (-1 : ℤ) < k := by exact_mod_cast ‹(-1 : ℝ) < k›
    have : k < 1 := by exact_mod_cast ‹(k : ℝ) < 1›
    omega
  exact div_ne_zero (Real.log_ne_zero_of_pos_of_ne_one hc_pos
    ((dissymmetrizationFactor_eq_one_iff hp hm).not.mpr hne)) hlog_pos.ne' (by simp [hrat, hk0])

end PoissonKernelPowers

end Papers.arxiv_2208_00910
