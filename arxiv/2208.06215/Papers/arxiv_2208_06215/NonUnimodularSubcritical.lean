module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. R. Mirotin, "$\mu$-Hankel Operators on
   Compact Abelian Groups", arXiv:2208.06215, https://arxiv.org/abs/2208.06215. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.CompactAbelianHankel
public import Papers.arxiv_2208_06215.Defs
public import TauCeti.Analysis.Normed.Operator.Nuclear

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic

/-!
# Section 3.3 (Subcritical Case): $\mu$-Hankel Operators with $|\mu(\chi_1)| < 1$

This module formalizes Section 3.3 (`lem1`, `lemeq1`, and `thm3`) of `arXiv:2208.06215v1`
(`main.tex:301-395`) under standard Lean axioms, when the ordered dual $\widehat{G}$ possesses a
least strictly positive character $\chi_1$:

1. **Least positive character and cyclic Hardy subspace**: `posCharOfLeast`, the cyclic Hardy
   subspace `hardySpanLeast` ($H^2(\chi_1)$), its orthogonal characterization
   `mem_hardySpanLeast_orthogonal_iff`, and strict monotonicity/injectivity of powers of $\chi_1$.
2. **Semigroup ideal (`lem1`)**: `mem_sdiff_powers_iff_forall_pow_lt`,
   `mem_sdiff_powers_isIdeal`, and `lem1` showing $X_+ \setminus X_+^i$ is an ideal of $X_+$.
3. **Subcritical intertwining equation (`lemeq1`)**: `lemeq1`, `lemeq1_summable`, and
   `lemeq1_phi0`, characterizing bounded solutions of $QX = XS_{\chi_1}$ for $\|Q\| < 1$ as
   norm-convergent rank-one series $\sum_{n=0}^\infty (Q^n\varphi_0) \otimes \chi_1^n$ with
   $\varphi_0 = X\chi_0$.
4. **Subcritical $\mu$-Hankel structure theorem (`thm3`)**: `subcriticalSemiChar`,
   `subcriticalOperator`, `thm3_necessity` ($0 < |q| < 1$), `thm3_sufficiency_of_hasSum`, and
   `thm3_sufficiency` ($|q| < 1$), establishing series representation, Fourier coefficients,
   vanishing on $H^2(\chi_1)^\perp$, nuclearity in `TauCeti.nuclearOperators`, and the bound
   $\|A\| \le M / (1 - |q|)$.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_06215

open CompactAbelianHardy MeasureTheory InnerProductSpace Filter
open scoped ComplexConjugate ENNReal InnerProductSpace

/-! ### 1. Least Positive Character and the Cyclic Hardy Subspace $H^2(\chi_1)$ -/

section LeastPosChar

section OrderBasic

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [LinearOrder (PontryaginDual G)]

/-- The least strictly positive character satisfies `1 < χ₁`. -/
theorem one_lt_of_isLeast {χ₁ : PontryaginDual G} (hχ₁ : IsLeast (strictPosCone G) χ₁) :
    1 < χ₁ :=
  (mem_strictPosCone_iff G _).mp hχ₁.1

end OrderBasic

section OrderProperties

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [LinearOrder (PontryaginDual G)]
  [IsOrderedMonoid (PontryaginDual G)]

/-- Package the least element `χ₁` of `strictPosCone G` as an element of `positiveCone G`. -/
def posCharOfLeast {χ₁ : PontryaginDual G} (hχ₁ : IsLeast (strictPosCone G) χ₁) :
    positiveCone G :=
  ⟨χ₁, (mem_positiveCone_iff G _).mpr (le_of_lt ((mem_strictPosCone_iff G _).mp hχ₁.1))⟩

/-- Definitional unfolding of `posCharOfLeast`. -/
theorem posCharOfLeast_def {χ₁ : PontryaginDual G} (hχ₁ : IsLeast (strictPosCone G) χ₁) :
    posCharOfLeast hχ₁ =
      ⟨χ₁, (mem_positiveCone_iff G _).mpr (le_of_lt ((mem_strictPosCone_iff G _).mp hχ₁.1))⟩ := by
  rfl

/-- Coercion of `posCharOfLeast hχ₁` to `PontryaginDual G` recovers `χ₁`. -/
@[simp]
theorem coe_posCharOfLeast {χ₁ : PontryaginDual G} (hχ₁ : IsLeast (strictPosCone G) χ₁) :
    (posCharOfLeast hχ₁ : PontryaginDual G) = χ₁ := by
  rfl

/-- Powers `n ↦ χ ^ n` of a strictly positive character `1 < χ` are strictly increasing. -/
theorem pow_strictMono_of_one_lt {χ : PontryaginDual G} (hχ : 1 < χ) :
    StrictMono (fun n : ℕ ↦ χ ^ n) := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  have hle : χ ^ n ≤ χ ^ (n + 1) := by
    simpa only [mul_one, pow_succ] using mul_le_mul_right hχ.le (χ ^ n)
  exact lt_of_le_of_ne hle fun heq ↦ hχ.ne <| by
    have heq' : χ ^ n * 1 = χ ^ n * χ := by simpa only [mul_one, pow_succ] using heq
    exact mul_left_cancel heq'

/-- Powers `n ↦ χ₁ ^ n` of the least strictly positive character are strictly increasing. -/
theorem pow_strictMono_of_isLeast {χ₁ : PontryaginDual G} (hχ₁ : IsLeast (strictPosCone G) χ₁) :
    StrictMono (fun n : ℕ ↦ χ₁ ^ n) :=
  pow_strictMono_of_one_lt (one_lt_of_isLeast hχ₁)

/-- Powers `n ↦ posCharOfLeast hχ₁ ^ n` are injective in `positiveCone G`. -/
theorem posCharOfLeast_pow_injective {χ₁ : PontryaginDual G}
    (hχ₁ : IsLeast (strictPosCone G) χ₁) :
    Function.Injective (fun n : ℕ ↦ posCharOfLeast hχ₁ ^ n) := by
  intro m n hmn
  have hcoe : χ₁ ^ m = χ₁ ^ n := by
    simpa only [SubmonoidClass.coe_pow, coe_posCharOfLeast] using congrArg Subtype.val hmn
  exact (pow_strictMono_of_isLeast hχ₁).injective hcoe

/-- Nonzero powers of `posCharOfLeast hχ₁` never equal `1`. -/
theorem posCharOfLeast_pow_ne_one {χ₁ : PontryaginDual G}
    (hχ₁ : IsLeast (strictPosCone G) χ₁) {n : ℕ} (hn : n ≠ 0) :
    posCharOfLeast hχ₁ ^ n ≠ 1 := by
  intro h
  rw [← pow_zero (posCharOfLeast hχ₁)] at h
  exact hn (posCharOfLeast_pow_injective hχ₁ h)

end OrderProperties

section CyclicHardy

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [LinearOrder (PontryaginDual G)]
  [IsOrderedMonoid (PontryaginDual G)]

/-- The closed cyclic Hardy subspace $H^2(\chi_1) \le H^2(G)$ generated by
$\{\chi_1^n : n \in \mathbb{N}\}$. -/
def hardySpanLeast (χ₁Pos : positiveCone G) : Submodule ℂ (HardySpace G) :=
  Submodule.topologicalClosure
    (Submodule.span ℂ (Set.range fun n : ℕ ↦ hardyBasis G (χ₁Pos ^ n)))

/-- Definitional unfolding of `hardySpanLeast`. -/
theorem hardySpanLeast_def (χ₁Pos : positiveCone G) :
    hardySpanLeast χ₁Pos =
      Submodule.topologicalClosure
        (Submodule.span ℂ (Set.range fun n : ℕ ↦ hardyBasis G (χ₁Pos ^ n))) := by
  rfl

/-- Each cyclic basis vector `hardyBasis G (χ₁Pos ^ n)` lies in `hardySpanLeast χ₁Pos`. -/
theorem hardyBasis_pow_mem_hardySpanLeast (χ₁Pos : positiveCone G) (n : ℕ) :
    hardyBasis G (χ₁Pos ^ n) ∈ hardySpanLeast χ₁Pos :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩)

/-- The sequence `n ↦ hardyBasis G (posCharOfLeast hχ₁ ^ n)` is orthonormal in `HardySpace G`. -/
theorem orthonormal_hardyBasis_pow {χ₁ : PontryaginDual G}
    (hχ₁ : IsLeast (strictPosCone G) χ₁) :
    Orthonormal ℂ (fun n : ℕ ↦ hardyBasis G (posCharOfLeast hχ₁ ^ n)) :=
  (hardyBasis G).orthonormal.comp _ (posCharOfLeast_pow_injective hχ₁)

/-- A function `f : HardySpace G` lies in `(hardySpanLeast χ₁Pos)ᗮ` iff it is orthogonal to
every power `hardyBasis G (χ₁Pos ^ n)`. -/
theorem mem_hardySpanLeast_orthogonal_iff (χ₁Pos : positiveCone G) (f : HardySpace G) :
    f ∈ (hardySpanLeast χ₁Pos)ᗮ ↔ ∀ n : ℕ, ⟪hardyBasis G (χ₁Pos ^ n), f⟫_ℂ = 0 := by
  constructor
  · intro hf n
    exact (hardySpanLeast χ₁Pos).inner_right_of_mem_orthogonal
      (hardyBasis_pow_mem_hardySpanLeast χ₁Pos n) hf
  · intro hf
    have hle : hardySpanLeast χ₁Pos ≤ (innerSL ℂ f).ker := by
      rw [hardySpanLeast_def]
      refine Submodule.topologicalClosure_minimal _ ?_ (innerSL ℂ f).isClosed_ker
      rw [Submodule.span_le]
      rintro _ ⟨n, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
        inner_eq_zero_symm]
      exact hf n
    rw [Submodule.mem_orthogonal]
    intro u hu
    exact inner_eq_zero_symm.mp (hle hu)

end CyclicHardy

end LeastPosChar

/-! ### 2. Ideal Property of $X_+ \setminus X_+^i$ (Lemma `lem1`) -/

section Lemma1

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [LinearOrder (PontryaginDual G)]
  [IsOrderedMonoid (PontryaginDual G)]

/-- Characterization of $X_+ \setminus X_+^i$: an element `χ : positiveCone G` lies outside
the powers `{χ₁ ^ n | n : ℕ}` iff `χ₁ ^ n < χ.1` for every `n : ℕ`. -/
theorem mem_sdiff_powers_iff_forall_pow_lt {χ₁ : PontryaginDual G}
    (hχ₁ : IsLeast (strictPosCone G) χ₁) (χ : positiveCone G) :
    χ.1 ∉ Set.range (fun n : ℕ ↦ χ₁ ^ n) ↔ ∀ n : ℕ, χ₁ ^ n < χ.1 := by
  refine ⟨fun hχ ↦ (positiveCone_sdiff_powers_isIdeal hχ₁ hχ).1, fun hlt ⟨n, hn⟩ ↦ ?_⟩
  exact (hlt n).ne hn

/-- Ideal property of $X_+ \setminus X_+^i$ inside `positiveCone G`, directly specializing
`CompactAbelianHardy.positiveCone_sdiff_powers_isIdeal`. -/
theorem mem_sdiff_powers_isIdeal {χ₁ : PontryaginDual G} (hχ₁ : IsLeast (strictPosCone G) χ₁)
    {χ : positiveCone G} (hχ : χ.1 ∉ Set.range (fun n : ℕ ↦ χ₁ ^ n)) :
    (∀ n : ℕ, χ₁ ^ n < χ.1) ∧
      ∀ ξ : positiveCone G, (ξ * χ).1 ∉ Set.range (fun n : ℕ ↦ χ₁ ^ n) :=
  positiveCone_sdiff_powers_isIdeal hχ₁ hχ

/-- **Lemma 3.3 (`lem1`)**: $X_+ \setminus X_+^i$ consists precisely of characters strictly
above every $\chi_1^n$ and forms a two-sided semigroup ideal of $X_+$. -/
theorem lem1 {χ₁ : PontryaginDual G} (hχ₁ : IsLeast (strictPosCone G) χ₁) :
    (∀ χ : positiveCone G, (χ.1 ∉ Set.range (fun n : ℕ ↦ χ₁ ^ n) ↔ ∀ n : ℕ, χ₁ ^ n < χ.1)) ∧
      ∀ (ξ χ : positiveCone G), χ.1 ∉ Set.range (fun n : ℕ ↦ χ₁ ^ n) →
        (ξ * χ).1 ∉ Set.range (fun n : ℕ ↦ χ₁ ^ n) ∧
        (χ * ξ).1 ∉ Set.range (fun n : ℕ ↦ χ₁ ^ n) := by
  refine ⟨mem_sdiff_powers_iff_forall_pow_lt hχ₁, fun ξ χ hχ ↦ ?_⟩
  have hid := (positiveCone_sdiff_powers_isIdeal hχ₁ hχ).2 ξ
  refine ⟨hid, ?_⟩
  rwa [mul_comm χ ξ]

end Lemma1

/-! ### 3. Operator Equation $Q X = X S_{\chi_1}$ (Lemma `lemeq1`) -/

section LemmaEq1

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [LinearOrder (PontryaginDual G)]
  [IsOrderedMonoid (PontryaginDual G)]

private def subcriticalIntertwiner {χ₁ : PontryaginDual G}
    (hχ₁ : IsLeast (strictPosCone G) χ₁) (Q : NegHardySpace G →L[ℂ] NegHardySpace G) :
    (HardySpace G →L[ℂ] NegHardySpace G) →L[ℂ] (HardySpace G →L[ℂ] NegHardySpace G) :=
  ContinuousLinearMap.postcomp (HardySpace G) Q ∘L
    ContinuousLinearMap.precomp (NegHardySpace G)
      (ContinuousLinearMap.adjoint (posShift (posCharOfLeast hχ₁)))

private lemma subcriticalIntertwiner_apply {χ₁ : PontryaginDual G}
    (hχ₁ : IsLeast (strictPosCone G) χ₁) (Q : NegHardySpace G →L[ℂ] NegHardySpace G)
    (Y : HardySpace G →L[ℂ] NegHardySpace G) :
    subcriticalIntertwiner hχ₁ Q Y =
      Q ∘L Y ∘L ContinuousLinearMap.adjoint (posShift (posCharOfLeast hχ₁)) :=
  rfl

private def precompShift (T : HardySpace G →L[ℂ] HardySpace G) :
    (HardySpace G →L[ℂ] NegHardySpace G) →L[ℂ] (HardySpace G →L[ℂ] NegHardySpace G) :=
  ContinuousLinearMap.precomp (NegHardySpace G) T

omit [IsOrderedMonoid (PontryaginDual G)] in
private lemma precompShift_apply (T : HardySpace G →L[ℂ] HardySpace G)
    (Y : HardySpace G →L[ℂ] NegHardySpace G) :
    precompShift T Y = Y ∘L T :=
  rfl

private lemma opNorm_posShift_adjoint_le (χ : positiveCone G) :
    ‖ContinuousLinearMap.adjoint (posShift χ)‖ ≤ 1 := by
  rw [ContinuousLinearMap.adjoint.norm_map]
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul, (isometry_posShift χ).norm_map_of_map_zero (map_zero _)]

private lemma opNorm_negShift_adjoint_le (χ : positiveCone G) :
    ‖ContinuousLinearMap.adjoint (negShift χ)‖ ≤ 1 := by
  rw [ContinuousLinearMap.adjoint.norm_map]
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul, (isometry_negShift χ).norm_map_of_map_zero (map_zero _)]

private lemma norm_subcriticalIntertwiner_apply_le {χ₁ : PontryaginDual G}
    (hχ₁ : IsLeast (strictPosCone G) χ₁) (Q : NegHardySpace G →L[ℂ] NegHardySpace G)
    (Y : HardySpace G →L[ℂ] NegHardySpace G) :
    ‖subcriticalIntertwiner hχ₁ Q Y‖ ≤ ‖Q‖ * ‖Y‖ := by
  rw [subcriticalIntertwiner_apply]
  calc ‖Q ∘L Y ∘L ContinuousLinearMap.adjoint (posShift (posCharOfLeast hχ₁))‖
      ≤ ‖Q‖ * ‖Y ∘L ContinuousLinearMap.adjoint (posShift (posCharOfLeast hχ₁))‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖Q‖ * (‖Y‖ * ‖ContinuousLinearMap.adjoint (posShift (posCharOfLeast hχ₁))‖) := by
        gcongr
        exact ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖Q‖ * (‖Y‖ * 1) := by
        gcongr
        exact opNorm_posShift_adjoint_le (posCharOfLeast hχ₁)
    _ = ‖Q‖ * ‖Y‖ := by rw [mul_one]

private lemma subcriticalIntertwiner_pow_rankOne {χ₁ : PontryaginDual G}
    (hχ₁ : IsLeast (strictPosCone G) χ₁) (Q : NegHardySpace G →L[ℂ] NegHardySpace G)
    (φ₀ : NegHardySpace G) (n : ℕ) :
    ((subcriticalIntertwiner hχ₁ Q ^ n)
        (InnerProductSpace.rankOne ℂ φ₀ (hardyBasis G 1))) =
      InnerProductSpace.rankOne ℂ ((Q ^ n) φ₀) (hardyBasis G (posCharOfLeast hχ₁ ^ n)) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, subcriticalIntertwiner_apply,
      comp_rankOne_comp, ContinuousLinearMap.adjoint_adjoint, posShift_hardyBasis,
      ← pow_succ']
    conv_rhs => rw [pow_succ', mul_apply_eq_comp]

private lemma norm_pow_apply_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Q : E →L[ℂ] E) (x : E) (n : ℕ) :
    ‖(Q ^ n) x‖ ≤ ‖Q‖ ^ n * ‖x‖ := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, pow_succ']
    calc ‖Q ((Q ^ n) x)‖ ≤ ‖Q‖ * ‖(Q ^ n) x‖ := Q.le_opNorm _
      _ ≤ ‖Q‖ * (‖Q‖ ^ n * ‖x‖) := by gcongr
      _ = ‖Q‖ * ‖Q‖ ^ n * ‖x‖ := by ring

/-- Operator-norm summability of the rank-one series in `lemeq1` when `‖Q‖ < 1`. -/
theorem lemeq1_summable {χ₁ : PontryaginDual G} (hχ₁ : IsLeast (strictPosCone G) χ₁)
    {Q : NegHardySpace G →L[ℂ] NegHardySpace G} (hQ : ‖Q‖ < 1) (φ₀ : NegHardySpace G) :
    Summable (fun n : ℕ ↦
      ‖InnerProductSpace.rankOne ℂ ((Q ^ n) φ₀)
        (hardyBasis G (posCharOfLeast hχ₁ ^ n))‖) := by
  have hgeom : Summable (fun n : ℕ ↦ ‖Q‖ ^ n * ‖φ₀‖) :=
    (summable_geometric_of_lt_one (norm_nonneg Q) hQ).mul_right ‖φ₀‖
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hgeom
  rw [norm_rankOne_eq, (hardyBasis G).orthonormal.norm_eq_one _, mul_one]
  exact norm_pow_apply_le Q φ₀ n

/-- Identification of the leading vector `φ₀ = X (hardyBasis G 1)` from the rank-one series
expansion in `lemeq1`. -/
theorem lemeq1_phi0 {χ₁ : PontryaginDual G} (hχ₁ : IsLeast (strictPosCone G) χ₁)
    {Q : NegHardySpace G →L[ℂ] NegHardySpace G} {φ₀ : NegHardySpace G}
    {X : HardySpace G →L[ℂ] NegHardySpace G}
    (hX : HasSum (fun n : ℕ ↦
      InnerProductSpace.rankOne ℂ ((Q ^ n) φ₀)
        (hardyBasis G (posCharOfLeast hχ₁ ^ n))) X) :
    φ₀ = X (hardyBasis G 1) := by
  have heval := hX.mapL (ContinuousLinearMap.apply ℂ (NegHardySpace G) (hardyBasis G 1))
  let f : ℕ → NegHardySpace G := fun n ↦
    InnerProductSpace.rankOne ℂ ((Q ^ n) φ₀)
      (hardyBasis G (posCharOfLeast hχ₁ ^ n)) (hardyBasis G 1)
  have hf0 : f 0 = φ₀ := by
    dsimp only [f]
    rw [pow_zero Q, one_apply_eq_self, pow_zero, rankOne_eq_smul_apply]
    have h11 : ⟪hardyBasis G 1, hardyBasis G 1⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, (hardyBasis G).orthonormal.norm_eq_one 1]
      norm_num
    rw [h11, one_smul]
  have hsingle : HasSum f φ₀ := by
    rw [← hf0]
    refine hasSum_single 0 fun n hn ↦ ?_
    dsimp only [f]
    rw [rankOne_eq_smul_apply,
      (hardyBasis G).orthonormal.inner_eq_zero (posCharOfLeast_pow_ne_one hχ₁ hn), zero_smul]
  exact hsingle.unique heval

private lemma lemeq1_mp {χ₁ : PontryaginDual G} (hχ₁ : IsLeast (strictPosCone G) χ₁)
    {Q : NegHardySpace G →L[ℂ] NegHardySpace G} (hQ : ‖Q‖ < 1)
    {X : HardySpace G →L[ℂ] NegHardySpace G}
    (hQX : Q ∘L X = X ∘L posShift (posCharOfLeast hχ₁)) :
    ∃ φ₀ : NegHardySpace G,
      HasSum (fun n : ℕ ↦
        InnerProductSpace.rankOne ℂ ((Q ^ n) φ₀)
          (hardyBasis G (posCharOfLeast hχ₁ ^ n))) X := by
  let χ₁Pos := posCharOfLeast hχ₁
  let φ₀ : NegHardySpace G := X (hardyBasis G 1)
  refine ⟨φ₀, ?_⟩
  have hnorm_sum := lemeq1_summable hχ₁ hQ φ₀
  obtain ⟨S, hS⟩ := Summable.of_norm hnorm_sum
  let 𝒯 := subcriticalIntertwiner hχ₁ Q
  let R₀ : HardySpace G →L[ℂ] NegHardySpace G :=
    InnerProductSpace.rankOne ℂ φ₀ (hardyBasis G 1)
  have hS_shift : HasSum (fun n : ℕ ↦ (𝒯 ^ (n + 1)) R₀) (𝒯 S) := by
    have hmap := hS.mapL 𝒯
    refine hmap.congr_fun fun n ↦ ?_
    dsimp only [𝒯, R₀]
    rw [← subcriticalIntertwiner_pow_rankOne hχ₁ Q φ₀ n, pow_succ', mul_apply_eq_comp]
  have hS_full : HasSum (fun n : ℕ ↦ (𝒯 ^ n) R₀) (R₀ + 𝒯 S) := by
    have h0 : (𝒯 ^ 0) R₀ = R₀ := by rw [pow_zero, one_apply_eq_self]
    have hz := HasSum.zero_add (f := fun n : ℕ ↦ (𝒯 ^ n) R₀) hS_shift
    rwa [h0] at hz
  have hS_orig : HasSum (fun n : ℕ ↦ (𝒯 ^ n) R₀) S := by
    refine hS.congr_fun fun n ↦ ?_
    dsimp only [𝒯, R₀]
    exact subcriticalIntertwiner_pow_rankOne hχ₁ Q φ₀ n
  have hS_eq : S - 𝒯 S = R₀ := sub_eq_iff_eq_add.mpr (hS_orig.unique hS_full)
  have hX_eq : X - 𝒯 X = R₀ := by
    have hcomm :
        𝒯 X = X ∘L (posShift χ₁Pos ∘L ContinuousLinearMap.adjoint (posShift χ₁Pos)) := by
      dsimp only [𝒯]
      rw [subcriticalIntertwiner_apply, ← ContinuousLinearMap.comp_assoc, hQX,
        ContinuousLinearMap.comp_assoc]
    rw [hcomm, show χ₁Pos = ⟨χ₁, (mem_positiveCone_iff G _).mpr
        (le_of_lt ((mem_strictPosCone_iff G _).mp hχ₁.1))⟩ from rfl,
      posShift_comp_adjoint_least hχ₁, ContinuousLinearMap.comp_sub,
      ContinuousLinearMap.comp_id]
    have hcomp_r1 :
        X ∘L InnerProductSpace.rankOne ℂ (hardyBasis G 1) (hardyBasis G 1) = R₀ := by
      rw [InnerProductSpace.comp_rankOne]
    rw [hcomp_r1, sub_sub_cancel]
  have hdiff : X - S = 𝒯 (X - S) := by
    have hsub : (X - 𝒯 X) - (S - 𝒯 S) = 0 := by rw [hX_eq, hS_eq, sub_self]
    rw [map_sub]
    exact sub_eq_zero.mp (by rw [← hsub]; abel)
  have hnorm_zero : ‖X - S‖ = 0 := by
    have hle : ‖X - S‖ ≤ ‖Q‖ * ‖X - S‖ := by
      calc ‖X - S‖ = ‖𝒯 (X - S)‖ := congrArg norm hdiff
        _ ≤ ‖Q‖ * ‖X - S‖ := norm_subcriticalIntertwiner_apply_le hχ₁ Q (X - S)
    have h1Q : 0 < 1 - ‖Q‖ := sub_pos.mpr hQ
    have hprod : (1 - ‖Q‖) * ‖X - S‖ ≤ 0 := by linarith
    exact le_antisymm (nonpos_of_mul_nonpos_right hprod h1Q) (norm_nonneg _)
  have hXS : X = S := sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)
  rwa [hXS]

private lemma lemeq1_mpr {χ₁ : PontryaginDual G} (hχ₁ : IsLeast (strictPosCone G) χ₁)
    {Q : NegHardySpace G →L[ℂ] NegHardySpace G}
    {X : HardySpace G →L[ℂ] NegHardySpace G} {φ₀ : NegHardySpace G}
    (hX : HasSum (fun n : ℕ ↦
      InnerProductSpace.rankOne ℂ ((Q ^ n) φ₀) (hardyBasis G (posCharOfLeast hχ₁ ^ n))) X) :
    Q ∘L X = X ∘L posShift (posCharOfLeast hχ₁) := by
  let χ₁Pos := posCharOfLeast hχ₁
  have hL : HasSum
      (fun n : ℕ ↦
        InnerProductSpace.rankOne ℂ ((Q ^ (n + 1)) φ₀) (hardyBasis G (χ₁Pos ^ n)))
      (Q ∘L X) := by
    have hmap := hX.mapL (ContinuousLinearMap.postcomp (HardySpace G) Q)
    refine hmap.congr_fun fun n ↦ ?_
    rw [ContinuousLinearMap.postcomp_apply, InnerProductSpace.comp_rankOne, pow_succ',
      mul_apply_eq_comp]
  have hR : HasSum
      (fun n : ℕ ↦
        InnerProductSpace.rankOne ℂ ((Q ^ n) φ₀) (hardyBasis G (χ₁Pos ^ n)) ∘L
          posShift χ₁Pos)
      (X ∘L posShift χ₁Pos) := by
    have hmap := hX.mapL (precompShift (posShift χ₁Pos))
    rw [precompShift_apply] at hmap
    refine hmap.congr_fun fun n ↦ ?_
    rw [precompShift_apply]
  have hg0 :
      InnerProductSpace.rankOne ℂ ((Q ^ 0) φ₀) (hardyBasis G (χ₁Pos ^ 0)) ∘L
        posShift χ₁Pos = 0 := by
    rw [pow_zero Q, one_apply_eq_self, pow_zero, InnerProductSpace.rankOne_comp,
      show χ₁Pos = ⟨χ₁, (mem_positiveCone_iff G _).mpr
        (le_of_lt ((mem_strictPosCone_iff G _).mp hχ₁.1))⟩ from rfl,
      adjoint_posShift_hardyBasis_one hχ₁, map_zero]
  have hg_succ (n : ℕ) :
      InnerProductSpace.rankOne ℂ ((Q ^ (n + 1)) φ₀) (hardyBasis G (χ₁Pos ^ (n + 1))) ∘L
          posShift χ₁Pos =
        InnerProductSpace.rankOne ℂ ((Q ^ (n + 1)) φ₀) (hardyBasis G (χ₁Pos ^ n)) := by
    rw [InnerProductSpace.rankOne_comp, pow_succ' χ₁Pos n,
      ← posShift_hardyBasis χ₁Pos (χ₁Pos ^ n),
      ← ContinuousLinearMap.comp_apply (ContinuousLinearMap.adjoint (posShift χ₁Pos))
        (posShift χ₁Pos),
      adjoint_posShift_comp_posShift χ₁Pos, ContinuousLinearMap.id_apply]
  have h0 : HasSum
      (fun n : ℕ ↦
        InnerProductSpace.rankOne ℂ ((Q ^ (n + 1)) φ₀) (hardyBasis G (χ₁Pos ^ (n + 1))) ∘L
          posShift χ₁Pos)
      (Q ∘L X) :=
    hL.congr_fun fun n ↦ hg_succ n
  have hz := HasSum.zero_add
    (f := fun n : ℕ ↦
      InnerProductSpace.rankOne ℂ ((Q ^ n) φ₀) (hardyBasis G (χ₁Pos ^ n)) ∘L posShift χ₁Pos)
    h0
  rw [hg0, zero_add] at hz
  exact hz.unique hR

/-- **Lemma 3.4 (`lemeq1`)**: for `‖Q‖ < 1`, an operator `X : HardySpace G →L[ℂ] NegHardySpace G`
satisfies `Q ∘L X = X ∘L posShift (posCharOfLeast hχ₁)` iff it is the operator-norm sum
`∑' n, rankOne ℂ ((Q ^ n) φ₀) (hardyBasis G (posCharOfLeast hχ₁ ^ n))` for some `φ₀`. -/
theorem lemeq1 {χ₁ : PontryaginDual G} (hχ₁ : IsLeast (strictPosCone G) χ₁)
    {Q : NegHardySpace G →L[ℂ] NegHardySpace G} (hQ : ‖Q‖ < 1)
    (X : HardySpace G →L[ℂ] NegHardySpace G) :
    Q ∘L X = X ∘L posShift (posCharOfLeast hχ₁) ↔
      ∃ φ₀ : NegHardySpace G,
        HasSum (fun n : ℕ ↦
          InnerProductSpace.rankOne ℂ ((Q ^ n) φ₀)
            (hardyBasis G (posCharOfLeast hχ₁ ^ n))) X :=
  ⟨lemeq1_mp hχ₁ hQ, fun ⟨_, hX⟩ ↦ lemeq1_mpr hχ₁ hX⟩

end LemmaEq1

/-! ### 4. Subcritical Semicharacter, Series Operator, and Theorem `thm3` -/

section Theorem3

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [LinearOrder (PontryaginDual G)]
  [IsOrderedMonoid (PontryaginDual G)]

/-- Canonical subcritical generalized semicharacter on `positiveCone G` sending `χ₁Pos ^ n` to
`q ^ n` and all characters outside `{χ₁Pos ^ n | n : ℕ}` to `0`. -/
def subcriticalSemiChar (χ₁Pos : positiveCone G) (q : ℂ) (χ : positiveCone G) : ℂ :=
  let _ := Classical.propDecidable (∃ n : ℕ, χ₁Pos ^ n = χ)
  if h : ∃ n : ℕ, χ₁Pos ^ n = χ then q ^ h.choose else 0

/-- Definitional unfolding of `subcriticalSemiChar`. -/
theorem subcriticalSemiChar_def (χ₁Pos : positiveCone G) (q : ℂ) (χ : positiveCone G) :
    subcriticalSemiChar χ₁Pos q χ =
      let _ := Classical.propDecidable (∃ n : ℕ, χ₁Pos ^ n = χ)
      if h : ∃ n : ℕ, χ₁Pos ^ n = χ then q ^ h.choose else 0 := by
  rfl

/-- Evaluation of `subcriticalSemiChar χ₁Pos q` on powers `χ₁Pos ^ n` whenever `1 < χ₁Pos.1`. -/
@[simp]
theorem subcriticalSemiChar_pow {χ₁Pos : positiveCone G} (hχ₁ : 1 < χ₁Pos.1) (q : ℂ)
    (n : ℕ) : subcriticalSemiChar χ₁Pos q (χ₁Pos ^ n) = q ^ n := by
  classical
  rw [subcriticalSemiChar_def]
  have hex : ∃ m : ℕ, χ₁Pos ^ m = χ₁Pos ^ n := ⟨n, rfl⟩
  rw [dite_eq_left hex]
  have hcoe : χ₁Pos.1 ^ hex.choose = χ₁Pos.1 ^ n := by
    simpa only [SubmonoidClass.coe_pow] using congrArg Subtype.val hex.choose_spec
  rw [(pow_strictMono_of_one_lt hχ₁).injective hcoe]

/-- On `1 = χ₁Pos ^ 0`, `subcriticalSemiChar` evaluates to `1` (even when `q = 0`). -/
@[simp]
theorem subcriticalSemiChar_one {χ₁Pos : positiveCone G} (hχ₁ : 1 < χ₁Pos.1) (q : ℂ) :
    subcriticalSemiChar χ₁Pos q 1 = 1 := by
  simpa only [pow_zero] using subcriticalSemiChar_pow hχ₁ q 0

/-- Outside the powers `{χ₁Pos.1 ^ n | n : ℕ}`, `subcriticalSemiChar` vanishes. -/
theorem subcriticalSemiChar_eq_zero (χ₁Pos : positiveCone G) (q : ℂ) {χ : positiveCone G}
    (hχ : χ.1 ∉ Set.range (fun n : ℕ ↦ χ₁Pos.1 ^ n)) :
    subcriticalSemiChar χ₁Pos q χ = 0 := by
  classical
  rw [subcriticalSemiChar_def]
  have hnot : ¬ ∃ n : ℕ, χ₁Pos ^ n = χ := fun ⟨n, hn⟩ ↦
    hχ ⟨n, by simpa only [SubmonoidClass.coe_pow] using congrArg Subtype.val hn⟩
  exact dite_eq_right hnot

/-- When `χ₁` is the least strictly positive character,
`subcriticalSemiChar (posCharOfLeast hχ₁) q` is a generalized semicharacter on `positiveCone G`
for every `q : ℂ` (including `q = 0`). -/
theorem isSemiCharacter_subcriticalSemiChar {χ₁ : PontryaginDual G}
    (hχ₁ : IsLeast (strictPosCone G) χ₁) (q : ℂ) :
    IsSemiCharacter (subcriticalSemiChar (posCharOfLeast hχ₁) q) := by
  let χ₁Pos := posCharOfLeast hχ₁
  have h1lt : 1 < χ₁Pos.1 := one_lt_of_isLeast hχ₁
  refine (isSemiCharacter_iff _).mpr ⟨subcriticalSemiChar_one h1lt q, fun χ ψ ↦ ?_⟩
  by_cases hχ : χ.1 ∈ Set.range (fun n : ℕ ↦ χ₁ ^ n)
  · obtain ⟨m, hm⟩ := hχ
    have hχeq : χ = χ₁Pos ^ m := by
      refine Subtype.ext ?_
      dsimp only [χ₁Pos]
      rw [SubmonoidClass.coe_pow, coe_posCharOfLeast]
      exact hm.symm
    by_cases hψ : ψ.1 ∈ Set.range (fun n : ℕ ↦ χ₁ ^ n)
    · obtain ⟨n, hn⟩ := hψ
      have hψeq : ψ = χ₁Pos ^ n := by
        refine Subtype.ext ?_
        dsimp only [χ₁Pos]
        rw [SubmonoidClass.coe_pow, coe_posCharOfLeast]
        exact hn.symm
      rw [hχeq, hψeq, ← pow_add, subcriticalSemiChar_pow h1lt, subcriticalSemiChar_pow h1lt,
        subcriticalSemiChar_pow h1lt, pow_add]
    · have hid : (χ * ψ).1 ∉ Set.range (fun k : ℕ ↦ χ₁ ^ k) :=
        (positiveCone_sdiff_powers_isIdeal hχ₁ hψ).2 χ
      rw [subcriticalSemiChar_eq_zero χ₁Pos q hid, subcriticalSemiChar_eq_zero χ₁Pos q hψ,
        mul_zero]
  · have hid : (χ * ψ).1 ∉ Set.range (fun k : ℕ ↦ χ₁ ^ k) := by
      rw [mul_comm]
      exact (positiveCone_sdiff_powers_isIdeal hχ₁ hχ).2 ψ
    rw [subcriticalSemiChar_eq_zero χ₁Pos q hid, subcriticalSemiChar_eq_zero χ₁Pos q hχ,
      zero_mul]

section OperatorAndMainTheorems

variable [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- The rank-one series operator `∑' n, q ^ n • rankOne ℂ (φ n) (hardyBasis G (χ₁Pos ^ n))`. -/
def subcriticalOperator (χ₁Pos : positiveCone G) (q : ℂ) (φ : ℕ → NegHardySpace G) :
    HardySpace G →L[ℂ] NegHardySpace G :=
  ∑' n : ℕ, q ^ n • InnerProductSpace.rankOne ℂ (φ n) (hardyBasis G (χ₁Pos ^ n))

/-- Definitional unfolding of `subcriticalOperator`. -/
theorem subcriticalOperator_def (χ₁Pos : positiveCone G) (q : ℂ) (φ : ℕ → NegHardySpace G) :
    subcriticalOperator χ₁Pos q φ =
      ∑' n : ℕ, q ^ n • InnerProductSpace.rankOne ℂ (φ n) (hardyBasis G (χ₁Pos ^ n)) := by
  rfl

/-- Norm summability of the series defining `subcriticalOperator` when `‖q‖ < 1` and `φ` is
uniformly bounded. -/
theorem summable_norm_subcriticalOperator (χ₁Pos : positiveCone G) {q : ℂ} (hq1 : ‖q‖ < 1)
    {φ : ℕ → NegHardySpace G} {M : ℝ} (hM : ∀ n : ℕ, ‖φ n‖ ≤ M) :
    Summable (fun n : ℕ ↦
      ‖q ^ n • InnerProductSpace.rankOne ℂ (φ n) (hardyBasis G (χ₁Pos ^ n))‖) := by
  have hgeom : Summable (fun n : ℕ ↦ ‖q‖ ^ n * M) :=
    (summable_geometric_of_lt_one (norm_nonneg q) hq1).mul_right M
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hgeom
  rw [norm_smul, norm_pow, norm_rankOne_eq, (hardyBasis G).orthonormal.norm_eq_one _, mul_one]
  exact mul_le_mul_of_nonneg_left (hM n) (pow_nonneg (norm_nonneg q) n)

/-- Operator-norm `HasSum` for `subcriticalOperator` when `‖q‖ < 1` and `φ` is uniformly
bounded. -/
theorem hasSum_subcriticalOperator (χ₁Pos : positiveCone G) {q : ℂ} (hq1 : ‖q‖ < 1)
    {φ : ℕ → NegHardySpace G} {M : ℝ} (hM : ∀ n : ℕ, ‖φ n‖ ≤ M) :
    HasSum
      (fun n : ℕ ↦ q ^ n • InnerProductSpace.rankOne ℂ (φ n) (hardyBasis G (χ₁Pos ^ n)))
      (subcriticalOperator χ₁Pos q φ) :=
  (Summable.of_norm (summable_norm_subcriticalOperator χ₁Pos hq1 hM)).hasSum

/-- Common properties of any operator `A` represented by the norm-convergent rank-one series
`∑' n, q ^ n • rankOne ℂ (φ n) (hardyBasis G (χ₁Pos ^ n))`: vanishing on
`(hardySpanLeast χ₁Pos)ᗮ`, nuclearity in `TauCeti.nuclearOperators`, and `‖A‖ ≤ M / (1 - ‖q‖)`. -/
private lemma thm3_common_of_hasSum (χ₁Pos : positiveCone G) {q : ℂ} (hq1 : ‖q‖ < 1)
    {φ : ℕ → NegHardySpace G} {M : ℝ} (hM : ∀ n : ℕ, ‖φ n‖ ≤ M)
    {A : HardySpace G →L[ℂ] NegHardySpace G}
    (hA : HasSum
      (fun n : ℕ ↦ q ^ n • InnerProductSpace.rankOne ℂ (φ n) (hardyBasis G (χ₁Pos ^ n))) A) :
    (∀ f ∈ (hardySpanLeast χ₁Pos)ᗮ, A f = 0) ∧
      A ∈ TauCeti.nuclearOperators ℂ (HardySpace G) (NegHardySpace G) ∧
      ‖A‖ ≤ M / (1 - ‖q‖) := by
  refine ⟨?_, ?_, ?_⟩
  · intro f hf
    rw [mem_hardySpanLeast_orthogonal_iff] at hf
    have heval := hA.mapL (ContinuousLinearMap.apply ℂ (NegHardySpace G) f)
    have hzero : HasSum
        (fun n : ℕ ↦
          (ContinuousLinearMap.apply ℂ (NegHardySpace G) f)
            (q ^ n • InnerProductSpace.rankOne ℂ (φ n) (hardyBasis G (χ₁Pos ^ n))))
        0 := by
      refine (hasSum_zero (α := NegHardySpace G)).congr_fun fun n ↦ ?_
      simp [hf n]
    exact heval.unique hzero
  · rw [TauCeti.mem_nuclearOperators_iff_exists_hasSum]
    refine ⟨fun n ↦ innerSL ℂ (hardyBasis G (χ₁Pos ^ n)), fun n ↦ q ^ n • φ n, ?_, fun x ↦ ?_⟩
    · have hgeom : Summable (fun n : ℕ ↦ ‖q‖ ^ n * M) :=
        (summable_geometric_of_lt_one (norm_nonneg q) hq1).mul_right M
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hgeom
      rw [innerSL_apply_norm, (hardyBasis G).orthonormal.norm_eq_one _, one_mul, norm_smul,
        norm_pow]
      exact mul_le_mul_of_nonneg_left (hM n) (pow_nonneg (norm_nonneg q) n)
    · have heval := hA.mapL (ContinuousLinearMap.apply ℂ (NegHardySpace G) x)
      refine heval.congr_fun fun n ↦ ?_
      simp only [ContinuousLinearMap.apply_apply, smul_apply, rankOne_eq_smul_apply,
        coe_innerSL_apply]
      rw [smul_comm]
  · have hnorm_sum := summable_norm_subcriticalOperator χ₁Pos hq1 hM
    rw [← hA.tsum_eq]
    calc ‖∑' n : ℕ, q ^ n • InnerProductSpace.rankOne ℂ (φ n) (hardyBasis G (χ₁Pos ^ n))‖
        ≤ ∑' n : ℕ, ‖q ^ n • InnerProductSpace.rankOne ℂ (φ n) (hardyBasis G (χ₁Pos ^ n))‖ :=
          norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' n : ℕ, ‖q‖ ^ n * M := by
          refine hnorm_sum.tsum_le_tsum (fun n ↦ ?_)
            ((summable_geometric_of_lt_one (norm_nonneg q) hq1).mul_right M)
          rw [norm_smul, norm_pow, norm_rankOne_eq, (hardyBasis G).orthonormal.norm_eq_one _,
            mul_one]
          exact mul_le_mul_of_nonneg_left (hM n) (pow_nonneg (norm_nonneg q) n)
      _ = (∑' n : ℕ, ‖q‖ ^ n) * M := tsum_mul_right
      _ = M / (1 - ‖q‖) := by
          rw [tsum_geometric_of_lt_one (norm_nonneg q) hq1, mul_comm, div_eq_mul_inv]

/-- Evaluation of any operator represented by the subcritical rank-one series on the cyclic
basis vectors `hardyBasis G (posCharOfLeast hχ₁ ^ k)`. -/
theorem apply_hardyBasis_pow_of_hasSum {χ₁ : PontryaginDual G}
    (hχ₁ : IsLeast (strictPosCone G) χ₁) {q : ℂ} {φ : ℕ → NegHardySpace G}
    {A : HardySpace G →L[ℂ] NegHardySpace G}
    (hA : HasSum
      (fun n : ℕ ↦
        q ^ n • InnerProductSpace.rankOne ℂ (φ n) (hardyBasis G (posCharOfLeast hχ₁ ^ n)))
      A)
    (k : ℕ) :
    A (hardyBasis G (posCharOfLeast hχ₁ ^ k)) = q ^ k • φ k := by
  let χ₁Pos := posCharOfLeast hχ₁
  have heval := hA.mapL
    (ContinuousLinearMap.apply ℂ (NegHardySpace G) (hardyBasis G (χ₁Pos ^ k)))
  dsimp only [χ₁Pos] at heval
  let f : ℕ → NegHardySpace G := fun n ↦
    (ContinuousLinearMap.apply ℂ (NegHardySpace G) (hardyBasis G (posCharOfLeast hχ₁ ^ k)))
      (q ^ n • InnerProductSpace.rankOne ℂ (φ n) (hardyBasis G (posCharOfLeast hχ₁ ^ n)))
  have hkk : f k = q ^ k • φ k := by
    dsimp only [f]
    rw [ContinuousLinearMap.apply_apply, smul_apply, rankOne_eq_smul_apply]
    have hinner :
        ⟪hardyBasis G (posCharOfLeast hχ₁ ^ k), hardyBasis G (posCharOfLeast hχ₁ ^ k)⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, (hardyBasis G).orthonormal.norm_eq_one _]
      norm_num
    rw [hinner, one_smul]
  have hsingle : HasSum f (q ^ k • φ k) := by
    rw [← hkk]
    refine hasSum_single k fun n hn ↦ ?_
    dsimp only [f]
    rw [ContinuousLinearMap.apply_apply, smul_apply, rankOne_eq_smul_apply]
    have hne : posCharOfLeast hχ₁ ^ n ≠ posCharOfLeast hχ₁ ^ k :=
      fun h ↦ hn (posCharOfLeast_pow_injective hχ₁ h)
    rw [(hardyBasis G).orthonormal.inner_eq_zero hne, zero_smul, smul_zero]
  exact heval.unique hsingle

/-- **Theorem 3.5 (`thm3`, necessity)**: if `A` is a bounded `μ`-Hankel operator with
`IsSemiCharacter μ` and `q := μ (posCharOfLeast hχ₁)` satisfies `0 < ‖q‖ < 1`, then setting
`φ n := ((negShift (posCharOfLeast hχ₁)).adjoint ^ n) (A (hardyBasis G 1))` yields a
norm-convergent rank-one series for `A` with `‖φ n‖ ≤ ‖φ 0‖`, Fourier coefficients
`⟪negHardyBasis G ξ, φ n⟫_ℂ = a (posConeMulStrict (posCharOfLeast hχ₁ ^ n) ξ)`, vanishing on
`(hardySpanLeast (posCharOfLeast hχ₁))ᗮ`, nuclearity, and `‖A‖ ≤ ‖φ 0‖ / (1 - ‖q‖)`. -/
theorem thm3_necessity {μ : positiveCone G → ℂ} (hμ : IsSemiCharacter μ)
    {χ₁ : PontryaginDual G} (hχ₁ : IsLeast (strictPosCone G) χ₁)
    {a : {ξ : PontryaginDual G // 1 < ξ} → ℂ} {A : HardySpace G →L[ℂ] NegHardySpace G}
    (hA : IsMuHankel μ a A)
    (_hq0 : 0 < ‖μ (posCharOfLeast hχ₁)‖) (hq1 : ‖μ (posCharOfLeast hχ₁)‖ < 1) :
    let q : ℂ := μ (posCharOfLeast hχ₁)
    let φ : ℕ → NegHardySpace G :=
      fun n ↦ (ContinuousLinearMap.adjoint (negShift (posCharOfLeast hχ₁)) ^ n)
        (A (hardyBasis G 1))
    HasSum
        (fun n : ℕ ↦
          q ^ n • InnerProductSpace.rankOne ℂ (φ n) (hardyBasis G (posCharOfLeast hχ₁ ^ n)))
        A ∧
      (∀ n : ℕ, ‖φ n‖ ≤ ‖φ 0‖) ∧
      (∀ (n : ℕ) (ξ : {ξ : PontryaginDual G // 1 < ξ}),
        ⟪negHardyBasis G ξ, φ n⟫_ℂ = a (posConeMulStrict (posCharOfLeast hχ₁ ^ n) ξ)) ∧
      (∀ f ∈ (hardySpanLeast (posCharOfLeast hχ₁))ᗮ, A f = 0) ∧
      A ∈ TauCeti.nuclearOperators ℂ (HardySpace G) (NegHardySpace G) ∧
      ‖A‖ ≤ ‖φ 0‖ / (1 - ‖q‖) := by
  let χ₁Pos : positiveCone G := posCharOfLeast hχ₁
  let q : ℂ := μ χ₁Pos
  let T : NegHardySpace G →L[ℂ] NegHardySpace G := ContinuousLinearMap.adjoint (negShift χ₁Pos)
  let φ : ℕ → NegHardySpace G := fun n ↦ (T ^ n) (A (hardyBasis G 1))
  let Q : NegHardySpace G →L[ℂ] NegHardySpace G := q • T
  have hQ_norm : ‖Q‖ < 1 := by
    calc ‖Q‖ = ‖q‖ * ‖T‖ := norm_smul q T
      _ ≤ ‖q‖ * 1 := by gcongr; exact opNorm_negShift_adjoint_le χ₁Pos
      _ = ‖q‖ := mul_one _
      _ < 1 := hq1
  have hQA : Q ∘L A = A ∘L posShift χ₁Pos := by
    refine (hardyBasis G).ext_inner_apply (negHardyBasis G) fun ξ ψ ↦ ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, posShift_hardyBasis,
      (isMuHankel_iff μ a A).mp hA (χ₁Pos * ψ) ξ, hμ.map_mul]
    change ⟪negHardyBasis G ξ, q • T (A (hardyBasis G ψ))⟫_ℂ = _
    rw [inner_smul_right, show T = ContinuousLinearMap.adjoint (negShift χ₁Pos) from rfl,
      ContinuousLinearMap.adjoint_inner_right, negShift_negHardyBasis]
    let ξ' : {ζ : PontryaginDual G // 1 < ζ} := ⟨χ₁Pos.1 * ξ.1,
      lt_of_lt_of_le ξ.2 (le_mul_of_one_le_left' ((mem_positiveCone_iff G _).mp χ₁Pos.2))⟩
    change q * ⟪negHardyBasis G ξ', A (hardyBasis G ψ)⟫_ℂ = _
    rw [(isMuHankel_iff μ a A).mp hA ψ ξ']
    have hmul : posConeMulStrict (χ₁Pos * ψ) ξ = posConeMulStrict ψ ξ' := by
      refine Subtype.ext ?_
      simp only [coe_posConeMulStrict, Submonoid.coe_mul, ξ']
      rw [mul_assoc, mul_left_comm]
    rw [hmul]
    ring
  obtain ⟨φ₀, hsum₀⟩ := (lemeq1 hχ₁ hQ_norm A).mp hQA
  have hφ₀ : φ₀ = A (hardyBasis G 1) := lemeq1_phi0 hχ₁ hsum₀
  have hQpow (n : ℕ) : (Q ^ n) φ₀ = q ^ n • φ n := by
    induction n with
    | zero =>
      simp [φ, hφ₀]
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih]
      change q • T (q ^ n • φ n) = q ^ (n + 1) • (T ^ (n + 1)) (A (hardyBasis G 1))
      rw [map_smul, smul_smul, ← pow_succ' q n, ← mul_apply_eq_comp T (T ^ n), ← pow_succ' T n]
  have hsum : HasSum
      (fun n : ℕ ↦ q ^ n • InnerProductSpace.rankOne ℂ (φ n) (hardyBasis G (χ₁Pos ^ n))) A := by
    dsimp only [χ₁Pos]
    refine hsum₀.congr_fun fun n ↦ ?_
    rw [hQpow n, map_smul, smul_apply]
  have hnorm : ∀ n : ℕ, ‖φ n‖ ≤ ‖φ 0‖ := fun n ↦ by
    have h0 : φ 0 = A (hardyBasis G 1) := by simp [φ]
    rw [h0]
    induction n with
    | zero =>
      simp [φ]
    | succ n ih =>
      have hsucc : φ (n + 1) = T (φ n) := by
        dsimp [φ]
        rw [pow_succ', mul_apply_eq_comp]
      rw [hsucc]
      calc ‖T (φ n)‖ ≤ ‖T‖ * ‖φ n‖ := T.le_opNorm _
        _ ≤ 1 * ‖A (hardyBasis G 1)‖ :=
            mul_le_mul (opNorm_negShift_adjoint_le χ₁Pos) ih (norm_nonneg _) zero_le_one
        _ = ‖A (hardyBasis G 1)‖ := one_mul _
  have hcoeff : ∀ (n : ℕ) (ξ : {ξ : PontryaginDual G // 1 < ξ}),
      ⟪negHardyBasis G ξ, φ n⟫_ℂ = a (posConeMulStrict (χ₁Pos ^ n) ξ) := by
    intro n
    induction n with
    | zero =>
      intro ξ
      have h0 : φ 0 = A (hardyBasis G 1) := by simp [φ]
      rw [h0, pow_zero, (isMuHankel_iff μ a A).mp hA 1 ξ, hμ.map_one, one_mul]
    | succ n ih =>
      intro ξ
      have hsucc : φ (n + 1) = T (φ n) := by
        dsimp [φ]
        rw [pow_succ', mul_apply_eq_comp]
      rw [hsucc, show T = ContinuousLinearMap.adjoint (negShift χ₁Pos) from rfl,
        ContinuousLinearMap.adjoint_inner_right, negShift_negHardyBasis]
      let ξ' : {ζ : PontryaginDual G // 1 < ζ} := ⟨χ₁Pos.1 * ξ.1,
        lt_of_lt_of_le ξ.2 (le_mul_of_one_le_left' ((mem_positiveCone_iff G _).mp χ₁Pos.2))⟩
      change ⟪negHardyBasis G ξ', φ n⟫_ℂ = _
      rw [ih ξ']
      congr 1
      ext
      simp only [coe_posConeMulStrict, SubmonoidClass.coe_pow, ξ']
      rw [pow_succ, mul_assoc]
  obtain ⟨hker, hnuc, hbd⟩ := thm3_common_of_hasSum χ₁Pos hq1 hnorm hsum
  exact ⟨hsum, hnorm, hcoeff, hker, hnuc, hbd⟩

/-- **Theorem 3.5 (`thm3`, sufficiency for any series sum)**: given any `A` satisfying the
norm-convergent rank-one series with `‖q‖ < 1`, uniform bound `‖φ n‖ ≤ M`, and Fourier condition
`ha`, `A` is a nuclear `(subcriticalSemiChar (posCharOfLeast hχ₁) q)`-Hankel operator with symbol
`a`, vanishes on `(hardySpanLeast (posCharOfLeast hχ₁))ᗮ`, and satisfies
`‖A‖ ≤ M / (1 - ‖q‖)`. -/
theorem thm3_sufficiency_of_hasSum {χ₁ : PontryaginDual G}
    (hχ₁ : IsLeast (strictPosCone G) χ₁) {q : ℂ} (hq1 : ‖q‖ < 1) {φ : ℕ → NegHardySpace G}
    {M : ℝ} (hM : ∀ n : ℕ, ‖φ n‖ ≤ M) {a : {ξ : PontryaginDual G // 1 < ξ} → ℂ}
    (ha : ∀ (n : ℕ) (ξ : {ξ : PontryaginDual G // 1 < ξ}),
      ⟪negHardyBasis G ξ, φ n⟫_ℂ = a (posConeMulStrict (posCharOfLeast hχ₁ ^ n) ξ))
    {A : HardySpace G →L[ℂ] NegHardySpace G}
    (hA : HasSum
      (fun n : ℕ ↦
        q ^ n • InnerProductSpace.rankOne ℂ (φ n) (hardyBasis G (posCharOfLeast hχ₁ ^ n)))
      A) :
    let χ₁Pos : positiveCone G := posCharOfLeast hχ₁
    let μ : positiveCone G → ℂ := subcriticalSemiChar χ₁Pos q
    IsSemiCharacter μ ∧
      IsMuHankel μ a A ∧
      (∀ f ∈ (hardySpanLeast χ₁Pos)ᗮ, A f = 0) ∧
      A ∈ TauCeti.nuclearOperators ℂ (HardySpace G) (NegHardySpace G) ∧
      ‖A‖ ≤ M / (1 - ‖q‖) := by
  let χ₁Pos : positiveCone G := posCharOfLeast hχ₁
  let μ : positiveCone G → ℂ := subcriticalSemiChar χ₁Pos q
  have hμ : IsSemiCharacter μ := isSemiCharacter_subcriticalSemiChar hχ₁ q
  have hhank : IsMuHankel μ a A := by
    rw [isMuHankel_iff]
    intro χ ξ
    by_cases hχ : χ.1 ∈ Set.range (fun n : ℕ ↦ χ₁ ^ n)
    · obtain ⟨k, hk⟩ := hχ
      have hχeq : χ = χ₁Pos ^ k := by
        refine Subtype.ext ?_
        dsimp only [χ₁Pos]
        rw [SubmonoidClass.coe_pow, coe_posCharOfLeast]
        exact hk.symm
      rw [hχeq, apply_hardyBasis_pow_of_hasSum hχ₁ hA k, inner_smul_right, ha k ξ]
      dsimp only [μ]
      rw [subcriticalSemiChar_pow (one_lt_of_isLeast hχ₁) q k]
    · have horth : hardyBasis G χ ∈ (hardySpanLeast χ₁Pos)ᗮ := by
        rw [mem_hardySpanLeast_orthogonal_iff]
        intro n
        have hne : χ₁Pos ^ n ≠ χ := fun heq ↦ hχ ⟨n, by
          have h1 : (χ₁Pos : PontryaginDual G) ^ n = χ.1 := by
            simpa only [SubmonoidClass.coe_pow] using congrArg Subtype.val heq
          dsimp only [χ₁Pos] at h1
          rwa [coe_posCharOfLeast] at h1⟩
        exact (hardyBasis G).orthonormal.inner_eq_zero hne
      obtain ⟨hker, -, -⟩ := thm3_common_of_hasSum χ₁Pos hq1 hM hA
      rw [hker _ horth, inner_zero_right]
      dsimp only [μ]
      rw [subcriticalSemiChar_eq_zero χ₁Pos q hχ, zero_mul]
  obtain ⟨hker, hnuc, hbd⟩ := thm3_common_of_hasSum χ₁Pos hq1 hM hA
  exact ⟨hμ, hhank, hker, hnuc, hbd⟩

/-- **Theorem 3.5 (`thm3`, sufficiency)**: for any `‖q‖ < 1` (including `q = 0`), uniformly
bounded sequence `φ : ℕ → NegHardySpace G`, and `a` satisfying
`⟪negHardyBasis G ξ, φ n⟫_ℂ = a (posConeMulStrict (posCharOfLeast hχ₁ ^ n) ξ)`, the series
operator `A := subcriticalOperator (posCharOfLeast hχ₁) q φ` converges in operator norm, defines
a nuclear `(subcriticalSemiChar (posCharOfLeast hχ₁) q)`-Hankel operator with symbol `a`,
vanishes on `(hardySpanLeast (posCharOfLeast hχ₁))ᗮ`, and satisfies `‖A‖ ≤ M / (1 - ‖q‖)`. -/
theorem thm3_sufficiency {χ₁ : PontryaginDual G} (hχ₁ : IsLeast (strictPosCone G) χ₁)
    {q : ℂ} (hq1 : ‖q‖ < 1) {φ : ℕ → NegHardySpace G} {M : ℝ} (hM : ∀ n : ℕ, ‖φ n‖ ≤ M)
    {a : {ξ : PontryaginDual G // 1 < ξ} → ℂ}
    (ha : ∀ (n : ℕ) (ξ : {ξ : PontryaginDual G // 1 < ξ}),
      ⟪negHardyBasis G ξ, φ n⟫_ℂ = a (posConeMulStrict (posCharOfLeast hχ₁ ^ n) ξ)) :
    let χ₁Pos : positiveCone G := posCharOfLeast hχ₁
    let μ : positiveCone G → ℂ := subcriticalSemiChar χ₁Pos q
    let A : HardySpace G →L[ℂ] NegHardySpace G := subcriticalOperator χ₁Pos q φ
    HasSum
        (fun n : ℕ ↦ q ^ n • InnerProductSpace.rankOne ℂ (φ n) (hardyBasis G (χ₁Pos ^ n)))
        A ∧
      IsSemiCharacter μ ∧
      IsMuHankel μ a A ∧
      (∀ f ∈ (hardySpanLeast χ₁Pos)ᗮ, A f = 0) ∧
      A ∈ TauCeti.nuclearOperators ℂ (HardySpace G) (NegHardySpace G) ∧
      ‖A‖ ≤ M / (1 - ‖q‖) := by
  have hsum := hasSum_subcriticalOperator (posCharOfLeast hχ₁) hq1 hM
  obtain ⟨hμ, hhank, hker, hnuc, hbd⟩ := thm3_sufficiency_of_hasSum hχ₁ hq1 hM ha hsum
  exact ⟨hsum, hμ, hhank, hker, hnuc, hbd⟩

end OperatorAndMainTheorems

end Theorem3

end Papers.arxiv_2208_06215
