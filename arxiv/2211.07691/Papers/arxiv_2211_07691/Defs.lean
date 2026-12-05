module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashanth Amireddy, Ankit Garg, Neeraj
   Kayal, Chandan Saha, Bhargav Thankey, "Low-depth arithmetic circuit lower bounds via shifted
   partials", arXiv:2211.07691, https://arxiv.org/abs/2211.07691. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Arithmetic.SigmaPi
public import CslibFrontier.Computability.Circuit.Arithmetic.SPCircuit
public import CslibFrontier.Computability.Circuit.Arithmetic.WordPolynomial
public import CslibFrontier.Foundations.Data.MvPolynomial.LinearSubstitution
public import CslibFrontier.Foundations.Data.MvPolynomial.PartialDerivatives
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Core Definitions for Low-Depth Arithmetic Circuit Lower Bounds via Shifted Partials

Core definitions and basic API for `arXiv:2211.07691` (*Low-depth arithmetic circuit lower bounds
via shifted partials* by Prashanth Amireddy, Ankit Garg, Neeraj Kayal, Chandan Saha, and Bhargav
Thankey), reusing canonical arithmetic circuit/formula, iterated partial derivative, linear
substitution, iterated matrix multiplication, and word polynomial carriers from `Mathlib` and
`CslibFrontier`.

## Main definitions

- `Papers.arxiv_2211_07691.monomialCount`: `M(a, b) = Nat.choose (a + b - 1) b`.
- `Papers.arxiv_2211_07691.approxFactor`: multiplicative approximation `a ≈_c b`.
- `Papers.arxiv_2211_07691.residue`: the residue `residue_k(d₁, …, dₜ)` of a degree sequence
  (`sec_prelim.tex:19-25`).
- `Papers.arxiv_2211_07691.pderivMultiset`: order-independent iterated partial derivative
  `∂_X P` indexed by a multiset `X : Multiset σ`.
- `Papers.arxiv_2211_07691.shiftedPartialDim`, `Papers.arxiv_2211_07691.affineProjPartialDim`,
  and `Papers.arxiv_2211_07691.skewedPartialDim`: the complexity measures `SP_{k, ℓ}`,
  `APP_{k, n₀}`, and `SkewP_{y, k}` (`sec_prelim.tex:106-112`, `app_prelim.tex:73`).
- `Papers.arxiv_2211_07691.IsHomogeneousFormula`, `Papers.arxiv_2211_07691.BinTree`,
  `Papers.arxiv_2211_07691.BinTree.canon`, `Papers.arxiv_2211_07691.parseTrees`, and
  `Papers.arxiv_2211_07691.IsUPTFormula`: homogeneous formulas, binary trees, canonical parse
  trees, and unique-parse-tree (UPT) formulas (`sec_prelim.tex:146-276`, `app_prelim.tex:27-51`).
- `Papers.arxiv_2211_07691.nwPoly` and `Papers.arxiv_2211_07691.stitchedNWPoly`: the
  Nisan-Wigderson design polynomial `NW_{q, d, k}` (`sec_prelim.tex:312-314`) and its stitched
  family (`sec_upt_lb.tex:215-217`).
-/

public section

namespace Papers.arxiv_2211_07691

open MvPolynomial Cslib.Circuits.Arithmetic

/-! ### Basic notation, monomial counts, and residue -/

/-- `M(a, b) = (a + b - 1).choose b`, the number of degree-`b` monic monomials in `a` variables
(Section 2.1, `sec_prelim.tex:32`). Equal to `Nat.multichoose a b`. -/
def monomialCount (a b : ℕ) : ℕ :=
  Nat.multichoose a b

/-- `monomialCount a b` equals `(a + b - 1).choose b`. -/
theorem monomialCount_eq_choose (a b : ℕ) :
    monomialCount a b = (a + b - 1).choose b := by
  exact Nat.multichoose_eq a b

@[simp]
theorem monomialCount_zero_right (a : ℕ) : monomialCount a 0 = 1 := by
  exact Nat.multichoose_zero_right a

@[simp]
theorem monomialCount_one_right (a : ℕ) : monomialCount a 1 = a := by
  exact Nat.multichoose_one_right a

@[simp]
theorem monomialCount_one_left (b : ℕ) : monomialCount 1 b = 1 := by
  exact Nat.multichoose_one b

theorem monomialCount_pos {a : ℕ} (ha : 0 < a) (b : ℕ) : 0 < monomialCount a b := by
  rw [monomialCount_eq_choose]
  exact Nat.choose_pos (by omega)

theorem monomialCount_mono_left {a₁ a₂ : ℕ} (h : a₁ ≤ a₂) (b : ℕ) :
    monomialCount a₁ b ≤ monomialCount a₂ b := by
  rw [monomialCount_eq_choose, monomialCount_eq_choose]
  exact Nat.choose_le_choose b (by omega)

/-- `a ≈_c b` means `a ∈ [b / c, b]` (`sec_prelim.tex:13`). -/
def approxFactor (c a b : ℝ) : Prop :=
  b / c ≤ a ∧ a ≤ b

theorem approxFactor_iff {c a b : ℝ} : approxFactor c a b ↔ b / c ≤ a ∧ a ≤ b := by
  rfl

/-- Distance from a real number `x` to the nearest integer:
`min (Int.fract x) (1 - Int.fract x)`. -/
noncomputable def distToInt (x : ℝ) : ℝ :=
  min (Int.fract x) (1 - Int.fract x)

theorem distToInt_nonneg (x : ℝ) : 0 ≤ distToInt x := by
  unfold distToInt
  exact le_min (Int.fract_nonneg x) (by linarith [Int.fract_lt_one x])

theorem distToInt_le_half (x : ℝ) : distToInt x ≤ 1 / 2 := by
  unfold distToInt
  rcases le_or_gt (Int.fract x) (1 / 2) with h | h
  · exact (min_le_left _ _).trans h
  · exact (min_le_right _ _).trans (by linarith)

theorem distToInt_le_abs_sub_int (x : ℝ) (z : ℤ) : distToInt x ≤ |(z : ℝ) - x| := by
  unfold distToInt
  have hfx : Int.fract x = x - ⌊x⌋ := Int.fract.eq_1 x
  rcases le_or_gt z ⌊x⌋ with hz | hz
  · have h1 : (z : ℝ) ≤ (⌊x⌋ : ℝ) := by exact_mod_cast hz
    have h2 : Int.fract x ≤ x - z := by linarith
    exact (min_le_left _ _).trans (h2.trans (by rw [abs_sub_comm]; exact le_abs_self _))
  · have h1 : (⌊x⌋ : ℝ) + 1 ≤ (z : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hz
    have h2 : 1 - Int.fract x ≤ z - x := by linarith
    exact (min_le_right _ _).trans (h2.trans (le_abs_self _))

theorem distToInt_eq_abs_sub_round (x : ℝ) :
    ∃ z : ℤ, distToInt x = |(z : ℝ) - x| := by
  unfold distToInt
  have hfx : Int.fract x = x - ⌊x⌋ := Int.fract.eq_1 x
  have h0 : 0 ≤ Int.fract x := Int.fract_nonneg x
  have h1 : Int.fract x < 1 := Int.fract_lt_one x
  rcases le_or_gt (Int.fract x) (1 - Int.fract x) with h | h
  · refine ⟨⌊x⌋, ?_⟩
    rw [min_eq_left h]
    have hsub : (⌊x⌋ : ℝ) - x = -Int.fract x := by linarith
    rw [hsub, abs_neg, abs_of_nonneg h0]
  · refine ⟨⌊x⌋ + 1, ?_⟩
    rw [min_eq_right h.le]
    have hsub : ((⌊x⌋ + 1 : ℤ) : ℝ) - x = 1 - Int.fract x := by push_cast; linarith
    rw [hsub, abs_of_nonneg (by linarith)]

theorem distToInt_eq_abs_sub_nat_of_nonneg {x : ℝ} (hx : 0 ≤ x) {M : ℕ} (hM : x ≤ M) :
    ∃ m : ℕ, m ≤ M ∧ distToInt x = |(m : ℝ) - x| := by
  unfold distToInt
  have hfl0 : 0 ≤ ⌊x⌋ := Int.floor_nonneg.mpr hx
  have h0 : 0 ≤ Int.fract x := Int.fract_nonneg x
  have h1 : Int.fract x < 1 := Int.fract_lt_one x
  have hfx : Int.fract x = x - ⌊x⌋ := Int.fract.eq_1 x
  rcases le_or_gt (Int.fract x) (1 - Int.fract x) with h | h
  · refine ⟨⌊x⌋.toNat, ?_, ?_⟩
    · have : (⌊x⌋ : ℝ) ≤ M := (Int.floor_le x).trans hM
      have : ⌊x⌋ ≤ (M : ℤ) := by exact_mod_cast this
      omega
    · rw [min_eq_left h]
      have hcoe : ((⌊x⌋.toNat : ℕ) : ℝ) = (⌊x⌋ : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hfl0
      have hsub : ((⌊x⌋.toNat : ℕ) : ℝ) - x = -Int.fract x := by linarith
      rw [hsub, abs_neg, abs_of_nonneg h0]
  · have hlt : (⌊x⌋ : ℝ) < M := by linarith
    have hltZ : ⌊x⌋ < (M : ℤ) := by exact_mod_cast hlt
    refine ⟨(⌊x⌋ + 1).toNat, by omega, ?_⟩
    rw [min_eq_right h.le]
    have hcoe : (((⌊x⌋ + 1).toNat : ℕ) : ℝ) = (⌊x⌋ : ℝ) + 1 := by
      have : ((⌊x⌋ + 1).toNat : ℤ) = ⌊x⌋ + 1 := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    have hsub : (((⌊x⌋ + 1).toNat : ℕ) : ℝ) - x = 1 - Int.fract x := by linarith
    rw [hsub, abs_of_nonneg (by linarith)]

theorem distToInt_zero : distToInt 0 = 0 := by
  simp [distToInt]

/-- The residue `residue_k(d₁, …, dₜ)` of a sequence of degrees (`sec_prelim.tex:19-25`):
`residue_k(d₁, …, dₜ) = (1/2) * min_{k₁,…,kₜ ∈ ℤ} ∑_i |kᵢ - (k / d) * dᵢ|`,
equivalently `(1/2) * ∑_i distToInt ((k / d) * dᵢ)` where `d = ∑_i dᵢ`. -/
noncomputable def residue (k : ℕ) {t : ℕ} (ds : Fin t → ℕ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin t, distToInt ((k : ℝ) / ((∑ j, ds j : ℕ) : ℝ) * (ds i : ℝ))

theorem residue_nonneg (k : ℕ) {t : ℕ} (ds : Fin t → ℕ) : 0 ≤ residue k ds := by
  unfold residue
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => distToInt_nonneg _)

/-- Universal lower-bound characterization of `residue` (`sec_prelim.tex:22`): for any integer
choices `ks : Fin t → ℤ`, `residue k ds ≤ (1/2) * ∑ i, |ks i - (k / d) * ds i|`. -/
theorem residue_le_half_sum_abs (k : ℕ) {t : ℕ} (ds : Fin t → ℕ) (ks : Fin t → ℤ) :
    residue k ds ≤
      (1 / 2 : ℝ) * ∑ i : Fin t,
        |(ks i : ℝ) - (k : ℝ) / ((∑ j, ds j : ℕ) : ℝ) * (ds i : ℝ)| := by
  unfold residue
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact Finset.sum_le_sum fun i _ => distToInt_le_abs_sub_int _ (ks i)

/-- The minimum in `Definition (residue)` is attained by rounding each `(k / d) * ds i` to the
nearest integer (`sec_prelim.tex:24`), and when `k ≤ ∑ ds`, the minimizers lie in `[0, ds i]`. -/
theorem exists_residue_minimizer {k t : ℕ} {ds : Fin t → ℕ} (hk : k ≤ ∑ j, ds j) :
    ∃ ks : Fin t → ℕ, (∀ i, ks i ≤ ds i) ∧
      residue k ds =
        (1 / 2 : ℝ) * ∑ i : Fin t,
          |(ks i : ℝ) - (k : ℝ) / ((∑ j, ds j : ℕ) : ℝ) * (ds i : ℝ)| := by
  classical
  have hex : ∀ i : Fin t, ∃ m : ℕ, m ≤ ds i ∧
      distToInt ((k : ℝ) / ((∑ j, ds j : ℕ) : ℝ) * (ds i : ℝ)) =
        |(m : ℝ) - (k : ℝ) / ((∑ j, ds j : ℕ) : ℝ) * (ds i : ℝ)| := by
    intro i
    have hnonneg : 0 ≤ (k : ℝ) / ((∑ j, ds j : ℕ) : ℝ) * (ds i : ℝ) := by positivity
    have hle : (k : ℝ) / ((∑ j, ds j : ℕ) : ℝ) * (ds i : ℝ) ≤ (ds i : ℝ) := by
      rcases Nat.eq_zero_or_pos (∑ j, ds j) with hd | hd
      · simp [hd]
      · have hkd : (k : ℝ) / ((∑ j, ds j : ℕ) : ℝ) ≤ 1 := by
          rw [div_le_one (by exact_mod_cast hd)]
          exact_mod_cast hk
        nlinarith [Nat.cast_nonneg (α := ℝ) (ds i)]
    exact distToInt_eq_abs_sub_nat_of_nonneg hnonneg hle
  choose ks hks_le hks_eq using hex
  exact ⟨ks, hks_le, by
    unfold residue
    congr 1
    exact Finset.sum_congr rfl fun i _ => hks_eq i⟩

/-- `residue k ds ≤ k / 2` (`sec_prelim.tex:24`). -/
theorem residue_le_half_k (k : ℕ) {t : ℕ} (ds : Fin t → ℕ) (hd : 0 < ∑ j, ds j) :
    residue k ds ≤ (k : ℝ) / 2 := by
  have h := residue_le_half_sum_abs k ds (fun _ => 0)
  have hsum :
      ∑ i : Fin t, |((0 : ℤ) : ℝ) - (k : ℝ) / ((∑ j, ds j : ℕ) : ℝ) * (ds i : ℝ)| = (k : ℝ) := by
    have hterm : ∀ i : Fin t,
        |((0 : ℤ) : ℝ) - (k : ℝ) / ((∑ j, ds j : ℕ) : ℝ) * (ds i : ℝ)| =
          (k : ℝ) / ((∑ j, ds j : ℕ) : ℝ) * (ds i : ℝ) := fun i => by
      rw [Int.cast_zero, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
    simp_rw [hterm, ← Finset.mul_sum]
    have hcast : ∑ x : Fin t, (ds x : ℝ) = ((∑ j, ds j : ℕ) : ℝ) := by push_cast; rfl
    rw [hcast, div_mul_cancel₀ _ (by exact_mod_cast hd.ne')]
  linarith

theorem residue_zero_left {t : ℕ} (ds : Fin t → ℕ) : residue 0 ds = 0 := by
  simp [residue, distToInt_zero]

/-! ### Order-independent multiset partial derivatives and monomial sets -/

section PDerivMultiset

variable {R : Type*} {σ : Type*} [CommSemiring R]

/-- Order-independent iterated partial derivative `∂_X P` indexed by a multiset `X : Multiset σ`
(`sec_prelim.tex:51`). Well-defined because partial derivatives commute
(`MvPolynomial.pderiv_comm`). -/
noncomputable def pderivMultiset (X : Multiset σ) : Module.End R (MvPolynomial σ R) :=
  Quotient.liftOn X (fun l => l.foldr (fun v f => (pderiv v).toLinearMap.comp f) 1) (by
    intro l₁ l₂ h
    induction h with
    | nil => rfl
    | cons v _ ih =>
      dsimp only [List.foldr_cons]
      rw [ih]
    | swap v w l =>
      dsimp only [List.foldr_cons]
      refine LinearMap.ext fun p => ?_
      simp only [LinearMap.comp_apply, Derivation.coeFn_coe]
      exact pderiv_comm w v _
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂)

theorem pderivMultiset_zero :
    pderivMultiset (R := R) (σ := σ) 0 = 1 := by
  rfl

theorem pderivMultiset_cons (v : σ) (X : Multiset σ) :
    pderivMultiset (R := R) (v ::ₘ X) =
      (pderiv (R := R) v).toLinearMap.comp (pderivMultiset (R := R) X) := by
  induction X using Quotient.inductionOn with
  | h l => rfl

@[simp]
theorem pderivMultiset_zero_apply (P : MvPolynomial σ R) :
    pderivMultiset (0 : Multiset σ) P = P := by
  rfl

@[simp]
theorem pderivMultiset_cons_apply (v : σ) (X : Multiset σ) (P : MvPolynomial σ R) :
    pderivMultiset (v ::ₘ X) P = pderiv v (pderivMultiset X P) := by
  rw [pderivMultiset_cons]
  rfl

@[simp]
theorem pderivMultiset_singleton_apply (v : σ) (P : MvPolynomial σ R) :
    pderivMultiset ({v} : Multiset σ) P = pderiv v P := by
  have h : ({v} : Multiset σ) = v ::ₘ 0 := rfl
  rw [h, pderivMultiset_cons_apply, pderivMultiset_zero_apply]

theorem pderivMultiset_add_apply (X Y : Multiset σ) (P : MvPolynomial σ R) :
    pderivMultiset (X + Y) P = pderivMultiset X (pderivMultiset Y P) := by
  induction X using Multiset.induction with
  | empty => simp
  | cons v X ih =>
    rw [Multiset.cons_add, pderivMultiset_cons_apply, pderivMultiset_cons_apply, ih]

/-- Relation between `pderivMultiset` and `CslibFrontier`'s `MvPolynomial.iteratedPDeriv`. -/
theorem pderivMultiset_ofList_ofFn {k : ℕ} (μ : Fin k → σ) (P : MvPolynomial σ R) :
    pderivMultiset (Multiset.ofList (List.ofFn μ)) P = iteratedPDeriv μ P := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, show Multiset.ofList (μ 0 :: List.ofFn (fun i => μ i.succ)) =
      μ 0 ::ₘ Multiset.ofList (List.ofFn (fun i => μ i.succ)) from rfl,
      pderivMultiset_cons_apply, iteratedPDeriv_succ_apply, ih]
    rfl

theorem pderivMultiset_image_univ {k : ℕ} (μ : Fin k → σ) (P : MvPolynomial σ R) :
    pderivMultiset (Finset.univ.val.map μ) P = iteratedPDeriv μ P := by
  rw [← pderivMultiset_ofList_ofFn]
  congr 1
  have h1 : (Finset.univ : Finset (Fin k)).val = Multiset.ofList (List.finRange k) := rfl
  rw [h1, Multiset.map_coe, List.ofFn_eq_map]

/-- Partial differentiation by a variable lowers homogeneity degree by `1`. -/
theorem isHomogeneous_pderiv (v : σ) {d : ℕ} {P : MvPolynomial σ R}
    (hP : P.IsHomogeneous d) :
    (pderiv v P).IsHomogeneous (d - 1) := by
  classical
  intro m hm
  rw [coeff_pderiv] at hm
  have hcoeff : P.coeff (m + Finsupp.single v 1) ≠ 0 := by
    intro h
    simp [h] at hm
  have hdeg := hP hcoeff
  have hsing : Finsupp.weight (1 : σ → ℕ) (Finsupp.single v 1) = 1 := by
    simp [Finsupp.weight_apply]
  rw [map_add, hsing] at hdeg
  omega

theorem pderiv_eq_zero_of_isHomogeneous_zero (v : σ) {P : MvPolynomial σ R}
    (hP : P.IsHomogeneous 0) :
    pderiv v P = 0 := by
  classical
  ext m
  rw [coeff_pderiv, AddMonoidAlgebra.coeff_zero]
  by_cases h : P.coeff (m + Finsupp.single v 1) = 0
  · simp [h]
  · exfalso
    have hdeg := hP h
    have hsing : Finsupp.weight (1 : σ → ℕ) (Finsupp.single v 1) = 1 := by
      simp [Finsupp.weight_apply]
    rw [map_add, hsing] at hdeg
    omega

theorem isHomogeneous_pderivMultiset (X : Multiset σ) {d : ℕ} {P : MvPolynomial σ R}
    (hP : P.IsHomogeneous d) :
    (pderivMultiset X P).IsHomogeneous (d - Multiset.card X) := by
  induction X using Multiset.induction generalizing d with
  | empty => simpa using hP
  | cons v X ih =>
    rw [pderivMultiset_cons_apply, Multiset.card_cons]
    have h1 := isHomogeneous_pderiv v (ih hP)
    simpa [Nat.sub_sub, add_comm] using h1

theorem pderivMultiset_eq_zero_of_card_gt {X : Multiset σ} {d : ℕ} {P : MvPolynomial σ R}
    (hP : P.IsHomogeneous d) (hgt : d < Multiset.card X) :
    pderivMultiset X P = 0 := by
  induction X using Multiset.induction generalizing d with
  | empty => simp at hgt
  | cons v X ih =>
    rw [Multiset.card_cons] at hgt
    rw [pderivMultiset_cons_apply]
    rcases lt_or_ge d (Multiset.card X) with h | h
    · rw [ih hP h, map_zero]
    · have heq : d - Multiset.card X = 0 := by omega
      have h0 : (pderivMultiset X P).IsHomogeneous 0 := heq ▸ isHomogeneous_pderivMultiset X hP
      exact pderiv_eq_zero_of_isHomogeneous_zero v h0

theorem pderivMultiset_rename {τ : Type*} {f : σ → τ} (hf : Function.Injective f)
    (X : Multiset σ) (P : MvPolynomial σ R) :
    pderivMultiset (X.map f) (rename f P) = rename f (pderivMultiset X P) := by
  induction X using Multiset.induction with
  | empty => simp
  | cons v X ih =>
    rw [Multiset.map_cons, pderivMultiset_cons_apply, pderivMultiset_cons_apply, ih,
      pderiv_rename hf]

end PDerivMultiset

/-! ### Monomial sets, partial derivative sets, and complexity measures -/

section ComplexityMeasures

variable {K : Type*} [Field K]

/-- The finite set of exponent vectors of degree `ℓ` in `n` variables. -/
noncomputable def expSet (n ℓ : ℕ) : Finset (Fin n →₀ ℕ) :=
  (Finset.univ : Finset (Sym (Fin n) ℓ)).image fun s => Multiset.toFinsupp s.1

theorem mem_expSet_iff {n ℓ : ℕ} {m : Fin n →₀ ℕ} :
    m ∈ expSet n ℓ ↔ m.degree = ℓ := by
  classical
  simp only [expSet, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨s, rfl⟩
    have hsum := Finsupp.card_toMultiset (Multiset.toFinsupp s.1)
    rw [Multiset.toFinsupp_toMultiset] at hsum
    exact (show (Multiset.toFinsupp s.1).degree = Multiset.card s.1 from hsum.symm).trans s.2
  · intro hm
    refine ⟨⟨m.toMultiset, ?_⟩, Finsupp.toMultiset_toFinsupp m⟩
    exact (Finsupp.card_toMultiset m).trans hm

theorem card_expSet (n ℓ : ℕ) : (expSet n ℓ).card = monomialCount n ℓ := by
  classical
  rw [expSet, Finset.card_image_of_injective]
  · rw [Finset.card_univ, Sym.card_sym_eq_multichoose, Fintype.card_fin, monomialCount]
  · intro s₁ s₂ h
    exact Subtype.ext (Multiset.toFinsupp.injective h)

/-- The set `x^ℓ` of all monic monomials of degree `ℓ` in `n` variables (`sec_prelim.tex:66`). -/
noncomputable def monomialSet (K : Type*) [CommSemiring K] (n ℓ : ℕ) :
    Finset (MvPolynomial (Fin n) K) :=
  let _ := Classical.decEq K
  (expSet n ℓ).image fun m => monomial m (1 : K)

theorem mem_monomialSet_iff {n ℓ : ℕ} {p : MvPolynomial (Fin n) K} :
    p ∈ monomialSet K n ℓ ↔ ∃ m : Fin n →₀ ℕ, m.degree = ℓ ∧ p = monomial m 1 := by
  classical
  simp only [monomialSet, Finset.mem_image, mem_expSet_iff]
  constructor
  · rintro ⟨m, hm, rfl⟩; exact ⟨m, hm, rfl⟩
  · rintro ⟨m, hm, rfl⟩; exact ⟨m, hm, rfl⟩

theorem card_monomialSet (n ℓ : ℕ) :
    (monomialSet K n ℓ).card = monomialCount n ℓ := by
  classical
  unfold monomialSet
  rw [Finset.card_image_of_injective _ (fun m₁ m₂ h => by
    have := congrArg (fun p : MvPolynomial (Fin n) K => p.coeff m₁) h
    simp only [coeff_monomial, ↓reduceIte] at this
    by_contra hne
    rw [ite_eq_right (fun h' => hne h'.symm)] at this
    exact one_ne_zero this), card_expSet]

/-- The finite set `∂^k P` of all `k`-th order partial derivatives of `P` (`sec_prelim.tex:68`). -/
noncomputable def pderivSet {n : ℕ} (k : ℕ) (P : MvPolynomial (Fin n) K) :
    Finset (MvPolynomial (Fin n) K) :=
  let _ := Classical.decEq K
  (Finset.univ : Finset (Sym (Fin n) k)).image fun s => pderivMultiset s.1 P

theorem mem_pderivSet_iff {n : ℕ} {k : ℕ} {P q : MvPolynomial (Fin n) K} :
    q ∈ pderivSet k P ↔
      ∃ X : Multiset (Fin n), Multiset.card X = k ∧ pderivMultiset X P = q := by
  classical
  simp only [pderivSet, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨s, rfl⟩; exact ⟨s.1, s.2, rfl⟩
  · rintro ⟨X, hX, rfl⟩; exact ⟨⟨X, hX⟩, rfl⟩

theorem card_pderivSet_le {n : ℕ} (k : ℕ) (P : MvPolynomial (Fin n) K) :
    (pderivSet k P).card ≤ monomialCount n k := by
  classical
  unfold pderivSet
  calc ((Finset.univ : Finset (Sym (Fin n) k)).image fun s => pderivMultiset s.1 P).card
      ≤ (Finset.univ : Finset (Sym (Fin n) k)).card := Finset.card_image_le
    _ = monomialCount n k := by
        rw [Finset.card_univ, Sym.card_sym_eq_multichoose, Fintype.card_fin, monomialCount]

/-- Pointwise product of two finite sets of polynomials `S · T = {p * q | p ∈ S, q ∈ T}`
(`sec_prelim.tex:77`). -/
noncomputable def polySetMul {σ : Type*} (S T : Finset (MvPolynomial σ K)) :
    Finset (MvPolynomial σ K) :=
  let _ := Classical.decEq σ
  let _ := Classical.decEq K
  (S ×ˢ T).image fun pq => pq.1 * pq.2

theorem mem_polySetMul_iff {σ : Type*} {S T : Finset (MvPolynomial σ K)}
    {r : MvPolynomial σ K} :
    r ∈ polySetMul S T ↔ ∃ p ∈ S, ∃ q ∈ T, p * q = r := by
  classical
  simp only [polySetMul, Finset.mem_image, Finset.mem_product, Prod.exists]
  exact ⟨fun ⟨p, q, ⟨hp, hq⟩, h⟩ => ⟨p, hp, q, hq, h⟩,
    fun ⟨p, hp, q, hq, h⟩ => ⟨p, q, ⟨hp, hq⟩, h⟩⟩

theorem card_polySetMul_le {σ : Type*} (S T : Finset (MvPolynomial σ K)) :
    (polySetMul S T).card ≤ S.card * T.card := by
  classical
  unfold polySetMul
  exact Finset.card_image_le.trans (Finset.card_product S T).le

/-- The shifted partial derivative subspace `⟨x^ℓ · ∂^k P⟩` (`sec_prelim.tex:109`). -/
noncomputable def shiftedPartialSpace {n : ℕ} (k ℓ : ℕ) (P : MvPolynomial (Fin n) K) :
    Submodule K (MvPolynomial (Fin n) K) :=
  Submodule.span K (polySetMul (monomialSet K n ℓ) (pderivSet k P) : Set (MvPolynomial (Fin n) K))

theorem shiftedPartialSpace_eq_span {n : ℕ} (k ℓ : ℕ) (P : MvPolynomial (Fin n) K) :
    shiftedPartialSpace k ℓ P =
      Submodule.span K
        (polySetMul (monomialSet K n ℓ) (pderivSet k P) : Set (MvPolynomial (Fin n) K)) := by
  rfl

theorem finiteDimensional_shiftedPartialSpace {n : ℕ} (k ℓ : ℕ) (P : MvPolynomial (Fin n) K) :
    FiniteDimensional K (shiftedPartialSpace k ℓ P) :=
  FiniteDimensional.span_of_finite K (polySetMul _ _).finite_toSet

/-- The shifted partials complexity measure `SP_{k, ℓ}(P) = dim ⟨x^ℓ · ∂^k P⟩`
(`sec_prelim.tex:109`). -/
noncomputable def shiftedPartialDim {n : ℕ} (k ℓ : ℕ) (P : MvPolynomial (Fin n) K) : ℕ :=
  Module.finrank K (shiftedPartialSpace k ℓ P)

theorem shiftedPartialDim_eq_finrank {n : ℕ} (k ℓ : ℕ) (P : MvPolynomial (Fin n) K) :
    shiftedPartialDim k ℓ P = Module.finrank K (shiftedPartialSpace k ℓ P) := by
  rfl

/-- The linear-projection partial derivative subspace `⟨π_L(∂^k P)⟩` for a linear map
`L : x → ⟨z⟩` represented by `A : Matrix (Fin n) (Fin n₀) K` (`sec_prelim.tex:69-71, 110`). -/
noncomputable def projPartialSpace {n n₀ : ℕ} (k : ℕ) (A : Matrix (Fin n) (Fin n₀) K)
    (P : MvPolynomial (Fin n) K) : Submodule K (MvPolynomial (Fin n₀) K) :=
  Submodule.span K (linearSubst A '' (pderivSet k P : Set (MvPolynomial (Fin n) K)))

theorem projPartialSpace_eq_span {n n₀ : ℕ} (k : ℕ) (A : Matrix (Fin n) (Fin n₀) K)
    (P : MvPolynomial (Fin n) K) :
    projPartialSpace k A P =
      Submodule.span K (linearSubst A '' (pderivSet k P : Set (MvPolynomial (Fin n) K))) := by
  rfl

theorem finiteDimensional_projPartialSpace {n n₀ : ℕ} (k : ℕ) (A : Matrix (Fin n) (Fin n₀) K)
    (P : MvPolynomial (Fin n) K) :
    FiniteDimensional K (projPartialSpace k A P) :=
  FiniteDimensional.span_of_finite K ((pderivSet k P).finite_toSet.image _)

/-- The affine projections of partials complexity measure
`APP_{k, n₀}(P) = max_{L : x → ⟨z⟩} dim ⟨π_L(∂^k P)⟩` (`sec_prelim.tex:110`). -/
noncomputable def affineProjPartialDim {n : ℕ} (k n₀ : ℕ) (P : MvPolynomial (Fin n) K) : ℕ :=
  sSup { d : ℕ | ∃ A : Matrix (Fin n) (Fin n₀) K,
    Module.finrank K (projPartialSpace k A P) = d }

/-- Helper lemma: the set of dimensions in `APP_{k, n₀}(P)` is bounded above by `M(n, k)`. -/
theorem bddAbove_projPartialDim {n : ℕ} (k n₀ : ℕ) (P : MvPolynomial (Fin n) K) :
    BddAbove { d : ℕ | ∃ A : Matrix (Fin n) (Fin n₀) K,
      Module.finrank K (projPartialSpace k A P) = d } := by
  classical
  refine ⟨monomialCount n k, ?_⟩
  rintro d ⟨A, rfl⟩
  have hcoe : (linearSubst A '' (pderivSet k P : Set (MvPolynomial (Fin n) K))) =
      (((pderivSet k P).image (linearSubst A) : Finset (MvPolynomial (Fin n₀) K)) :
        Set (MvPolynomial (Fin n₀) K)) := by
    rw [Finset.coe_image]
  have hle : Module.finrank K (projPartialSpace k A P) ≤
      ((pderivSet k P).image (linearSubst A)).card := by
    rw [projPartialSpace, hcoe]
    exact finrank_span_finset_le_card (R := K) _
  exact hle.trans (Finset.card_image_le.trans (card_pderivSet_le k P))

theorem finrank_projPartialSpace_le_app {n : ℕ} (k n₀ : ℕ) (A : Matrix (Fin n) (Fin n₀) K)
    (P : MvPolynomial (Fin n) K) :
    Module.finrank K (projPartialSpace k A P) ≤ affineProjPartialDim k n₀ P :=
  le_csSup (bddAbove_projPartialDim k n₀ P) ⟨A, rfl⟩

theorem affineProjPartialDim_le_iff {n : ℕ} {k n₀ B : ℕ} {P : MvPolynomial (Fin n) K} :
    affineProjPartialDim k n₀ P ≤ B ↔
      ∀ A : Matrix (Fin n) (Fin n₀) K, Module.finrank K (projPartialSpace k A P) ≤ B := by
  constructor
  · intro h A
    exact (finrank_projPartialSpace_le_app k n₀ A P).trans h
  · intro h
    refine csSup_le ⟨Module.finrank K (projPartialSpace k (0 : Matrix (Fin n) (Fin n₀) K) P),
      0, rfl⟩ ?_
    rintro d ⟨A, rfl⟩
    exact h A

/-- The skewed partials measure `SkewP_{Y, k}(P) = dim ⟨ [∂_m P]_{Y = 0} : m ∈ Y^k ⟩`
(`app_prelim.tex:73`). -/
noncomputable def skewedPartialDim {n : ℕ} (Y : Finset (Fin n)) (k : ℕ)
    (P : MvPolynomial (Fin n) K) : ℕ :=
  let zeroY : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K :=
    aeval fun i => if i ∈ Y then (0 : MvPolynomial (Fin n) K) else X i
  let S : Set (MvPolynomial (Fin n) K) :=
    { q | ∃ X : Multiset (Fin n), Multiset.card X = k ∧ (∀ v ∈ X, v ∈ Y) ∧
      q = zeroY (pderivMultiset X P) }
  Module.finrank K (Submodule.span K S)

theorem skewedPartialDim_le_of_span_le {n : ℕ} (Y : Finset (Fin n)) (k : ℕ)
    (P : MvPolynomial (Fin n) K) {W : Submodule K (MvPolynomial (Fin n) K)}
    [FiniteDimensional K W]
    (hW : ∀ M : Multiset (Fin n), Multiset.card M = k → (∀ v ∈ M, v ∈ Y) →
      aeval (fun i => if i ∈ Y then (0 : MvPolynomial (Fin n) K) else X i)
        (pderivMultiset M P) ∈ W) :
    skewedPartialDim Y k P ≤ Module.finrank K W := by
  unfold skewedPartialDim
  refine Submodule.finrank_mono (Submodule.span_le.mpr ?_)
  rintro q ⟨M, hMk, hMY, rfl⟩
  exact hW M hMk hMY

end ComplexityMeasures

/-! ### Homogeneous formulas, binary trees, canonical trees, and UPT formulas -/

section HomogeneousAndUPT

/-- A formula `F : SPFormula K n` is semantically **homogeneous** if every subformula (gate)
computes a homogeneous polynomial (`sec_prelim.tex:148`). -/
@[expose]
def IsHomogeneousFormula {K : Type*} [CommSemiring K] {n : ℕ} : SPFormula K n → Prop
  | .input _ => True
  | .gate op args =>
      (∃ d, SPFormula.polynomial (.gate op args : SPFormula K n) |>.IsHomogeneous d) ∧
        ∀ j, IsHomogeneousFormula (args j)

theorem isHomogeneousFormula_input {K : Type*} [CommSemiring K] {n : ℕ} (i : Fin n) :
    IsHomogeneousFormula (.input i : SPFormula K n) := by
  unfold IsHomogeneousFormula; trivial

theorem isHomogeneousFormula_zero {K : Type*} [CommSemiring K] {n : ℕ} :
    IsHomogeneousFormula (SPFormula.zero : SPFormula K n) := by
  refine ⟨⟨0, ?_⟩, fun j => j.elim0⟩
  rw [SPFormula.polynomial_zero]
  exact isHomogeneous_zero _ _ _

/-- A full rooted binary tree with leaves representing variables and internal nodes representing
binary multiplication gates (`sec_prelim.tex:255-263`). -/
inductive BinTree : Type
  /-- A leaf (representing a variable). -/
  | leaf : BinTree
  /-- An internal binary node with left and right subtrees. -/
  | node (left right : BinTree) : BinTree
  deriving DecidableEq

namespace BinTree

/-- Number of leaves in a binary tree (`sec_prelim.tex:256`). -/
@[expose]
def leaves : BinTree → ℕ
  | .leaf => 1
  | .node l r => l.leaves + r.leaves

@[simp]
theorem leaves_leaf : leaves .leaf = 1 := by rfl

@[simp]
theorem leaves_node (l r : BinTree) : leaves (.node l r) = l.leaves + r.leaves := by rfl

theorem leaves_pos (T : BinTree) : 0 < T.leaves := by
  induction T with
  | leaf => rw [leaves_leaf]; omega
  | node l r ihl ihr => rw [leaves_node]; omega

/-- A binary tree is **right-heavy** if every internal node has `leaves left ≤ leaves right`
(`sec_prelim.tex:259`). -/
@[expose]
def IsRightHeavy : BinTree → Prop
  | .leaf => True
  | .node l r => l.leaves ≤ r.leaves ∧ l.IsRightHeavy ∧ r.IsRightHeavy

@[simp]
theorem isRightHeavy_leaf : IsRightHeavy .leaf := by unfold IsRightHeavy; trivial

theorem isRightHeavy_node_iff {l r : BinTree} :
    IsRightHeavy (.node l r) ↔ l.leaves ≤ r.leaves ∧ l.IsRightHeavy ∧ r.IsRightHeavy := by
  rfl

/-- Unordered tree isomorphism (`sec_prelim.tex:260`): two binary trees are isomorphic iff
there is a bijection preserving the parent-child relation. -/
@[expose]
def IsIso : BinTree → BinTree → Prop
  | .leaf, .leaf => True
  | .node l₁ r₁, .node l₂ r₂ =>
      (IsIso l₁ l₂ ∧ IsIso r₁ r₂) ∨ (IsIso l₁ r₂ ∧ IsIso r₁ l₂)
  | _, _ => False

theorem isIso_refl (T : BinTree) : T.IsIso T := by
  induction T with
  | leaf => unfold IsIso; trivial
  | node l r ihl ihr => exact Or.inl ⟨ihl, ihr⟩

theorem isIso_symm {T₁ T₂ : BinTree} (h : T₁.IsIso T₂) : T₂.IsIso T₁ := by
  induction T₁ generalizing T₂ with
  | leaf =>
    cases T₂ with
    | leaf => unfold IsIso; trivial
    | node _ _ => exact h.elim
  | node l₁ r₁ ihl ihr =>
    cases T₂ with
    | leaf => exact h.elim
    | node l₂ r₂ =>
      rcases h with ⟨hl, hr⟩ | ⟨hl, hr⟩
      · exact Or.inl ⟨ihl hl, ihr hr⟩
      · exact Or.inr ⟨ihr hr, ihl hl⟩

theorem isIso_trans {T₁ T₂ T₃ : BinTree} (h₁₂ : T₁.IsIso T₂) (h₂₃ : T₂.IsIso T₃) :
    T₁.IsIso T₃ := by
  induction T₁ generalizing T₂ T₃ with
  | leaf =>
    cases T₂ with
    | leaf =>
      cases T₃ with
      | leaf => unfold IsIso; trivial
      | node _ _ => exact h₂₃.elim
    | node _ _ => exact h₁₂.elim
  | node l₁ r₁ ihl ihr =>
    cases T₂ with
    | leaf => exact h₁₂.elim
    | node l₂ r₂ =>
      cases T₃ with
      | leaf => exact h₂₃.elim
      | node l₃ r₃ =>
        rcases h₁₂ with ⟨hll, hrr⟩ | ⟨hlr, hrl⟩ <;>
          rcases h₂₃ with ⟨hll', hrr'⟩ | ⟨hlr', hrl'⟩
        · exact Or.inl ⟨ihl hll hll', ihr hrr hrr'⟩
        · exact Or.inr ⟨ihl hll hlr', ihr hrr hrl'⟩
        · exact Or.inr ⟨ihl hlr hrr', ihr hrl hll'⟩
        · exact Or.inl ⟨ihl hlr hrl', ihr hrl hlr'⟩

theorem IsIso.leaves_eq {T₁ T₂ : BinTree} (h : T₁.IsIso T₂) : T₁.leaves = T₂.leaves := by
  induction T₁ generalizing T₂ with
  | leaf => cases T₂ <;> first | rfl | exact h.elim
  | node l₁ r₁ ihl ihr =>
    cases T₂ with
    | leaf => exact h.elim
    | node l₂ r₂ =>
      rcases h with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;> simp [ihl hl, ihr hr, add_comm]

/-- A node address in a binary tree (`List Bool`, where `false` goes left and `true` goes right),
paired with validity in `T`. -/
@[expose]
def ValidPos : BinTree → List Bool → Prop
  | _, [] => True
  | .leaf, _ :: _ => False
  | .node l _, false :: p => l.ValidPos p
  | .node _ r, true :: p => r.ValidPos p

@[simp]
theorem validPos_nil (T : BinTree) : T.ValidPos [] := by cases T <;> trivial

@[simp]
theorem validPos_leaf_cons (b : Bool) (p : List Bool) : ¬ BinTree.leaf.ValidPos (b :: p) :=
  False.elim

@[simp]
theorem validPos_node_false (l r : BinTree) (p : List Bool) :
    (BinTree.node l r).ValidPos (false :: p) ↔ l.ValidPos p := Iff.rfl

@[simp]
theorem validPos_node_true (l r : BinTree) (p : List Bool) :
    (BinTree.node l r).ValidPos (true :: p) ↔ r.ValidPos p := Iff.rfl

/-- The subtree `T_v` rooted at a position `p` in `T` (`sec_prelim.tex:256`). -/
@[expose]
def subtree : BinTree → List Bool → BinTree
  | T, [] => T
  | .leaf, _ :: _ => .leaf
  | .node l _, false :: p => l.subtree p
  | .node _ r, true :: p => r.subtree p

@[simp]
theorem subtree_nil (T : BinTree) : T.subtree [] = T := by cases T <;> rfl

@[simp]
theorem subtree_node_false (l r : BinTree) (p : List Bool) :
    (BinTree.node l r).subtree (false :: p) = l.subtree p := rfl

@[simp]
theorem subtree_node_true (l r : BinTree) (p : List Bool) :
    (BinTree.node l r).subtree (true :: p) = r.subtree p := rfl

/-- Explicit isomorphism witness between `T₁` and `T₂` specifying, at each internal node, whether
left and right children are kept or swapped. -/
inductive Iso : BinTree → BinTree → Type
  /-- The unique isomorphism from `leaf` to `leaf`. -/
  | leaf : Iso .leaf .leaf
  /-- Isomorphism preserving left and right children. -/
  | keep {l₁ r₁ l₂ r₂ : BinTree} (fl : Iso l₁ l₂) (fr : Iso r₁ r₂) :
      Iso (.node l₁ r₁) (.node l₂ r₂)
  /-- Isomorphism swapping left and right children. -/
  | swap {l₁ r₁ l₂ r₂ : BinTree} (fl : Iso l₁ r₂) (fr : Iso r₁ l₂) :
      Iso (.node l₁ r₁) (.node l₂ r₂)

/-- Action of a tree isomorphism `φ : Iso T₁ T₂` on node addresses. -/
@[expose]
def Iso.mapPos : {T₁ T₂ : BinTree} → Iso T₁ T₂ → List Bool → List Bool
  | _, _, _, [] => []
  | _, _, .leaf, p => p
  | _, _, .keep fl _, false :: p => false :: fl.mapPos p
  | _, _, .keep _ fr, true :: p => true :: fr.mapPos p
  | _, _, .swap fl _, false :: p => true :: fl.mapPos p
  | _, _, .swap _ fr, true :: p => false :: fr.mapPos p

@[simp]
theorem Iso.mapPos_nil {T₁ T₂ : BinTree} (φ : Iso T₁ T₂) : φ.mapPos [] = [] := by
  cases φ <;> rfl

/-- Fixed injective encoding of binary trees into `ℕ` using Cantor pairing
(`app_prelim.tex:41`). -/
@[expose]
def encode : BinTree → ℕ
  | .leaf => 0
  | .node l r => Nat.pair l.encode r.encode + 1

theorem encode_injective : Function.Injective encode := by
  intro T₁ T₂ h
  induction T₁ generalizing T₂ with
  | leaf =>
    cases T₂ with
    | leaf => rfl
    | node _ _ => simp [encode] at h
  | node l₁ r₁ ihl ihr =>
    cases T₂ with
    | leaf => simp [encode] at h
    | node l₂ r₂ =>
      simp only [encode, Nat.add_right_cancel_iff] at h
      have hp := congrArg Nat.unpair h
      simp only [Nat.unpair_pair, Prod.mk.injEq] at hp
      rw [ihl hp.1, ihr hp.2]

/-- Canonical right-heavy representative `canon(T)` (`app_prelim.tex:27-51`). -/
@[expose]
def canon : BinTree → BinTree
  | .leaf => .leaf
  | .node l r =>
    let cl := l.canon
    let cr := r.canon
    if cl.leaves > cr.leaves ∨ (cl.leaves = cr.leaves ∧ cl.encode > cr.encode) then
      .node cr cl
    else
      .node cl cr

@[simp]
theorem canon_leaf : canon .leaf = .leaf := by rfl

theorem canon_node (l r : BinTree) :
    canon (.node l r) =
      if l.canon.leaves > r.canon.leaves ∨
          (l.canon.leaves = r.canon.leaves ∧ l.canon.encode > r.canon.encode) then
        .node r.canon l.canon
      else
        .node l.canon r.canon := rfl

end BinTree

/-- Predicate that a formula has binary multiplication gates (arity `2`) and no constant leaves
(`sec_prelim.tex:163-173`). Note that `SPFormula.zero = add 0` is permitted as an empty sum. -/
@[expose]
def IsBinaryMulFormula {K : Type*} {n : ℕ} : SPFormula K n → Prop
  | .input _ => True
  | .gate (.const _) _ => False
  | .gate (.add _ _) args => ∀ j, IsBinaryMulFormula (args j)
  | .gate (.mul m) args => m = 2 ∧ ∀ j, IsBinaryMulFormula (args j)

/-- The finite set of parse trees of a binary-multiplication formula (`sec_prelim.tex:163-167`). -/
@[expose]
noncomputable def parseTrees {K : Type*} {n : ℕ} : SPFormula K n → Finset BinTree
  | .input _ => { .leaf }
  | .gate (.const _) _ => ∅
  | .gate (.add _ _) args => Finset.univ.biUnion fun j => parseTrees (args j)
  | .gate (.mul 2) args =>
      (parseTrees (args 0) ×ˢ parseTrees (args 1)).image fun p => BinTree.node p.1 p.2
  | .gate (.mul _) _ => ∅

@[simp]
theorem parseTrees_input {K : Type*} {n : ℕ} (i : Fin n) :
    parseTrees (.input i : SPFormula K n) = { .leaf } := by rfl

@[simp]
theorem parseTrees_zero {K : Type*} {n : ℕ} :
    parseTrees (SPFormula.zero : SPFormula K n) = ∅ := by
  simp [parseTrees]

@[simp]
theorem parseTrees_const {K : Type*} {n : ℕ} (a : K) (args : Fin 0 → SPFormula K n) :
    parseTrees (.gate (.const a) args : SPFormula K n) = ∅ := rfl

theorem parseTrees_add_gate {K : Type*} {n m : ℕ} (c : Fin m → K) (args : Fin m → SPFormula K n) :
    parseTrees (.gate (.add m c) args : SPFormula K n) =
      Finset.univ.biUnion fun j => parseTrees (args j) := rfl

theorem parseTrees_mul_two_gate {K : Type*} {n : ℕ} (args : Fin 2 → SPFormula K n) :
    parseTrees (.gate (.mul 2) args : SPFormula K n) =
      (parseTrees (args 0) ×ˢ parseTrees (args 1)).image fun p => BinTree.node p.1 p.2 := rfl

theorem parseTrees_mul_ne_two_gate {K : Type*} {n m : ℕ} (hm : m ≠ 2)
    (args : Fin m → SPFormula K n) :
    parseTrees (.gate (.mul m) args : SPFormula K n) = ∅ := by
  match m, hm with
  | 0, _ => rfl
  | 1, _ => rfl
  | _ + 3, _ => rfl

/-- A binary-multiplication formula is a **unique-parse-tree (UPT) formula** with canonical parse
tree `T` if it has binary multiplications, no constant leaves, and every parse tree `P` of `C`
satisfies `P.canon = T` (`sec_prelim.tex:169-173, 274-276`). Notice this automatically implies
homogeneity of degree `T.leaves` at the root and of degree `P_v.leaves` at every gate. -/
@[expose]
def IsUPTFormula {K : Type*} {n : ℕ} (C : SPFormula K n) (T : BinTree) : Prop :=
  IsBinaryMulFormula C ∧ T = T.canon ∧ ∀ P ∈ parseTrees C, P.canon = T

/-- A binary-multiplication formula has unique parse tree (up to isomorphism) if all of its parse
trees are mutually isomorphic (`sec_prelim.tex:169-173`). -/
@[expose]
def HasUniqueParseTree {K : Type*} {n : ℕ} (C : SPFormula K n) : Prop :=
  IsBinaryMulFormula C ∧ ∀ P₁ ∈ parseTrees C, ∀ P₂ ∈ parseTrees C, P₁.IsIso P₂

end HomogeneousAndUPT

/-! ### Nisan-Wigderson design polynomial -/

section NisanWigderson

/-- The Nisan-Wigderson design polynomial `NW_{q, d, k}` (`sec_prelim.tex:312-314`):
`NW_{q, d, k} = ∑_{h ∈ (ZMod q)[z], deg(h) < k} ∏_{i ∈ Fin d} x_{i, h(i)}`.
Variables are indexed by `Fin d × Fin q`, with `h(i)` mapped into `Fin q` via `ZMod.val`. -/
noncomputable def nwPoly (K : Type*) [CommSemiring K] (q d k : ℕ) [NeZero q] :
    MvPolynomial (Fin d × Fin q) K :=
  ∑ c : Fin k → ZMod q,
    ∏ i : Fin d,
      X (i, ⟨(∑ j : Fin k, c j * ((i : ℕ) : ZMod q) ^ (j : ℕ)).val, ZMod.val_lt _⟩)

theorem nwPoly_eq_sum (K : Type*) [CommSemiring K] (q d k : ℕ) [NeZero q] :
    nwPoly K q d k =
      ∑ c : Fin k → ZMod q,
        ∏ i : Fin d,
          X (i, ⟨(∑ j : Fin k, c j * ((i : ℕ) : ZMod q) ^ (j : ℕ)).val, ZMod.val_lt _⟩) := by
  rfl

/-- Every term of `NW_{q, d, k}` is a monic set-multilinear monomial of degree `d`, so
`NW_{q, d, k}` is homogeneous of degree `d`. -/
theorem isHomogeneous_nwPoly (K : Type*) [CommSemiring K] (q d k : ℕ) [NeZero q] :
    (nwPoly K q d k).IsHomogeneous d := by
  unfold nwPoly
  refine IsHomogeneous.sum _ _ _ fun c _ => ?_
  have h := IsHomogeneous.prod Finset.univ
    (fun i : Fin d =>
      (X (i, ⟨(∑ j : Fin k, c j * ((i : ℕ) : ZMod q) ^ (j : ℕ)).val, ZMod.val_lt _⟩) :
        MvPolynomial (Fin d × Fin q) K))
    (fun _ => 1) fun i _ => isHomogeneous_X K _
  simpa using h

/-- The stitched Nisan-Wigderson polynomial `∑_{i = ⌊d/30⌋}^{⌈d/2⌉} y_i · NW_{q, d, i}`
used in Theorem 5.7 (`sec_upt_lb.tex:215-217`).
Variables are `Fin d × Fin q ⊕ Fin (d + 1)`, with `Sum.inl` for `x`-variables and `Sum.inr i`
for `y_i`. -/
noncomputable def stitchedNWPoly (K : Type*) [CommSemiring K] (q d : ℕ) [NeZero q] :
    MvPolynomial ((Fin d × Fin q) ⊕ Fin (d + 1)) K :=
  ∑ i : Fin (d + 1),
    if d / 30 ≤ (i : ℕ) ∧ (i : ℕ) ≤ (d + 1) / 2 then
      X (Sum.inr i) * rename Sum.inl (nwPoly K q d i)
    else 0

theorem stitchedNWPoly_eq_sum (K : Type*) [CommSemiring K] (q d : ℕ) [NeZero q] :
    stitchedNWPoly K q d =
      ∑ i : Fin (d + 1),
        if d / 30 ≤ (i : ℕ) ∧ (i : ℕ) ≤ (d + 1) / 2 then
          X (Sum.inr i) * rename Sum.inl (nwPoly K q d i)
        else 0 := by
  rfl

theorem isHomogeneous_stitchedNWPoly (K : Type*) [CommSemiring K] (q d : ℕ) [NeZero q] :
    (stitchedNWPoly K q d).IsHomogeneous (d + 1) := by
  unfold stitchedNWPoly
  refine IsHomogeneous.sum _ _ _ fun i _ => ?_
  split_ifs
  · have h1 : (X (Sum.inr i) : MvPolynomial ((Fin d × Fin q) ⊕ Fin (d + 1)) K).IsHomogeneous 1 :=
      isHomogeneous_X K _
    have h2 :
        (rename (Sum.inl : Fin d × Fin q → (Fin d × Fin q) ⊕ Fin (d + 1))
          (nwPoly K q d i)).IsHomogeneous d :=
      IsHomogeneous.rename_isHomogeneous (isHomogeneous_nwPoly K q d i)
    simpa [add_comm] using h1.mul h2
  · exact isHomogeneous_zero _ _ _

end NisanWigderson

end Papers.arxiv_2211_07691
