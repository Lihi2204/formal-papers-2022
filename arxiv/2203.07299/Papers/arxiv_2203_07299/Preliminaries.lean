module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Lang, Aleš Nekvinda, "Embedding between
   Lebesgue and weak Lebesgue sequence spaces is strictly singular", arXiv:2203.07299 (v1),
   https://arxiv.org/abs/2203.07299. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fredholm.Inessential
public import PaperLib.Analysis.BanachLattice.LatticeNormedSpace.KrengelOperator
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Count
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Measure.Count
public import TauCeti.MeasureTheory.Function.DecreasingRearrangement
public import TauCeti.Topology.Order.DecreasingRearrangement

import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Preliminaries on Strictly Singular Operators, Sequence Function Spaces, and Rearrangements

This module formalizes the strictly singular characterizations, abstract sequence Banach function
spaces (`IsSeqFunctionNorm`, `SeqBanachFunctionSpace`), distribution function, non-increasing
rearrangements (`seqERearrangement`, `seqRearrangement`), errata witnesses, and support
rearrangement (`u^⋄`) from Section 2 of Jan Lang and Aleš Nekvinda, *Embedding between Lebesgue
and weak Lebesgue sequence spaces is strictly singular* (`arXiv:2203.07299v1`), in Lean with
standard axioms:

1. **Strictly singular characterizations**: topological-isomorphism
   (`isStrictlySingular_iff_no_closed_linearEquiv`) and unit-sphere infimum
   (`isStrictlySingular_iff_sInf_unit_eq_zero`) characterizations.
2. **Sequence Banach function spaces**: `IsSeqFunctionNorm` and `SeqBanachFunctionSpace`, with
   normed lattice structure and Riesz–Fischer completeness (`instCompleteSpace`).
3. **Distribution and rearrangements**: `seqDistFun`, `seqERearrangement`, `seqRearrangement`,
   `isLeast_seqRearrangement`, errata witnesses (`harmonicInv_isLeast_off_by_one`,
   `singleZero_dist_set_eq_Ioi`), and `supportRearrangement` (`u^⋄`).

## Main declarations

* `Papers.arxiv_2203_07299.fact_one_le_of_fact_one_lt`,
  `Papers.arxiv_2203_07299.fact_one_lt_ofNat_ennreal`
* `Papers.arxiv_2203_07299.isStrictlySingular_iff_no_closed_linearEquiv`,
  `Papers.arxiv_2203_07299.isStrictlySingular_iff_sInf_unit_eq_zero`
* `Papers.arxiv_2203_07299.IsSeqFunctionNorm`, `Papers.arxiv_2203_07299.SeqBanachFunctionSpace`
* `Papers.arxiv_2203_07299.seqDistFun`, `Papers.arxiv_2203_07299.seqERearrangement`,
  `Papers.arxiv_2203_07299.seqRearrangement`,
  `Papers.arxiv_2203_07299.isLeast_seqRearrangement`,
  `Papers.arxiv_2203_07299.harmonicInv_isLeast_off_by_one`,
  `Papers.arxiv_2203_07299.singleZero_dist_set_eq_Ioi`,
  `Papers.arxiv_2203_07299.supportRearrangement`,
  `Papers.arxiv_2203_07299.supportRearrangement_eq_seqRearrangement_sub`

## Source correspondence

Corresponds to `arXiv:2203.07299v1`, Section 2: Definitions 2.1–2.5, Remark 2.6, and eq. (2.1).
-/

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal lp

namespace Papers.arxiv_2203_07299

@[expose] public section

/-! ### 1. Scoped Exponent Helpers and Strictly Singular Characterizations -/

/-- Scoped helper deriving `Fact (1 ≤ p)` from `Fact (1 < p)`. -/
scoped instance fact_one_le_of_fact_one_lt {p : ℝ≥0∞} [h : Fact (1 < p)] : Fact (1 ≤ p) :=
  ⟨by exact h.out.le⟩

/-- Scoped helper deriving `Fact ((1 : ℝ≥0∞) < ofNat(n))` for numerals `n ≥ 2`. -/
scoped instance fact_one_lt_ofNat_ennreal (n : ℕ) [n.AtLeastTwo] :
    Fact ((1 : ℝ≥0∞) < ofNat(n)) :=
  ⟨Nat.one_lt_ofNat⟩

/-- Topological-isomorphism characterization of strictly singular operators: `T : X →L[ℝ] Y` is
strictly singular if and only if there is no closed infinite-dimensional subspace `Z ≤ X` admitting
a continuous linear equivalence onto `LinearMap.range (T.comp Z.subtypeL : Z →ₗ[ℝ] Y)` induced by
`T`. -/
theorem isStrictlySingular_iff_no_closed_linearEquiv
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →L[ℝ] Y) :
    T.IsStrictlySingular ↔
      ¬ ∃ Z : Submodule ℝ X, IsClosed (Z : Set X) ∧ ¬ Module.Finite ℝ Z ∧
        ∃ e : Z ≃L[ℝ] LinearMap.range (T.comp Z.subtypeL : Z →ₗ[ℝ] Y),
          ∀ z : Z, (e z : Y) = T z := by
  rw [T.isStrictlySingular_iff]
  constructor
  · rintro hT ⟨Z, hZ_closed, hZ_inf, e, he⟩
    let g : LinearMap.range (T.comp Z.subtypeL : Z →ₗ[ℝ] Y) →L[ℝ] Z := e.symm
    refine hT Z hZ_closed hZ_inf ⟨(‖g‖ + 1)⁻¹, inv_pos.mpr (by positivity), fun z ↦ ?_⟩
    have hnorm : ‖e z‖ = ‖T z‖ := by change ‖(e z : Y)‖ = ‖T z‖; rw [he z]
    have hz : ‖z‖ ≤ (‖g‖ + 1) * ‖T z‖ := by
      calc ‖z‖ = ‖g (e z)‖ := by rw [show g (e z) = e.symm (e z) from rfl, e.symm_apply_apply]
        _ ≤ ‖g‖ * ‖e z‖ := g.le_opNorm (e z)
        _ ≤ (‖g‖ + 1) * ‖e z‖ := by gcongr; linarith
        _ = (‖g‖ + 1) * ‖T z‖ := by rw [hnorm]
    exact (inv_mul_le_iff₀ (by positivity)).mpr hz
  · intro hno Z hZ_closed hZ_inf ⟨c, hc, hbd⟩
    let R := LinearMap.range (T.comp Z.subtypeL : Z →ₗ[ℝ] Y)
    let f : Z →ₗ[ℝ] R := LinearMap.rangeRestrict (T.comp Z.subtypeL : Z →ₗ[ℝ] Y)
    have hf_inj : Function.Injective f := fun z₁ z₂ h ↦ by
      have hval : T z₁ = T z₂ := congrArg (Subtype.val : R → Y) h
      have h0 : c * ‖z₁ - z₂‖ ≤ 0 := by
        simpa only [Submodule.coe_sub, map_sub, hval, sub_self, norm_zero] using hbd (z₁ - z₂)
      exact sub_eq_zero.mp (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right h0 hc))
    let e_lin : Z ≃ₗ[ℝ] R :=
      LinearEquiv.ofBijective f ⟨hf_inj, LinearMap.surjective_rangeRestrict _⟩
    have hinv_bd : ∀ y : R, ‖e_lin.symm y‖ ≤ c⁻¹ * ‖y‖ := fun y ↦ by
      have hy : (y : Y) = T (e_lin.symm y) :=
        (congrArg (Subtype.val : R → Y) (e_lin.apply_symm_apply y)).symm
      have hnorm : ‖y‖ = ‖T (e_lin.symm y)‖ := by change ‖(y : Y)‖ = _; rw [hy]
      exact (le_inv_mul_iff₀ hc).mpr (hnorm ▸ hbd (e_lin.symm y))
    exact hno ⟨Z, hZ_closed, hZ_inf,
      { toLinearEquiv := e_lin
        continuous_toFun := Continuous.subtype_mk (T.continuous.comp continuous_subtype_val) _
        continuous_invFun := (e_lin.symm.toLinearMap.mkContinuous c⁻¹ hinv_bd).continuous },
      fun _ ↦ rfl⟩

/-- Unit-sphere infimum characterization of strictly singular operators: `T : X →L[ℝ] Y` is
strictly singular if and only if on every infinite-dimensional subspace `Z ≤ X` (without requiring
closedness), `{r : ℝ | ∃ x ∈ Z, ‖x‖ = 1 ∧ r = ‖T x‖}` is nonempty, bounded below, and has infimum
`0`. -/
theorem isStrictlySingular_iff_sInf_unit_eq_zero
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →L[ℝ] Y) :
    T.IsStrictlySingular ↔
      ∀ Z : Submodule ℝ X, ¬ Module.Finite ℝ Z →
        {r : ℝ | ∃ x ∈ Z, ‖x‖ = 1 ∧ r = ‖T x‖}.Nonempty ∧
        BddBelow {r : ℝ | ∃ x ∈ Z, ‖x‖ = 1 ∧ r = ‖T x‖} ∧
        sInf {r : ℝ | ∃ x ∈ Z, ‖x‖ = 1 ∧ r = ‖T x‖} = 0 := by
  rw [T.isStrictlySingular_iff_forall_submodule]
  constructor
  · intro hT Z hZ_inf
    obtain ⟨v, hvZ, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := Z) fun hb ↦
      hZ_inf (by rw [hb]; infer_instance)
    have hne : {r : ℝ | ∃ x ∈ Z, ‖x‖ = 1 ∧ r = ‖T x‖}.Nonempty :=
      ⟨‖T (‖v‖⁻¹ • v)‖, ‖v‖⁻¹ • v, Z.smul_mem _ hvZ,
        by simp [norm_smul, inv_mul_cancel₀ (norm_pos_iff.mpr hv0).ne'], rfl⟩
    have hbdd : BddBelow {r : ℝ | ∃ x ∈ Z, ‖x‖ = 1 ∧ r = ‖T x‖} :=
      ⟨0, by rintro _ ⟨_, _, _, rfl⟩; exact norm_nonneg _⟩
    refine ⟨hne, hbdd, le_antisymm ?_ (le_csInf hne fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ norm_nonneg _)⟩
    by_contra! hpos
    refine hT Z hZ_inf ⟨sInf {r : ℝ | ∃ x ∈ Z, ‖x‖ = 1 ∧ r = ‖T x‖}, hpos, fun x ↦ ?_⟩
    by_cases hx0 : (x : X) = 0
    · simp [show x = 0 from Subtype.ext hx0]
    have hx_pos : 0 < ‖(x : X)‖ := norm_pos_iff.mpr hx0
    have hle := csInf_le hbdd ⟨‖(x : X)‖⁻¹ • (x : X), Z.smul_mem _ x.2,
      by simp [norm_smul, inv_mul_cancel₀ hx_pos.ne'], rfl⟩
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx_pos)] at hle
    exact (le_inv_mul_iff₀' hx_pos).mp hle
  · intro h Z hZ_inf ⟨c, hc, hbd⟩
    obtain ⟨hne, hbdd, hinf⟩ := h Z hZ_inf
    obtain ⟨_, ⟨x, hxZ, hx1, rfl⟩, hrc⟩ := (csInf_lt_iff hbdd hne).mp (hinf ▸ hc)
    have h1 : c * ‖x‖ ≤ ‖T x‖ := hbd ⟨x, hxZ⟩
    rw [hx1, mul_one] at h1; linarith

/-! ### 2. Sequence Banach Function Spaces and Riesz–Fischer Completeness -/

/-- Predicate expressing that `N : (ℕ → ℝ) → ℝ≥0∞` is a sequence Banach function norm. -/
structure IsSeqFunctionNorm (N : (ℕ → ℝ) → ℝ≥0∞) : Prop where
  /-- Subadditivity of `N` on real sequences. -/
  map_add_le : ∀ u v, N (u + v) ≤ N u + N v
  /-- Positive homogeneity of `N` under real scalar multiplication. -/
  map_smul : ∀ (c : ℝ) u, N (c • u) = ENNReal.ofReal |c| * N u
  /-- Faithfulness: `N u = 0` if and only if `u = 0`. -/
  eq_zero_iff : ∀ u, N u = 0 ↔ u = 0
  /-- Invariance under taking coordinatewise absolute values. -/
  map_abs : ∀ u, N u = N |u|
  /-- Solidity: coordinatewise domination of moduli implies domination under `N`. -/
  mono_abs : ∀ u v, |u| ≤ |v| → N u ≤ N v
  /-- Monotone convergence property for nonnegative coordinatewise increasing sequences. -/
  tendsto_of_monotone :
    ∀ (u : ℕ → ℕ → ℝ) (v : ℕ → ℝ), (∀ i, 0 ≤ u 0 i) → Monotone u →
      (∀ i, Tendsto (fun n ↦ u n i) atTop (𝓝 (v i))) → Tendsto (fun n ↦ N (u n)) atTop (𝓝 (N v))
  /-- Finiteness on sequences of finite support. -/
  lt_top_of_finite_support : ∀ u, (Function.support u).Finite → N u < ∞

namespace IsSeqFunctionNorm

variable {N : (ℕ → ℝ) → ℝ≥0∞}

/-- A sequence Banach function norm vanishes on the zero sequence. -/
theorem map_zero (hN : IsSeqFunctionNorm N) : N 0 = 0 := (hN.eq_zero_iff 0).mpr rfl

/-- Invariance of a sequence Banach function norm under negation. -/
theorem map_neg (hN : IsSeqFunctionNorm N) (u : ℕ → ℝ) : N (-u) = N u := by
  simpa only [neg_one_smul, abs_neg, abs_one, ENNReal.ofReal_one, one_mul] using
    hN.map_smul (-1 : ℝ) u

/-- Every coordinate basis vector `Pi.single i 1` has strictly positive, finite norm `N`. -/
theorem single_one_pos_and_lt_top (hN : IsSeqFunctionNorm N) (i : ℕ) :
    0 < N (Pi.single i 1) ∧ N (Pi.single i 1) < ∞ :=
  ⟨pos_iff_ne_zero.mpr fun h0 ↦ by have h := congrFun ((hN.eq_zero_iff _).mp h0) i; simp at h,
    hN.lt_top_of_finite_support _ <| (Set.finite_singleton i).subset fun _ hj ↦ by
      by_contra hji; exact hj (Pi.single_eq_of_ne hji 1)⟩

/-- Coordinate lower bound `|u i| * N (Pi.single i 1) ≤ N u` in `ℝ≥0∞`. -/
theorem ofReal_abs_mul_single_le (hN : IsSeqFunctionNorm N) (u : ℕ → ℝ) (i : ℕ) :
    ENNReal.ofReal |u i| * N (Pi.single i 1) ≤ N u := by
  rw [← hN.map_smul (u i) (Pi.single i 1)]
  refine hN.mono_abs _ _ fun j ↦ ?_
  by_cases hji : j = i
  · subst hji; simp
  · simp [hji]

end IsSeqFunctionNorm

private lemma abs_sup_le_add_abs (a b : ℝ) : |a ⊔ b| ≤ |a| + |b| := by
  rcases le_total a b with h | h
  · rw [sup_eq_right.mpr h]; linarith [abs_nonneg a]
  · rw [sup_eq_left.mpr h]; linarith [abs_nonneg b]

private lemma abs_inf_le_add_abs (a b : ℝ) : |a ⊓ b| ≤ |a| + |b| := by
  rcases le_total a b with h | h
  · rw [inf_eq_left.mpr h]; linarith [abs_nonneg b]
  · rw [inf_eq_right.mpr h]; linarith [abs_nonneg a]

/-- Sequence Banach function space `{u : ℕ → ℝ | N u < ∞}` associated to `N : (ℕ → ℝ) → ℝ≥0∞`. -/
@[ext]
structure SeqBanachFunctionSpace (N : (ℕ → ℝ) → ℝ≥0∞) where
  /-- Underlying real sequence. -/
  toSeq : ℕ → ℝ
  /-- Finiteness of `N`. -/
  eNorm_lt_top : N toSeq < ∞

namespace SeqBanachFunctionSpace

variable {N : (ℕ → ℝ) → ℝ≥0∞}

/-- Coercion of elements of `SeqBanachFunctionSpace N` to sequences `ℕ → ℝ`. -/
instance instFunLike : FunLike (SeqBanachFunctionSpace N) ℕ ℝ where
  coe := SeqBanachFunctionSpace.toSeq
  coe_injective _ _ h := by exact SeqBanachFunctionSpace.ext h

@[simp, grind =] theorem coe_mk (u : ℕ → ℝ) (hu : N u < ∞) :
    ((⟨u, hu⟩ : SeqBanachFunctionSpace N) : ℕ → ℝ) = u := rfl
@[simp, grind =] theorem mk_apply (u : ℕ → ℝ) (hu : N u < ∞) (i : ℕ) :
    (⟨u, hu⟩ : SeqBanachFunctionSpace N) i = u i := rfl

/-- Coordinatewise partial order on `SeqBanachFunctionSpace N`. -/
instance instPartialOrder : PartialOrder (SeqBanachFunctionSpace N) :=
  PartialOrder.lift (⇑) DFunLike.coe_injective

/-- Coordinatewise characterization of `≤` on `SeqBanachFunctionSpace N`. -/
theorem le_def {u v : SeqBanachFunctionSpace N} : u ≤ v ↔ ∀ i, u i ≤ v i := Iff.rfl

section WithNorm

variable [hN : Fact (IsSeqFunctionNorm N)]

/-- Zero element of `SeqBanachFunctionSpace N`. -/
instance instZero : Zero (SeqBanachFunctionSpace N) :=
  ⟨⟨0, by rw [hN.out.map_zero]; exact ENNReal.zero_lt_top⟩⟩
/-- Coordinatewise addition on `SeqBanachFunctionSpace N`. -/
instance instAdd : Add (SeqBanachFunctionSpace N) :=
  ⟨fun u v ↦ ⟨(u : ℕ → ℝ) + v, by
    exact (hN.out.map_add_le u v).trans_lt
      (ENNReal.add_lt_top.mpr ⟨u.eNorm_lt_top, v.eNorm_lt_top⟩)⟩⟩
/-- Coordinatewise negation on `SeqBanachFunctionSpace N`. -/
instance instNeg : Neg (SeqBanachFunctionSpace N) :=
  ⟨fun u ↦ ⟨-u, by exact (hN.out.map_neg u).trans_lt u.eNorm_lt_top⟩⟩
/-- Coordinatewise subtraction on `SeqBanachFunctionSpace N`. -/
instance instSub : Sub (SeqBanachFunctionSpace N) :=
  ⟨fun u v ↦ ⟨(u : ℕ → ℝ) - v, by
    rw [sub_eq_add_neg]
    exact (hN.out.map_add_le u (-v)).trans_lt
      (ENNReal.add_lt_top.mpr ⟨u.eNorm_lt_top, (hN.out.map_neg v).trans_lt v.eNorm_lt_top⟩)⟩⟩
/-- Real scalar multiplication on `SeqBanachFunctionSpace N`. -/
instance instSMulReal : SMul ℝ (SeqBanachFunctionSpace N) :=
  ⟨fun c u ↦ ⟨c • (u : ℕ → ℝ), by
    exact (hN.out.map_smul c u).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top u.eNorm_lt_top)⟩⟩
/-- Natural-number scalar multiplication on `SeqBanachFunctionSpace N`. -/
instance instSMulNat : SMul ℕ (SeqBanachFunctionSpace N) :=
  ⟨fun n u ↦ ⟨n • (u : ℕ → ℝ), by
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    exact (hN.out.map_smul (n : ℝ) u).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top u.eNorm_lt_top)⟩⟩
/-- Integer scalar multiplication on `SeqBanachFunctionSpace N`. -/
instance instSMulInt : SMul ℤ (SeqBanachFunctionSpace N) :=
  ⟨fun z u ↦ ⟨z • (u : ℕ → ℝ), by
    rw [← Int.cast_smul_eq_zsmul ℝ]
    exact (hN.out.map_smul (z : ℝ) u).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top u.eNorm_lt_top)⟩⟩

@[simp, grind =] theorem coe_zero : ((0 : SeqBanachFunctionSpace N) : ℕ → ℝ) = 0 := rfl
@[simp, grind =] theorem coe_add (u v : SeqBanachFunctionSpace N) :
    ((u + v : SeqBanachFunctionSpace N) : ℕ → ℝ) = u + v := rfl
@[simp, grind =] theorem coe_neg (u : SeqBanachFunctionSpace N) :
    ((-u : SeqBanachFunctionSpace N) : ℕ → ℝ) = -u := rfl
@[simp, grind =] theorem coe_sub (u v : SeqBanachFunctionSpace N) :
    ((u - v : SeqBanachFunctionSpace N) : ℕ → ℝ) = u - v := rfl
@[simp, grind =] theorem coe_smul (c : ℝ) (u : SeqBanachFunctionSpace N) :
    ((c • u : SeqBanachFunctionSpace N) : ℕ → ℝ) = c • (u : ℕ → ℝ) := rfl
@[simp, grind =] theorem zero_apply (i : ℕ) : (0 : SeqBanachFunctionSpace N) i = 0 := rfl
@[simp, grind =] theorem add_apply (u v : SeqBanachFunctionSpace N) (i : ℕ) :
    (u + v) i = u i + v i := rfl
@[simp, grind =] theorem neg_apply (u : SeqBanachFunctionSpace N) (i : ℕ) : (-u) i = -u i := rfl
@[simp, grind =] theorem sub_apply (u v : SeqBanachFunctionSpace N) (i : ℕ) :
    (u - v) i = u i - v i := rfl
@[simp, grind =] theorem smul_apply (c : ℝ) (u : SeqBanachFunctionSpace N) (i : ℕ) :
    (c • u) i = c * u i := rfl

/-- Additive commutative group structure on `SeqBanachFunctionSpace N`. -/
instance instAddCommGroup : AddCommGroup (SeqBanachFunctionSpace N) :=
  DFunLike.coe_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
/-- Real vector space structure on `SeqBanachFunctionSpace N`. -/
instance instModuleReal : Module ℝ (SeqBanachFunctionSpace N) :=
  DFunLike.coe_injective.module ℝ
    { toFun := (⇑), map_zero' := rfl, map_add' := fun _ _ ↦ rfl } (fun _ _ ↦ rfl)

private lemma abs_add_abs_lt_top (u v : SeqBanachFunctionSpace N) :
    N (|(u : ℕ → ℝ)| + |(v : ℕ → ℝ)|) < ∞ :=
  (hN.out.map_add_le _ _).trans_lt (ENNReal.add_lt_top.mpr
    ⟨(hN.out.map_abs u).symm.trans_lt u.eNorm_lt_top,
      (hN.out.map_abs v).symm.trans_lt v.eNorm_lt_top⟩)

/-- Coordinatewise lattice structure on `SeqBanachFunctionSpace N`. -/
instance instLattice : Lattice (SeqBanachFunctionSpace N) where
  sup u v := ⟨fun i ↦ u i ⊔ v i, by
    refine (hN.out.mono_abs _ _ fun i ↦ ?_).trans_lt (abs_add_abs_lt_top u v)
    exact (abs_sup_le_add_abs (u i) (v i)).trans (le_abs_self _)⟩
  inf u v := ⟨fun i ↦ u i ⊓ v i, by
    refine (hN.out.mono_abs _ _ fun i ↦ ?_).trans_lt (abs_add_abs_lt_top u v)
    exact (abs_inf_le_add_abs (u i) (v i)).trans (le_abs_self _)⟩
  le_sup_left _ _ _ := by exact le_sup_left
  le_sup_right _ _ _ := by exact le_sup_right
  sup_le _ _ _ h₁ h₂ i := by exact sup_le (h₁ i) (h₂ i)
  inf_le_left _ _ _ := by exact inf_le_left
  inf_le_right _ _ _ := by exact inf_le_right
  le_inf _ _ _ h₁ h₂ i := by exact le_inf (h₁ i) (h₂ i)

@[simp, grind =] theorem sup_apply (u v : SeqBanachFunctionSpace N) (i : ℕ) :
    (u ⊔ v) i = u i ⊔ v i := rfl
@[simp, grind =] theorem inf_apply (u v : SeqBanachFunctionSpace N) (i : ℕ) :
    (u ⊓ v) i = u i ⊓ v i := rfl
@[simp, grind =] theorem abs_apply (u : SeqBanachFunctionSpace N) (i : ℕ) : |u| i = |u i| := by
  change (u ⊔ -u) i = |u i|; rw [sup_apply, neg_apply, abs_eq_max_neg]

/-- Translation-invariant order on `SeqBanachFunctionSpace N`. -/
instance instIsOrderedAddMonoid : IsOrderedAddMonoid (SeqBanachFunctionSpace N) where
  add_le_add_left _ _ huv w i := by exact add_le_add_left (huv i) (w i)

/-- Real norm `‖u‖ = (N u).toReal` on `SeqBanachFunctionSpace N`. -/
noncomputable instance instNorm : Norm (SeqBanachFunctionSpace N) := ⟨fun u ↦ (N u).toReal⟩

/-- Normed space core axioms for `SeqBanachFunctionSpace N`. -/
theorem normedSpaceCore : NormedSpace.Core ℝ (SeqBanachFunctionSpace N) where
  norm_nonneg _ := ENNReal.toReal_nonneg
  norm_smul c u := by
    change (N (c • (u : ℕ → ℝ))).toReal = ‖c‖ * (N u).toReal
    rw [Real.norm_eq_abs, hN.out.map_smul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg c)]
  norm_triangle u v := by
    change (N ((u : ℕ → ℝ) + v)).toReal ≤ (N (u : ℕ → ℝ)).toReal + (N (v : ℕ → ℝ)).toReal
    have hu : N (u : ℕ → ℝ) ≠ ∞ := u.eNorm_lt_top.ne
    have hv : N (v : ℕ → ℝ) ≠ ∞ := v.eNorm_lt_top.ne
    rw [← ENNReal.toReal_add hu hv]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hu, hv⟩) (hN.out.map_add_le u v)
  norm_eq_zero_iff u := by
    change (N (u : ℕ → ℝ)).toReal = 0 ↔ u = 0
    have hu : N (u : ℕ → ℝ) ≠ ∞ := u.eNorm_lt_top.ne
    rw [ENNReal.toReal_eq_zero_iff, or_iff_left hu, hN.out.eq_zero_iff]
    exact ⟨fun h ↦ DFunLike.coe_injective h, fun h ↦ congrArg DFunLike.coe h⟩

/-- Normed additive commutative group structure on `SeqBanachFunctionSpace N`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (SeqBanachFunctionSpace N) :=
  NormedAddCommGroup.ofCore normedSpaceCore

omit hN in
/-- Definitional unfolding of the norm on `SeqBanachFunctionSpace N`. -/
theorem norm_def (u : SeqBanachFunctionSpace N) : ‖u‖ = (N u).toReal := rfl

omit hN in
/-- Recovery of `N u` from `‖u‖` on `SeqBanachFunctionSpace N`. -/
@[simp, grind =] theorem ofReal_norm (u : SeqBanachFunctionSpace N) :
    ENNReal.ofReal ‖u‖ = N u := ENNReal.ofReal_toReal u.eNorm_lt_top.ne

/-- Real normed space structure on `SeqBanachFunctionSpace N`. -/
noncomputable instance instNormedSpace : NormedSpace ℝ (SeqBanachFunctionSpace N) :=
  NormedSpace.ofCore normedSpaceCore

/-- Monotonicity of nonnegative scalar multiplication on `SeqBanachFunctionSpace N`. -/
instance instPosSMulMono : PosSMulMono ℝ (SeqBanachFunctionSpace N) where
  smul_le_smul_of_nonneg_left _ hc _ _ huv i := by exact mul_le_mul_of_nonneg_left (huv i) hc

/-- Solidity of the norm on `SeqBanachFunctionSpace N`. -/
instance instHasSolidNorm : HasSolidNorm (SeqBanachFunctionSpace N) where
  solid u v huv := by
    rw [norm_def, norm_def]
    refine ENNReal.toReal_mono v.eNorm_lt_top.ne (hN.out.mono_abs u v fun i ↦ ?_)
    have hi : |u| i ≤ |v| i := huv i
    simpa only [abs_apply, Pi.abs_apply] using hi

/-- Boundedness of coordinate evaluation on `SeqBanachFunctionSpace N`. -/
theorem norm_apply_le_mul_norm (u : SeqBanachFunctionSpace N) (i : ℕ) :
    |u i| ≤ (N (Pi.single i 1)).toReal⁻¹ * ‖u‖ := by
  obtain ⟨hpos, hlt⟩ := hN.out.single_one_pos_and_lt_top i
  have hle : (ENNReal.ofReal |u i| * N (Pi.single i 1)).toReal ≤ ‖u‖ := by
    rw [norm_def]; exact ENNReal.toReal_mono u.eNorm_lt_top.ne (hN.out.ofReal_abs_mul_single_le u i)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)] at hle
  exact (le_inv_mul_iff₀' (ENNReal.toReal_pos hpos.ne' hlt.ne)).mpr hle

/-- **Riesz–Fischer completeness theorem** for sequence Banach function spaces. -/
instance instCompleteSpace : CompleteSpace (SeqBanachFunctionSpace N) := by
  refine Metric.complete_of_convergent_controlled_sequences
    (fun k ↦ (1 / 2 : ℝ) ^ k) (fun _ ↦ by positivity) fun u hu ↦ ?_
  have hcauchy_coord : ∀ i : ℕ, CauchySeq (fun n ↦ u n i) := fun i ↦ by
    rw [Metric.cauchySeq_iff]; intro ε hε
    let C : ℝ := (N (Pi.single i 1)).toReal⁻¹
    have hC_nn : 0 ≤ C := inv_nonneg.mpr ENNReal.toReal_nonneg
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (div_pos hε (by linarith : 0 < C + 1))
      (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨K, fun m hm n hn ↦ ?_⟩; rw [Real.dist_eq, ← sub_apply]
    calc |(u m - u n) i| ≤ C * ‖u m - u n‖ := norm_apply_le_mul_norm (u m - u n) i
      _ ≤ (C + 1) * ‖u m - u n‖ := by nlinarith [norm_nonneg (u m - u n)]
      _ = (C + 1) * dist (u m) (u n) := by rw [dist_eq_norm]
      _ < (C + 1) * (ε / (C + 1)) :=
          mul_lt_mul_of_pos_left ((hu K m n hm hn).trans hK) (by linarith)
      _ = ε := mul_div_cancel₀ ε (by linarith)
  choose v hv using fun i ↦ cauchySeq_tendsto_of_complete (hcauchy_coord i)
  let d : ℕ → SeqBanachFunctionSpace N := fun k ↦ u (k + 1) - u k
  have hd_norm : ∀ k : ℕ, ‖d k‖ ≤ (1 / 2 : ℝ) ^ k := fun k ↦ by
    dsimp only [d]; rw [← dist_eq_norm, dist_comm]; exact (hu k k (k + 1) le_rfl (Nat.le_succ k)).le
  have hd_enorm : ∀ k : ℕ, N (d k) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := fun k ↦ by
    rw [← ofReal_norm (d k)]; exact ENNReal.ofReal_le_ofReal (hd_norm k)
  have hgeom_sum : ∀ m r : ℕ,
      ∑ k ∈ Finset.range r, (1 / 2 : ℝ) ^ (m + k) ≤ 2 * (1 / 2 : ℝ) ^ m := fun m r ↦ by
    rw [show ∑ k ∈ Finset.range r, (1 / 2 : ℝ) ^ (m + k) =
      (1 / 2 : ℝ) ^ m * ∑ k ∈ Finset.range r, (1 / 2 : ℝ) ^ k by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ pow_add _ m k,
      geom_sum_eq (by norm_num)]
    have h0 : 0 ≤ (1 / 2 : ℝ) ^ r := by positivity
    nlinarith [(by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m),
      show ((1 / 2 : ℝ) ^ r - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ r by ring]
  have htail_enorm : ∀ m : ℕ, N (v - u m) ≤ ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ m) := fun m ↦ by
    have hsum_coord : ∀ i : ℕ, Summable (fun k : ℕ ↦ |d (m + k) i|) := fun i ↦
      Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
        (fun k ↦ (norm_apply_le_mul_norm (d (m + k)) i).trans
          (mul_le_mul_of_nonneg_left (hd_norm (m + k)) (inv_nonneg.mpr ENNReal.toReal_nonneg)))
        (((summable_geometric_of_lt_one (by positivity) (by norm_num)).comp_injective
          (add_right_injective m)).mul_left (N (Pi.single i 1)).toReal⁻¹)
    let W : ℕ → ℕ → ℝ := fun r i ↦ ∑ k ∈ Finset.range r, |d (m + k) i|
    let w : ℕ → ℝ := fun i ↦ ∑' k : ℕ, |d (m + k) i|
    have hW_lim : ∀ i : ℕ, Tendsto (fun r ↦ W r i) atTop (𝓝 (w i)) := fun i ↦
      (hsum_coord i).hasSum.tendsto_sum_nat
    have hNW_le : ∀ r : ℕ, N (W r) ≤ ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ m) := fun r ↦ by
      have hind : N (W r) ≤ ∑ k ∈ Finset.range r, ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + k)) := by
        induction r with
        | zero => simp [show W 0 = 0 by ext; simp [W], hN.out.map_zero]
        | succ r ih =>
          rw [show W (r + 1) = W r + |(d (m + r) : ℕ → ℝ)| by
            ext i; simp [W, Finset.sum_range_succ], Finset.sum_range_succ]
          exact (hN.out.map_add_le _ _).trans
            (add_le_add ih ((hN.out.map_abs _).symm.trans_le (hd_enorm (m + r))))
      exact hind.trans ((ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity).symm.trans_le
        (ENNReal.ofReal_le_ofReal (hgeom_sum m r)))
    have hNw_le : N w ≤ ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ m) :=
      le_of_tendsto (hN.out.tendsto_of_monotone W w (fun _ ↦ by simp [W])
        (fun _ _ hr _ ↦ Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hr)
          fun _ _ _ ↦ abs_nonneg _) hW_lim) (Eventually.of_forall hNW_le)
    have hvw_le : |v - (u m : ℕ → ℝ)| ≤ |w| := fun i ↦ by
      have htel : ∀ r : ℕ, |u (r + m) i - u m i| ≤ W r i := fun r ↦ by
        induction r with
        | zero => simp [W]
        | succ r ih =>
          have hsplit : u (r + 1 + m) i - u m i = (u (r + m) i - u m i) + d (m + r) i := by
            have h1 : r + 1 + m = m + r + 1 := by omega
            have h2 : r + m = m + r := by omega
            change u (r + 1 + m) i - u m i =
              (u (r + m) i - u m i) + (u (m + r + 1) i - u (m + r) i)
            rw [h1, h2]; ring
          rw [hsplit]
          simpa only [W, Finset.sum_range_succ] using (abs_add_le _ _).trans (add_le_add ih le_rfl)
      exact (le_of_tendsto_of_tendsto
        ((((hv i).comp (tendsto_add_atTop_nat m)).sub_const (u m i)).abs)
        (hW_lim i) (Eventually.of_forall htel)).trans (le_abs_self (w i))
    exact (hN.out.mono_abs _ _ hvw_le).trans hNw_le
  have hv_lt : N v < ∞ := by
    rw [show v = (v - u 0) + u 0 from (sub_add_cancel v (u 0)).symm]
    exact (hN.out.map_add_le _ _).trans_lt
      (ENNReal.add_lt_top.mpr ⟨(htail_enorm 0).trans_lt ENNReal.ofReal_lt_top, (u 0).eNorm_lt_top⟩)
  refine ⟨⟨v, hv_lt⟩, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
  refine eventually_atTop.mpr ⟨M, fun m hm ↦ ?_⟩
  rw [dist_comm, dist_eq_norm, norm_def, coe_sub, coe_mk]
  have hle : (N (v - u m)).toReal ≤ 2 * (1 / 2 : ℝ) ^ m := by
    rw [← ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ m)]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (htail_enorm m)
  linarith [pow_le_pow_of_le_one (by positivity : (0 : ℝ) ≤ 1 / 2) (by norm_num) hm]

end WithNorm

end SeqBanachFunctionSpace

/-! ### 3. Distribution Function, Rearrangements, Errata Counterexamples, and `u^⋄` -/

/-- Distribution function `μ_a(λ) = #{i ∈ ℕ | |a i| > λ}` of `a : ℕ → ℝ`, valued in `ℕ∞`. -/
noncomputable def seqDistFun (a : ℕ → ℝ) (lam : ℝ) : ℕ∞ := Set.encard {i : ℕ | lam < |a i|}

/-- Definitional unfolding of `seqDistFun`. -/
theorem seqDistFun_def (a : ℕ → ℝ) (lam : ℝ) :
    seqDistFun a lam = Set.encard {i : ℕ | lam < |a i|} := rfl

/-- Coercion of `seqDistFun a lam` (`0 ≤ lam`) to `ℝ≥0∞` as counting measure of the superlevel
set. -/
theorem coe_seqDistFun_eq_count (a : ℕ → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    (seqDistFun a lam : ℝ≥0∞) = Measure.count {i : ℕ | ENNReal.ofReal lam < ‖a i‖ₑ} := by
  rw [Measure.count_apply .of_discrete, seqDistFun_def]
  congr 2; ext i
  simp only [mem_ofPred_eq, ← ofReal_norm, Real.norm_eq_abs,
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg hlam]

/-- For every null sequence `a ∈ c_0` and `0 < lam`, `{i | lam < |a i|}` is finite and
`seqDistFun a lam < ⊤`. -/
theorem seqDistFun_lt_top_of_tendsto_zero {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0))
    {lam : ℝ} (hlam : 0 < lam) :
    {i : ℕ | lam < |a i|}.Finite ∧ seqDistFun a lam < ⊤ := by
  have hfin : {i : ℕ | lam < |a i|}.Finite := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_zero_iff_norm_tendsto_zero.mp ha).eventually
      (gt_mem_nhds hlam))
    exact (Set.finite_Iio N).subset fun i (hi : lam < |a i|) ↦ by
      by_contra hge; exact hi.not_gt (by simpa only [Real.norm_eq_abs] using hN i (not_lt.mp hge))
  exact ⟨hfin, Set.encard_lt_top_iff.mpr hfin⟩

/-- Extended-real non-increasing rearrangement `u*(j)` of `u : ℕ → ℝ` at 0-based index `j : ℕ`. -/
noncomputable def seqERearrangement (u : ℕ → ℝ) (j : ℕ) : ℝ≥0∞ :=
  Measure.count.decreasingRearrangement (‖u ·‖ₑ) j

/-- Definitional unfolding of `seqERearrangement`. -/
theorem seqERearrangement_def (u : ℕ → ℝ) (j : ℕ) :
    seqERearrangement u j = Measure.count.decreasingRearrangement (‖u ·‖ₑ) j := rfl

/-- Real-valued non-increasing rearrangement `a*(j)` of `a : ℕ → ℝ` at 0-based index `j : ℕ`. -/
noncomputable def seqRearrangement (a : ℕ → ℝ) (j : ℕ) : ℝ :=
  TauCeti.decreasingRearrangement (fun i ↦ |a i|) j

/-- Definitional unfolding of `seqRearrangement`. -/
theorem seqRearrangement_def (a : ℕ → ℝ) (j : ℕ) :
    seqRearrangement a j = TauCeti.decreasingRearrangement (fun i ↦ |a i|) j := rfl

/-- Antitonicity of `seqERearrangement u`. -/
theorem antitone_seqERearrangement (u : ℕ → ℝ) : Antitone (seqERearrangement u) :=
  fun _ _ h ↦ Measure.count.antitone_decreasingRearrangement (‖u ·‖ₑ) (Nat.cast_le.mpr h)

/-- Antitonicity of `seqRearrangement a` for bounded sequences. -/
theorem antitone_seqRearrangement {a : ℕ → ℝ} (_hbdd : BddAbove (Set.range fun i ↦ |a i|)) :
    Antitone (seqRearrangement a) := fun _ _ h ↦ TauCeti.antitone_decreasingRearrangement h

/-- Nonnegativity of `seqRearrangement a j`. -/
theorem seqRearrangement_nonneg (a : ℕ → ℝ) (j : ℕ) : 0 ≤ seqRearrangement a j :=
  TauCeti.decreasingRearrangement_nonneg j

/-- The counting-measure decreasing rearrangement is constant on each unit interval `[j, j + 1)`. -/
theorem count_decreasingRearrangement_eq_seqERearrangement (u : ℕ → ℝ) (j : ℕ)
    {s : ℝ} (hs : s ∈ Set.Ico (j : ℝ) ((j : ℝ) + 1)) :
    Measure.count.decreasingRearrangement (‖u ·‖ₑ) s = seqERearrangement u j := by
  refine eq_of_forall_lt_iff fun c ↦ ?_
  rw [Measure.lt_decreasingRearrangement_iff, seqERearrangement_def,
    Measure.lt_decreasingRearrangement_iff]
  by_cases hinf : {i : ℕ | c < ‖u i‖ₑ}.Infinite
  · rw [Measure.count_apply_infinite hinf]; simp
  · have hfin : {i : ℕ | c < ‖u i‖ₑ}.Finite := Set.not_infinite.mp hinf
    rw [Measure.count_apply_finite _ hfin]
    have hs0 : 0 ≤ s := (Nat.cast_nonneg j).trans hs.1
    rw [ENNReal.ofReal_natCast, Nat.cast_lt, ← ENNReal.ofReal_natCast hfin.toFinset.card,
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs0]
    refine ⟨fun hsk ↦ ?_, fun hjk ↦ hs.2.trans_le (by exact_mod_cast Nat.succ_le_of_lt hjk)⟩
    by_contra! hkj; exact hsk.not_ge ((Nat.cast_le.mpr hkj).trans hs.1)

/-- Agreement of `seqERearrangement u` and `ENNReal.ofReal (seqRearrangement u j)` for bounded `u`.
-/
theorem seqERearrangement_eq_ofReal {u : ℕ → ℝ}
    (hbdd : BddAbove (Set.range fun i ↦ |u i|)) (j : ℕ) :
    seqERearrangement u j = ENNReal.ofReal (seqRearrangement u j) := by
  have ⟨M, hM⟩ := hbdd
  let M' : ℝ := max M 0
  have hlt_top : seqERearrangement u j < ∞ := by
    have hle : seqERearrangement u j ≤ ENNReal.ofReal M' := by
      rw [seqERearrangement_def, Measure.decreasingRearrangement_le_iff]
      have hemp : {i : ℕ | ENNReal.ofReal M' < ‖u i‖ₑ} = ∅ := by
        ext i; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt, ← ofReal_norm,
          Real.norm_eq_abs]
        exact ENNReal.ofReal_le_ofReal ((hM ⟨i, rfl⟩).trans (le_max_left M 0))
      simp [hemp]
    exact hle.trans_lt ENNReal.ofReal_lt_top
  have hkey : ∀ r : ℝ, 0 ≤ r →
      (r < (seqERearrangement u j).toReal ↔ r < seqRearrangement u j) := fun r hr ↦ by
    rw [← ENNReal.ofReal_lt_iff_lt_toReal hr hlt_top.ne, seqERearrangement_def,
      Measure.lt_decreasingRearrangement_iff, ← coe_seqDistFun_eq_count u hr,
      ENNReal.ofReal_natCast, seqRearrangement_def, TauCeti.lt_decreasingRearrangement_iff hbdd hr]
    change ((j : ℕ∞) : ℝ≥0∞) < (seqDistFun u r : ℝ≥0∞) ↔ _
    rw [ENat.toENNReal_lt, seqDistFun_def]
    constructor
    · intro hlt
      obtain ⟨t, -, ht_sub, ht_card⟩ := Set.exists_superset_subset_encard_eq (s := ∅)
        (empty_subset _) (by simp) (Order.add_one_le_of_lt hlt)
      have ht_fin : t.Finite := Set.encard_lt_top_iff.mp
        (by rw [ht_card]; exact ENat.natCast_lt_top _)
      refine ⟨ht_fin.toFinset, ?_, fun i hi ↦ ht_sub (ht_fin.mem_toFinset.mp hi)⟩
      have hc := ht_fin.encard_eq_coe_toFinset_card; rw [ht_card] at hc; exact_mod_cast hc.symm
    · rintro ⟨s, hs_card, hs_sub⟩
      have hle : ((j + 1 : ℕ) : ℕ∞) ≤ {i : ℕ | r < |u i|}.encard := by
        rw [← hs_card, ← Set.encard_coe_eq_coe_finsetCard]
        exact Set.encard_le_encard fun i hi ↦ hs_sub i (Finset.mem_coe.mp hi)
      exact (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self j)).trans_le hle
  have h_eq : (seqERearrangement u j).toReal = seqRearrangement u j := by
    rcases lt_trichotomy (seqERearrangement u j).toReal (seqRearrangement u j) with h | h | h
    · exact absurd ((hkey _ ENNReal.toReal_nonneg).mpr h) (lt_irrefl _)
    · exact h
    · exact absurd ((hkey _ (seqRearrangement_nonneg u j)).mp h) (lt_irrefl _)
  rw [← h_eq, ENNReal.ofReal_toReal hlt_top.ne]

/-- If `{|u i|}` is unbounded above, then `seqERearrangement u j = ∞` for every `j : ℕ`. -/
theorem seqERearrangement_eq_top_of_not_bddAbove {u : ℕ → ℝ}
    (hunbdd : ¬ BddAbove (Set.range fun i ↦ |u i|)) (j : ℕ) : seqERearrangement u j = ∞ := by
  refine top_unique (le_of_forall_lt fun c hc ↦ ?_)
  rw [seqERearrangement_def, Measure.lt_decreasingRearrangement_iff]
  have hinf : {i : ℕ | c.toReal < |u i|}.Infinite := fun hfin ↦ hunbdd <| by
    by_cases hne : hfin.toFinset.Nonempty
    · refine ⟨max c.toReal (hfin.toFinset.sup' hne fun i ↦ |u i|), ?_⟩
      rintro _ ⟨i, rfl⟩; dsimp only
      by_cases hi : c.toReal < |u i|
      · exact (Finset.le_sup' (fun k ↦ |u k|) (hfin.mem_toFinset.mpr hi)).trans (le_max_right _ _)
      · exact (not_lt.mp hi).trans (le_max_left _ _)
    · refine ⟨c.toReal, ?_⟩; rintro _ ⟨i, rfl⟩; by_contra! hgt
      exact hne ⟨i, hfin.mem_toFinset.mpr hgt⟩
  have hsub : {i : ℕ | c.toReal < |u i|} ⊆ {i : ℕ | c < ‖u i‖ₑ} := fun i hi ↦ by
    rw [mem_ofPred_eq, ← ENNReal.ofReal_toReal hc.ne, ← ofReal_norm, Real.norm_eq_abs]
    exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg |>.mpr hi
  rw [Measure.count_apply_infinite (hinf.mono hsub)]; exact ENNReal.ofReal_lt_top

/-- **Minimum characterization of `seqRearrangement`** on `c_0`. -/
theorem isLeast_seqRearrangement {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) (j : ℕ) :
    IsLeast {lam : ℝ | 0 ≤ lam ∧ seqDistFun a lam ≤ (j : ℕ∞)} (seqRearrangement a j) := by
  have ha_abs : Tendsto (fun i ↦ |a i|) cofinite (𝓝 0) := by
    rw [Nat.cofinite_eq_atTop]; exact tendsto_zero_iff_norm_tendsto_zero.mp ha
  have hbdd : BddAbove (Set.range fun i ↦ |a i|) := ha_abs.bddAbove_range_of_cofinite
  refine ⟨⟨seqRearrangement_nonneg a j, ?_⟩, fun lam ⟨hlam0, hdist⟩ ↦ ?_⟩
  · have hle := Measure.count.decreasingRearrangement_le_iff.mp
      (seqERearrangement_eq_ofReal hbdd j).le
    rw [← coe_seqDistFun_eq_count a (seqRearrangement_nonneg a j), ENNReal.ofReal_natCast] at hle
    exact ENat.toENNReal_le.mp hle
  · by_contra! hlt
    obtain ⟨s, hs_card, hs_lt⟩ := (TauCeti.lt_decreasingRearrangement_iff hbdd hlam0 j).mp hlt
    have hcard : ((j + 1 : ℕ) : ℕ∞) ≤ seqDistFun a lam := by
      rw [← hs_card, ← Set.encard_coe_eq_coe_finsetCard, seqDistFun_def]
      exact Set.encard_le_encard fun i hi ↦ hs_lt i (Finset.mem_coe.mp hi)
    exact absurd (hcard.trans hdist)
      (not_le_of_gt (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self j)))

/-- A nonnegative antitone sequence equals its own decreasing rearrangement. -/
theorem seqRearrangement_eq_self_of_antitone {a : ℕ → ℝ}
    (ha0 : ∀ i, 0 ≤ a i) (hanti : Antitone a) (j : ℕ) : seqRearrangement a j = a j := by
  have hbdd : BddAbove (Set.range fun i ↦ |a i|) :=
    ⟨a 0, by rintro _ ⟨i, rfl⟩; dsimp only; rw [abs_of_nonneg (ha0 i)]; exact hanti (Nat.zero_le i)⟩
  rw [seqRearrangement_def]
  exact le_antisymm
    (TauCeti.decreasingRearrangement_le_of_card_le (ha0 j) (s := Finset.range j) (by simp)
      fun i hi ↦ by
        rw [abs_of_nonneg (ha0 i)]; exact hanti (not_lt.mp (Finset.mem_range.not.mp hi)))
    (TauCeti.le_decreasingRearrangement hbdd (s := Finset.range (j + 1)) (by simp)
      fun i hi ↦ by
        rw [abs_of_nonneg (ha0 i)]; exact hanti (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))

/-- Off-by-one witness on `c_0 ∩ ℓ_2` for `a i = (i + 1)⁻¹`. -/
theorem harmonicInv_isLeast_off_by_one :
    let a : ℕ → ℝ := fun i ↦ ((i + 1 : ℝ))⁻¹
    Memℓp a 2 ∧ Tendsto a atTop (𝓝 0) ∧
      ∀ j : ℕ, 1 ≤ j →
        IsLeast {lam : ℝ | 0 < lam ∧ seqDistFun a lam ≤ (j : ℕ∞)} ((j + 1 : ℝ)⁻¹) ∧
        seqRearrangement a (j - 1) = (j : ℝ)⁻¹ ∧
        ((j + 1 : ℝ)⁻¹ : ℝ) ≠ (j : ℝ)⁻¹ := by
  intro a
  have ha_mem : Memℓp a 2 := by
    rw [memℓp_gen_iff (by norm_num)]
    refine ((Real.summable_one_div_nat_add_rpow 1 2).mpr (by norm_num)).congr fun i ↦ ?_
    dsimp only [a]
    rw [ENNReal.toReal_ofNat, Real.norm_eq_abs, abs_of_pos (by positivity),
      abs_of_pos (by positivity), one_div, Real.rpow_two, Real.rpow_two, inv_pow]
  have ha_lim : Tendsto a atTop (𝓝 0) := by
    simpa only [a, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have ha_rearr : ∀ k : ℕ, seqRearrangement a k = ((k + 1 : ℝ))⁻¹ :=
    seqRearrangement_eq_self_of_antitone (fun _ ↦ by positivity) fun i k hik ↦
      inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hik 1)
  refine ⟨ha_mem, ha_lim, fun j hj ↦ ?_⟩
  have hleast0 := isLeast_seqRearrangement ha_lim j; rw [ha_rearr j] at hleast0
  refine ⟨⟨⟨by positivity, hleast0.1.2⟩, fun lam ⟨hlam0, hdist⟩ ↦ hleast0.2 ⟨hlam0.le, hdist⟩⟩,
    by rw [ha_rearr (j - 1)]; congr 1; exact_mod_cast Nat.sub_add_cancel hj,
    fun heq ↦ by have := inv_inj.mp heq; linarith⟩

/-- Strict-positivity witness on `c_0 ∩ ℓ_2` for `e₀ = Pi.single 0 1`. -/
theorem singleZero_dist_set_eq_Ioi :
    let e₀ : ℕ → ℝ := Pi.single 0 1
    Memℓp e₀ 2 ∧ Tendsto e₀ atTop (𝓝 0) ∧
      {lam : ℝ | 0 < lam ∧ seqDistFun e₀ lam ≤ 1} = Set.Ioi 0 ∧
      ¬ ∃ m : ℝ, IsLeast {lam : ℝ | 0 < lam ∧ seqDistFun e₀ lam ≤ 1} m := by
  intro e₀
  have he_mem : Memℓp e₀ 2 := by
    rw [memℓp_gen_iff (by norm_num)]
    exact summable_of_ne_finset_zero (s := {0}) fun i hi ↦ by
      rw [Finset.mem_singleton] at hi; simp [e₀, hi]
  have he_lim : Tendsto e₀ atTop (𝓝 0) :=
    tendsto_atTop_of_eventually_const (i₀ := 1) fun i hi ↦ Pi.single_eq_of_ne (by omega) 1
  have hset : {lam : ℝ | 0 < lam ∧ seqDistFun e₀ lam ≤ 1} = Set.Ioi 0 := by
    ext lam; simp only [mem_ofPred_eq, mem_Ioi, and_iff_left_iff_imp]; intro hlam
    rw [seqDistFun_def, ← Set.encard_singleton 0]
    refine Set.encard_le_encard fun i (hi : lam < |e₀ i|) ↦ ?_
    by_contra hi0; rw [mem_singleton_iff] at hi0
    simp only [e₀, Pi.single_eq_of_ne hi0, abs_zero] at hi; linarith
  refine ⟨he_mem, he_lim, hset, ?_⟩
  rw [hset]; rintro ⟨m, hm_pos, hm_lb⟩
  have hpos : 0 < m := hm_pos
  linarith [hm_lb (show 0 < m / 2 from half_pos hpos)]

/-- If `Function.support u ⊆ s`, then `seqRearrangement u j = 0` for all `j ≥ s.card`. -/
theorem seqRearrangement_eq_zero_of_support_subset {u : ℕ → ℝ} {s : Finset ℕ}
    (hs : Function.support u ⊆ (s : Set ℕ)) {j : ℕ} (hj : s.card ≤ j) :
    seqRearrangement u j = 0 :=
  le_antisymm
    (TauCeti.decreasingRearrangement_le_of_card_le le_rfl hj fun i hi ↦ by
      simp [Function.notMem_support.mp fun hmem ↦ hi (hs hmem)])
    (seqRearrangement_nonneg u j)

/-- Support rearrangement `u^⋄` placing `seqRearrangement u` along `Function.support u`. -/
noncomputable def supportRearrangement (u : ℕ → ℝ) : ℕ → ℝ :=
  fun i ↦ if u i = 0 then 0 else seqRearrangement u (Nat.count (fun m ↦ u m ≠ 0) i)

/-- Definitional unfolding of `supportRearrangement`. -/
theorem supportRearrangement_def (u : ℕ → ℝ) :
    supportRearrangement u =
      fun i ↦ if u i = 0 then 0 else seqRearrangement u (Nat.count (fun m ↦ u m ≠ 0) i) := rfl

@[simp, grind =] theorem supportRearrangement_apply (u : ℕ → ℝ) (i : ℕ) :
    supportRearrangement u i =
      if u i = 0 then 0 else seqRearrangement u (Nat.count (fun m ↦ u m ≠ 0) i) := rfl

/-- `supportRearrangement u` vanishes wherever `u` vanishes. -/
theorem supportRearrangement_of_eq_zero {u : ℕ → ℝ} {i : ℕ} (hi : u i = 0) :
    supportRearrangement u i = 0 := by simp [hi]

/-- `supportRearrangement u` vanishes outside a finite support set `s`. -/
theorem supportRearrangement_of_notMem_finset {u : ℕ → ℝ} {s : Finset ℕ}
    (hs : Function.support u = (s : Set ℕ)) {i : ℕ} (hi : i ∉ s) :
    supportRearrangement u i = 0 := by
  have hu0 : u i = 0 := Function.notMem_support.mp fun h ↦ hi (Finset.mem_coe.mp (hs ▸ h))
  simp [hu0]

/-- Evaluation of `supportRearrangement u` along the increasing enumeration of finite `supp u`. -/
theorem supportRearrangement_orderEmbOfFin {u : ℕ → ℝ} {s : Finset ℕ}
    (hs : Function.support u = (s : Set ℕ)) (j : Fin s.card) :
    supportRearrangement u (s.orderEmbOfFin rfl j) = seqRearrangement u j := by
  let e := s.orderEmbOfFin rfl
  have he_mem : e j ∈ Function.support u :=
    hs ▸ Finset.mem_coe.mpr (Finset.orderEmbOfFin_mem s rfl j)
  have hcount : Nat.count (fun m ↦ u m ≠ 0) (e j) = (j : ℕ) := by
    rw [Nat.count_eq_card_filter_range]
    have hfilt : {m ∈ Finset.range (e j) | u m ≠ 0} =
        Finset.map e.toEmbedding (Finset.Iio j) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map, Finset.mem_Iio,
        RelEmbedding.coe_toEmbedding]
      refine ⟨fun ⟨hlt, hne⟩ ↦ ?_, fun ⟨k, hkj, hk⟩ ↦ ?_⟩
      · have hms : m ∈ s := Finset.mem_coe.mp (hs ▸ Function.mem_support.mpr hne)
        have hm_im : m ∈ Finset.map e.toEmbedding Finset.univ := by
          rwa [Finset.map_orderEmbOfFin_univ s rfl]
        obtain ⟨k, -, rfl⟩ := Finset.mem_map.mp hm_im; exact ⟨k, e.lt_iff_lt.mp hlt, rfl⟩
      · subst hk; exact ⟨e.lt_iff_lt.mpr hkj,
          Function.mem_support.mp (hs ▸ Finset.mem_coe.mpr (Finset.orderEmbOfFin_mem s rfl k))⟩
    rw [hfilt, Finset.card_map, Fin.card_Iio]
  rw [supportRearrangement_apply, ite_eq_right_iff.mpr fun h0 ↦ (he_mem h0).elim, hcount]

/-- Contiguous-support formula: if `Function.support u = Set.Ico n m`, then for all `j ≥ n`,
`supportRearrangement u j = seqRearrangement u (j - n)`. -/
theorem supportRearrangement_eq_seqRearrangement_sub {u : ℕ → ℝ} {n m j : ℕ}
    (hsupp : Function.support u = Set.Ico n m) (hj : n ≤ j) :
    supportRearrangement u j = seqRearrangement u (j - n) := by
  by_cases hjm : j < m
  · have hju : u j ≠ 0 := Function.mem_support.mp (hsupp ▸ ⟨hj, hjm⟩)
    have hcount : Nat.count (fun k ↦ u k ≠ 0) j = j - n := by
      rw [Nat.count_eq_card_filter_range]
      have hfilt : {k ∈ Finset.range j | u k ≠ 0} = Finset.Ico n j := by
        ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico,
          ← Function.mem_support, hsupp, Set.mem_Ico]
        exact ⟨fun ⟨hkj, hnk, _⟩ ↦ ⟨hnk, hkj⟩, fun ⟨hnk, hkj⟩ ↦ ⟨hkj, hnk, hkj.trans hjm⟩⟩
      rw [hfilt, Nat.card_Ico]
    rw [supportRearrangement_apply, ite_eq_right_iff.mpr fun h0 ↦ (hju h0).elim, hcount]
  · have hju : u j = 0 := Function.notMem_support.mp (by rw [hsupp, Set.mem_Ico]; omega)
    rw [supportRearrangement_of_eq_zero hju]
    exact (seqRearrangement_eq_zero_of_support_subset (s := Finset.Ico n m)
      (by rw [hsupp, Finset.coe_Ico]) (by rw [Nat.card_Ico]; omega)).symm

end
end Papers.arxiv_2203_07299
