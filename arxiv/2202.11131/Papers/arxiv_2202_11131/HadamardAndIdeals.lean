module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masood Aryapoor, "Rational twisted series",
   arXiv:2202.11131, https://arxiv.org/abs/2202.11131. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2202_11131.Basic
public import Papers.arxiv_2202_11131.Recognizable
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Hadamard Products and Syntactic Left Ideals of Twisted Power Series (Section 3.3 and Section 4)

This module formalizes Section 3.3 and Section 4 of Masood Aryapoor's *"Rational twisted series"*
(`arXiv:2202.11131`) under standard Lean axioms, for an arbitrary commutative field `K` and an
arbitrary field endomorphism `σ : K →+* K`:

- **Hadamard product (`Section 3.3`)**: coefficientwise product `hadamard`, algebraic and
  shift identities (`hadamard_C_mul_C`, `shift_hadamard`), and rationality closure
  (`IsRational.hadamard`).
- **Left `K[T; σ]`-module action (`Section 4.1`)**: linear dual `evalDual`, linear equivalence
  `seriesEquivDual`, left action `circ` (`P ∘ f`), adjoint identity `evalDual_circ`, formulas
  `X_circ`, `C_circ`, `mul_circ`, and scoped module `PolyAction.instModuleSkewPolySeries`.
- **Syntactic left ideal and rank (`Section 4.2–4.3`)**: annihilator `syntacticIdeal f`,
  maximality inside `ker (evalDual f)`, semilinear equivalence
  `quotSyntacticIdealEquivSmallestStable` with `smallestStableSubspace f`, representation rank
  bounds (`repEvalMap`, `seriesRank_le_of_isRep`), rank equality with `smallestStableSubspace f`,
  explicit basis `quotSpanSingletonBasis` of `K[T; σ] ⧸ Ideal.span {R}`, and
  `isRational_iff_syntacticIdeal_ne_bot`.

## Source correspondence

- `RationalTwistedSeries_arxiv.tex` (`arXiv:2202.11131`):
  - Section 3.3 (`L388–417`, ): `hadamard`, `hadamard_add_left`,
    `hadamard_add_right`, `hadamard_C_mul_C`, `shift_hadamard`, `IsRational.hadamard`.
  - Section 4.1 (`L427–451`, ): `evalDual`, `seriesEquivDual`, `circ`, `coeff_circ`,
    `evalDual_circ`, `coeff_zero_circ`, `X_circ`, `C_circ`, `mul_circ`,
    `PolyAction.instModuleSkewPolySeries`.
  - Section 4.2 (`L453–468`, ): `syntacticIdeal`,
    `syntacticIdeal_le_ker_evalDual`, `le_syntacticIdeal_of_le_ker_evalDual`.
  - Section 4.3 (`L470–507`, , ):
    `quotSyntacticIdealEquivSmallestStable`, `seriesRank`, `seriesNatRank`, `repEvalMap`,
    `seriesRank_le_of_isRep`, `seriesNatRank_le_of_isRep`,
    `seriesRank_eq_rank_smallestStableSubspace`,
    `seriesNatRank_eq_finrank_smallestStableSubspace`,
    `isRational_iff_finiteDimensional_quotSyntacticIdeal`, `isRational_iff_seriesRank_lt_aleph0`,
    `quotSpanSingletonBasis`, `finrank_quot_span_singleton`,
    `isRational_iff_syntacticIdeal_ne_bot`.

## Formalization Notes

None in Section 3.3 or Section 4 beyond minor typographical slips quietly normalized in
formalization (`L_f : K[T;\sigma] \to K[T;\sigma]` at `L428` means `K[T;\sigma] \to K`, as shown
at `L429–431`).
-/

public section

namespace Papers.arxiv_2202_11131

open MulOpposite
open scoped Papers.arxiv_2202_11131

section HadamardProduct

section SemiringHadamard

variable {K : Type*} [Semiring K] {σ : K →+* K}

/-- The Hadamard (coefficientwise) product `f ⊙ g = ∑ n, f_n g_n T^n` of two twisted formal
power series (`Section 3.3`, `L390–393`). -/
def hadamard (f g : SkewSeries K σ) : SkewSeries K σ :=
  Ring.SkewFormalPowerSeries.ofSeq (fun n ↦ f.coeff n * g.coeff n)

/-- Unfolding formula for `hadamard`. -/
theorem hadamard_def (f g : SkewSeries K σ) :
    hadamard f g = Ring.SkewFormalPowerSeries.ofSeq (fun n ↦ f.coeff n * g.coeff n) := by
  rfl

/-- Coefficient of a Hadamard product (`L392`). -/
@[simp, grind =]
theorem coeff_hadamard (f g : SkewSeries K σ) (n : ℕ) :
    (hadamard f g).coeff n = f.coeff n * g.coeff n := by
  rfl

/-- Associativity of the Hadamard product. -/
theorem hadamard_assoc (f g h : SkewSeries K σ) :
    hadamard (hadamard f g) h = hadamard f (hadamard g h) := by ext n; simp [mul_assoc]

/-- Left zero absorption for the Hadamard product. -/
@[simp] theorem hadamard_zero_left (f : SkewSeries K σ) : hadamard 0 f = 0 := by ext n; simp

/-- Right zero absorption for the Hadamard product. -/
@[simp] theorem hadamard_zero_right (f : SkewSeries K σ) : hadamard f 0 = 0 := by ext n; simp

/-- Lemma `(L)HadamardLemma` (1) (`L397`): `(f₁ + f₂) ⊙ g = f₁ ⊙ g + f₂ ⊙ g`. -/
theorem hadamard_add_left (f₁ f₂ g : SkewSeries K σ) :
    hadamard (f₁ + f₂) g = hadamard f₁ g + hadamard f₂ g := by ext n; simp [add_mul]

/-- Lemma `(L)HadamardLemma` (2) (`L398`): `f ⊙ (g₁ + g₂) = f ⊙ g₁ + f ⊙ g₂`. -/
theorem hadamard_add_right (f g₁ g₂ : SkewSeries K σ) :
    hadamard f (g₁ + g₂) = hadamard f g₁ + hadamard f g₂ := by ext n; simp [mul_add]

/-- Lemma `(L)HadamardLemma` (4) (`L400`): `s(f ⊙ g) = s(f) ⊙ s(g)`. -/
theorem shift_hadamard (f g : SkewSeries K σ) :
    shift (hadamard f g) = hadamard (shift f) (shift g) := by ext n; simp

end SemiringHadamard

section RingHadamard

variable {K : Type*} [Ring K] {σ : K →+* K}

/-- Left identity of the Hadamard product: `geomOne ⊙ f = f`. -/
@[simp]
theorem hadamard_geomOne_left (f : SkewSeries K σ) :
    hadamard (Ring.SkewFormalPowerSeries.geomOne : SkewSeries K σ) f = f := by
  ext n; simp [Ring.SkewFormalPowerSeries.coeff_geomOne]

/-- Right identity of the Hadamard product: `f ⊙ geomOne = f`. -/
@[simp]
theorem hadamard_geomOne_right (f : SkewSeries K σ) :
    hadamard f (Ring.SkewFormalPowerSeries.geomOne : SkewSeries K σ) = f := by
  ext n; simp [Ring.SkewFormalPowerSeries.coeff_geomOne]

end RingHadamard

section CommSemiringHadamard

variable {K : Type*} [CommSemiring K] {σ : K →+* K}

/-- Commutativity of the Hadamard product over a commutative semiring. -/
theorem hadamard_comm (f g : SkewSeries K σ) : hadamard f g = hadamard g f := by
  ext n; simp [mul_comm]

/-- Lemma `(L)HadamardLemma` (3) (`L399`): `(a f b) ⊙ (c g d) = (a c) (f ⊙ g) (b d)`. -/
theorem hadamard_C_mul_C (a b c d : K) (f g : SkewSeries K σ) :
    hadamard (Ring.SkewFormalPowerSeries.C a * f * Ring.SkewFormalPowerSeries.C b)
        (Ring.SkewFormalPowerSeries.C c * g * Ring.SkewFormalPowerSeries.C d) =
      Ring.SkewFormalPowerSeries.C (a * c) * hadamard f g *
        Ring.SkewFormalPowerSeries.C (b * d) := by
  ext n
  simp only [coeff_hadamard, coeff_mul_C', coeff_C_mul', iterate_map_mul]
  ring

end CommSemiringHadamard

private lemma hadamard_sum_left {K : Type*} [Semiring K] {σ : K →+* K} {ι : Type*}
    (s : Finset ι) (f : ι → SkewSeries K σ) (g : SkewSeries K σ) :
    hadamard (∑ i ∈ s, f i) g = ∑ i ∈ s, hadamard (f i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, hadamard_add_left, ih]

private lemma hadamard_sum_right {K : Type*} [Semiring K] {σ : K →+* K} {ι : Type*}
    (s : Finset ι) (f : SkewSeries K σ) (g : ι → SkewSeries K σ) :
    hadamard f (∑ i ∈ s, g i) = ∑ i ∈ s, hadamard f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, hadamard_add_right, ih]

private lemma sum_basis_mul_C {K : Type*} [Field K] {σ : K →+* K} {m : ℕ}
    {V : Submodule Kᵐᵒᵖ (SkewSeries K σ)} (b : Module.Basis (Fin m) Kᵐᵒᵖ V)
    {h : SkewSeries K σ} (hh : h ∈ V) :
    h = ∑ i : Fin m, (b i).1 * Ring.SkewFormalPowerSeries.C ((b.repr ⟨h, hh⟩ i).unop) := by
  have hsum := congrArg Subtype.val (b.sum_repr ⟨h, hh⟩)
  simp only [Submodule.coe_sum, SetLike.val_smul] at hsum
  nth_rw 1 [← hsum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← op_unop (b.repr _ i), op_smul_def]; rfl

private lemma recognizable_hadamard {K : Type*} [Field K] {σ : K →+* K}
    {f g : SkewSeries K σ} (hf : IsRecognizable f) (hg : IsRecognizable g) :
    IsRecognizable (hadamard f g) := by
  rw [isRecognizable_iff_mem_finiteDimensional_stable] at hf hg ⊢
  obtain ⟨V, _, hV, hfV⟩ := hf
  obtain ⟨W, _, hW, hgW⟩ := hg
  let bV := Module.finBasis Kᵐᵒᵖ V
  let bW := Module.finBasis Kᵐᵒᵖ W
  let gens : Fin (Module.finrank Kᵐᵒᵖ V) × Fin (Module.finrank Kᵐᵒᵖ W) → SkewSeries K σ :=
    fun p ↦ hadamard (bV p.1).1 (bW p.2).1
  let U : Submodule Kᵐᵒᵖ (SkewSeries K σ) := Submodule.span Kᵐᵒᵖ (Set.range gens)
  have hUfin : FiniteDimensional Kᵐᵒᵖ U :=
    Module.Finite.span_of_finite Kᵐᵒᵖ (Set.finite_range gens)
  have hmem_U : ∀ {h l : SkewSeries K σ}, h ∈ V → l ∈ W → hadamard h l ∈ U := by
    intro h l hh hl
    nth_rw 1 [sum_basis_mul_C bV hh, sum_basis_mul_C bW hl]
    rw [hadamard_sum_left]
    refine Submodule.sum_mem U fun i _ ↦ ?_
    rw [hadamard_sum_right]
    refine Submodule.sum_mem U fun j _ ↦ ?_
    have hC := hadamard_C_mul_C (1 : K) ((bV.repr ⟨h, hh⟩ i).unop) (1 : K)
      ((bW.repr ⟨l, hl⟩ j).unop) (bV i).1 (bW j).1
    have hterm : hadamard
        ((bV i).1 * Ring.SkewFormalPowerSeries.C ((bV.repr ⟨h, hh⟩ i).unop))
        ((bW j).1 * Ring.SkewFormalPowerSeries.C ((bW.repr ⟨l, hl⟩ j).unop)) =
        op ((bV.repr ⟨h, hh⟩ i).unop * (bW.repr ⟨l, hl⟩ j).unop) • gens (i, j) := by
      simpa only [one_mul, map_one, gens, op_smul_def] using hC
    rw [hterm]
    exact U.smul_mem _ (Submodule.subset_span ⟨(i, j), rfl⟩)
  have hUstable : IsShiftStable (U : Set (SkewSeries K σ)) := by
    rw [isShiftStable_iff]
    intro x hx
    change x ∈ U at hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨⟨i, j⟩, rfl⟩
      dsimp only [gens]
      rw [shift_hadamard]
      exact hmem_U (isShiftStable_iff.mp hV _ (bV i).2) (isShiftStable_iff.mp hW _ (bW j).2)
    | zero => rw [shift_zero]; exact U.zero_mem
    | add x y _ _ hx hy => rw [shift_add]; exact U.add_mem hx hy
    | smul c x _ hx => rw [← op_unop c, shift_op_smul]; exact U.smul_mem _ hx
  exact ⟨U, hUfin, hUstable, hmem_U hfV hgW⟩

/-- Theorem (`L403`): the Hadamard product of two rational twisted series is rational. -/
theorem IsRational.hadamard {K : Type*} [Field K] {σ : K →+* K}
    {f g : SkewSeries K σ} (hf : IsRational f) (hg : IsRational g) :
    IsRational (Papers.arxiv_2202_11131.hadamard f g) :=
  isRational_iff_isRecognizable.mpr
    (recognizable_hadamard (isRational_iff_isRecognizable.mp hf)
      (isRational_iff_isRecognizable.mp hg))

end HadamardProduct

section PolyActionSection

section EvalDual

variable {K : Type*} [Ring K] {σ : K →+* K}

/-- The left `K`-linear functional `L_f : K[T; σ] →ₗ[K] K` sending `∑ b_n T^n` to `∑ b_n a_n`
(`Section 4.1`, `L428–429`). -/
noncomputable def evalDual (f : SkewSeries K σ) : SkewPoly K σ →ₗ[K] K :=
  (Finsupp.lsum ℕ fun i ↦ LinearMap.mulRight K (f.coeff i)).comp
    TauCeti.OreExtension.leftCoeffLinearEquiv.toLinearMap

/-- Explicit finite-support sum formula for `evalDual`. -/
theorem evalDual_apply (f : SkewSeries K σ) (P : SkewPoly K σ) :
    evalDual f P = ∑ i ∈ P.toFinsupp.support, P.coeff i * f.coeff i := by
  simp only [evalDual, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    Finsupp.lsum_apply, Finsupp.sum, TauCeti.OreExtension.leftCoeffLinearEquiv_apply,
    LinearMap.mulRight_apply, TauCeti.OreExtension.coeff_def]

@[simp]
theorem evalDual_monomial (f : SkewSeries K σ) (n : ℕ) (a : K) :
    evalDual f (TauCeti.OreExtension.monomial n a) = a * f.coeff n := by
  dsimp only [evalDual]; simp [TauCeti.OreExtension.leftCoeffLinearEquiv_apply]

@[simp]
theorem evalDual_C (f : SkewSeries K σ) (a : K) :
    evalDual f (TauCeti.OreExtension.C a) = a * f.coeff 0 := by
  rw [← TauCeti.OreExtension.monomial_zero_left, evalDual_monomial]

@[simp]
theorem evalDual_X_pow (f : SkewSeries K σ) (n : ℕ) :
    evalDual f (TauCeti.OreExtension.X ^ n) = f.coeff n := by
  rw [TauCeti.OreExtension.X_pow_eq_monomial, evalDual_monomial, one_mul]

@[simp]
theorem evalDual_X (f : SkewSeries K σ) : evalDual f TauCeti.OreExtension.X = f.coeff 1 := by
  simpa using evalDual_X_pow f 1

@[simp]
theorem evalDual_one (f : SkewSeries K σ) : evalDual f 1 = f.coeff 0 := by
  simpa using evalDual_X_pow f 0

end EvalDual

section SeriesEquivDual

/-- Left `K`-linear isomorphism `K[[T; σ]] ≃ₗ[K] (K[T; σ] →ₗ[K] K)` sending `f` to `L_f`
(`Section 4.1`, `L430`). Requires commutativity of `K` for `Module K (SkewPoly K σ →ₗ[K] K)`. -/
noncomputable def seriesEquivDual (K : Type*) [CommRing K] (σ : K →+* K) :
    SkewSeries K σ ≃ₗ[K] (SkewPoly K σ →ₗ[K] K) where
  toFun := evalDual
  invFun L := Ring.SkewFormalPowerSeries.ofSeq (fun n ↦ L (TauCeti.OreExtension.X ^ n))
  map_add' f g := by
    ext P
    simp only [LinearMap.add_apply, evalDual_apply, Ring.SkewFormalPowerSeries.coeff_add,
      mul_add, Finset.sum_add_distrib]
  map_smul' a f := by
    ext P
    simp only [RingHom.id_apply, LinearMap.smul_apply, smul_eq_mul, evalDual_apply, left_smul_def,
      coeff_C_mul', Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  left_inv f := by ext n; simp
  right_inv L := by
    ext P
    have hsum := TauCeti.OreExtension.sum_monomial_eq P
    conv_rhs => rw [← hsum]
    conv_lhs => rw [← hsum]
    simp only [map_sum, evalDual_monomial, Ring.SkewFormalPowerSeries.coeff_ofSeq]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← TauCeti.OreExtension.C_mul_X_pow_eq_monomial, ← TauCeti.OreExtension.smul_eq_C_mul,
      L.map_smul, smul_eq_mul]

@[simp]
theorem seriesEquivDual_apply {K : Type*} [CommRing K] {σ : K →+* K} (f : SkewSeries K σ) :
    seriesEquivDual K σ f = evalDual f := by
  rfl

@[simp]
theorem coeff_seriesEquivDual_symm {K : Type*} [CommRing K] {σ : K →+* K}
    (L : SkewPoly K σ →ₗ[K] K) (n : ℕ) :
    ((seriesEquivDual K σ).symm L).coeff n = L (TauCeti.OreExtension.X ^ n) := by
  rfl

end SeriesEquivDual

section CircRing

variable {K : Type*} [Ring K] {σ : K →+* K}

/-- Left `K[T; σ]`-action on `K[[T; σ]]`, given by
`P ∘ f = ∑_{n ≥ 0} (∑_{i ≥ 0} a_{n+i} σ^n(b_i)) T^n` (`Section 4.1`, `Equation (Pof)`, `L448`). -/
noncomputable def circ (P : SkewPoly K σ) (f : SkewSeries K σ) : SkewSeries K σ :=
  Ring.SkewFormalPowerSeries.ofSeq
    (fun n ↦ ∑ i ∈ P.toFinsupp.support, f.coeff (n + i) * (σ^[n]) (P.coeff i))

/-- Unfolding formula for `circ`. -/
theorem circ_def (P : SkewPoly K σ) (f : SkewSeries K σ) :
    circ P f = Ring.SkewFormalPowerSeries.ofSeq
      (fun n ↦ ∑ i ∈ P.toFinsupp.support, f.coeff (n + i) * (σ^[n]) (P.coeff i)) := by
  rfl

/-- Equation `(Pof)` (`L448`): coefficient formula for `P ∘ f`. -/
@[simp, grind =]
theorem coeff_circ (P : SkewPoly K σ) (f : SkewSeries K σ) (n : ℕ) :
    (circ P f).coeff n = ∑ i ∈ P.toFinsupp.support, f.coeff (n + i) * (σ^[n]) (P.coeff i) := by
  rfl

private lemma coeff_circ_eq_sum_of_subset {P : SkewPoly K σ} {f : SkewSeries K σ} {n : ℕ}
    {s : Finset ℕ} (hs : P.toFinsupp.support ⊆ s) :
    (circ P f).coeff n = ∑ i ∈ s, f.coeff (n + i) * (σ^[n]) (P.coeff i) := by
  rw [coeff_circ]
  refine Finset.sum_subset hs fun i _ hnot ↦ ?_
  have hi0 : P.coeff i = 0 := by
    rw [TauCeti.OreExtension.coeff_def]; exact Finsupp.notMem_support_iff.mp hnot
  rw [hi0, iterate_map_zero, mul_zero]

/-- Explicit formula for `(monomial m a) ∘ f`. -/
@[simp]
theorem circ_monomial (m : ℕ) (a : K) (f : SkewSeries K σ) :
    circ (TauCeti.OreExtension.monomial m a) f =
      Ring.SkewFormalPowerSeries.ofSeq (fun n ↦ f.coeff (n + m) * (σ^[n]) a) := by
  ext n
  have hsub : (TauCeti.OreExtension.monomial
      (σ := σ.toIntAlgHom) (δ := 0) m a).toFinsupp.support ⊆ {m} := by
    rw [TauCeti.OreExtension.toFinsupp_monomial]; exact Finsupp.support_single_subset
  rw [Ring.SkewFormalPowerSeries.coeff_ofSeq, coeff_circ_eq_sum_of_subset hsub,
    Finset.sum_singleton, TauCeti.OreExtension.coeff_monomial,
    ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]

/-- `T ∘ f = shift f` (`L450`). -/
@[simp]
theorem X_circ (f : SkewSeries K σ) : circ TauCeti.OreExtension.X f = shift f := by
  ext n
  rw [← pow_one (TauCeti.OreExtension.X : SkewPoly K σ),
    TauCeti.OreExtension.X_pow_eq_monomial, circ_monomial, Ring.SkewFormalPowerSeries.coeff_ofSeq,
    iterate_map_one, mul_one, coeff_shift]

/-- `T ^ m ∘ f = shift^[m] f`. -/
@[simp]
theorem X_pow_circ (m : ℕ) (f : SkewSeries K σ) :
    circ (TauCeti.OreExtension.X ^ m) f = (shift^[m]) f := by
  ext n
  rw [TauCeti.OreExtension.X_pow_eq_monomial, circ_monomial,
    Ring.SkewFormalPowerSeries.coeff_ofSeq, iterate_map_one, mul_one, coeff_iterate_shift]

/-- `C a ∘ f = f * C a` (`L450`). -/
@[simp]
theorem C_circ (a : K) (f : SkewSeries K σ) :
    circ (TauCeti.OreExtension.C a) f = f * Ring.SkewFormalPowerSeries.C a := by
  ext n
  rw [← TauCeti.OreExtension.monomial_zero_left, circ_monomial,
    Ring.SkewFormalPowerSeries.coeff_ofSeq, add_zero, coeff_mul_C']

/-- `0 ∘ f = 0`. -/
@[simp] theorem zero_circ (f : SkewSeries K σ) : circ (0 : SkewPoly K σ) f = 0 := by ext n; simp

/-- `P ∘ 0 = 0`. -/
@[simp] theorem circ_zero (P : SkewPoly K σ) : circ P (0 : SkewSeries K σ) = 0 := by ext n; simp

/-- `1 ∘ f = f` (`L441`). -/
@[simp] theorem one_circ (f : SkewSeries K σ) : circ (1 : SkewPoly K σ) f = f := by
  simpa using X_pow_circ 0 f

/-- `(P + Q) ∘ f = P ∘ f + Q ∘ f` (`L439`). -/
theorem add_circ (P Q : SkewPoly K σ) (f : SkewSeries K σ) :
    circ (P + Q) f = circ P f + circ Q f := by
  ext n
  rw [Ring.SkewFormalPowerSeries.coeff_add]
  have hsubPQ : (P + Q).toFinsupp.support ⊆ P.toFinsupp.support ∪ Q.toFinsupp.support := by
    intro i hi
    rw [Finsupp.mem_support_iff, ← TauCeti.OreExtension.coeff_def,
      TauCeti.OreExtension.coeff_add] at hi
    by_cases hP : P.coeff i = 0
    · rw [hP, zero_add, TauCeti.OreExtension.coeff_def] at hi
      exact Finset.mem_union_right _ (Finsupp.mem_support_iff.mpr hi)
    · rw [TauCeti.OreExtension.coeff_def] at hP
      exact Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr hP)
  rw [coeff_circ_eq_sum_of_subset hsubPQ,
    coeff_circ_eq_sum_of_subset Finset.subset_union_left,
    coeff_circ_eq_sum_of_subset Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [TauCeti.OreExtension.coeff_add, iterate_map_add, mul_add]

/-- `P ∘ (f + g) = P ∘ f + P ∘ g` (`L440`). -/
theorem circ_add (P : SkewPoly K σ) (f g : SkewSeries K σ) :
    circ P (f + g) = circ P f + circ P g := by
  ext n; simp [add_mul, Finset.sum_add_distrib]

end CircRing

section CircCommRing

variable {K : Type*} [CommRing K] {σ : K →+* K}

/-- `(P ∘ f)(0) = L_f(P)` (`L450`). -/
theorem coeff_zero_circ (P : SkewPoly K σ) (f : SkewSeries K σ) :
    (circ P f).coeff 0 = evalDual f P := by
  rw [coeff_circ, evalDual_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]

/-- Adjoint identity `L_{P ∘ f}(Q) = L_f(Q * P)` (`Section 4.1`, `L433`). -/
theorem evalDual_circ (P Q : SkewPoly K σ) (f : SkewSeries K σ) :
    evalDual (circ P f) Q = evalDual f (Q * P) := by
  have hmon : ∀ (n : ℕ) (b : K),
      evalDual (circ P f) (TauCeti.OreExtension.monomial n b) =
        evalDual f (TauCeti.OreExtension.monomial n b * P) := by
    intro n b
    rw [evalDual_monomial, coeff_circ, Finset.mul_sum]
    have hP := TauCeti.OreExtension.sum_monomial_eq P
    conv_rhs => rw [← hP, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [TauCeti.OreExtension.monomial_mul_monomial_zero, evalDual_monomial]
    change b * (f.coeff (n + i) * (σ^[n]) (P.coeff i)) = b * (σ^[n]) (P.coeff i) * f.coeff (n + i)
    ring
  have hQ := TauCeti.OreExtension.sum_monomial_eq Q
  conv_lhs => rw [← hQ, map_sum]
  conv_rhs => rw [← hQ, Finset.sum_mul, map_sum]
  exact Finset.sum_congr rfl fun n _ ↦ hmon n (Q.coeff n)

/-- Lemma (`L434`): `(P₁ * P₂) ∘ f = P₁ ∘ (P₂ ∘ f)`. -/
theorem mul_circ (P₁ P₂ : SkewPoly K σ) (f : SkewSeries K σ) :
    circ (P₁ * P₂) f = circ P₁ (circ P₂ f) := by
  ext n
  have h := evalDual_circ (P₁ * P₂) (TauCeti.OreExtension.X ^ n) f
  rw [← mul_assoc, ← evalDual_circ P₂ _ f, ← evalDual_circ P₁ _ (circ P₂ f)] at h
  simpa using h

/-- `(C a * P) ∘ f = op a • (P ∘ f)`. -/
theorem C_mul_circ (a : K) (P : SkewPoly K σ) (f : SkewSeries K σ) :
    circ (TauCeti.OreExtension.C a * P) f = op a • circ P f := by
  rw [mul_circ, C_circ, op_smul_def]

end CircCommRing

namespace PolyAction

/-- Scoped left `K[T; σ]`-module structure on `K[[T; σ]]` via `P • f = circ P f`
(`Lemma L434–435`). -/
noncomputable scoped instance instModuleSkewPolySeries {K : Type*} [CommRing K] {σ : K →+* K} :
    Module (SkewPoly K σ) (SkewSeries K σ) where
  smul := circ
  one_smul := one_circ
  mul_smul := mul_circ
  smul_zero := circ_zero
  smul_add := circ_add
  add_smul := add_circ
  zero_smul := zero_circ

end PolyAction

section
open scoped PolyAction

/-- Unfolding formula for the `PolyAction` scalar multiplication `P • f = circ P f`. -/
@[simp]
theorem poly_smul_def {K : Type*} [CommRing K] {σ : K →+* K}
    (P : SkewPoly K σ) (f : SkewSeries K σ) : P • f = circ P f := by
  rfl

end

end PolyActionSection

section SyntacticIdealsAndRank

/-- Scoped scalar tower `K ⊆ K[T; σ]` on left multiplication. -/
scoped instance instIsScalarTowerSkewPoly {K : Type*} [Ring K] {σ : K →+* K} :
    IsScalarTower K (SkewPoly K σ) (SkewPoly K σ) where
  smul_assoc a P Q := by
    change (a • P) * Q = a • (P * Q)
    rw [TauCeti.OreExtension.smul_eq_C_mul, TauCeti.OreExtension.smul_eq_C_mul, mul_assoc]

/-- Scoped `RingHomInvPair` for `RingEquiv.toOpposite K : K ≃+* Kᵐᵒᵖ`. -/
scoped instance instRingHomInvPairToOpposite {K : Type*} [CommSemiring K] :
    RingHomInvPair (RingEquiv.toOpposite K : K →+* Kᵐᵒᵖ)
      ((RingEquiv.toOpposite K).symm : Kᵐᵒᵖ →+* K) :=
  RingHomInvPair.of_ringEquiv (RingEquiv.toOpposite K)

/-- Scoped `RingHomInvPair` for `(RingEquiv.toOpposite K).symm : Kᵐᵒᵖ ≃+* K`. -/
scoped instance instRingHomInvPairToOppositeSymm {K : Type*} [CommSemiring K] :
    RingHomInvPair ((RingEquiv.toOpposite K).symm : Kᵐᵒᵖ →+* K)
      (RingEquiv.toOpposite K : K →+* Kᵐᵒᵖ) :=
  RingHomInvPair.of_ringEquiv_symm (RingEquiv.toOpposite K)

section SyntacticIdeal

variable {K : Type*} [CommRing K] {σ : K →+* K}

/-- The syntactic left ideal `I_f = {P ∈ K[T; σ] | P ∘ f = 0}` of a twisted series `f`
(`Section 4.2`, `L454–456`). -/
def syntacticIdeal (f : SkewSeries K σ) : Ideal (SkewPoly K σ) where
  carrier := {P | circ P f = 0}
  zero_mem' := zero_circ f
  add_mem' {P Q} hP hQ := by
    simp only [Set.mem_ofPred_eq] at hP hQ ⊢
    rw [add_circ, hP, hQ, add_zero]
  smul_mem' Q {P} hP := by
    change circ (Q * P) f = 0
    rw [mul_circ, hP, circ_zero]

/-- Membership characterization for `syntacticIdeal`. -/
@[simp, grind =]
theorem mem_syntacticIdeal_iff (f : SkewSeries K σ) (P : SkewPoly K σ) :
    P ∈ syntacticIdeal f ↔ circ P f = 0 := by
  rfl

/-- Lemma `(L)Largestideal` (`L458`) part 1: `I_f ⊆ ker L_f`. -/
theorem syntacticIdeal_le_ker_evalDual (f : SkewSeries K σ) :
    (syntacticIdeal f).restrictScalars K ≤ LinearMap.ker (evalDual f) := by
  intro P hP
  rw [Submodule.restrictScalars_mem, mem_syntacticIdeal_iff] at hP
  rw [LinearMap.mem_ker, ← coeff_zero_circ, hP, Ring.SkewFormalPowerSeries.coeff_zero]

/-- Lemma `(L)Largestideal` (`L458`) part 2: every left ideal contained in `ker L_f` is
contained in `I_f`. -/
theorem le_syntacticIdeal_of_le_ker_evalDual (f : SkewSeries K σ)
    {I : Ideal (SkewPoly K σ)} (hI : I.restrictScalars K ≤ LinearMap.ker (evalDual f)) :
    I ≤ syntacticIdeal f := by
  intro P hP
  rw [mem_syntacticIdeal_iff]
  ext n
  rw [Ring.SkewFormalPowerSeries.coeff_zero]
  have hQP : evalDual f (TauCeti.OreExtension.X ^ n * P) = 0 := by
    simpa [LinearMap.mem_ker] using hI (I.mul_mem_left _ hP)
  rw [← evalDual_circ, evalDual_X_pow] at hQP
  exact hQP

end SyntacticIdeal

section RankAndQuotientEquiv

private noncomputable def basisOfSemilinearEquiv {R₁ R₂ V W ι : Type*}
    [Semiring R₁] [Semiring R₂] [AddCommMonoid V] [AddCommMonoid W]
    [Module R₁ V] [Module R₂ W] {σ₁₂ : R₁ →+* R₂} {σ₂₁ : R₂ →+* R₁}
    [RingHomInvPair σ₁₂ σ₂₁] [RingHomInvPair σ₂₁ σ₁₂]
    (e : V ≃ₛₗ[σ₁₂] W) (b : Module.Basis ι R₁ V) : Module.Basis ι R₂ W :=
  Module.Basis.ofRepr
    { toFun := fun w ↦ (b.repr (e.symm w)).mapRange σ₁₂ (map_zero σ₁₂)
      invFun := fun f ↦ e (b.repr.symm (f.mapRange σ₂₁ (map_zero σ₂₁)))
      left_inv := fun w ↦ by
        dsimp only
        have h : ((b.repr (e.symm w)).mapRange σ₁₂ (map_zero σ₁₂)).mapRange
            σ₂₁ (map_zero σ₂₁) = b.repr (e.symm w) := by
          ext i; simp only [Finsupp.mapRange_apply, RingHomInvPair.comp_apply_eq]
        rw [h, LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]
      right_inv := fun f ↦ by
        dsimp only
        rw [LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]
        ext i; simp only [Finsupp.mapRange_apply, RingHomInvPair.comp_apply_eq₂]
      map_add' := fun w₁ w₂ ↦ by
        ext i; simp only [map_add, Finsupp.mapRange_apply, Finsupp.coe_add, Pi.add_apply]
      map_smul' := fun r w ↦ by
        ext i
        simp only [Finsupp.mapRange_apply, RingHom.id_apply, Finsupp.coe_smul, Pi.smul_apply,
          smul_eq_mul]
        rw [map_smulₛₗ, LinearEquiv.map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
          map_mul, RingHomInvPair.comp_apply_eq₂] }

private noncomputable def circActionLinearMap {K : Type*} [Field K] {σ : K →+* K}
    (f : SkewSeries K σ) :
    SkewPoly K σ →ₛₗ[(RingEquiv.toOpposite K : K →+* Kᵐᵒᵖ)] smallestStableSubspace f where
  toFun P := ⟨circ P f, by
    rw [← TauCeti.OreExtension.sum_monomial_eq P]
    have hmon : ∀ i ∈ P.toFinsupp.support,
        circ (TauCeti.OreExtension.monomial i (P.coeff i)) f ∈ smallestStableSubspace f := by
      intro i _
      rw [← TauCeti.OreExtension.C_mul_X_pow_eq_monomial, C_mul_circ, X_pow_circ]
      exact (smallestStableSubspace f).smul_mem _ (iterate_shift_mem_smallestStableSubspace f i)
    have hcirc : ∀ (s : Finset ℕ) (g : ℕ → SkewPoly K σ),
        circ (∑ i ∈ s, g i) f = ∑ i ∈ s, circ (g i) f := by
      intro s g; classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, add_circ, ih]
    rw [hcirc]
    exact Submodule.sum_mem _ hmon⟩
  map_add' P Q := Subtype.ext (add_circ P Q f)
  map_smul' a P := Subtype.ext (by
    change circ (a • P) f = op a • circ P f
    rw [TauCeti.OreExtension.smul_eq_C_mul, C_mul_circ])

/-- Semilinear isomorphism `K[T; σ] / I_f ≃ₛₗ V(f)` induced by `P ↦ P ∘ f`
(`L457` and `L495`). -/
noncomputable def quotSyntacticIdealEquivSmallestStable {K : Type*} [Field K] {σ : K →+* K}
    (f : SkewSeries K σ) :
    (SkewPoly K σ ⧸ (syntacticIdeal f).restrictScalars K) ≃ₛₗ[
      (RingEquiv.toOpposite K : K →+* Kᵐᵒᵖ)] smallestStableSubspace f :=
  let φ := (syntacticIdeal f).restrictScalars K |>.liftQ (circActionLinearMap f) fun P hP ↦ by
    rw [Submodule.restrictScalars_mem, mem_syntacticIdeal_iff] at hP
    rw [LinearMap.mem_ker]; exact Subtype.ext hP
  LinearEquiv.ofBijective φ ⟨by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro q hq
    induction q using Submodule.Quotient.induction_on with | _ P =>
    rw [LinearMap.mem_ker] at hq
    change circActionLinearMap f P = 0 at hq
    rw [Submodule.Quotient.mk_eq_zero, Submodule.restrictScalars_mem, mem_syntacticIdeal_iff]
    exact congrArg Subtype.val hq, by
    rintro ⟨g, hg⟩
    suffices h : ∃ q, (φ q : SkewSeries K σ) = g by
      obtain ⟨q, hq⟩ := h; exact ⟨q, Subtype.ext hq⟩
    change g ∈ smallestStableSubspace f at hg
    rw [smallestStableSubspace_def] at hg
    induction hg using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨i, rfl⟩
      refine ⟨Submodule.Quotient.mk (TauCeti.OreExtension.X ^ i), ?_⟩
      change circ (TauCeti.OreExtension.X ^ i) f = (shift^[i]) f
      exact X_pow_circ i f
    | zero => exact ⟨0, by rw [map_zero]; rfl⟩
    | add x y _ _ ihx ihy =>
      obtain ⟨qx, hqx⟩ := ihx; obtain ⟨qy, hqy⟩ := ihy
      refine ⟨qx + qy, ?_⟩; rw [map_add, Submodule.coe_add, hqx, hqy]
    | smul c x _ ihx =>
      obtain ⟨qx, hqx⟩ := ihx
      refine ⟨c.unop • qx, ?_⟩
      rw [LinearMap.map_smulₛₗ, SetLike.val_smul]
      change op c.unop • (φ qx : SkewSeries K σ) = c • x
      rw [op_unop, hqx]⟩

@[simp]
theorem quotSyntacticIdealEquivSmallestStable_mk {K : Type*} [Field K] {σ : K →+* K}
    (f : SkewSeries K σ) (P : SkewPoly K σ) :
    (quotSyntacticIdealEquivSmallestStable f (Submodule.Quotient.mk P) : SkewSeries K σ) =
      circ P f := by
  rfl

/-- The rank of a twisted series `f ∈ K[[T; σ]]`, defined as `dim_K(K[T; σ] / I_f)`
(`Section 4.3`, `L471`). -/
noncomputable def seriesRank {K : Type*} [Field K] {σ : K →+* K} (f : SkewSeries K σ) :
    Cardinal :=
  Module.rank K (SkewPoly K σ ⧸ (syntacticIdeal f).restrictScalars K)

/-- Unfolding formula for `seriesRank`. -/
theorem seriesRank_def {K : Type*} [Field K] {σ : K →+* K} (f : SkewSeries K σ) :
    seriesRank f = Module.rank K (SkewPoly K σ ⧸ (syntacticIdeal f).restrictScalars K) := by
  rfl

/-- The natural-number rank `dim_K(K[T; σ] / I_f)` (`Section 4.3`, `L471`). -/
noncomputable def seriesNatRank {K : Type*} [Field K] {σ : K →+* K} (f : SkewSeries K σ) : ℕ :=
  Module.finrank K (SkewPoly K σ ⧸ (syntacticIdeal f).restrictScalars K)

/-- Unfolding formula for `seriesNatRank`. -/
theorem seriesNatRank_def {K : Type*} [Field K] {σ : K →+* K} (f : SkewSeries K σ) :
    seriesNatRank f = Module.finrank K (SkewPoly K σ ⧸ (syntacticIdeal f).restrictScalars K) := by
  rfl

/-- The `K`-linear map `L : K[T; σ] →ₗ[K] K^{m × 1}` associated to a `σ`-linear representation
`R = (X, A, Y)` (`L479–480`). -/
noncomputable def repEvalMap {K : Type*} [Field K] {σ : K →+* K} {m : ℕ}
    (R : SigmaLinearRep σ m) : SkewPoly K σ →ₗ[K] Matrix (Fin m) (Fin 1) K :=
  (Finsupp.lsum ℕ fun n ↦
    (LinearMap.id : K →ₗ[K] K).smulRight (sigmaProd σ R.A n * R.Y.map (σ^[n]))).comp
      TauCeti.OreExtension.leftCoeffLinearEquiv.toLinearMap

/-- Explicit finite-support sum formula for `repEvalMap`. -/
theorem repEvalMap_apply {K : Type*} [Field K] {σ : K →+* K} {m : ℕ}
    (R : SigmaLinearRep σ m) (P : SkewPoly K σ) :
    repEvalMap R P =
      ∑ n ∈ P.toFinsupp.support, P.coeff n • (sigmaProd σ R.A n * R.Y.map (σ^[n])) := by
  simp only [repEvalMap, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    Finsupp.lsum_apply, Finsupp.sum, TauCeti.OreExtension.leftCoeffLinearEquiv_apply,
    LinearMap.smulRight_apply, LinearMap.id_apply, TauCeti.OreExtension.coeff_def]

@[simp]
theorem repEvalMap_monomial {K : Type*} [Field K] {σ : K →+* K} {m : ℕ}
    (R : SigmaLinearRep σ m) (n : ℕ) (a : K) :
    repEvalMap R (TauCeti.OreExtension.monomial n a) =
      a • (sigmaProd σ R.A n * R.Y.map (σ^[n])) := by
  dsimp only [repEvalMap]; simp [TauCeti.OreExtension.leftCoeffLinearEquiv_apply]

private lemma iterate_map_sum {K : Type*} [Semiring K] (σ : K →+* K) (k : ℕ) {ι : Type*}
    (s : Finset ι) (g : ι → K) : (σ^[k]) (∑ i ∈ s, g i) = ∑ i ∈ s, (σ^[k]) (g i) := by
  induction k with
  | zero => simp
  | succ k ih => simp [Function.iterate_succ_apply', ih, map_sum]

private lemma matrix_map_mul_iterate {K : Type*} [Semiring K] (σ : K →+* K) (k : ℕ)
    {l m n : ℕ} (A : Matrix (Fin l) (Fin m) K) (B : Matrix (Fin m) (Fin n) K) :
    (A * B).map (σ^[k]) = A.map (σ^[k]) * B.map (σ^[k]) := by
  ext i j; simp [Matrix.mul_apply, iterate_map_sum, iterate_map_mul]

private lemma matrix_map_one_iterate {K : Type*} [Semiring K] (σ : K →+* K) (k m : ℕ) :
    (1 : Matrix (Fin m) (Fin m) K).map (σ^[k]) = 1 := by
  ext i j
  by_cases h : i = j
  · subst h; simp
  · simp [h]

private lemma matrix_map_iterate_map {K : Type*} [Semiring K] (σ : K →+* K) {l m : ℕ}
    (M : Matrix (Fin l) (Fin m) K) (k n : ℕ) :
    (M.map (σ^[n])).map (σ^[k]) = M.map (σ^[k + n]) := by
  ext i j; simp [Function.iterate_add_apply]

private lemma sigmaProd_add {K : Type*} [Ring K] (σ : K →+* K) {m : ℕ}
    (A : Matrix (Fin m) (Fin m) K) (k n : ℕ) :
    sigmaProd σ A (k + n) = sigmaProd σ A k * (sigmaProd σ A n).map (σ^[k]) := by
  induction n with
  | zero => rw [add_zero, sigmaProd_zero, matrix_map_one_iterate, Matrix.mul_one]
  | succ n ih =>
    have hadd : k + (n + 1) = (k + n) + 1 := by omega
    rw [hadd, sigmaProd_succ, ih, sigmaProd_succ, matrix_map_mul_iterate, Matrix.mul_assoc,
      matrix_map_iterate_map]

/-- Key left-shift equivariance of `repEvalMap` (`L486–492`):
`repEvalMap R (T^k * P) = sigmaProd σ R.A k * (repEvalMap R P).map (σ^[k])`. -/
theorem repEvalMap_X_pow_mul {K : Type*} [Field K] {σ : K →+* K} {m : ℕ}
    (R : SigmaLinearRep σ m) (k : ℕ) (P : SkewPoly K σ) :
    repEvalMap R (TauCeti.OreExtension.X ^ k * P) =
      sigmaProd σ R.A k * (repEvalMap R P).map (σ^[k]) := by
  have hP := TauCeti.OreExtension.sum_monomial_eq P
  conv_lhs => rw [← hP, Finset.mul_sum, map_sum]
  conv_rhs => rw [← hP, map_sum]
  have hmap_sum : ∀ (s : Finset ℕ) (g : ℕ → Matrix (Fin m) (Fin 1) K),
      (∑ n ∈ s, g n).map (σ^[k]) = ∑ n ∈ s, (g n).map (σ^[k]) := by
    intro s g; classical
    induction s using Finset.induction_on with
    | empty => ext i j; simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; ext i j; simp
  rw [hmap_sum, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [TauCeti.OreExtension.X_pow_eq_monomial, TauCeti.OreExtension.monomial_mul_monomial_zero,
    one_mul, repEvalMap_monomial, repEvalMap_monomial]
  have hsmul : (P.coeff n • (sigmaProd σ R.A n * R.Y.map (σ^[n]))).map (σ^[k]) =
      (σ^[k]) (P.coeff n) • (sigmaProd σ R.A n * R.Y.map (σ^[n])).map (σ^[k]) := by
    ext i j; simp [iterate_map_mul]
  rw [hsmul, Matrix.mul_smul, matrix_map_mul_iterate, matrix_map_iterate_map,
    ← Matrix.mul_assoc, ← sigmaProd_add]
  rfl

/-- `ker (repEvalMap R) ⊆ syntacticIdeal f` whenever `R` represents `f` (`L481–493`). -/
theorem ker_repEvalMap_le_syntacticIdeal {K : Type*} [Field K] {σ : K →+* K} {m : ℕ}
    {R : SigmaLinearRep σ m} {f : SkewSeries K σ} (hR : IsRep R f) :
    LinearMap.ker (repEvalMap R) ≤ (syntacticIdeal f).restrictScalars K := by
  have hker_eval : LinearMap.ker (repEvalMap R) ≤ LinearMap.ker (evalDual f) := by
    intro P hP
    rw [LinearMap.mem_ker] at hP ⊢
    have hX : (R.X * repEvalMap R P) 0 0 = 0 := by rw [hP, Matrix.mul_zero, Matrix.zero_apply]
    rw [repEvalMap_apply, Matrix.mul_sum] at hX
    rw [evalDual_apply, ← hX]
    simp only [Matrix.sum_apply, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    congr 1; rw [isRep_iff.mp hR n, SigmaLinearRep.evalCoeff_def, Matrix.mul_assoc]
  have hmul_ker : ∀ (Q P : SkewPoly K σ),
      P ∈ LinearMap.ker (repEvalMap R) → Q * P ∈ LinearMap.ker (repEvalMap R) := by
    intro Q P hP
    rw [LinearMap.mem_ker] at hP ⊢
    rw [← TauCeti.OreExtension.sum_monomial_eq Q, Finset.sum_mul, map_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [← TauCeti.OreExtension.C_mul_X_pow_eq_monomial, ← TauCeti.OreExtension.smul_eq_C_mul,
      smul_mul_assoc, LinearMap.map_smul, repEvalMap_X_pow_mul, hP]
    ext i j; simp
  let I : Ideal (SkewPoly K σ) :=
    { carrier := LinearMap.ker (repEvalMap R)
      zero_mem' := (LinearMap.ker (repEvalMap R)).zero_mem
      add_mem' := (LinearMap.ker (repEvalMap R)).add_mem
      smul_mem' := fun Q P hP ↦ hmul_ker Q P hP }
  have hle : I ≤ syntacticIdeal f := le_syntacticIdeal_of_le_ker_evalDual f hker_eval
  intro P hP; exact hle hP

private noncomputable def matrixColEquivFun (K : Type*) [Semiring K] (m : ℕ) :
    Matrix (Fin m) (Fin 1) K ≃ₗ[K] (Fin m → K) where
  toFun A i := A i 0
  invFun v i _ := v i
  left_inv A := by ext i j; fin_cases j; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Theorem `(T)Finiterank` (i) (`L473`): `seriesRank f ≤ m` for any `m`-dimensional
`σ`-linear representation of `f`. -/
theorem seriesRank_le_of_isRep {K : Type*} [Field K] {σ : K →+* K} {m : ℕ}
    {R : SigmaLinearRep σ m} {f : SkewSeries K σ} (hR : IsRep R f) :
    seriesRank f ≤ (m : Cardinal) := by
  rw [seriesRank_def]
  have h1 := LinearMap.rank_le_of_surjective _
    (Submodule.factor_surjective (ker_repEvalMap_le_syntacticIdeal hR))
  have h2 : Module.rank K (SkewPoly K σ ⧸ LinearMap.ker (repEvalMap R)) =
      Module.rank K (LinearMap.range (repEvalMap R)) := (repEvalMap R).quotKerEquivRange.rank_eq
  have h3 : Module.rank K (LinearMap.range (repEvalMap R)) ≤
      Module.rank K (Matrix (Fin m) (Fin 1) K) := Submodule.rank_le _
  have h4 : Module.rank K (Matrix (Fin m) (Fin 1) K) = (m : Cardinal) := by
    rw [(matrixColEquivFun K m).rank_eq, rank_fun', Fintype.card_fin]
  exact h1.trans (h2.trans_le (h3.trans_eq h4))

/-- Natural-number form of Theorem `(T)Finiterank` (i): `seriesNatRank f ≤ m`. -/
theorem seriesNatRank_le_of_isRep {K : Type*} [Field K] {σ : K →+* K} {m : ℕ}
    {R : SigmaLinearRep σ m} {f : SkewSeries K σ} (hR : IsRep R f) :
    seriesNatRank f ≤ m := by
  rw [seriesNatRank_def, Module.finrank, ← seriesRank_def]
  simpa using Cardinal.toNat_le_toNat (seriesRank_le_of_isRep hR) Cardinal.natCast_lt_aleph0

/-- Theorem `(T)Finiterank` (ii) (`L474`): `seriesRank f = dim_K V(f)`. -/
theorem seriesRank_eq_rank_smallestStableSubspace {K : Type*} [Field K] {σ : K →+* K}
    (f : SkewSeries K σ) :
    seriesRank f = Module.rank Kᵐᵒᵖ (smallestStableSubspace f) := by
  rw [seriesRank_def]
  let b := Module.Basis.ofVectorSpace K (SkewPoly K σ ⧸ (syntacticIdeal f).restrictScalars K)
  exact b.mk_eq_rank''.symm.trans
    (basisOfSemilinearEquiv (quotSyntacticIdealEquivSmallestStable f) b).mk_eq_rank''

/-- Natural-number form of Theorem `(T)Finiterank` (ii):
`seriesNatRank f = finrank Kᵐᵒᵖ (smallestStableSubspace f)`. -/
theorem seriesNatRank_eq_finrank_smallestStableSubspace {K : Type*} [Field K] {σ : K →+* K}
    (f : SkewSeries K σ) :
    seriesNatRank f = Module.finrank Kᵐᵒᵖ (smallestStableSubspace f) := by
  rw [seriesNatRank_def, Module.finrank, ← seriesRank_def,
    seriesRank_eq_rank_smallestStableSubspace]
  rfl

/-- Theorem `(T)Finiterank` (`L474`): `f` is rational if and only if `K[T; σ] / I_f` is
finite-dimensional over `K`. -/
theorem isRational_iff_finiteDimensional_quotSyntacticIdeal {K : Type*} [Field K]
    {σ : K →+* K} {f : SkewSeries K σ} :
    IsRational f ↔
      FiniteDimensional K (SkewPoly K σ ⧸ (syntacticIdeal f).restrictScalars K) := by
  rw [isRational_iff_isRecognizable, isRecognizable_iff_finiteDimensional_smallestStableSubspace]
  refine ⟨fun hfin ↦ ?_, fun hfin ↦ ?_⟩
  · exact Module.Finite.of_basis (basisOfSemilinearEquiv
      (quotSyntacticIdealEquivSmallestStable f).symm (Module.finBasis Kᵐᵒᵖ _))
  · exact Module.Finite.of_basis (basisOfSemilinearEquiv
      (quotSyntacticIdealEquivSmallestStable f) (Module.finBasis K _))

/-- Rank characterization of rationality (`L474`): `f` is rational iff
`seriesRank f < Cardinal.aleph0`. -/
theorem isRational_iff_seriesRank_lt_aleph0 {K : Type*} [Field K] {σ : K →+* K}
    {f : SkewSeries K σ} : IsRational f ↔ seriesRank f < Cardinal.aleph0 := by
  rw [isRational_iff_finiteDimensional_quotSyntacticIdeal, seriesRank_def,
    Module.rank_lt_aleph0_iff]

end RankAndQuotientEquiv

section NonzeroIdeal

private lemma leadingCoeff_isUnit {K : Type*} [Field K] {σ : K →+* K}
    {R : SkewPoly K σ} (hR : R ≠ 0) : IsUnit R.leadingCoeff :=
  isUnit_iff_ne_zero.mpr (TauCeti.OreExtension.leadingCoeff_eq_zero.not.mpr hR)

private lemma modByUnit_eq_self_of_lt {K : Type*} [Field K] {σ : K →+* K}
    {P R : SkewPoly K σ} (hR : R ≠ 0) (hP : P = 0 ∨ P.natDegree < R.natDegree) :
    TauCeti.OreExtension.modByUnit P (leadingCoeff_isUnit hR) = P :=
  (TauCeti.OreExtension.eq_divByUnit_and_modByUnit_of_eq (leadingCoeff_isUnit hR)
    (by rw [zero_mul, zero_add]) hP).2.symm

private noncomputable def remCoeffsMap {K : Type*} [Field K] {σ : K →+* K}
    {R : SkewPoly K σ} (hR : R ≠ 0) :
    SkewPoly K σ →ₗ[K] (Fin R.natDegree → K) where
  toFun P i := (TauCeti.OreExtension.modByUnit P (leadingCoeff_isUnit hR)).coeff i.1
  map_add' P Q := by
    ext i
    let hRu := leadingCoeff_isUnit hR
    have heq : P + Q =
        (TauCeti.OreExtension.divByUnit P hRu + TauCeti.OreExtension.divByUnit Q hRu) * R +
        (TauCeti.OreExtension.modByUnit P hRu + TauCeti.OreExtension.modByUnit Q hRu) := by
      rw [add_mul, add_add_add_comm, TauCeti.OreExtension.divByUnit_mul_add_modByUnit,
        TauCeti.OreExtension.divByUnit_mul_add_modByUnit]
    have hdeg : TauCeti.OreExtension.modByUnit P hRu + TauCeti.OreExtension.modByUnit Q hRu = 0 ∨
        (TauCeti.OreExtension.modByUnit P hRu + TauCeti.OreExtension.modByUnit Q hRu).natDegree <
          R.natDegree := by
      rcases TauCeti.OreExtension.modByUnit_eq_zero_or_natDegree_lt P hRu with hP | hP
      · rcases TauCeti.OreExtension.modByUnit_eq_zero_or_natDegree_lt Q hRu with hQ | hQ
        · exact Or.inl (by rw [hP, hQ, add_zero])
        · exact Or.inr (by simpa [hP] using hQ)
      · rcases TauCeti.OreExtension.modByUnit_eq_zero_or_natDegree_lt Q hRu with hQ | hQ
        · exact Or.inr (by simpa [hQ] using hP)
        · exact Or.inr ((TauCeti.OreExtension.natDegree_add_le _ _).trans_lt (max_lt hP hQ))
    rw [← (TauCeti.OreExtension.eq_divByUnit_and_modByUnit_of_eq hRu heq hdeg).2,
      TauCeti.OreExtension.coeff_add]; rfl
  map_smul' a P := by
    ext i
    let hRu := leadingCoeff_isUnit hR
    have heq : a • P =
        (TauCeti.OreExtension.C a * TauCeti.OreExtension.divByUnit P hRu) * R +
        (a • TauCeti.OreExtension.modByUnit P hRu) := by
      calc a • P = TauCeti.OreExtension.C a * P := TauCeti.OreExtension.smul_eq_C_mul a P
        _ = TauCeti.OreExtension.C a * (TauCeti.OreExtension.divByUnit P hRu * R +
              TauCeti.OreExtension.modByUnit P hRu) := by
            rw [TauCeti.OreExtension.divByUnit_mul_add_modByUnit]
        _ = (TauCeti.OreExtension.C a * TauCeti.OreExtension.divByUnit P hRu) * R +
              a • TauCeti.OreExtension.modByUnit P hRu := by
            rw [mul_add, mul_assoc, TauCeti.OreExtension.smul_eq_C_mul]
    have hdeg : a • TauCeti.OreExtension.modByUnit P hRu = 0 ∨
        (a • TauCeti.OreExtension.modByUnit P hRu).natDegree < R.natDegree := by
      rcases TauCeti.OreExtension.modByUnit_eq_zero_or_natDegree_lt P hRu with hP | hP
      · exact Or.inl (by rw [hP, smul_zero])
      · refine Or.inr (lt_of_le_of_lt ?_ hP)
        rw [TauCeti.OreExtension.natDegree_le_iff]
        intro j hj
        rw [TauCeti.OreExtension.coeff_smul,
          TauCeti.OreExtension.coeff_eq_zero_of_natDegree_lt hj, smul_zero]
    rw [← (TauCeti.OreExtension.eq_divByUnit_and_modByUnit_of_eq hRu heq hdeg).2,
      TauCeti.OreExtension.coeff_smul, Pi.smul_apply, RingHom.id_apply]

private lemma ker_remCoeffsMap {K : Type*} [Field K] {σ : K →+* K}
    {R : SkewPoly K σ} (hR : R ≠ 0) :
    LinearMap.ker (remCoeffsMap hR) =
      (Ideal.span ({R} : Set (SkewPoly K σ))).restrictScalars K := by
  let hRu := leadingCoeff_isUnit hR
  ext P
  rw [LinearMap.mem_ker, Submodule.restrictScalars_mem,
    ← TauCeti.OreExtension.modByUnit_eq_zero_iff P hRu]
  refine ⟨fun h ↦ TauCeti.OreExtension.ext fun j ↦ ?_, fun h ↦ ?_⟩
  · rw [TauCeti.OreExtension.coeff_zero]
    by_cases hj : j < R.natDegree
    · exact congrFun h ⟨j, hj⟩
    · rcases TauCeti.OreExtension.modByUnit_eq_zero_or_natDegree_lt P hRu with h0 | hdeg
      · rw [h0, TauCeti.OreExtension.coeff_zero]
      · exact TauCeti.OreExtension.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hdeg (by omega))
  · ext i
    dsimp only [remCoeffsMap, LinearMap.coe_mk, AddHom.coe_mk]
    rw [h, TauCeti.OreExtension.coeff_zero, Pi.zero_apply]

private lemma surj_remCoeffsMap {K : Type*} [Field K] {σ : K →+* K}
    {R : SkewPoly K σ} (hR : R ≠ 0) : Function.Surjective (remCoeffsMap hR) := by
  intro c
  let P : SkewPoly K σ := ∑ i : Fin R.natDegree, TauCeti.OreExtension.monomial i.1 (c i)
  have hdeg : P = 0 ∨ P.natDegree < R.natDegree := by
    by_cases hd0 : R.natDegree = 0
    · exact Or.inl (Finset.sum_eq_zero fun i _ ↦ absurd i.2 (by omega))
    · refine Or.inr (lt_of_le_of_lt ?_ (Nat.sub_lt (Nat.pos_of_ne_zero hd0) Nat.one_pos))
      rw [TauCeti.OreExtension.natDegree_le_iff]
      intro j hj
      rw [TauCeti.OreExtension.finsetSum_coeff]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hine : i.1 ≠ j := by omega
      simp [TauCeti.OreExtension.coeff_monomial, hine]
  refine ⟨P, funext fun i ↦ ?_⟩
  change (TauCeti.OreExtension.modByUnit P (leadingCoeff_isUnit hR)).coeff i.1 = c i
  rw [modByUnit_eq_self_of_lt hR hdeg, TauCeti.OreExtension.finsetSum_coeff,
    Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have hjne : j.1 ≠ i.1 := fun h ↦ hji (Fin.ext h)
    simp [TauCeti.OreExtension.coeff_monomial, hjne]
  · intro hnot; exact (hnot (Finset.mem_univ _)).elim

/-- Explicit `K`-basis `{[1], [T], ..., [T^{d - 1}]}` of `K[T; σ] / K[T; σ] R` for any nonzero
`R ∈ K[T; σ]` of degree `d = R.natDegree` (`L504`). -/
noncomputable def quotSpanSingletonBasis {K : Type*} [Field K] {σ : K →+* K}
    {R : SkewPoly K σ} (hR : R ≠ 0) :
    Module.Basis (Fin R.natDegree) K
      (SkewPoly K σ ⧸ (Ideal.span ({R} : Set (SkewPoly K σ))).restrictScalars K) :=
  Module.Basis.ofEquivFun
    ((Submodule.quotEquivOfEq _ _ (ker_remCoeffsMap hR).symm).trans
      ((remCoeffsMap hR).quotKerEquivOfSurjective (surj_remCoeffsMap hR)))

@[simp]
theorem quotSpanSingletonBasis_apply {K : Type*} [Field K] {σ : K →+* K}
    {R : SkewPoly K σ} (hR : R ≠ 0) (i : Fin R.natDegree) :
    quotSpanSingletonBasis hR i = Submodule.Quotient.mk (TauCeti.OreExtension.X ^ i.1) := by
  let e : (SkewPoly K σ ⧸ (Ideal.span ({R} : Set (SkewPoly K σ))).restrictScalars K) ≃ₗ[K]
      (Fin R.natDegree → K) :=
    (Submodule.quotEquivOfEq _ _ (ker_remCoeffsMap hR).symm).trans
      ((remCoeffsMap hR).quotKerEquivOfSurjective (surj_remCoeffsMap hR))
  change (Module.Basis.ofEquivFun e) i = Submodule.Quotient.mk (TauCeti.OreExtension.X ^ i.1)
  rw [Module.Basis.coe_ofEquivFun]
  dsimp only; apply e.injective; rw [e.apply_symm_apply]
  have hrem := modByUnit_eq_self_of_lt (σ := σ) hR
    (P := TauCeti.OreExtension.X ^ i.1) (Or.inr (by simp))
  ext j
  have he : e (Submodule.Quotient.mk (TauCeti.OreExtension.X ^ i.1)) j =
      (remCoeffsMap hR (TauCeti.OreExtension.X ^ i.1)) j := rfl
  rw [he]
  dsimp only [remCoeffsMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [hrem, TauCeti.OreExtension.X_pow_eq_monomial, TauCeti.OreExtension.coeff_monomial]
  by_cases hji : i = j
  · subst hji; simp
  · have hne : i.1 ≠ j.1 := fun h ↦ hji (Fin.ext h)
    simp [hne, hji]

/-- Codimension of a nonzero principal left ideal `K[T; σ] R` equals `R.natDegree` (`L504`). -/
theorem finrank_quot_span_singleton {K : Type*} [Field K] {σ : K →+* K}
    {R : SkewPoly K σ} (hR : R ≠ 0) :
    Module.finrank K (SkewPoly K σ ⧸ (Ideal.span ({R} : Set (SkewPoly K σ))).restrictScalars K) =
      R.natDegree := by
  simpa using Module.finrank_eq_card_basis (quotSpanSingletonBasis hR)

/-- Corollary `(C)Nonzeroideal` (`L500–505`): a twisted series `f ∈ K[[T; σ]]` is rational if and
only if its syntactic left ideal `syntacticIdeal f` is nonzero. -/
theorem isRational_iff_syntacticIdeal_ne_bot {K : Type*} [Field K] {σ : K →+* K}
    {f : SkewSeries K σ} : IsRational f ↔ syntacticIdeal f ≠ ⊥ := by
  rw [isRational_iff_finiteDimensional_quotSyntacticIdeal]
  refine ⟨fun hfin hbot ↦ ?_, fun hne ↦ ?_⟩
  · have hsub_bot : (syntacticIdeal f).restrictScalars K = ⊥ := by ext P; simp [hbot]
    have hpoly_fin : FiniteDimensional K (SkewPoly K σ) :=
      (Submodule.quotEquivOfEqBot _ hsub_bot).finiteDimensional
    let d := Module.finrank K (SkewPoly K σ)
    let b := TauCeti.OreExtension.monomialBasis
      (σ := σ.toIntAlgHom) (δ := (0 : TauCeti.SigmaDerivation σ.toIntAlgHom))
    have hle := (b.linearIndependent.comp (Fin.val : Fin (d + 1) → ℕ)
      Fin.val_injective).fintype_card_le_finrank
    simp only [Fintype.card_fin] at hle
    exact (Nat.not_succ_le_self d) hle
  · obtain ⟨R, hRmonic, hI⟩ := TauCeti.OreExtension.exists_monic_span_singleton_of_ne_bot hne
    have hR : R ≠ 0 := hRmonic.ne_zero
    have hres : (syntacticIdeal f).restrictScalars K =
        (Ideal.span ({R} : Set (SkewPoly K σ))).restrictScalars K := by ext P; simp [hI]
    have : FiniteDimensional K
        (SkewPoly K σ ⧸ (Ideal.span ({R} : Set (SkewPoly K σ))).restrictScalars K) :=
      Module.Finite.of_basis (quotSpanSingletonBasis hR)
    exact (Submodule.quotEquivOfEq _ _ hres.symm).finiteDimensional

end NonzeroIdeal

end SyntacticIdealsAndRank

end Papers.arxiv_2202_11131
