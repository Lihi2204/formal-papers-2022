module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodrigo Angelo, "A hidden signal in
   Hofstadter's $H$ sequence", arXiv:2206.00750 (v1), https://arxiv.org/abs/2206.00750. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/
public import PaperLib.Algebra.LinearRecurrence.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.SplittingField.IsSplittingField
public import Papers.arxiv_2206_00750.Defs
import PaperLib.Algebra.LinearRecurrence.BinetOperator
import Mathlib.Algebra.Order.Round
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import TauCeti.FieldTheory.GaloisGroups.Orbits
/-!
# Linear Recurrences, Big Galois Automorphisms, and Signal Integrality

Formalization of Section 8 (`\label{htype}`, Theorems 8.1–8.2 `\label{alpharecurence}` and
`\label{integrality}`, and associated remarks) of Rodrigo Angelo, *"A hidden signal in Hofstadter's
$H$ sequence"* (`arXiv:2206.00750v1`, lines 994–1086): `monicRecurrence`,
`SatisfiesMonicRecurrence`, `IsBigGaloisAut`, `mem_splittingField_and_fixed_of_tendsto_distToInt`,
`erratum_alpharecurence_X_counterexample`, `exists_nz_int_mul_tendsto_distToInt_of_fixed_big`,
`recurrenceSignalSubring`, `isIntegral_of_mem_recurrenceSignalSubring`, `unitTailSeq`,
`mem_recurrenceSignalSubring_iff_unitTail`, `mem_recurrenceSignalSubring_X_sub_two_iff`,
`not_isIntegral_half`, and `isIntegral_adjoin_inv_of_mem_recurrenceSignalSubring`. (Examples
8.3–8.4 reside in `Papers.arxiv_2206_00750.RecurrenceExamples`.)

## Formalization Notes
- Theorem 8.1 (`\label{alpharecurence}`, lines 994–1005): the forward direction omits the nonzero
  constant-term assumption `P.coeff 0 ≠ 0`, which fails for $P = X$, $K = \mathbb{Q}$, $a_0 = 1$,
  $a_{n+1} = 0$, and $\alpha = \sqrt{2}$ (`erratum_alpharecurence_X_counterexample`). -/
@[expose] public section
open Filter Finset Polynomial Topology
open scoped ComplexConjugate
namespace Papers.arxiv_2206_00750
/-! ### Integer Linear Recurrences and Eventual Rounding Stability -/
/-- Homogeneous integer linear recurrence of order `P.natDegree` with coeffs `-P.coeff i`. -/
noncomputable abbrev monicRecurrence (P : ℤ[X]) : LinearRecurrence ℤ := LinearRecurrence.ofMonic P
/-- `a : ℕ → ℤ` satisfies the linear recurrence of order `d = P.natDegree` for `P`. -/
def SatisfiesMonicRecurrence (P : ℤ[X]) (a : ℕ → ℤ) : Prop := (monicRecurrence P).IsSolution a
private lemma SatisfiesMonicRecurrence.apply {P : ℤ[X]} {a : ℕ → ℤ}
    (ha : SatisfiesMonicRecurrence P a) (n : ℕ) :
    a (n + P.natDegree) = ∑ i : Fin P.natDegree, (-P.coeff i) * a (n + i) := ha n
private lemma monicRecurrence_order (P : ℤ[X]) : (monicRecurrence P).order = P.natDegree := rfl
/-- Shifting a solution of `SatisfiesMonicRecurrence P` by `k` steps yields another solution. -/
lemma SatisfiesMonicRecurrence.shift {P : ℤ[X]} {a : ℕ → ℤ} (ha : SatisfiesMonicRecurrence P a)
    (k : ℕ) : SatisfiesMonicRecurrence P (fun n ↦ a (n + k)) :=
  LinearRecurrence.IsSolution.shift ha k
private lemma int_eq_zero_of_abs_cast_lt_half {z : ℤ} (hz : |(z : ℝ)| < 1 / 2) : z = 0 := by
  rw [abs_lt] at hz; have : (-1 : ℤ) < z ∧ z < 1 :=
    ⟨by exact_mod_cast (by linarith : (-1 : ℝ) < z), by exact_mod_cast (by linarith : (z : ℝ) < 1)⟩
  omega
private lemma exists_eventually_round_recurrence (P : ℤ[X]) {a : ℕ → ℤ}
    (ha : SatisfiesMonicRecurrence P a) {α : ℝ}
    (hα : Tendsto (fun n ↦ Real.distInt (α * (a n : ℝ))) atTop (𝓝 0)) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → round (α * (a (n + P.natDegree) : ℝ)) =
      ∑ i : Fin P.natDegree, (-P.coeff i) * round (α * (a (n + i) : ℝ)) := by
  set d := P.natDegree; set b : ℕ → ℤ := fun m ↦ round (α * (a m : ℝ))
  set ε : ℕ → ℝ := fun m ↦ α * (a m : ℝ) - (b m : ℝ)
  set C : ℝ := (∑ i : Fin d, |(P.coeff i : ℝ)|) + 2
  have hC_pos : 0 < C := add_pos_of_nonneg_of_pos (sum_nonneg fun _ _ ↦ abs_nonneg _) zero_lt_two
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hα) (1 / (2 * C)) (by positivity)
  refine ⟨N₀, fun n hn ↦ sub_eq_zero.mp (int_eq_zero_of_abs_cast_lt_half ?_)⟩
  have hε : ∀ m, N₀ ≤ m → |ε m| < 1 / (2 * C) := fun m hm ↦ by
    have h1 := hN₀ m hm
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (Real.distInt_nonneg _), Real.distInt_def] at h1
  rw [show ((b (n + d) - ∑ i : Fin d, (-P.coeff i) * b (n + i) : ℤ) : ℝ) =
      (∑ i : Fin d, (-P.coeff i : ℝ) * ε (n + i)) - ε (n + d) by
    have hrecR := congrArg (Int.cast : ℤ → ℝ) (ha.apply n); push_cast at hrecR
    have ha' : α * (a (n + d) : ℝ) = ∑ i : Fin d, (-P.coeff i : ℝ) * (α * (a (n + i) : ℝ)) := by
      rw [hrecR, mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
    dsimp [ε]; push_cast; simp_rw [mul_sub, sum_sub_distrib, ← ha']; ring]
  calc |(∑ i : Fin d, (-P.coeff i : ℝ) * ε (n + i)) - ε (n + d)|
    _ ≤ |∑ i : Fin d, (-P.coeff i : ℝ) * ε (n + i)| + |ε (n + d)| := abs_sub _ _
    _ ≤ (∑ i : Fin d, |(P.coeff i : ℝ)| * |ε (n + i)|) + |ε (n + d)| := by
        gcongr; exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ ↦ by rw [abs_mul, abs_neg])
    _ ≤ (∑ i : Fin d, |(P.coeff i : ℝ)| * (1 / (2 * C))) + 1 / (2 * C) := by
        gcongr with i _; · exact le_of_lt (hε (n + i) (by omega))
        · exact le_of_lt (hε (n + d) (by omega))
    _ = (C - 1) * (1 / (2 * C)) := by rw [← sum_mul]; dsimp [C]; ring
    _ < 1 / 2 := by
        have : (C - 1) * (1 / (2 * C)) < C * (1 / (2 * C)) := by gcongr; linarith
        simpa [hC_pos.ne'] using this
private lemma exists_shift_satisfiesMonicRecurrence_round (P : ℤ[X]) {a : ℕ → ℤ}
    (ha : SatisfiesMonicRecurrence P a) {α : ℝ}
    (hα : Tendsto (fun n ↦ Real.distInt (α * (a n : ℝ))) atTop (𝓝 0)) :
    ∃ N₀ : ℕ, SatisfiesMonicRecurrence P (fun n ↦ round (α * (a (n + N₀) : ℝ))) := by
  obtain ⟨N₀, hN₀⟩ := exists_eventually_round_recurrence P ha hα
  refine ⟨N₀, fun n ↦ ?_⟩; have h1 := hN₀ (n + N₀) (by omega)
  change round (α * (a (n + P.natDegree + N₀) : ℝ)) =
    ∑ i : Fin P.natDegree, (-P.coeff i) * round (α * (a (n + i + N₀) : ℝ))
  rw [show n + P.natDegree + N₀ = n + N₀ + P.natDegree by omega, h1]
  exact sum_congr rfl fun i _ ↦ by rw [show n + N₀ + (i : ℕ) = n + (i : ℕ) + N₀ by omega]
/-! ### Big Galois Automorphisms and Spectral Binet Decomposition -/
/-- An automorphism `σ : K ≃ₐ[ℚ] K` of a field extension `K` embedded into `ℂ` is *big* with
respect to `P : ℤ[X]` (Section 8 of `arXiv:2206.00750v1`) if there exist roots `α₁ α₂ : K` of
`P.map (algebraMap ℤ K)` with `1 ≤ ‖algebraMap K ℂ α₁‖`, `1 ≤ ‖algebraMap K ℂ α₂‖`, and
`σ α₁ = α₂`. -/
def IsBigGaloisAut {K : Type*} [Field K] [Algebra ℚ K] [Algebra K ℂ]
    (P : ℤ[X]) (σ : K ≃ₐ[ℚ] K) : Prop :=
  ∃ α₁ α₂ : K, (P.map (algebraMap ℤ K)).IsRoot α₁ ∧ (P.map (algebraMap ℤ K)).IsRoot α₂ ∧
    1 ≤ ‖algebraMap K ℂ α₁‖ ∧ 1 ≤ ‖algebraMap K ℂ α₂‖ ∧ σ α₁ = α₂
/-- The identity automorphism is big whenever `P.map (algebraMap ℤ K)` has at least one root of
modulus at least `1`. -/
lemma IsBigGaloisAut.refl {K : Type*} [Field K] [Algebra ℚ K] [Algebra K ℂ]
    {P : ℤ[X]} {α₁ : K} (hroot : (P.map (algebraMap ℤ K)).IsRoot α₁)
    (hnorm : 1 ≤ ‖algebraMap K ℂ α₁‖) : IsBigGaloisAut P (AlgEquiv.refl : K ≃ₐ[ℚ] K) :=
  ⟨α₁, α₁, hroot, hroot, hnorm, hnorm, rfl⟩
/-- The inverse of a big Galois automorphism is big. -/
lemma IsBigGaloisAut.symm {K : Type*} [Field K] [Algebra ℚ K] [Algebra K ℂ]
    {P : ℤ[X]} {σ : K ≃ₐ[ℚ] K} (hσ : IsBigGaloisAut P σ) : IsBigGaloisAut P σ.symm :=
  let ⟨α₁, α₂, hr₁, hr₂, hn₁, hn₂, heq⟩ := hσ
  ⟨α₂, α₁, hr₂, hr₁, hn₂, hn₁, σ.symm_apply_eq.mpr heq.symm⟩
private lemma map_int_eq_map_rat (P : ℤ[X]) (K : Type*) [Field K] [Algebra ℚ K] :
    P.map (algebraMap ℤ K) = (P.map (algebraMap ℤ ℚ)).map (algebraMap ℚ K) := by
  rw [Polynomial.map_map, IsScalarTower.algebraMap_eq ℤ ℚ K]
private lemma isRoot_map_algEquiv {K : Type*} [Field K] [Algebra ℚ K] (P : ℤ[X]) (σ : K ≃ₐ[ℚ] K)
    {x : K} (hx : (P.map (algebraMap ℤ K)).IsRoot x) : (P.map (algebraMap ℤ K)).IsRoot (σ x) := by
  rw [IsRoot.def, map_int_eq_map_rat, eval_map, ← aeval_def] at hx ⊢
  rw [aeval_algHom_apply, hx, map_zero]
private lemma mem_rootSet_of_isRoot {K : Type*} [Field K] [Algebra ℚ K] {P : ℤ[X]}
    (hP_monic : P.Monic) {x : K} (hx : (P.map (algebraMap ℤ K)).IsRoot x) :
    x ∈ (P.map (algebraMap ℤ ℚ)).rootSet K := mem_rootSet.mpr ⟨(hP_monic.map _).ne_zero, by
  rwa [IsRoot.def, map_int_eq_map_rat, eval_map, ← aeval_def] at hx⟩
private lemma isPretransitive_rootSet_splittingField {K : Type*} [Field K] [Algebra ℚ K]
    {P : ℤ[X]} (hP_monic : P.Monic) (hP_irr : Irreducible (P.map (algebraMap ℤ ℚ)))
    [hSplit : IsSplittingField ℚ K (P.map (algebraMap ℤ ℚ))] :
    MulAction.IsPretransitive (K ≃ₐ[ℚ] K) ((P.map (algebraMap ℤ ℚ)).rootSet K) := by
  let pQ := P.map (algebraMap ℤ ℚ); have : Fact (pQ.map (algebraMap ℚ K)).Splits := ⟨hSplit.splits⟩
  have : Normal ℚ K := Normal.of_isSplittingField pQ
  have hdeg : 0 < pQ.natDegree := by
    rw [hP_monic.natDegree_map]; exact Nat.pos_of_ne_zero fun hd0 ↦ by
      simp [eq_one_of_monic_natDegree_zero hP_monic hd0] at hP_irr
  exact (TauCeti.isPretransitive_algEquiv_rootSet_iff_gal (p := pQ) K).mpr
    ((TauCeti.isPretransitive_iff_irreducible (p := pQ) K hP_irr.separable hdeg).mpr hP_irr)
section SplittingFieldTheory
variable {K : Type*} [Field K] [Algebra ℚ K] [Algebra K ℂ] [IsScalarTower ℚ K ℂ]
omit [Algebra K ℂ] [IsScalarTower ℚ K ℂ] in
private lemma exists_distinct_roots_splittingField {P : ℤ[X]} (hP_monic : P.Monic)
    (hP_irr : Irreducible (P.map (algebraMap ℤ ℚ)))
    [hSplit : IsSplittingField ℚ K (P.map (algebraMap ℤ ℚ))] :
    ∃ ρ : Fin P.natDegree → K, Function.Injective ρ ∧
      (∀ j : Fin P.natDegree, (P.map (algebraMap ℤ K)).IsRoot (ρ j)) ∧
      P.map (algebraMap ℤ K) = ∏ j : Fin P.natDegree, (X - C (ρ j)) := by classical
  have hPK_splits : (P.map (algebraMap ℤ K)).Splits := map_int_eq_map_rat P K ▸ hSplit.splits
  have hPK_sep : (P.map (algebraMap ℤ K)).Separable := map_int_eq_map_rat P K ▸ hP_irr.separable.map
  let e : Fin P.natDegree ≃ (P.map (algebraMap ℤ K)).rootSet K := (Fintype.equivFinOfCardEq
    (by rw [card_rootSet_eq_natDegree hPK_sep (by simpa [map_id] using hPK_splits),
      hP_monic.natDegree_map])).symm
  refine ⟨fun j ↦ (e j).1, fun _ _ hij ↦ e.injective (Subtype.ext hij),
    fun j ↦ (mem_rootSet.mp (e j).2).2, ?_⟩
  conv_lhs => rw [hPK_splits.eq_prod_roots_of_monic (hP_monic.map _),
    show (P.map (algebraMap ℤ K)).roots = (univ.image fun j ↦ (e j).1).val from
      (Multiset.Nodup.ext (nodup_roots hPK_sep) (nodup _)).mpr fun x ↦ by
        simp only [mem_val, mem_image, mem_univ, true_and, mem_roots (hP_monic.map _).ne_zero,
          IsRoot.def]
        exact ⟨fun hx ↦ ⟨e.symm ⟨x, mem_rootSet.mpr ⟨(hP_monic.map _).ne_zero, hx⟩⟩, by simp⟩,
          fun ⟨j, hj⟩ ↦ hj ▸ (mem_rootSet.mp (e j).2).2⟩]
  exact prod_image fun _ _ _ _ hij ↦ e.injective (Subtype.ext hij)
omit [Algebra ℚ K] [IsScalarTower ℚ K ℂ] in
private lemma exists_root_norm_ge_one {P : ℤ[X]} (_hP_monic : P.Monic) (hdeg : 1 ≤ P.natDegree)
    (hP0 : P.coeff 0 ≠ 0) {ρ : Fin P.natDegree → K}
    (hprod : P.map (algebraMap ℤ K) = ∏ j : Fin P.natDegree, (X - C (ρ j))) :
    (∀ j : Fin P.natDegree, ρ j ≠ 0) ∧ ∃ i : Fin P.natDegree, 1 ≤ ‖algebraMap K ℂ (ρ i)‖ := by
  have : CharZero K := RingHom.charZero (algebraMap K ℂ)
  have heval0 : algebraMap ℤ K (P.coeff 0) = (-1 : K) ^ P.natDegree * ∏ j, ρ j := by
    have h1 := congrArg (Polynomial.eval 0) hprod
    rw [← coeff_zero_eq_eval_zero, coeff_map, eval_prod] at h1
    rw [h1, prod_congr rfl fun _ _ ↦ by rw [eval_sub, eval_X, eval_C, zero_sub, neg_eq_neg_one_mul],
      prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  have hprod_nz : ∏ j : Fin P.natDegree, ρ j ≠ 0 := fun hz ↦ by
    rw [hz, mul_zero] at heval0; exact hP0 ((algebraMap ℤ K).injective_int (by simpa using heval0))
  have hρ_nz : ∀ j : Fin P.natDegree, ρ j ≠ 0 := fun j hj ↦ hprod_nz (prod_eq_zero (mem_univ j) hj)
  refine ⟨hρ_nz, ?_⟩; by_contra hlt; push Not at hlt
  have hC0 : ((P.coeff 0 : ℤ) : ℂ) = (-1 : ℂ) ^ P.natDegree * ∏ j, algebraMap K ℂ (ρ j) := by
    have h2 := congrArg (algebraMap K ℂ) heval0
    rwa [← IsScalarTower.algebraMap_apply ℤ K ℂ, map_mul, map_pow, map_neg, map_one, map_prod] at h2
  have : (1 : ℝ) ≤ ‖((P.coeff 0 : ℤ) : ℂ)‖ := by
    rw [Complex.norm_intCast]; exact_mod_cast Int.one_le_abs hP0
  have : ‖((P.coeff 0 : ℤ) : ℂ)‖ = ∏ j : Fin P.natDegree, ‖algebraMap K ℂ (ρ j)‖ := by
    rw [hC0, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_prod]
  have : Nonempty (Fin P.natDegree) := Fin.pos_iff_nonempty.mp (by omega)
  have hprod_lt : ∏ j : Fin P.natDegree, ‖algebraMap K ℂ (ρ j)‖ < 1 := (prod_lt_prod_of_nonempty₀
      (fun j _ ↦ norm_pos_iff.mpr ((map_ne_zero_iff _ (algebraMap K ℂ).injective).mpr (hρ_nz j)))
      (fun j _ ↦ hlt j) univ_nonempty).trans_eq (by simp)
  linarith
private noncomputable def complexConjAut [Normal ℚ K] : K ≃ₐ[ℚ] K :=
  ((Complex.conjAe.restrictScalars ℚ).toAlgHom.comp
    (IsScalarTower.toAlgHom ℚ K ℂ)).restrictNormal' K
private lemma algebraMap_complexConjAut [Normal ℚ K] (x : K) :
    algebraMap K ℂ (complexConjAut x) = conj (algebraMap K ℂ x) := by
  simp [complexConjAut, AlgHom.restrictNormal']
private lemma exists_root_idx_of_prod {R : Type*} [CommRing R] [IsDomain R] {P : ℤ[X]}
    {d : ℕ} {ρ : Fin d → R} (hprod : P.map (algebraMap ℤ R) = ∏ j : Fin d, (X - C (ρ j)))
    {x : R} (hx : (P.map (algebraMap ℤ R)).IsRoot x) : ∃ j : Fin d, ρ j = x := by
  rw [IsRoot.def, hprod, eval_prod, prod_eq_zero_iff] at hx; obtain ⟨j, _, hj⟩ := hx
  simp only [eval_sub, eval_X, eval_C] at hj; exact ⟨j, (sub_eq_zero.mp hj).symm⟩
omit [Algebra K ℂ] [IsScalarTower ℚ K ℂ] in
private lemma existsUnique_binetCoeff_galois {P : ℤ[X]} (hP_monic : P.Monic)
    (hP_irr : Irreducible (P.map (algebraMap ℤ ℚ)))
    [hSplit : IsSplittingField ℚ K (P.map (algebraMap ℤ ℚ))]
    {ρ : Fin P.natDegree → K} (hρ_inj : Function.Injective ρ)
    (hρ_prod : P.map (algebraMap ℤ K) = ∏ j : Fin P.natDegree, (X - C (ρ j)))
    {a : ℕ → ℤ} (ha : SatisfiesMonicRecurrence P a) : ∃! cK : Fin P.natDegree → K,
      (∀ n : ℕ, algebraMap ℤ K (a n) = LinearRecurrence.binetSeq cK ρ n) ∧
      (∀ (σ : K ≃ₐ[ℚ] K) (i j : Fin P.natDegree), σ (ρ i) = ρ j → σ (cK i) = cK j) ∧
      ((∃ n, a n ≠ 0) → ∀ j : Fin P.natDegree, cK j ≠ 0) := by
  have : CharZero K :=
    ⟨fun _ _ hmn ↦ Nat.cast_injective ((algebraMap ℚ K).injective (by simpa using hmn))⟩
  let EK : LinearRecurrence K := (monicRecurrence P).map (algebraMap ℤ K)
  let ρE : Fin EK.order → K := ρ
  obtain ⟨cK, hcK_eq, hcK_uniq⟩ := LinearRecurrence.existsUnique_binetCoeff_of_charPoly_eq_prod
    (E := EK) (lam := ρE) hρ_inj (by
      rw [LinearRecurrence.charPoly_map, LinearRecurrence.charPoly_ofMonic hP_monic, hρ_prod]; rfl)
    (LinearRecurrence.IsSolution.map (algebraMap ℤ K) ha)
  have hroot_ρ : ∀ m : Fin P.natDegree, (P.map (algebraMap ℤ K)).IsRoot (ρ m) := fun m ↦ by
    rw [IsRoot.def, hρ_prod, eval_prod]; exact prod_eq_zero (mem_univ m) (by simp)
  have hcK_gal : ∀ (σ : K ≃ₐ[ℚ] K) (i j : Fin P.natDegree), σ (ρ i) = ρ j → σ (cK i) = cK j := by
    intro σ i j hij; choose π hπ using fun m : Fin P.natDegree ↦
      exists_root_idx_of_prod hρ_prod (isRoot_map_algEquiv P σ (hroot_ρ m))
    let eπ : Equiv.Perm (Fin P.natDegree) := Equiv.ofBijective π (Finite.injective_iff_bijective.mp
      fun _ _ hm ↦ hρ_inj (σ.injective (by rw [← hπ _, ← hπ _, hm])))
    let cK' : Fin EK.order → K := fun k ↦ σ (cK (eπ.symm k))
    have hkey := congrFun (hcK_uniq cK' fun n ↦ by
      have h1 := congrArg σ (hcK_eq n); dsimp [Function.comp_def] at h1 ⊢
      have hInt : σ (a n : K) = (a n : K) := map_intCast σ (a n)
      rw [← hInt, h1, LinearRecurrence.binetSeq_apply, map_sum, LinearRecurrence.binetSeq_apply]
      refine (Equiv.sum_comp eπ.symm _).symm.trans (sum_congr rfl fun k _ ↦ ?_)
      rw [map_mul, map_pow]; dsimp [cK', ρE]; rw [← hπ (eπ.symm k)]
      change σ (cK (eπ.symm k)) * ρ (eπ (eπ.symm k)) ^ n = σ (cK (eπ.symm k)) * ρ k ^ n
      rw [eπ.apply_symm_apply]) (eπ i)
    obtain rfl : eπ i = j := hρ_inj ((hπ i).trans hij)
    dsimp [cK'] at hkey; rwa [eπ.symm_apply_apply] at hkey
  refine ⟨cK, ⟨hcK_eq, hcK_gal, ?_⟩, fun cK' hcK' ↦ hcK_uniq cK' hcK'.1⟩; rintro ⟨n₀, hn₀⟩ j hcj
  have hall_zero : ∀ i : Fin P.natDegree, cK i = 0 := fun i ↦ by
    obtain ⟨σ, hσ⟩ :=
      (isPretransitive_rootSet_splittingField (K := K) hP_monic hP_irr).exists_smul_eq
        ⟨ρ j, mem_rootSet_of_isRoot hP_monic (hroot_ρ j)⟩
        ⟨ρ i, mem_rootSet_of_isRoot hP_monic (hroot_ρ i)⟩
    rw [← hcK_gal σ j i (congrArg Subtype.val hσ), hcj, map_zero]
  have h1 := hcK_eq n₀; dsimp [Function.comp_def] at h1
  rw [LinearRecurrence.binetSeq_apply, sum_eq_zero fun i _ ↦ by rw [hall_zero i, zero_mul]] at h1
  exact hn₀ ((algebraMap ℤ K).injective_int (by simpa using h1))
end SplittingFieldTheory
/-! ### Polynomial Shift Annihilators and Modulus Peeling -/
private lemma tendsto_aeval_shift_zero (Q : ℂ[X]) {u : ℕ → ℂ} (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (Polynomial.aeval (LinearMap.funLeft ℂ ℂ Nat.succ) Q u) atTop (𝓝 0) :=
  Polynomial.induction_on' Q
    (fun _ _ ih₁ ih₂ ↦ by rw [map_add, LinearMap.add_apply]; convert ih₁.add ih₂ using 1; simp)
    (fun n c ↦ by
      rw [aeval_monomial]
      have hshift : Tendsto (((LinearMap.funLeft ℂ ℂ Nat.succ) ^ n) u) atTop (𝓝 0) := by
        convert (tendsto_add_atTop_iff_nat n).mpr hu using 1
        ext m; exact congrFun (LinearRecurrence.funLeft_succ_pow_apply n u) m
      convert hshift.const_smul c using 1; ext m; simp [smul_eq_mul])
private lemma aeval_shift_geom (Q : ℂ[X]) (z : ℂ) (n : ℕ) :
    Polynomial.aeval (LinearMap.funLeft ℂ ℂ Nat.succ) Q (fun m ↦ z ^ m) n = Q.eval z * z ^ n :=
  Polynomial.induction_on' Q (fun _ _ ih₁ ih₂ ↦ by
      rw [map_add, LinearMap.add_apply, Pi.add_apply, eval_add, ih₁, ih₂, add_mul])
    (fun k c ↦ by simp [aeval_monomial, eval_monomial, pow_add]; ring)
private lemma eq_zero_of_tendsto_sum_unit_pow {ι : Type*} (s : Finset ι)
    {w z : ι → ℂ} (hz_inj : Set.InjOn z s) (hz_unit : ∀ j ∈ s, ‖z j‖ = 1)
    (hu : Tendsto (fun n ↦ ∑ j ∈ s, w j * (z j) ^ n) atTop (𝓝 0)) : ∀ j ∈ s, w j = 0 := by
  classical
  intro j₀ hj₀; let Q : ℂ[X] := ∏ j ∈ s.erase j₀, (X - C (z j))
  have heval : ∀ n : ℕ, Polynomial.aeval (LinearMap.funLeft ℂ ℂ Nat.succ) Q
      (fun m ↦ ∑ j ∈ s, w j * (z j) ^ m) n =
      w j₀ * (∏ j ∈ s.erase j₀, (z j₀ - z j)) * (z j₀) ^ n := fun n ↦ by
    rw [show (fun m ↦ ∑ j ∈ s, w j * (z j) ^ m) = ∑ j ∈ s, w j • (fun m ↦ (z j) ^ m) from
        funext fun m ↦ by simp [smul_eq_mul], map_sum, Finset.sum_apply, sum_eq_single j₀]
    · simp only [map_smul, Pi.smul_apply, smul_eq_mul, aeval_shift_geom]; dsimp [Q]
      simp [eval_prod]; ring
    · intro j hj hne; simp only [map_smul, Pi.smul_apply, smul_eq_mul, aeval_shift_geom]
      rw [show Q.eval (z j) = 0 by
        dsimp [Q]; rw [eval_prod]; exact prod_eq_zero (mem_erase.mpr ⟨hne, hj⟩) (by simp),
        zero_mul, mul_zero]
    · exact fun hnot ↦ False.elim (hnot hj₀)
  have hnorm_lim : Tendsto (fun _ : ℕ ↦ ‖w j₀ * ∏ j ∈ s.erase j₀, (z j₀ - z j)‖) atTop (𝓝 0) := by
    simpa [heval, norm_mul, norm_pow, hz_unit j₀ hj₀] using (tendsto_aeval_shift_zero Q hu).norm
  rcases mul_eq_zero.mp (norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hnorm_lim)) with
    hw0 | hp0
  · exact hw0
  · obtain ⟨j, hj, hsub⟩ := prod_eq_zero_iff.mp hp0; rw [mem_erase] at hj
    exact False.elim (hj.1 (hz_inj hj.2 hj₀ (sub_eq_zero.mp hsub).symm))
private lemma eq_zero_of_tendsto_binetSeq_of_one_le_norm {d : ℕ} {w r : Fin d → ℂ}
    (hr_inj : Function.Injective r)
    (hu : Tendsto (fun n ↦ ∑ j : Fin d, w j * (r j) ^ n) atTop (𝓝 0)) :
    ∀ j : Fin d, 1 ≤ ‖r j‖ → w j = 0 := by classical
  by_contra hnot; push Not at hnot
  let S : Finset (Fin d) := univ.filter (fun j ↦ 1 ≤ ‖r j‖ ∧ w j ≠ 0)
  have hS : S.Nonempty := let ⟨j, h1, h2⟩ := hnot; ⟨j, mem_filter.mpr ⟨mem_univ j, h1, h2⟩⟩
  let R : ℝ := S.sup' hS (fun j ↦ ‖r j‖)
  obtain ⟨jmax, hjmax_mem, hjmax_eq⟩ := exists_mem_eq_sup' hS (fun j ↦ ‖r j‖)
  have hR_ge1 : 1 ≤ R := by dsimp only [R]; rw [hjmax_eq]; exact (mem_filter.mp hjmax_mem).2.1
  have hR_pos : 0 < R := by linarith
  let T : Finset (Fin d) := S.filter (fun j ↦ ‖r j‖ = R)
  have hT_lim : Tendsto (fun n ↦ ∑ j ∈ T, w j * (r j / (R : ℂ)) ^ n) atTop (𝓝 0) := by
    have hsplit : ∀ n : ℕ, (∑ j ∈ T, w j * (r j / (R : ℂ)) ^ n) =
        ((R : ℂ)⁻¹) ^ n * (∑ j : Fin d, w j * (r j) ^ n) -
          ∑ j ∈ univ \ T, w j * (r j / (R : ℂ)) ^ n := fun n ↦ eq_sub_of_add_eq' (by
      rw [sum_sdiff (subset_univ T), mul_sum]
      exact sum_congr rfl fun j _ ↦ by rw [div_eq_mul_inv, mul_pow]; ring)
    simp_rw [hsplit]; have hbd (n : ℕ) : ‖((R : ℂ)⁻¹) ^ n * ∑ j : Fin d, w j * r j ^ n‖ ≤
        ‖∑ j : Fin d, w j * r j ^ n‖ := by
      rw [norm_mul, norm_pow, norm_inv, Complex.norm_of_nonneg hR_pos.le]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (pow_le_one₀ (inv_nonneg.mpr hR_pos.le) (inv_le_one_of_one_le₀ hR_ge1))
    have hlim1 : Tendsto (fun n : ℕ ↦ ((R : ℂ)⁻¹) ^ n * ∑ j : Fin d, w j * r j ^ n) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) hbd
        (by simpa using hu.norm))
    have hlim2 : Tendsto (fun n ↦ ∑ j ∈ univ \ T, w j * (r j / (R : ℂ)) ^ n) atTop (𝓝 0) := by
      rw [← sum_const_zero]; refine tendsto_finsetSum (univ \ T) fun j hj ↦ ?_
      rw [Finset.mem_sdiff] at hj; by_cases hwj : w j = 0; · simp [hwj]
      have hlt : ‖r j / (R : ℂ)‖ < 1 := by
        rw [norm_div, Complex.norm_of_nonneg hR_pos.le, div_lt_one hR_pos]
        by_cases hge1 : 1 ≤ ‖r j‖
        · have hjS : j ∈ S := mem_filter.mpr ⟨mem_univ j, hge1, hwj⟩
          exact lt_of_le_of_ne (le_sup' (fun m ↦ ‖r m‖) hjS)
            (fun heq ↦ hj.2 (mem_filter.mpr ⟨hjS, heq⟩))
        · push Not at hge1; linarith
      simpa using (tendsto_zero_iff_norm_tendsto_zero.mpr (by
        simpa [norm_pow] using
          tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hlt)).const_mul (w j)
    simpa using hlim1.sub hlim2
  exact (mem_filter.mp hjmax_mem).2.2 (eq_zero_of_tendsto_sum_unit_pow T
    (fun _ _ _ _ hij ↦ hr_inj ((div_left_inj₀ (Complex.ofReal_ne_zero.mpr hR_pos.ne')).mp hij))
    (fun j hj ↦ by rw [norm_div, Complex.norm_of_nonneg hR_pos.le, (mem_filter.mp hj).2,
      div_self hR_pos.ne']) hT_lim jmax (mem_filter.mpr ⟨hjmax_mem, hjmax_eq.symm⟩))
/-! ### Theorem 8.1: Galois Characterization of Signal Parameters -/
/-- **Theorem 8.1 (Forward direction, `\label{alpharecurence}` in `arXiv:2206.00750v1`)**:
Let `P : ℤ[X]` be monic with nonzero constant term and `P.map (algebraMap ℤ ℚ)` irreducible, let
`K` be a splitting field of `P.map (algebraMap ℤ ℚ)` embedded into `ℂ`, and let `a : ℕ → ℤ` be a
nonzero sequence satisfying `SatisfiesMonicRecurrence P a`. If `α : ℝ` satisfies
`Real.distInt (α * (a n : ℝ)) → 0`, then there exists `αK : K` with `algebraMap K ℂ αK = (α : ℂ)`
such that `σ αK = αK` for every big Galois automorphism `σ : K ≃ₐ[ℚ] K`. -/
theorem mem_splittingField_and_fixed_of_tendsto_distToInt
    {K : Type*} [Field K] [Algebra ℚ K] [Algebra K ℂ]
    {P : ℤ[X]} (hP_monic : P.Monic) (hP_irr : Irreducible (P.map (algebraMap ℤ ℚ)))
    (hP0 : P.coeff 0 ≠ 0) [IsSplittingField ℚ K (P.map (algebraMap ℤ ℚ))]
    {a : ℕ → ℤ} (ha_rec : SatisfiesMonicRecurrence P a) (ha_nz : ∃ n, a n ≠ 0)
    {α : ℝ} (hα : Tendsto (fun n ↦ Real.distInt (α * (a n : ℝ))) atTop (𝓝 0)) :
    ∃ αK : K, algebraMap K ℂ αK = (α : ℂ) ∧ ∀ σ : K ≃ₐ[ℚ] K, IsBigGaloisAut P σ → σ αK = αK := by
  have hdeg_pos : 1 ≤ P.natDegree := Nat.one_le_iff_ne_zero.mpr fun hd0 ↦ by
    simp [eq_one_of_monic_natDegree_zero hP_monic hd0] at hP_irr
  obtain ⟨ρ, hρ_inj, _, hρ_prod⟩ := exists_distinct_roots_splittingField (K := K) hP_monic hP_irr
  obtain ⟨hρ_nz, ⟨i₀, hi₀_norm⟩⟩ := exists_root_norm_ge_one hP_monic hdeg_pos hP0 hρ_prod
  obtain ⟨cK, ⟨hcK_eq, hcK_gal, hcK_nz⟩, _⟩ :=
    existsUnique_binetCoeff_galois hP_monic hP_irr hρ_inj hρ_prod ha_rec
  obtain ⟨N₀, hb_rec⟩ := exists_shift_satisfiesMonicRecurrence_round P ha_rec hα
  set b_shift : ℕ → ℤ := fun n ↦ round (α * (a (n + N₀) : ℝ))
  obtain ⟨cK_shift, ⟨hcK_shift_eq, hcK_shift_gal, _⟩, _⟩ :=
    existsUnique_binetCoeff_galois hP_monic hP_irr hρ_inj hρ_prod hb_rec
  let cK' : Fin P.natDegree → K := fun j ↦ cK_shift j / (ρ j) ^ N₀
  let r : Fin P.natDegree → ℂ := fun j ↦ algebraMap K ℂ (ρ j)
  let c : Fin P.natDegree → ℂ := fun j ↦ algebraMap K ℂ (cK j)
  let c' : Fin P.natDegree → ℂ := fun j ↦ algebraMap K ℂ (cK' j)
  have hcinj := (algebraMap K ℂ).injective
  have hdiff_lim : Tendsto (fun n ↦
      ∑ j : Fin P.natDegree, ((c' j - (α : ℂ) * c j) * (r j) ^ N₀) * (r j) ^ n) atTop (𝓝 0) := by
    simp_rw [show ∀ n : ℕ,
        ∑ j : Fin P.natDegree, ((c' j - (α : ℂ) * c j) * (r j) ^ N₀) * (r j) ^ n =
        (b_shift n : ℂ) - (α : ℂ) * (a (n + N₀) : ℂ) from fun n ↦ by
      have ha1 := congrArg (algebraMap K ℂ) (hcK_eq (n + N₀))
      have hb1 := congrArg (algebraMap K ℂ) (hcK_shift_eq n)
      rw [← IsScalarTower.algebraMap_apply ℤ K ℂ, LinearRecurrence.binetSeq_apply, map_sum]
        at ha1 hb1
      change ((a (n + N₀) : ℤ) : ℂ) = _ at ha1; change ((b_shift n : ℤ) : ℂ) = _ at hb1
      rw [hb1, ha1, mul_sum, ← sum_sub_distrib]; refine sum_congr rfl fun j _ ↦ ?_
      have hrj_nz := pow_ne_zero N₀ ((map_ne_zero_iff _ hcinj).mpr (hρ_nz j))
      dsimp [c', cK', c, r]; rw [map_mul, map_mul, map_div₀, map_pow, map_pow, map_pow, pow_add]
      field_simp [hrj_nz]]
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    simp_rw [show ∀ n : ℕ, ‖(b_shift n : ℂ) - (α : ℂ) * (a (n + N₀) : ℂ)‖ =
      Real.distInt (α * (a (n + N₀) : ℝ)) from fun n ↦ by
        rw [show (b_shift n : ℂ) - (α : ℂ) * (a (n + N₀) : ℂ) =
          (((b_shift n : ℝ) - α * (a (n + N₀) : ℝ) : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs, abs_sub_comm, ← Real.distInt_def]]
    exact (tendsto_add_atTop_iff_nat N₀).mpr hα
  have hcoeff_eq : ∀ j : Fin P.natDegree, 1 ≤ ‖r j‖ → c' j = (α : ℂ) * c j := fun j hj ↦
    sub_eq_zero.mp ((mul_eq_zero.mp (eq_zero_of_tendsto_binetSeq_of_one_le_norm
      (fun _ _ hij ↦ hρ_inj (hcinj hij)) hdiff_lim j hj)).resolve_right
      (pow_ne_zero N₀ ((map_ne_zero_iff _ hcinj).mpr (hρ_nz j))))
  let αK : K := cK' i₀ / cK i₀; have hαK_map : algebraMap K ℂ αK = (α : ℂ) := by
    have h := hcoeff_eq i₀ hi₀_norm
    change algebraMap K ℂ (cK' i₀) = (α : ℂ) * algebraMap K ℂ (cK i₀) at h
    rw [map_div₀, h, mul_div_cancel_right₀ _ ((map_ne_zero_iff _ hcinj).mpr (hcK_nz ha_nz i₀))]
  refine ⟨αK, hαK_map, fun σ ⟨α₁, α₂, hr₁, hr₂, hn₁, hn₂, hσα⟩ ↦ ?_⟩
  obtain ⟨i, rfl⟩ := exists_root_idx_of_prod hρ_prod hr₁
  obtain ⟨j, rfl⟩ := exists_root_idx_of_prod hρ_prod hr₂
  apply hcinj; apply mul_right_cancel₀ ((map_ne_zero_iff _ hcinj).mpr (hcK_nz ha_nz j))
  have hαi : αK * cK i = cK' i := hcinj (by rw [map_mul, hαK_map]; exact (hcoeff_eq i hn₁).symm)
  calc algebraMap K ℂ (σ αK) * c j
    _ = algebraMap K ℂ (σ (αK * cK i)) := by dsimp [c]; rw [← hcK_gal σ i j hσα, map_mul, map_mul]
    _ = algebraMap K ℂ (σ (cK' i)) := by rw [hαi]
    _ = c' j := by dsimp [c', cK']; rw [map_div₀, map_pow, hσα, hcK_shift_gal σ i j hσα]
    _ = algebraMap K ℂ αK * c j := by rw [hcoeff_eq j hn₂, hαK_map]
/-- **Counterexample to Theorem 8.1 (`\label{alpharecurence}` in `arXiv:2206.00750v1`) without
`P.coeff 0 ≠ 0`**: For `P = Polynomial.X` (monic, `ℚ`-irreducible, with splitting field `ℚ`),
the sequence `a 0 = 1`, `a (n + 1) = 0` solves `SatisfiesMonicRecurrence P a` and satisfies
`Real.distInt (Real.sqrt 2 * (a n : ℝ)) → 0`, yet no `αK : ℚ` maps to `(Real.sqrt 2 : ℂ)`. -/
theorem erratum_alpharecurence_X_counterexample :
    let P : ℤ[X] := Polynomial.X
    let a : ℕ → ℤ := fun n ↦ if n = 0 then 1 else 0
    P.Monic ∧ Irreducible (P.map (algebraMap ℤ ℚ)) ∧
      IsSplittingField ℚ ℚ (P.map (algebraMap ℤ ℚ)) ∧
      SatisfiesMonicRecurrence P a ∧ (∃ n : ℕ, a n ≠ 0) ∧
      Tendsto (fun n ↦ Real.distInt (Real.sqrt 2 * (a n : ℝ))) atTop (𝓝 0) ∧
      ¬ ∃ αK : ℚ, algebraMap ℚ ℂ αK = (Real.sqrt 2 : ℂ) := by
  refine ⟨monic_X, by simpa using (Polynomial.irreducible_X : Irreducible (Polynomial.X : ℚ[X])),
    ⟨by simp, eq_top_iff.mpr fun x _ ↦ Subalgebra.algebraMap_mem _ x⟩,
    fun n ↦ by
      have hord : (monicRecurrence (X : ℤ[X])).order = 1 := natDegree_X
      let i₀ : Fin (monicRecurrence (X : ℤ[X])).order := ⟨0, by rw [hord]; omega⟩
      rw [Fintype.sum_eq_single i₀ fun i hi ↦ False.elim (hi (Fin.ext
        (Nat.lt_one_iff.mp (lt_of_lt_of_eq i.2 hord))))]
      have hpos : n + (monicRecurrence (X : ℤ[X])).order ≠ 0 := by omega
      have hcoeff : (monicRecurrence (X : ℤ[X])).coeffs i₀ = 0 := by
        change -(X : ℤ[X]).coeff 0 = 0; simp
      change (if n + (monicRecurrence (X : ℤ[X])).order = 0 then (1 : ℤ) else 0) =
        (monicRecurrence (X : ℤ[X])).coeffs i₀ * (if n + (i₀ : ℕ) = 0 then 1 else 0)
      rw [ite_eq_right (fun h ↦ absurd h hpos), hcoeff, zero_mul],
    ⟨0, by simp⟩,
    (tendsto_add_atTop_iff_nat 1).mp (by simp [Real.distInt_zero]), fun ⟨q, hq⟩ ↦ ?_⟩
  have hre : (q : ℝ) = Real.sqrt 2 := by simpa using congrArg Complex.re hq
  exact irrational_sqrt_two ⟨q, hre⟩
/-- **Theorem 8.1 (Converse direction, `\label{alpharecurence}` in `arXiv:2206.00750v1`)**:
If `αK : K` is fixed by every big Galois automorphism `σ : K ≃ₐ[ℚ] K`, then `algebraMap K ℂ αK` is
real (`algebraMap K ℂ αK = (α : ℂ)` for some `α : ℝ`) and there exists a nonzero integer `d : ℤ`
such that `Real.distInt ((d : ℝ) * α * (a n : ℝ))` decays exponentially (`≤ C * r ^ n` for some
`C ≥ 0` and `r ∈ [0, 1)`) and tends to `0`. -/
theorem exists_nz_int_mul_tendsto_distToInt_of_fixed_big
    {K : Type*} [Field K] [Algebra ℚ K] [Algebra K ℂ] [IsScalarTower ℚ K ℂ]
    {P : ℤ[X]} (hP_monic : P.Monic) (hP_irr : Irreducible (P.map (algebraMap ℤ ℚ)))
    [hSplit : IsSplittingField ℚ K (P.map (algebraMap ℤ ℚ))]
    {a : ℕ → ℤ} (ha_rec : SatisfiesMonicRecurrence P a)
    {αK : K} (hαK : ∀ σ : K ≃ₐ[ℚ] K, IsBigGaloisAut P σ → σ αK = αK) :
    ∃ α : ℝ, algebraMap K ℂ αK = (α : ℂ) ∧
      ∃ d : ℤ, d ≠ 0 ∧
        (∃ C ≥ 0, ∃ r ∈ Set.Ico (0 : ℝ) 1,
          ∀ n : ℕ, Real.distInt ((d : ℝ) * α * (a n : ℝ)) ≤ C * r ^ n) ∧
        Tendsto (fun n ↦ Real.distInt ((d : ℝ) * α * (a n : ℝ))) atTop (𝓝 0) := by
  classical
  have : Normal ℚ K := Normal.of_isSplittingField (P.map (algebraMap ℤ ℚ))
  have : FiniteDimensional ℚ K := IsSplittingField.finiteDimensional K (P.map (algebraMap ℤ ℚ))
  have hgal : IsGalois ℚ K := IsGalois.mk; have : CharZero K := RingHom.charZero (algebraMap K ℂ)
  have hdeg_pos : 1 ≤ P.natDegree := Nat.one_le_iff_ne_zero.mpr fun hd0 ↦ by
    simp [eq_one_of_monic_natDegree_zero hP_monic hd0] at hP_irr
  by_cases hP0 : P.coeff 0 = 0
  · have hP_eq_X : P = X := by
      have heqQ := eq_of_monic_of_associated (hP_monic.map (algebraMap ℤ ℚ)) monic_X
        (Irreducible.associated_of_dvd irreducible_X hP_irr
          (by rw [X_dvd_iff, coeff_map, hP0, map_zero])).symm
      ext n; exact (algebraMap ℤ ℚ).injective_int (by
        have h := congrArg (fun f : ℚ[X] ↦ f.coeff n) heqQ
        simp only [coeff_map, coeff_X, eq_intCast] at h ⊢; split_ifs at h ⊢ <;> simpa using h)
    have hK_bot := hSplit.adjoin_rootSet
    rw [show Algebra.adjoin ℚ ((P.map (algebraMap ℤ ℚ)).rootSet K) = ⊥ from eq_bot_iff.mpr
      (Algebra.adjoin_le_iff.mpr fun x hx ↦ by
        obtain rfl : x = 0 := (by simpa [hP_eq_X] using (mem_rootSet.mp hx).2)
        exact zero_mem _)] at hK_bot
    obtain ⟨q, hq⟩ := Algebra.mem_bot.mp (hK_bot ▸ Algebra.mem_top (x := αK))
    have hmul : ((q.den : ℤ) : ℝ) * (q : ℝ) = ((q.num : ℤ) : ℝ) := by
      have hq' : ((q.den : ℕ) : ℝ) * (q : ℝ) = ((q.num : ℤ) : ℝ) := by
        exact_mod_cast Rat.den_mul_eq_num q
      simpa using hq'
    have hzero : ∀ n : ℕ, Real.distInt (((q.den : ℤ) : ℝ) * (q : ℝ) * (a n : ℝ)) = 0 := fun n ↦ by
      rw [hmul, ← Int.cast_mul]; exact Real.distInt_intCast _
    refine ⟨(q : ℝ), by rw [← hq, ← IsScalarTower.algebraMap_apply ℚ K ℂ]; simp, (q.den : ℤ),
      Int.natCast_ne_zero.mpr q.pos.ne', ⟨0, le_rfl, 0, ⟨le_rfl, zero_lt_one⟩, fun n ↦ by
        rw [hzero n, zero_mul]⟩,
      tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ (hzero n).symm)⟩
  · obtain ⟨ρ, hρ_inj, hρ_root, hρ_prod⟩ :=
      exists_distinct_roots_splittingField (K := K) hP_monic hP_irr
    obtain ⟨_, ⟨i₀, hi₀_norm⟩⟩ := exists_root_norm_ge_one hP_monic hdeg_pos hP0 hρ_prod
    let α : ℝ := (algebraMap K ℂ αK).re
    have hα_eq : algebraMap K ℂ αK = (α : ℂ) := (Complex.conj_eq_iff_re.mp
      ((algebraMap_complexConjAut αK).symm.trans (congrArg (algebraMap K ℂ)
        (hαK complexConjAut ⟨ρ i₀, complexConjAut (ρ i₀), hρ_root i₀,
          isRoot_map_algEquiv P complexConjAut (hρ_root i₀), hi₀_norm,
          by rw [algebraMap_complexConjAut, Complex.norm_conj]; exact hi₀_norm, rfl⟩)))).symm
    obtain ⟨cK, ⟨hcK_eq, hcK_gal, _⟩, _⟩ :=
      existsUnique_binetCoeff_galois hP_monic hP_irr hρ_inj hρ_prod ha_rec
    let stab : Finset (K ≃ₐ[ℚ] K) := univ.filter (fun σ : K ≃ₐ[ℚ] K ↦ σ (ρ i₀) = ρ i₀)
    have htrans := isPretransitive_rootSet_splittingField (K := K) hP_monic hP_irr
    have hroot_σ : ∀ σ : K ≃ₐ[ℚ] K, (P.map (algebraMap ℤ K)).IsRoot (σ (ρ i₀)) :=
      fun σ ↦ isRoot_map_algEquiv P σ (hρ_root i₀)
    have hgal_sum_a : ∀ n : ℕ, (∑ σ : K ≃ₐ[ℚ] K, σ (cK i₀) * (σ (ρ i₀)) ^ n) =
        (stab.card : K) * algebraMap ℤ K (a n) := fun n ↦ by
      choose fj hfj using fun σ : K ≃ₐ[ℚ] K ↦ exists_root_idx_of_prod hρ_prod (hroot_σ σ)
      have ha_n := hcK_eq n; rw [LinearRecurrence.binetSeq_apply] at ha_n
      rw [← sum_fiberwise_of_maps_to (g := fj) (t := univ) (fun _ _ ↦ mem_univ _), ha_n, mul_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      have hcard_j : (univ.filter (fun σ : K ≃ₐ[ℚ] K ↦ fj σ = j)).card = stab.card := by
        obtain ⟨τ, hτ⟩ := htrans.exists_smul_eq ⟨ρ i₀, mem_rootSet_of_isRoot hP_monic (hρ_root i₀)⟩
          ⟨ρ j, mem_rootSet_of_isRoot hP_monic (hρ_root j)⟩
        have hτ' : τ (ρ i₀) = ρ j := congrArg Subtype.val hτ
        refine card_bij (fun σ _ ↦ τ⁻¹ * σ) (fun σ hσ ↦ mem_filter.mpr ⟨mem_univ _, by
          rw [AlgEquiv.mul_apply, ← hfj σ, (mem_filter.mp hσ).2, ← hτ']; simp⟩)
          (fun _ _ _ _ h ↦ mul_left_cancel h) (fun σ' hσ' ↦ ⟨τ * σ', mem_filter.mpr
            ⟨mem_univ _, hρ_inj ((hfj (τ * σ')).trans (by
              have hσ'' : σ' (ρ i₀) = ρ i₀ := (mem_filter.mp hσ').2
              change τ (σ' (ρ i₀)) = ρ j; rw [hσ'', hτ']))⟩, inv_mul_cancel_left τ σ'⟩)
      rw [sum_congr rfl fun σ hσ ↦ by
        have hσj : σ (ρ i₀) = ρ j := by rw [← hfj σ, (mem_filter.mp hσ).2]
        rw [hσj, hcK_gal σ i₀ j hσj], sum_const, nsmul_eq_mul, hcard_j]
    let vK : ℕ → K := fun n ↦ ∑ σ : K ≃ₐ[ℚ] K, σ αK * σ (cK i₀) * (σ (ρ i₀)) ^ n
    have hfixed_bot : IntermediateField.fixedField (⊤ : Subgroup (K ≃ₐ[ℚ] K)) = ⊥ :=
      (IsGalois.tfae.out 1 2).mp hgal
    have hvK_rat : ∀ i : Fin P.natDegree, ∃ q : ℚ, algebraMap ℚ K q = vK i := fun i ↦ by
      refine IntermediateField.mem_bot.mp ?_
      rw [← hfixed_bot, IntermediateField.mem_fixedField_iff]; intro τ _; dsimp [vK]; rw [map_sum]
      exact (sum_congr rfl fun σ _ ↦ by simp [AlgEquiv.mul_apply, mul_assoc]).trans
        (Equiv.sum_comp (Equiv.mulLeft τ)
          (fun σ : K ≃ₐ[ℚ] K ↦ σ αK * σ (cK i₀) * (σ (ρ i₀)) ^ (i : ℕ)))
    choose q hq using hvK_rat; let D : ℕ := ∏ i : Fin P.natDegree, (q i).den
    let init : Fin P.natDegree → ℤ := fun i ↦ (q i).num * ((D / (q i).den : ℕ) : ℤ)
    have hD₀_init : ∀ i : Fin P.natDegree, ((D : ℤ) : K) * vK i = algebraMap ℤ K (init i) :=
      fun i ↦ by
        have hD_eq : D = (q i).den * (D / (q i).den) :=
          (Nat.mul_div_cancel' (dvd_prod_of_mem _ (mem_univ i))).symm
        have hmulQ : ((D : ℤ) : ℚ) * q i = (init i : ℚ) := by
          dsimp [init]; rw [Int.cast_natCast]; nth_rw 1 [hD_eq]; rw [Nat.cast_mul, mul_right_comm]
          rw [Rat.den_mul_eq_num, ← Int.cast_natCast, ← Int.cast_mul]
          exact congrArg (Int.cast : ℤ → ℚ) (by push_cast; rfl)
        have hmap := congrArg (algebraMap ℚ K) hmulQ; rw [map_mul, map_intCast, hq i] at hmap
        simpa [IsScalarTower.algebraMap_eq ℤ ℚ K] using hmap
    let b : ℕ → ℤ := (monicRecurrence P).mkSol init
    have hvK_sol : ((monicRecurrence P).map (algebraMap ℤ K)).IsSolution vK :=
      (((monicRecurrence P).map (algebraMap ℤ K)).is_sol_iff_mem_solSpace vK).mpr
        ((show vK = ∑ σ : K ≃ₐ[ℚ] K, (σ αK * σ (cK i₀)) • (fun n : ℕ ↦ (σ (ρ i₀)) ^ n) from
          funext fun n ↦ by simp [vK, smul_eq_mul]) ▸
          Submodule.sum_mem _ fun σ _ ↦ Submodule.smul_mem _ _
            (by rw [← LinearRecurrence.is_sol_iff_mem_solSpace,
              LinearRecurrence.geom_sol_iff_root_charPoly, LinearRecurrence.charPoly_map,
              LinearRecurrence.charPoly_ofMonic hP_monic]; exact hroot_σ σ))
    have hb_eq_vK : ∀ n : ℕ, algebraMap ℤ K (b n) = ((D : ℤ) : K) * vK n :=
      congrFun (((monicRecurrence P).map (algebraMap ℤ K)).eq_iff_eqOn_range_order _ _
        (LinearRecurrence.IsSolution.map (algebraMap ℤ K) ((monicRecurrence P).is_sol_mkSol init))
        (((monicRecurrence P).map (algebraMap ℤ K)).solSpace.smul_mem ((D : ℤ) : K) hvK_sol) |>.mpr
        fun n hn ↦ by
          rw [coe_range, Set.mem_Iio] at hn; dsimp [b]
          rw [(monicRecurrence P).mkSol_eq_init init ⟨n, hn⟩, hD₀_init ⟨n, hn⟩]; rfl)
    have hnorm_bd : ∀ n : ℕ, Real.distInt
        ((((D : ℤ) * (stab.card : ℤ) : ℤ) : ℝ) * α * (a n : ℝ)) ≤
        ‖(D : ℂ) * ∑ σ : K ≃ₐ[ℚ] K, ((α : ℂ) - algebraMap K ℂ (σ αK)) *
          algebraMap K ℂ (σ (cK i₀)) * (algebraMap K ℂ (σ (ρ i₀))) ^ n‖ := fun n ↦ by
      refine (Real.distInt_le_abs_sub_int _ (b n)).trans_eq ?_
      have hbC := congrArg (algebraMap K ℂ) (hb_eq_vK n)
      have haC := congrArg (algebraMap K ℂ) (hgal_sum_a n)
      rw [← IsScalarTower.algebraMap_apply ℤ K ℂ, map_mul, map_intCast, map_sum] at hbC
      rw [map_sum, map_mul, map_natCast, ← IsScalarTower.algebraMap_apply ℤ K ℂ] at haC
      change ((b n : ℤ) : ℂ) = _ at hbC; change _ = (stab.card : ℂ) * ((a n : ℤ) : ℂ) at haC
      rw [← Real.norm_eq_abs, ← Complex.norm_real]; refine congrArg norm ?_; push_cast
      rw [hbC, show (D : ℂ) * (stab.card : ℂ) * (α : ℂ) * (a n : ℂ) =
          (D : ℂ) * ((α : ℂ) * ((stab.card : ℂ) * (a n : ℂ))) by ring,
        ← haC, show ((D : ℤ) : ℂ) = (D : ℂ) from rfl, ← mul_sub, mul_sum, ← sum_sub_distrib]
      exact congrArg ((D : ℂ) * ·) (sum_congr rfl fun _ _ ↦ by simp only [map_mul, map_pow]; ring)
    let S_lt : Finset (K ≃ₐ[ℚ] K) := univ.filter (fun σ ↦ ‖algebraMap K ℂ (σ (ρ i₀))‖ < 1)
    have hsum_eq_S : ∀ n : ℕ, (∑ σ : K ≃ₐ[ℚ] K, ((α : ℂ) - algebraMap K ℂ (σ αK)) *
        algebraMap K ℂ (σ (cK i₀)) * (algebraMap K ℂ (σ (ρ i₀))) ^ n) =
        ∑ σ ∈ S_lt, ((α : ℂ) - algebraMap K ℂ (σ αK)) *
          algebraMap K ℂ (σ (cK i₀)) * (algebraMap K ℂ (σ (ρ i₀))) ^ n := fun n ↦
      (sum_subset (filter_subset _ _) fun σ _ hσ ↦ by
        have hge : 1 ≤ ‖algebraMap K ℂ (σ (ρ i₀))‖ := by
          by_contra hlt; push Not at hlt; exact hσ (mem_filter.mpr ⟨mem_univ _, hlt⟩)
        have hfix := hαK σ ⟨ρ i₀, σ (ρ i₀), hρ_root i₀, hroot_σ σ, hi₀_norm, hge, rfl⟩
        simp [hfix, hα_eq]).symm
    have hexp : ∃ C ≥ 0, ∃ r ∈ Set.Ico (0 : ℝ) 1, ∀ n : ℕ,
        Real.distInt ((((D : ℤ) * (stab.card : ℤ) : ℤ) : ℝ) * α * (a n : ℝ)) ≤ C * r ^ n := by
      by_cases hS : S_lt.Nonempty
      · let r : ℝ := S_lt.sup' hS (fun σ ↦ ‖algebraMap K ℂ (σ (ρ i₀))‖)
        let C : ℝ := (D : ℝ) * ∑ σ ∈ S_lt,
          ‖((α : ℂ) - algebraMap K ℂ (σ αK)) * algebraMap K ℂ (σ (cK i₀))‖
        have hr0 : 0 ≤ r := by
          obtain ⟨σ₀, hσ₀⟩ := hS
          exact le_trans (norm_nonneg _)
            (le_sup' (fun σ ↦ ‖algebraMap K ℂ (σ (ρ i₀))‖) hσ₀)
        have hr1 : r < 1 := (sup'_lt_iff hS).mpr fun σ hσ ↦ (mem_filter.mp hσ).2
        refine ⟨C, by positivity, r, ⟨hr0, hr1⟩, fun n ↦ (hnorm_bd n).trans ?_⟩
        rw [hsum_eq_S n, norm_mul, Complex.norm_natCast]
        calc (D : ℝ) * ‖∑ σ ∈ S_lt, ((α : ℂ) - algebraMap K ℂ (σ αK)) *
              algebraMap K ℂ (σ (cK i₀)) * (algebraMap K ℂ (σ (ρ i₀))) ^ n‖
          _ ≤ (D : ℝ) * ∑ σ ∈ S_lt, ‖((α : ℂ) - algebraMap K ℂ (σ αK)) *
              algebraMap K ℂ (σ (cK i₀))‖ * ‖algebraMap K ℂ (σ (ρ i₀))‖ ^ n := by
              gcongr
              exact (norm_sum_le _ _).trans (sum_le_sum fun σ _ ↦ by rw [norm_mul, norm_pow])
          _ ≤ (D : ℝ) * ∑ σ ∈ S_lt, ‖((α : ℂ) - algebraMap K ℂ (σ αK)) *
              algebraMap K ℂ (σ (cK i₀))‖ * r ^ n := by
              gcongr with σ hσ; exact le_sup' (fun τ ↦ ‖algebraMap K ℂ (τ (ρ i₀))‖) hσ
          _ = C * r ^ n := by dsimp [C]; rw [← sum_mul, mul_assoc]
      · refine ⟨0, le_rfl, 0, ⟨le_rfl, zero_lt_one⟩, fun n ↦ (hnorm_bd n).trans ?_⟩
        rw [hsum_eq_S n, not_nonempty_iff_eq_empty.mp hS, sum_empty, mul_zero, norm_zero, zero_mul]
    obtain ⟨C, hC_nn, r, hr, hbd⟩ := hexp
    refine ⟨α, hα_eq, (D : ℤ) * (stab.card : ℤ), mul_ne_zero
      (Int.natCast_ne_zero.mpr (prod_pos fun i _ ↦ (q i).pos).ne') (Int.natCast_ne_zero.mpr
        (card_pos.mpr ⟨(AlgEquiv.refl : K ≃ₐ[ℚ] K), mem_filter.mpr ⟨mem_univ _, rfl⟩⟩ :
          0 < stab.card).ne'), ⟨C, hC_nn, r, hr, hbd⟩,
      squeeze_zero (fun _ ↦ Real.distInt_nonneg _) hbd
        (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr.1 hr.2).const_mul C)⟩
/-! ### Theorem 8.2: The Signal Subring and Integrality Over `ℤ` -/
/-- The subring of real numbers `β : ℝ` such that `Real.distInt (β * (a n : ℝ)) → 0` for every
integer sequence `a : ℕ → ℤ` satisfying `SatisfiesMonicRecurrence P a` (Section 8,
`\label{integrality}` in `arXiv:2206.00750v1`). -/
def recurrenceSignalSubring (P : ℤ[X]) : Subring ℝ where
  carrier := {β : ℝ | ∀ a : ℕ → ℤ, SatisfiesMonicRecurrence P a →
    Tendsto (fun n ↦ Real.distInt (β * (a n : ℝ))) atTop (𝓝 0)}
  zero_mem' _ _ := by simp [Real.distInt_zero]
  one_mem' _ _ := by simp [Real.distInt_intCast]
  neg_mem' hβ a ha := by simpa [neg_mul, Real.distInt_neg] using hβ a ha
  add_mem' {α β} hα hβ a ha := squeeze_zero (fun _ ↦ Real.distInt_nonneg _)
    (fun n ↦ (add_mul α β (a n : ℝ)) ▸ Real.distInt_add_le _ _)
    (by simpa using (hα a ha).add (hβ a ha))
  mul_mem' {α β} hα hβ a ha := by
    obtain ⟨N₀, hb_rec⟩ := exists_shift_satisfiesMonicRecurrence_round P ha (hβ a ha)
    let b : ℕ → ℤ := fun n ↦ round (β * (a n : ℝ))
    have hlim1 : Tendsto (fun n ↦ Real.distInt (α * (b n : ℝ))) atTop (𝓝 0) :=
      ((tendsto_add_atTop_iff_nat N₀).mp (hα (fun n ↦ b (n + N₀)) hb_rec) : _)
    refine squeeze_zero (fun _ ↦ Real.distInt_nonneg _) (fun n ↦ ?_)
      (by simpa using hlim1.add ((hβ a ha).const_mul |α|))
    have h1' := Real.distInt_add_le (α * (b n : ℝ)) (α * (β * (a n : ℝ) - (b n : ℝ)))
    rw [← show (α * β) * (a n : ℝ) = α * (b n : ℝ) + α * (β * (a n : ℝ) - (b n : ℝ)) by ring] at h1'
    have h0 : Real.distInt (α * (β * (a n : ℝ) - (b n : ℝ))) ≤
        |α| * Real.distInt (β * (a n : ℝ)) := by
      simpa [Real.distInt_def, abs_sub_comm, abs_mul] using
        Real.distInt_le_abs_sub_int (α * (β * (a n : ℝ) - (b n : ℝ))) 0
    linarith
private lemma exists_eventually_round_recurrence_LR (E : LinearRecurrence ℤ) {a : ℕ → ℤ}
    (ha : E.IsSolution a) {α : ℝ}
    (hα : Tendsto (fun n ↦ Real.distInt (α * (a n : ℝ))) atTop (𝓝 0)) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → round (α * (a (n + E.order) : ℝ)) =
      ∑ i : Fin E.order, E.coeffs i * round (α * (a (n + i) : ℝ)) := by
  set d := E.order; set b : ℕ → ℤ := fun m ↦ round (α * (a m : ℝ))
  set ε : ℕ → ℝ := fun m ↦ α * (a m : ℝ) - (b m : ℝ)
  set C : ℝ := (∑ i : Fin d, |(E.coeffs i : ℝ)|) + 2
  have hC_pos : 0 < C := add_pos_of_nonneg_of_pos (sum_nonneg fun _ _ ↦ abs_nonneg _) zero_lt_two
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hα) (1 / (2 * C)) (by positivity)
  refine ⟨N₀, fun n hn ↦ sub_eq_zero.mp (int_eq_zero_of_abs_cast_lt_half ?_)⟩
  have hε : ∀ m, N₀ ≤ m → |ε m| < 1 / (2 * C) := fun m hm ↦ by
    have h1 := hN₀ m hm
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (Real.distInt_nonneg _), Real.distInt_def] at h1
  rw [show ((b (n + d) - ∑ i : Fin d, E.coeffs i * b (n + i) : ℤ) : ℝ) =
      (∑ i : Fin d, (E.coeffs i : ℝ) * ε (n + i)) - ε (n + d) by
    have hrecR := congrArg (Int.cast : ℤ → ℝ) (ha n); push_cast at hrecR
    have ha' : α * (a (n + d) : ℝ) = ∑ i : Fin d, (E.coeffs i : ℝ) * (α * (a (n + i) : ℝ)) := by
      rw [hrecR, mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
    dsimp [ε]; push_cast; simp_rw [mul_sub, sum_sub_distrib, ← ha']; ring]
  calc |(∑ i : Fin d, (E.coeffs i : ℝ) * ε (n + i)) - ε (n + d)|
    _ ≤ |∑ i : Fin d, (E.coeffs i : ℝ) * ε (n + i)| + |ε (n + d)| := abs_sub _ _
    _ ≤ (∑ i : Fin d, |(E.coeffs i : ℝ)| * |ε (n + i)|) + |ε (n + d)| := by
        gcongr; exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ ↦ abs_mul _ _ |>.le)
    _ ≤ (∑ i : Fin d, |(E.coeffs i : ℝ)| * (1 / (2 * C))) + 1 / (2 * C) := by
        gcongr with i _; · exact le_of_lt (hε (n + i) (by omega))
        · exact le_of_lt (hε (n + d) (by omega))
    _ = (C - 1) * (1 / (2 * C)) := by rw [← sum_mul]; dsimp [C]; ring
    _ < 1 / 2 := by
        have : (C - 1) * (1 / (2 * C)) < C * (1 / (2 * C)) := by gcongr; linarith
        simpa [hC_pos.ne'] using this
private lemma isIntegral_of_charPoly_ring {A : Type} [CommRing A] (ι : A →+* ℝ)
    (E : LinearRecurrence ℤ) (hdeg : 1 ≤ E.order) (c₀inv : A)
    (hmul_inv : c₀inv * (-(E.coeffs ⟨0, hdeg⟩ : A)) = 1) {R : Subring ℝ}
    (hR : ∀ γ ∈ R, ∀ a : ℕ → ℤ, E.IsSolution a →
      Tendsto (fun n ↦ Real.distInt (γ * (a n : ℝ))) atTop (𝓝 0))
    {β : ℝ} (hβ : β ∈ R) :
    ∃ Q : A[X], Q.Monic ∧ Polynomial.eval₂ ι β Q = 0 := by
  have hmul_inv' : (E.coeffs ⟨0, hdeg⟩ : A) * c₀inv = -1 := by linear_combination -hmul_inv
  let EA : LinearRecurrence A := E.map (algebraMap ℤ A)
  let MZ := E.solSpace; let MA := EA.solSpace
  have hsum_split : ∀ (f : ℕ → A),
      (∑ i : Fin EA.order, EA.coeffs i * f i) = (E.coeffs ⟨0, hdeg⟩ : A) * f 0 +
        ∑ j : Fin (E.order - 1),
          (E.coeffs ⟨(j : ℕ) + 1, by omega⟩ : A) * f ((j : ℕ) + 1) := fun f ↦ by
    rw [Fintype.sum_equiv (finCongr (show EA.order = (E.order - 1) + 1 by simp [EA]; omega))
      (fun i : Fin EA.order ↦ EA.coeffs i * f i)
      (fun m : Fin ((E.order - 1) + 1) ↦
        (E.coeffs ⟨(m : ℕ), by omega⟩ : A) * f (m : ℕ)) (fun _ ↦ rfl), Fin.sum_univ_succ]
    simp
  let backwardStepA (v : Fin E.order → A) : Fin E.order → A := fun i ↦
    if hi : (i : ℕ) = 0 then
      c₀inv * ((∑ j : Fin (E.order - 1),
        (E.coeffs ⟨(j : ℕ) + 1, by omega⟩ : A) * v ⟨(j : ℕ), by omega⟩) -
        v ⟨E.order - 1, by omega⟩)
    else v ⟨(i : ℕ) - 1, by omega⟩
  have hback_shift : ∀ {w : ℕ → A} (hw : EA.IsSolution w) (N : ℕ),
      (backwardStepA)^[N] (fun j : Fin E.order ↦ w (N + j)) = fun j : Fin E.order ↦ w j := by
    intro w hw N; induction N with | zero => ext; simp | succ k ih =>
      rw [Function.iterate_succ_apply]
      have hstep : (backwardStepA fun j : Fin E.order ↦ w (k + 1 + j)) =
          fun j : Fin E.order ↦ w (k + j) := by
        ext i; dsimp [backwardStepA]; split_ifs with hi
        · obtain rfl : i = ⟨0, hdeg⟩ := Fin.ext hi
          have hwk := hw k
          change w (k + E.order) = ∑ i : Fin EA.order, EA.coeffs i * w (k + i) at hwk
          rw [hsum_split (fun m ↦ w (k + m))] at hwk
          rw [show k + 1 + (E.order - 1) = k + E.order by omega]
          simp only [show ∀ j : Fin (E.order - 1), k + 1 + (j : ℕ) = k + ((j : ℕ) + 1) by omega]
          rw [hwk]
          set s := ∑ j : Fin (E.order - 1),
            (E.coeffs ⟨(j : ℕ) + 1, by omega⟩ : A) * w (k + ((j : ℕ) + 1))
          calc c₀inv * (s - ((E.coeffs ⟨0, hdeg⟩ : A) * w k + s))
            _ = (c₀inv * -(E.coeffs ⟨0, hdeg⟩ : A)) * w k := by ring
            _ = w k := by rw [hmul_inv, one_mul]
        · rw [show k + 1 + ((i : ℕ) - 1) = k + (i : ℕ) by omega]
      rw [hstep, ih]
  have hmk_back : ∀ (N : ℕ) (v : Fin E.order → A) (n : ℕ),
      EA.mkSol ((backwardStepA)^[N] v) (n + N) = EA.mkSol v n := by
    have h1 : ∀ u : Fin E.order → A, ∀ m : ℕ,
        EA.mkSol (backwardStepA u) (m + 1) = EA.mkSol u m := fun u m ↦ by
      let w := EA.mkSol (backwardStepA u)
      have hw_sol := EA.is_sol_mkSol (backwardStepA u)
      refine EA.eq_mk_of_is_sol_of_eq_init (hw_sol.shift 1) (fun i ↦ ?_) m
      have hi_lt : (i : ℕ) < E.order := i.2
      by_cases hlt : (i : ℕ) + 1 < E.order
      · exact (EA.mkSol_eq_init (backwardStepA u) ⟨(i : ℕ) + 1, hlt⟩).trans
          (by simp [backwardStepA, show u ⟨(i : ℕ), hi_lt⟩ = u i from rfl])
      · have hw_d : w E.order = ∑ j : Fin EA.order, EA.coeffs j * w j := by
          have h0 := hw_sol 0; simp only [zero_add] at h0; exact h0
        have hw_succ : ∀ j : Fin (E.order - 1), w ((j : ℕ) + 1) = u ⟨(j : ℕ), by omega⟩ :=
          fun j ↦ (EA.mkSol_eq_init (backwardStepA u) ⟨(j : ℕ) + 1, by omega⟩).trans
            (by simp [backwardStepA])
        have hw0 : w 0 = c₀inv * ((∑ j : Fin (E.order - 1),
              (E.coeffs ⟨(j : ℕ) + 1, by omega⟩ : A) * u ⟨(j : ℕ), by omega⟩) -
              u ⟨E.order - 1, by omega⟩) :=
          (EA.mkSol_eq_init (backwardStepA u) ⟨0, hdeg⟩).trans (by simp [backwardStepA])
        have hsum_w : ∑ j : Fin (E.order - 1),
            (E.coeffs ⟨(j : ℕ) + 1, by omega⟩ : A) * w ((j : ℕ) + 1) =
            ∑ j : Fin (E.order - 1),
              (E.coeffs ⟨(j : ℕ) + 1, by omega⟩ : A) * u ⟨(j : ℕ), by omega⟩ :=
          sum_congr rfl fun j _ ↦ by rw [hw_succ j]
        change w ((i : ℕ) + 1) = u ⟨(i : ℕ), hi_lt⟩
        rw [show (i : ℕ) + 1 = E.order by omega, hw_d, hsum_split w, hw0, hsum_w,
          show (⟨(i : ℕ), hi_lt⟩ : Fin E.order) = ⟨E.order - 1, by omega⟩ from
            Fin.ext (by dsimp; omega)]
        set s := ∑ j : Fin (E.order - 1),
          (E.coeffs ⟨(j : ℕ) + 1, by omega⟩ : A) * u ⟨(j : ℕ), by omega⟩
        linear_combination (s - u ⟨E.order - 1, by omega⟩) * hmul_inv'
    intro N v n; induction N generalizing v with | zero => simp | succ N ih =>
      rw [Function.iterate_succ_apply', ← Nat.add_assoc, h1, ih]
  have hsol_eq_of_evA : ∀ u v : MA, (∃ N : ℕ, ∀ n ≥ N, u.1 n = v.1 n) → u = v :=
    fun u v ⟨N, hN⟩ ↦ Subtype.ext (funext fun m ↦ by
      have hinit_eq : (fun i : Fin EA.order ↦ u.1 i) = (fun i : Fin EA.order ↦ v.1 i) :=
        (hback_shift u.2 N).symm.trans
          ((congrArg ((backwardStepA)^[N]) (funext fun j ↦ hN (N + j) (by omega))).trans
            (hback_shift v.2 N))
      rw [EA.eq_mk_of_is_sol_of_eq_init u.2 (init := fun i ↦ u.1 i) (fun _ ↦ rfl),
        EA.eq_mk_of_is_sol_of_eq_init v.2 (init := fun i ↦ v.1 i) (fun _ ↦ rfl), hinit_eq])
  let isEvInt (w : MA) : Prop := ∃ N : ℕ, ∀ n ≥ N, ∃ z : ℤ, w.1 n = algebraMap ℤ A z
  have hMA_eq_of_ev_int : ∀ {w₁ w₂ : MA}, isEvInt w₁ → isEvInt w₂ →
      Tendsto (fun n ↦ ι (w₁.1 n) - ι (w₂.1 n)) atTop (𝓝 0) → w₁ = w₂ := by
    rintro w₁ w₂ ⟨N₁, hN₁⟩ ⟨N₂, hN₂⟩ hlim
    obtain ⟨N₃, hN₃⟩ := (Metric.tendsto_atTop.mp hlim) (1 / 2) (by norm_num)
    refine hsol_eq_of_evA w₁ w₂ ⟨max N₁ (max N₂ N₃), fun n hn ↦ ?_⟩
    obtain ⟨z₁, hz₁⟩ := hN₁ n (le_of_max_le_left hn)
    obtain ⟨z₂, hz₂⟩ := hN₂ n (le_of_max_le_left (le_of_max_le_right hn))
    have hd := hN₃ n (le_of_max_le_right (le_of_max_le_right hn))
    rw [Real.dist_eq, sub_zero] at hd
    have hdiff : ((z₁ - z₂ : ℤ) : ℝ) = ι (w₁.1 n) - ι (w₂.1 n) := by
      rw [hz₁, hz₂]; simp
    have hz_eq : z₁ = z₂ := sub_eq_zero.mp (int_eq_zero_of_abs_cast_lt_half (by rwa [hdiff]))
    rw [hz₁, hz₂, hz_eq]
  let toMA (u : MZ) : MA :=
    ⟨fun n ↦ algebraMap ℤ A (u.1 n), LinearRecurrence.IsSolution.map (algebraMap ℤ A) u.2⟩
  let shiftZ (u : MZ) : MZ := ⟨fun n ↦ u.1 (n + 1), u.2.shift 1⟩
  let S : MA →ₗ[A] MA :=
    { toFun := fun w ↦ ⟨fun n ↦ w.1 (n + 1), w.2.shift 1⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hS_pow : ∀ (N : ℕ) (w : MA) (k : ℕ), ((S ^ N) w).1 k = w.1 (k + N) := by
    intro N; induction N with
    | zero => intro w k; rfl
    | succ N ih =>
      intro w k; rw [pow_succ', mul_apply_eq_comp]
      change ((S ^ N) w).1 (k + 1) = _; rw [ih]; exact congrArg w.1 (by omega)
  have htoMA_basis : ∀ i : Fin E.order, toMA (E.basis i) = EA.basis i := fun i ↦ by
    let iA : Fin EA.order := i
    apply EA.basis.repr.injective; ext j
    have h2 := congrArg (fun f : Fin EA.order →₀ A ↦ f j) (EA.basis.repr_self iA)
    have h1 : (E.basis i).1 (j : ℕ) = (E.basis.repr (E.basis i)) ⟨(j : ℕ), j.2⟩ := rfl
    change algebraMap ℤ A ((E.basis i).1 (j : ℕ)) = (EA.basis.repr (EA.basis iA)) j
    rw [h1, h2, Module.Basis.repr_self, Finsupp.single_apply, Finsupp.single_apply]
    simp only [Fin.ext_iff]; split_ifs <;> simp
  have hu_basis : ∀ u : MZ, u = ∑ i : Fin E.order, u.1 (i : ℕ) • E.basis i := fun u ↦ by
    apply E.basis.repr.injective; ext j
    change u.1 (j : ℕ) = (∑ i : Fin E.order, u.1 (i : ℕ) • E.basis i).1 (j : ℕ)
    have hsum : ∀ (s : Finset (Fin E.order)) (f : Fin E.order → MZ) (n : ℕ),
        (∑ i ∈ s, f i).1 n = ∑ i ∈ s, (f i).1 n := fun s f n ↦ by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih => rw [sum_cons, sum_cons]; change (f a).1 n + _ = _; rw [ih]
    rw [hsum]; simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul]
    have hbij : ∀ i : Fin E.order, (E.basis i).1 (j : ℕ) = if i = j then 1 else 0 := fun i ↦ by
      have h1 : (E.basis i).1 (j : ℕ) = E.basis.repr (E.basis i) j := rfl
      rw [h1, Module.Basis.repr_self, Finsupp.single_apply]
    simp [hbij]
  have htoMA_sum : ∀ (s : Finset (Fin E.order)) (c : Fin E.order → ℤ),
      toMA (∑ i ∈ s, c i • E.basis i) = ∑ i ∈ s, (c i : A) • EA.basis i := fun s c ↦ by
    induction s using Finset.cons_induction with
    | empty => ext n; simp [toMA]
    | cons a s ha ih =>
      rw [sum_cons, sum_cons, ← ih, ← htoMA_basis a]; ext n
      change algebraMap ℤ A ((c a • E.basis a).1 n + (∑ i ∈ s, c i • E.basis i).1 n) =
        ((c a : A) • toMA (E.basis a)).1 n + (toMA (∑ i ∈ s, c i • E.basis i)).1 n
      simp [toMA, Algebra.smul_def, map_add, map_mul]
  choose act hact using fun (γ : R) (u : MZ) ↦ show ∃ w : MA,
      ∃ N : ℕ, (∀ n ≥ N, w.1 n = algebraMap ℤ A (round ((γ : ℝ) * (u.1 n : ℝ)))) ∧
        E.IsSolution (fun k ↦ round ((γ : ℝ) * (u.1 (k + N) : ℝ))) by
    obtain ⟨N, hN⟩ := exists_eventually_round_recurrence_LR E u.2 (hR γ γ.2 u.1 u.2)
    let v0 : Fin E.order → A := fun i ↦ algebraMap ℤ A (round ((γ : ℝ) * (u.1 (N + i) : ℝ)))
    have hsol : E.IsSolution (fun k ↦ round ((γ : ℝ) * (u.1 (k + N) : ℝ))) := fun k ↦ by
      have h1 := hN (k + N) (by omega)
      have hlhs : k + E.order + N = k + N + E.order := by omega
      have hrhs : ∀ i : Fin E.order, k + (i : ℕ) + N = k + N + (i : ℕ) := fun i ↦ by omega
      change round ((γ : ℝ) * (u.1 (k + E.order + N) : ℝ)) =
        ∑ i : Fin E.order, E.coeffs i * round ((γ : ℝ) * (u.1 (k + (i : ℕ) + N) : ℝ))
      rw [hlhs]
      simp_rw [hrhs]
      exact h1
    refine ⟨⟨EA.mkSol ((backwardStepA)^[N] v0), EA.is_sol_mkSol _⟩, N, ⟨fun m hm ↦ ?_, hsol⟩⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hm
    change EA.mkSol ((backwardStepA)^[N] v0) (N + n) =
      algebraMap ℤ A (round ((γ : ℝ) * (u.1 (N + n) : ℝ)))
    rw [Nat.add_comm N n, hmk_back N v0 n]
    have hsolA : EA.IsSolution (fun k ↦ algebraMap ℤ A (round ((γ : ℝ) * (u.1 (k + N) : ℝ)))) :=
      hsol.map (algebraMap ℤ A)
    have heq := EA.eq_mk_of_is_sol_of_eq_init hsolA (init := v0) (fun i ↦ by
      simp [v0, Nat.add_comm]) n
    simpa [Nat.add_comm n N] using heq.symm
  have hact_ev : ∀ (γ : R) (u : MZ), isEvInt (act γ u) := fun γ u ↦
    let ⟨N, hN, _⟩ := hact γ u; ⟨N, fun n hn ↦ ⟨_, hN n hn⟩⟩
  have hact_lim : ∀ (γ : R) (u : MZ),
      Tendsto (fun n ↦ (γ : ℝ) * (u.1 n : ℝ) - ι ((act γ u).1 n)) atTop (𝓝 0) := fun γ u ↦ by
    obtain ⟨N, hN, _⟩ := hact γ u
    refine (tendsto_add_atTop_iff_nat N).mp (tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        (by simpa using (tendsto_add_atTop_iff_nat N).mpr (hR γ γ.2 u.1 u.2))))
    rw [Real.norm_eq_abs, hN (k + N) (by omega), eq_intCast, map_intCast]
    change |(γ : ℝ) * (u.1 (k + N) : ℝ) - (round ((γ : ℝ) * (u.1 (k + N) : ℝ)) : ℝ)| ≤ _
    rw [← Real.distInt_def]
  have hact_neg_lim : ∀ (γ : R) (u : MZ),
      Tendsto (fun n ↦ ι ((act γ u).1 n) - (γ : ℝ) * (u.1 n : ℝ)) atTop (𝓝 0) := fun γ u ↦ by
    simpa using (hact_lim γ u).neg
  have hisEvInt_add : ∀ {w₁ w₂ : MA}, isEvInt w₁ → isEvInt w₂ → isEvInt (w₁ + w₂) := by
    rintro w₁ w₂ ⟨N₁, hN₁⟩ ⟨N₂, hN₂⟩; refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    obtain ⟨z₁, hz₁⟩ := hN₁ n (le_of_max_le_left hn)
    obtain ⟨z₂, hz₂⟩ := hN₂ n (le_of_max_le_right hn)
    exact ⟨z₁ + z₂, by change w₁.1 n + w₂.1 n = _; rw [hz₁, hz₂, map_add]⟩
  have hisEvInt_zsmul : ∀ (c : ℤ) {w : MA}, isEvInt w → isEvInt ((c : A) • w) := by
    rintro c w ⟨N, hN⟩; refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨z, hz⟩ := hN n hn
    exact ⟨c * z, by change (c : A) * w.1 n = _; simp [hz]⟩
  have hact_add_Z : ∀ (γ : R) (u₁ u₂ : MZ), act γ (u₁ + u₂) = act γ u₁ + act γ u₂ :=
    fun γ u₁ u₂ ↦ hMA_eq_of_ev_int (hact_ev γ (u₁ + u₂))
      (hisEvInt_add (hact_ev γ u₁) (hact_ev γ u₂)) (by
        have h1 : (fun n ↦ ι ((act γ (u₁ + u₂)).1 n) - ι ((act γ u₁ + act γ u₂).1 n)) =
            fun n ↦ (ι ((act γ (u₁ + u₂)).1 n) - (γ : ℝ) * ((u₁ + u₂).1 n : ℝ)) +
              ((γ : ℝ) * (u₁.1 n : ℝ) - ι ((act γ u₁).1 n)) +
              ((γ : ℝ) * (u₂.1 n : ℝ) - ι ((act γ u₂).1 n)) := funext fun n ↦ by
          change _ - ι ((act γ u₁).1 n + (act γ u₂).1 n) = _
          have hm : ((u₁ + u₂).1 n : ℝ) = (u₁.1 n : ℝ) + (u₂.1 n : ℝ) := by
            change ((u₁.1 n + u₂.1 n : ℤ) : ℝ) = _; push_cast; rfl
          rw [hm, map_add ι]; ring
        rw [h1]; simpa using ((hact_neg_lim γ (u₁ + u₂)).add (hact_lim γ u₁)).add (hact_lim γ u₂))
  have hact_zsmul_Z : ∀ (γ : R) (c : ℤ) (u : MZ), act γ (c • u) = (c : A) • act γ u :=
    fun γ c u ↦ hMA_eq_of_ev_int (hact_ev γ (c • u)) (hisEvInt_zsmul c (hact_ev γ u)) (by
      have h1 : (fun n ↦ ι ((act γ (c • u)).1 n) - ι (((c : A) • act γ u).1 n)) =
          fun n ↦ (ι ((act γ (c • u)).1 n) - (γ : ℝ) * ((c • u).1 n : ℝ)) +
            (c : ℝ) * ((γ : ℝ) * (u.1 n : ℝ) - ι ((act γ u).1 n)) := funext fun n ↦ by
        change _ - ι ((c : A) * (act γ u).1 n) = _
        have hm : ((c • u).1 n : ℝ) = (c : ℝ) * (u.1 n : ℝ) := by
          change ((c * u.1 n : ℤ) : ℝ) = _; push_cast; rfl
        rw [hm, map_mul ι, map_intCast ι]; ring
      rw [h1]; simpa using (hact_neg_lim γ (c • u)).add ((hact_lim γ u).const_mul (c : ℝ)))
  have hact_sum_Z : ∀ (γ : R) (s : Finset (Fin E.order)) (c : Fin E.order → ℤ),
      act γ (∑ i ∈ s, c i • E.basis i) = ∑ i ∈ s, (c i : A) • act γ (E.basis i) :=
    fun γ s c ↦ by
      induction s using Finset.cons_induction with
      | empty =>
        simpa using hMA_eq_of_ev_int (hact_ev γ 0) ⟨0, fun _ _ ↦ ⟨0, by simp⟩⟩
          (by simpa using hact_neg_lim γ 0)
      | cons a s ha ih =>
        rw [sum_cons, sum_cons, hact_add_Z, hact_zsmul_Z, ih]
  let φFun (γ : R) : Module.End A MA := EA.basis.constr A (fun i ↦ act γ (E.basis i))
  have hφ_basis : ∀ (γ : R) (i : Fin EA.order), φFun γ (EA.basis i) = act γ (E.basis i) :=
    fun γ i ↦ EA.basis.constr_basis A _ i
  have hφ_toMA : ∀ (γ : R) (u : MZ), φFun γ (toMA u) = act γ u := fun γ u ↦ by
    have hφ_basis' : ∀ i : Fin E.order, φFun γ (EA.basis i) = act γ (E.basis i) :=
      fun i ↦ hφ_basis γ i
    conv_lhs => rw [hu_basis u, htoMA_sum]
    rw [map_sum]; simp_rw [map_smul, hφ_basis']
    conv_rhs => rw [hu_basis u]
    exact (hact_sum_Z γ univ _).symm
  have hφ_shift : ∀ (γ : R), φFun γ ∘ₗ S = S ∘ₗ φFun γ := fun γ ↦ by
    apply EA.basis.ext; intro i
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hφ_basis]
    have hS_eq : S (EA.basis i) = toMA (shiftZ (E.basis i)) := by
      rw [← htoMA_basis i]; rfl
    rw [hS_eq, hφ_toMA]
    refine hMA_eq_of_ev_int (hact_ev γ (shiftZ (E.basis i)))
      (let ⟨N, hN⟩ := hact_ev γ (E.basis i); ⟨N, fun n hn ↦ hN (n + 1) (by omega)⟩) ?_
    have h1 : (fun n ↦ ι ((act γ (shiftZ (E.basis i))).1 n) -
          ι ((S (act γ (E.basis i))).1 n)) =
        fun n ↦ (ι ((act γ (shiftZ (E.basis i))).1 n) -
            (γ : ℝ) * ((shiftZ (E.basis i)).1 n : ℝ)) +
          ((γ : ℝ) * ((E.basis i).1 (n + 1) : ℝ) - ι ((act γ (E.basis i)).1 (n + 1))) :=
      funext fun n ↦ by simp [shiftZ, S]
    rw [h1]
    simpa using (hact_neg_lim γ (shiftZ (E.basis i))).add
      ((tendsto_add_atTop_iff_nat 1).mpr (hact_lim γ (E.basis i)))
  have hφ_shift_pow : ∀ (γ : R) (N : ℕ) (w : MA),
      φFun γ ((S ^ N) w) = (S ^ N) (φFun γ w) := by
    intro γ N; induction N with
    | zero => intro w; rfl
    | succ N ih =>
      intro w
      rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
      have hc := LinearMap.congr_fun (hφ_shift γ) ((S ^ N) w)
      rw [LinearMap.comp_apply, LinearMap.comp_apply] at hc
      rw [hc, ih]
  have hEA_basis_eq : ∀ i : Fin EA.order, ∃ j : Fin E.order, EA.basis i = toMA (E.basis j) :=
    fun i ↦ ⟨⟨i.1, i.2⟩, show EA.basis i = toMA (E.basis ⟨i.1, i.2⟩) from
      (htoMA_basis ⟨i.1, i.2⟩).symm⟩
  let φ : R →+* Module.End A MA :=
    { toFun := φFun
      map_one' := EA.basis.ext fun i ↦ by
        obtain ⟨j, hj⟩ := hEA_basis_eq i
        rw [hj, hφ_toMA, one_apply_eq_self]
        exact hMA_eq_of_ev_int (hact_ev 1 (E.basis j)) ⟨0, fun n _ ↦ ⟨_, rfl⟩⟩
          (by simpa [toMA] using hact_neg_lim 1 (E.basis j))
      map_zero' := EA.basis.ext fun i ↦ by
        obtain ⟨j, hj⟩ := hEA_basis_eq i
        rw [hj, hφ_toMA, LinearMap.zero_apply]
        exact hMA_eq_of_ev_int (hact_ev 0 (E.basis j)) ⟨0, fun _ _ ↦ ⟨0, by simp⟩⟩
          (by simpa using hact_neg_lim 0 (E.basis j))
      map_add' := fun γ₁ γ₂ ↦ EA.basis.ext fun i ↦ by
        obtain ⟨j, hj⟩ := hEA_basis_eq i
        rw [LinearMap.add_apply, hj, hφ_toMA, hφ_toMA, hφ_toMA]
        refine hMA_eq_of_ev_int (hact_ev (γ₁ + γ₂) (E.basis j))
          (hisEvInt_add (hact_ev γ₁ (E.basis j)) (hact_ev γ₂ (E.basis j))) ?_
        have h1 : (fun n ↦ ι ((act (γ₁ + γ₂) (E.basis j)).1 n) -
              ι ((act γ₁ (E.basis j) + act γ₂ (E.basis j)).1 n)) =
            fun n ↦ (ι ((act (γ₁ + γ₂) (E.basis j)).1 n) -
                ((γ₁ + γ₂ : R) : ℝ) * ((E.basis j).1 n : ℝ)) +
              ((γ₁ : ℝ) * ((E.basis j).1 n : ℝ) - ι ((act γ₁ (E.basis j)).1 n)) +
              ((γ₂ : ℝ) * ((E.basis j).1 n : ℝ) - ι ((act γ₂ (E.basis j)).1 n)) :=
          funext fun n ↦ by
            change _ - ι ((act γ₁ (E.basis j)).1 n + (act γ₂ (E.basis j)).1 n) = _
            rw [map_add ι]; push_cast; ring
        rw [h1]; simpa using
          ((hact_neg_lim (γ₁ + γ₂) (E.basis j)).add (hact_lim γ₁ (E.basis j))).add
            (hact_lim γ₂ (E.basis j))
      map_mul' := fun γ₁ γ₂ ↦ EA.basis.ext fun i ↦ by
        obtain ⟨j, hj⟩ := hEA_basis_eq i
        rw [mul_apply_eq_comp, hj, hφ_toMA, hφ_toMA]
        let w₂ := act γ₂ (E.basis j)
        obtain ⟨N₂, hN₂, hsol₂⟩ := hact γ₂ (E.basis j)
        let u₂ : MZ := ⟨fun k ↦ round ((γ₂ : ℝ) * ((E.basis j).1 (k + N₂) : ℝ)), hsol₂⟩
        have hSw₂ : (S ^ N₂) w₂ = toMA u₂ := by
          ext k; rw [hS_pow]; simpa [u₂, toMA, w₂] using hN₂ (k + N₂) (by omega)
        have hshift_eq : (S ^ N₂) (φFun γ₁ w₂) = act γ₁ u₂ := by
          rw [← hφ_shift_pow, hSw₂, hφ_toMA]
        have hev_rhs : isEvInt (φFun γ₁ w₂) := by
          obtain ⟨N₃, hN₃⟩ := hact_ev γ₁ u₂
          refine ⟨N₃ + N₂, fun n hn ↦ ?_⟩
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show N₂ ≤ n by omega)
          have h1 : (φFun γ₁ w₂).1 (N₂ + k) = (act γ₁ u₂).1 k := by
            rw [Nat.add_comm N₂ k, ← hS_pow N₂ (φFun γ₁ w₂) k, hshift_eq]
          rw [h1]; exact hN₃ k (by omega)
        refine hMA_eq_of_ev_int (hact_ev (γ₁ * γ₂) (E.basis j)) hev_rhs ?_
        refine (tendsto_add_atTop_iff_nat N₂).mp ?_
        have hdiff_k : ∀ k : ℕ, ι ((act (γ₁ * γ₂) (E.basis j)).1 (k + N₂)) -
              ι ((φFun γ₁ w₂).1 (k + N₂)) =
            (ι ((act (γ₁ * γ₂) (E.basis j)).1 (k + N₂)) -
                ((γ₁ * γ₂ : R) : ℝ) * ((E.basis j).1 (k + N₂) : ℝ)) +
              (γ₁ : ℝ) * ((γ₂ : ℝ) * ((E.basis j).1 (k + N₂) : ℝ) - ι (w₂.1 (k + N₂))) +
              ((γ₁ : ℝ) * (u₂.1 k : ℝ) - ι ((act γ₁ u₂).1 k)) := fun k ↦ by
          have hw_eq : ι ((φFun γ₁ w₂).1 (k + N₂)) = ι ((act γ₁ u₂).1 k) := by
            rw [← hS_pow N₂ (φFun γ₁ w₂) k, hshift_eq]
          have hu_eq : (u₂.1 k : ℝ) = ι (w₂.1 (k + N₂)) := by
            rw [hN₂ (k + N₂) (by omega)]; simp [u₂]
          rw [hw_eq, hu_eq]; change _ = (_ - ((γ₁ : ℝ) * (γ₂ : ℝ)) * _) + _ + _; ring
        refine Tendsto.congr (fun k ↦ (hdiff_k k).symm) ?_
        simpa using ((tendsto_add_atTop_iff_nat N₂).mpr (hact_neg_lim (γ₁ * γ₂) (E.basis j))).add
          (((tendsto_add_atTop_iff_nat N₂).mpr (hact_lim γ₂ (E.basis j))).const_mul
            (γ₁ : ℝ)) |>.add (hact_lim γ₁ u₂) }
  have : Module.Free A MA := Module.Free.of_basis EA.basis
  have : Module.Finite A MA := Module.Finite.of_basis EA.basis
  let γ : R := ⟨β, hβ⟩; let Q := (φ γ).charpoly
  refine ⟨Q, LinearMap.charpoly_monic _, ?_⟩
  let e₀ : MZ := E.basis ⟨0, hdeg⟩
  have he₀_0 : e₀.1 0 = 1 := by
    have h1 : e₀.1 (⟨0, hdeg⟩ : Fin E.order) = E.basis.repr e₀ ⟨0, hdeg⟩ := rfl
    change e₀.1 (⟨0, hdeg⟩ : Fin E.order) = 1
    rw [h1, Module.Basis.repr_self, Finsupp.single_eq_same]
  have he₀_inf : ∀ N : ℕ, ∃ n ≥ N, e₀.1 n ≠ 0 := fun N ↦ by
    by_contra hall0; push Not at hall0
    have h0 := congrArg (fun w : MA ↦ w.1 0) (hsol_eq_of_evA (toMA e₀) 0 ⟨N, fun n hn ↦ by
      change algebraMap ℤ A (e₀.1 n) = 0; rw [hall0 n hn, map_zero]⟩)
    have h0R := congrArg ι h0
    change ι (algebraMap ℤ A (e₀.1 0)) = ι 0 at h0R
    rw [he₀_0, map_one, map_one, map_zero] at h0R; exact one_ne_zero h0R
  have hQ_end : Polynomial.aeval (φ γ) Q = 0 := LinearMap.aeval_self_charpoly (φ γ)
  have hQ_sum := Q.as_sum_range
  have heval_zero : ∀ n : ℕ,
      ∑ k ∈ range (Q.natDegree + 1), ι (Q.coeff k) * ι ((act (γ ^ k) e₀).1 n) = 0 := by
    intro n
    have h0 : (Polynomial.aeval (φ γ) Q (toMA e₀)).1 n = 0 := by rw [hQ_end]; rfl
    have h0R := congrArg ι h0; rw [map_zero] at h0R
    have hsum_end : Polynomial.aeval (φ γ) Q (toMA e₀) =
        ∑ k ∈ range (Q.natDegree + 1), Q.coeff k • act (γ ^ k) e₀ := by
      conv_lhs => rw [hQ_sum, map_sum]
      rw [LinearMap.sum_apply]; refine sum_congr rfl fun k _ ↦ ?_
      rw [← C_mul_X_pow_eq_monomial, map_mul, aeval_C, mul_apply_eq_comp,
        Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self, map_pow,
        aeval_X, ← map_pow φ γ k]
      exact congrArg (Q.coeff k • ·) (hφ_toMA (γ ^ k) e₀)
    have hsum_val : ∀ (s : Finset ℕ) (f : ℕ → MA), (∑ k ∈ s, f k).1 n = ∑ k ∈ s, (f k).1 n :=
      fun s f ↦ by induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih => rw [sum_cons, sum_cons]; change (f a).1 n + _ = _; rw [ih]
    rw [hsum_end, hsum_val, map_sum] at h0R
    simpa [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, map_mul] using h0R
  have hQ_lim : Tendsto (fun n ↦ Polynomial.eval₂ ι β Q * (e₀.1 n : ℝ)) atTop (𝓝 0) := by
    have hrew : ∀ n : ℕ, Polynomial.eval₂ ι β Q * (e₀.1 n : ℝ) =
        ∑ k ∈ range (Q.natDegree + 1), ι (Q.coeff k) *
          (((γ ^ k : R) : ℝ) * (e₀.1 n : ℝ) - ι ((act (γ ^ k) e₀).1 n)) := fun n ↦ by
      have hQβ : Polynomial.eval₂ ι β Q = ∑ k ∈ range (Q.natDegree + 1), ι (Q.coeff k) * β ^ k := by
        rw [Polynomial.eval₂_eq_sum_range]
      rw [hQβ, sum_mul, ← sub_zero (∑ k ∈ range (Q.natDegree + 1), _), ← heval_zero n,
        ← sum_sub_distrib]
      refine sum_congr rfl fun k _ ↦ ?_
      have hgk : ((γ ^ k : R) : ℝ) = β ^ k := rfl
      rw [hgk]; ring
    simp_rw [hrew]; rw [← sum_const_zero]
    exact tendsto_finsetSum _ fun k _ ↦ by
      simpa using (hact_lim (γ ^ k) e₀).const_mul (ι (Q.coeff k))
  by_contra hne
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hQ_lim) |Polynomial.eval₂ ι β Q| (abs_pos.mpr hne)
  obtain ⟨n, hnN, he₀_nz⟩ := he₀_inf N
  have hd := hN n hnN; rw [Real.dist_eq, sub_zero, abs_mul] at hd
  have hge1 : (1 : ℝ) ≤ |(e₀.1 n : ℝ)| := by exact_mod_cast Int.one_le_abs he₀_nz
  nlinarith [abs_nonneg (Polynomial.eval₂ ι β Q)]

/-- **Theorem 8.2 (General integrality over $\mathbb{Z}[1/P(0)]$, `arXiv:2206.00750v1`,
line 1080)**: For any monic `P : ℤ[X]` with `1 ≤ P.natDegree` and `P.coeff 0 ≠ 0`, every
`β ∈ recurrenceSignalSubring P` is integral over `ℤ[(P.coeff 0 : ℝ)⁻¹]`. -/
theorem isIntegral_adjoin_inv_of_mem_recurrenceSignalSubring {P : ℤ[X]} (hP_monic : P.Monic)
    (hdeg : 1 ≤ P.natDegree) (hP0 : P.coeff 0 ≠ 0) {β : ℝ}
    (hβ : β ∈ recurrenceSignalSubring P) :
    IsIntegral (Algebra.adjoin ℤ ({((P.coeff 0 : ℝ)⁻¹)} : Set ℝ)) β := by
  let A := Algebra.adjoin ℤ ({((P.coeff 0 : ℝ)⁻¹)} : Set ℝ)
  let c₀inv : A := ⟨(P.coeff 0 : ℝ)⁻¹, Algebra.subset_adjoin (Set.mem_singleton _)⟩
  have hcoeff0 : (monicRecurrence P).coeffs ⟨0, hdeg⟩ =
      -((monicRecurrence P).charPoly.coeff 0) := by
    rw [(monicRecurrence P).charPoly_coeff_zero_of_order_pos hdeg, neg_neg]
  have hchar0 : (monicRecurrence P).charPoly.coeff 0 = P.coeff 0 := by
    rw [LinearRecurrence.charPoly_ofMonic hP_monic]
  have hmul_inv : c₀inv * (-((monicRecurrence P).coeffs ⟨0, hdeg⟩ : A)) = 1 := by
    apply Subtype.ext
    have hne : (P.coeff 0 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hP0
    change (P.coeff 0 : ℝ)⁻¹ * (-((((monicRecurrence P).coeffs ⟨0, hdeg⟩ : ℤ) : ℝ))) = 1
    rw [hcoeff0, hchar0, Int.cast_neg, neg_neg, inv_mul_cancel₀ hne]
  exact isIntegral_of_charPoly_ring (algebraMap A ℝ) (monicRecurrence P) hdeg c₀inv hmul_inv
    (R := recurrenceSignalSubring P) (fun _ hγ a ha ↦ hγ a ha) hβ

/-- **Theorem 8.2 (`\label{integrality}` in `arXiv:2206.00750v1`)**:
If `P : ℤ[X]` is monic of degree `1 ≤ P.natDegree` and `P.coeff 0 = 1 ∨ P.coeff 0 = -1`, then
every element `β ∈ recurrenceSignalSubring P` is integral over `ℤ`. -/
theorem isIntegral_of_mem_recurrenceSignalSubring {P : ℤ[X]} (hP_monic : P.Monic)
    (hdeg : 1 ≤ P.natDegree) (hP0 : P.coeff 0 = 1 ∨ P.coeff 0 = -1) {β : ℝ}
    (hβ : β ∈ recurrenceSignalSubring P) : IsIntegral ℤ β := by
  have hP0_ne : P.coeff 0 ≠ 0 := by rcases hP0 with h | h <;> rw [h] <;> norm_num
  obtain ⟨Q, hQ_monic, hQ_eval⟩ :=
    isIntegral_adjoin_inv_of_mem_recurrenceSignalSubring hP_monic hdeg hP0_ne hβ
  let A := Algebra.adjoin ℤ ({((P.coeff 0 : ℝ)⁻¹)} : Set ℝ)
  have hle : A ≤ ⊥ := Algebra.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr (by
    have heq : (P.coeff 0 : ℝ)⁻¹ = ((P.coeff 0 : ℤ) : ℝ) := by
      rcases hP0 with h | h <;> simp [h]
    rw [heq]; exact Subalgebra.algebraMap_mem _ (P.coeff 0)))
  let e : ℤ ≃+* A := RingEquiv.ofBijective (algebraMap ℤ A)
    ⟨fun z₁ z₂ hz ↦ Int.cast_injective (congrArg Subtype.val hz : (z₁ : ℝ) = (z₂ : ℝ)),
     fun ⟨x, hx⟩ ↦ let ⟨z, hz⟩ := Algebra.mem_bot.mp (hle hx); ⟨z, Subtype.ext hz⟩⟩
  refine ⟨Q.map e.symm.toRingHom, hQ_monic.map _, ?_⟩
  rw [eval₂_map]
  have hhom : (algebraMap ℤ ℝ).comp e.symm.toRingHom = algebraMap A ℝ :=
    RingHom.ext fun a ↦ congrArg Subtype.val (e.apply_symm_apply a)
  rw [hhom]
  exact hQ_eval

/-- The integer sequence satisfying `SatisfiesMonicRecurrence P` with initial terms
`(0, ..., 0, 1)` of length `P.natDegree` (zero when `P.natDegree = 0`). -/
noncomputable def unitTailSeq (P : ℤ[X]) : ℕ → ℤ :=
  (monicRecurrence P).mkSol fun i : Fin (monicRecurrence P).order ↦
    if (i : ℕ) + 1 = P.natDegree then 1 else 0

/-- `unitTailSeq P` satisfies `SatisfiesMonicRecurrence P`. -/
lemma unitTailSeq_satisfiesMonicRecurrence (P : ℤ[X]) :
    SatisfiesMonicRecurrence P (unitTailSeq P) :=
  (monicRecurrence P).is_sol_mkSol _

private lemma unitTailSeq_lt_sub_one {P : ℤ[X]} (hdeg : 1 ≤ P.natDegree) {j : ℕ}
    (hj : j < P.natDegree - 1) : unitTailSeq P j = 0 := by
  have hj' : j < (monicRecurrence P).order := by rw [monicRecurrence_order]; omega
  have h1 := (monicRecurrence P).mkSol_eq_init
    (fun i : Fin (monicRecurrence P).order ↦ if (i : ℕ) + 1 = P.natDegree then 1 else 0)
    ⟨j, hj'⟩
  simpa [unitTailSeq, show j + 1 ≠ P.natDegree by omega] using h1

private lemma unitTailSeq_sub_one {P : ℤ[X]} (hdeg : 1 ≤ P.natDegree) :
    unitTailSeq P (P.natDegree - 1) = 1 := by
  have hj' : P.natDegree - 1 < (monicRecurrence P).order := by rw [monicRecurrence_order]; omega
  have h1 := (monicRecurrence P).mkSol_eq_init
    (fun i : Fin (monicRecurrence P).order ↦ if (i : ℕ) + 1 = P.natDegree then 1 else 0)
    ⟨P.natDegree - 1, hj'⟩
  simpa [unitTailSeq, show P.natDegree - 1 + 1 = P.natDegree by omega] using h1

/-- Every solution of `SatisfiesMonicRecurrence P` is an integral linear combination of the first
`P.natDegree` forward shifts of `unitTailSeq P`. -/
lemma exists_int_coeffs_eq_sum_shift_unitTail {P : ℤ[X]} (hdeg : 1 ≤ P.natDegree) {a : ℕ → ℤ}
    (ha : SatisfiesMonicRecurrence P a) :
    ∃ c : Fin P.natDegree → ℤ,
      ∀ n : ℕ, a n = ∑ k : Fin P.natDegree, c k * unitTailSeq P (n + k) := by
  have hclaim : ∀ m : ℕ, m ≤ P.natDegree → ∀ b : ℕ → ℤ, SatisfiesMonicRecurrence P b →
      (∀ i : ℕ, i < P.natDegree - m → b i = 0) →
      ∃ c : Fin P.natDegree → ℤ,
        ∀ n : ℕ, b n = ∑ k : Fin P.natDegree, c k * unitTailSeq P (n + k) := by
    intro m; induction m with
    | zero =>
      intro _ b hb hzero
      refine ⟨0, fun n ↦ ?_⟩
      simp only [Pi.zero_apply, zero_mul, sum_const_zero]
      exact (monicRecurrence P).eq_mk_of_is_sol_of_eq_init hb (init := fun _ ↦ 0)
        (fun i ↦ hzero i (by rw [Nat.sub_zero]; exact i.2)) n |>.trans (by
          have h0 := (monicRecurrence P).eq_mk_of_is_sol_of_eq_init
            (0 : (monicRecurrence P).solSpace).2 (init := fun _ ↦ (0 : ℤ)) (fun _ ↦ rfl) n
          exact h0.symm)
    | succ m ih =>
      intro hm b hb hzero
      let r := P.natDegree - (m + 1)
      let k₀ : Fin P.natDegree := ⟨m, by omega⟩
      let b' : ℕ → ℤ := fun n ↦ b n - b r * unitTailSeq P (n + m)
      have hb' : SatisfiesMonicRecurrence P b' :=
        ((monicRecurrence P).is_sol_iff_mem_solSpace _).mpr
          ((monicRecurrence P).solSpace.sub_mem
            (((monicRecurrence P).is_sol_iff_mem_solSpace _).mp hb)
            ((monicRecurrence P).solSpace.smul_mem (b r)
              (((monicRecurrence P).is_sol_iff_mem_solSpace _).mp
                ((unitTailSeq_satisfiesMonicRecurrence P).shift m))))
      have hzero' : ∀ i : ℕ, i < P.natDegree - m → b' i = 0 := fun i hi ↦ by
        rcases Nat.lt_or_eq_of_le (show i ≤ r by omega) with hlt | rfl
        · have him : i + m < P.natDegree - 1 := by omega
          simp [b', hzero i hlt, unitTailSeq_lt_sub_one hdeg him]
        · have hrm : r + m = P.natDegree - 1 := by omega
          simp [b', hrm, unitTailSeq_sub_one hdeg]
      obtain ⟨c', hc'⟩ := ih (by omega) b' hb' hzero'
      refine ⟨fun k ↦ c' k + if k = k₀ then b r else 0, fun n ↦ ?_⟩
      have h1 := hc' n
      have hsingle : ∑ k : Fin P.natDegree,
          (if k = k₀ then b r else 0) * unitTailSeq P (n + k) =
          b r * unitTailSeq P (n + m) := by
        rw [sum_eq_single k₀]
        · simp [k₀]
        · intro k _ hne; simp [hne]
        · intro hmem; exact False.elim (hmem (mem_univ k₀))
      simp only [add_mul, sum_add_distrib, hsingle]
      dsimp [b'] at h1; linarith
  exact hclaim P.natDegree le_rfl a ha (fun i hi ↦ by omega)

/-- **Theorem 8.2 Remark (`arXiv:2206.00750v1`, line 1070)**: For `1 ≤ P.natDegree`,
`β ∈ recurrenceSignalSubring P` if and only if `Real.distInt (β * (unitTailSeq P n : ℝ)) → 0`
for the single sequence `unitTailSeq P` with initial terms `(0, ..., 0, 1)`. -/
theorem mem_recurrenceSignalSubring_iff_unitTail {P : ℤ[X]} (hdeg : 1 ≤ P.natDegree) (β : ℝ) :
    β ∈ recurrenceSignalSubring P ↔
      Tendsto (fun n ↦ Real.distInt (β * (unitTailSeq P n : ℝ))) atTop (𝓝 0) := by
  refine ⟨fun hβ ↦ hβ _ (unitTailSeq_satisfiesMonicRecurrence P), fun hunit a ha ↦ ?_⟩
  obtain ⟨c, hc⟩ := exists_int_coeffs_eq_sum_shift_unitTail hdeg ha
  have hsum_le : ∀ n : ℕ, Real.distInt (β * (a n : ℝ)) ≤
      ∑ k : Fin P.natDegree, |(c k : ℝ)| * Real.distInt (β * (unitTailSeq P (n + k) : ℝ)) := by
    intro n
    have hmul : β * (a n : ℝ) =
        ∑ k : Fin P.natDegree, (c k : ℝ) * (β * (unitTailSeq P (n + k) : ℝ)) := by
      rw [hc n]; push_cast; rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
    rw [hmul]
    clear hmul
    induction (univ : Finset (Fin P.natDegree)) using Finset.cons_induction with
    | empty => simp [Real.distInt_zero]
    | cons k s hk ih =>
      rw [sum_cons, sum_cons]
      refine (Real.distInt_add_le _ _).trans (add_le_add ?_ ih)
      have hz := Real.distInt_le_abs_sub_int
        ((c k : ℝ) * (β * (unitTailSeq P (n + k) : ℝ)))
        (c k * round (β * (unitTailSeq P (n + k) : ℝ)))
      rw [Int.cast_mul, ← mul_sub, abs_mul] at hz
      simpa [Real.distInt_def] using hz
  refine squeeze_zero (fun _ ↦ Real.distInt_nonneg _) hsum_le ?_
  rw [← sum_const_zero]
  exact tendsto_finsetSum univ fun k _ ↦ by
    simpa using ((tendsto_add_atTop_iff_nat (k : ℕ)).mpr hunit).const_mul |(c k : ℝ)|

private lemma unitTailSeq_X_sub_two (n : ℕ) : unitTailSeq (X - C 2) n = 2 ^ n := by
  have hdeg : (X - C (2 : ℤ)).natDegree = 1 := natDegree_X_sub_C (2 : ℤ)
  have hord : (monicRecurrence (X - C (2 : ℤ))).order = 1 := hdeg
  let i₀ : Fin (monicRecurrence (X - C (2 : ℤ))).order := ⟨0, by rw [hord]; omega⟩
  have hcoeff : (monicRecurrence (X - C (2 : ℤ))).coeffs i₀ = 2 := by
    change -((X - C (2 : ℤ)).coeff 0) = 2; simp
  have hsol : (monicRecurrence (X - C (2 : ℤ))).IsSolution (fun m ↦ (2 : ℤ) ^ m) := fun m ↦ by
    change (2 : ℤ) ^ (m + (monicRecurrence (X - C (2 : ℤ))).order) = _
    rw [Fintype.sum_eq_single i₀ fun i hi ↦ False.elim (hi (Fin.ext
      (Nat.lt_one_iff.mp (lt_of_lt_of_eq i.2 hord))))]
    have hi0 : (i₀ : ℕ) = 0 := rfl
    rw [hcoeff, hi0, add_zero, hord, pow_succ']
  have heq := (monicRecurrence (X - C (2 : ℤ))).eq_mk_of_is_sol_of_eq_init hsol
    (init := fun i ↦ if (i : ℕ) + 1 = (X - C (2 : ℤ)).natDegree then 1 else 0) (fun i ↦ by
      have hi : (i : ℕ) = 0 := Nat.lt_one_iff.mp (lt_of_lt_of_eq i.2 hord)
      rw [hi, pow_zero, zero_add, hdeg]; simp) n
  exact heq.symm

/-- **Theorem 8.2 Remark (`arXiv:2206.00750v1`, line 1080)**: For `P = X - C 2`,
`β ∈ recurrenceSignalSubring (X - C 2)` (equivalently `Real.distInt (β * 2 ^ n) → 0`) if and
only if `β ∈ Algebra.adjoin ℤ {(1 / 2 : ℝ)}`. -/
theorem mem_recurrenceSignalSubring_X_sub_two_iff (β : ℝ) :
    β ∈ recurrenceSignalSubring (X - C 2) ↔ β ∈ Algebra.adjoin ℤ ({(1 / 2 : ℝ)} : Set ℝ) := by
  have hdeg : 1 ≤ (X - C (2 : ℤ)).natDegree := by rw [natDegree_X_sub_C]
  rw [mem_recurrenceSignalSubring_iff_unitTail hdeg]
  simp_rw [unitTailSeq_X_sub_two, Int.cast_pow, Int.cast_ofNat]
  refine ⟨fun hlim ↦ ?_, fun hmem ↦ ?_⟩
  · have hord : (monicRecurrence (X - C (2 : ℤ))).order = 1 := natDegree_X_sub_C _
    let i₀ : Fin (monicRecurrence (X - C (2 : ℤ))).order := ⟨0, by rw [hord]; omega⟩
    have hcoeff : (monicRecurrence (X - C (2 : ℤ))).coeffs i₀ = 2 := by
      change -((X - C (2 : ℤ)).coeff 0) = 2; simp
    have hsol2 : SatisfiesMonicRecurrence (X - C 2) (fun n ↦ (2 : ℤ) ^ n) := fun m ↦ by
      change (2 : ℤ) ^ (m + (monicRecurrence (X - C (2 : ℤ))).order) = _
      rw [Fintype.sum_eq_single i₀ fun i hi ↦ False.elim (hi (Fin.ext
        (Nat.lt_one_iff.mp (lt_of_lt_of_eq i.2 hord))))]
      have hi0 : (i₀ : ℕ) = 0 := rfl
      rw [hcoeff, hi0, add_zero, hord, pow_succ']
    have hlim' : Tendsto (fun n ↦ Real.distInt (β * (((2 : ℤ) ^ n : ℤ) : ℝ))) atTop (𝓝 0) := by
      simpa using hlim
    obtain ⟨N₀, hN₀⟩ :=
      exists_eventually_round_recurrence_LR (monicRecurrence (X - C 2)) hsol2 hlim'
    have hpow : ∀ k : ℕ, round (β * (2 : ℝ) ^ (N₀ + k)) = 2 ^ k * round (β * (2 : ℝ) ^ N₀) := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        have hstep := hN₀ (N₀ + k) (by omega)
        rw [Fintype.sum_eq_single i₀ fun i hi ↦ False.elim (hi (Fin.ext
          (Nat.lt_one_iff.mp (lt_of_lt_of_eq i.2 hord))))] at hstep
        have hi0 : (i₀ : ℕ) = 0 := rfl
        rw [hcoeff, hi0, add_zero, hord] at hstep
        push_cast at hstep
        rw [show N₀ + (k + 1) = N₀ + k + 1 by omega, hstep, ih, pow_succ']; ring
    have hconst : Tendsto (fun k : ℕ ↦
        ((round (β * (2 : ℝ) ^ N₀) : ℝ) * (1 / 2 : ℝ) ^ N₀) - β) atTop (𝓝 0) := by
      have hdiff : Tendsto (fun k : ℕ ↦
          ((round (β * (2 : ℝ) ^ (N₀ + k)) : ℝ) - β * (2 : ℝ) ^ (N₀ + k)) *
            (1 / 2 : ℝ) ^ (N₀ + k)) atTop (𝓝 0) := by
        have hbound : Tendsto (fun k : ℕ ↦ Real.distInt (β * (2 : ℝ) ^ (N₀ + k))) atTop (𝓝 0) :=
          by simpa [Nat.add_comm N₀] using (tendsto_add_atTop_iff_nat N₀).mpr hlim
        refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun k ↦ ?_) (by simpa using hbound))
        rw [Real.norm_eq_abs, abs_mul, abs_sub_comm, ← Real.distInt_def,
          abs_of_nonneg (by positivity)]
        exact mul_le_of_le_one_right (Real.distInt_nonneg _)
          (pow_le_one₀ (by norm_num) (by norm_num))
      refine hdiff.congr fun k ↦ ?_
      have h1k : (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
      have h1N : (2 : ℝ) ^ N₀ * (1 / 2 : ℝ) ^ N₀ = 1 := by rw [← mul_pow]; norm_num
      rw [hpow k, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, pow_add, pow_add]
      calc (((2 : ℝ) ^ k * (round (β * (2 : ℝ) ^ N₀) : ℝ) -
              β * ((2 : ℝ) ^ N₀ * (2 : ℝ) ^ k)) *
            ((1 / 2 : ℝ) ^ N₀ * (1 / 2 : ℝ) ^ k))
        _ = (round (β * (2 : ℝ) ^ N₀) : ℝ) * (1 / 2 : ℝ) ^ N₀ *
              ((2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k) -
            β * ((2 : ℝ) ^ N₀ * (1 / 2 : ℝ) ^ N₀) * ((2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k) := by ring
        _ = ((round (β * (2 : ℝ) ^ N₀) : ℝ) * (1 / 2 : ℝ) ^ N₀) - β := by rw [h1k, h1N]; ring
    have hβ_eq : β = ((round (β * (2 : ℝ) ^ N₀) : ℤ) : ℝ) * (1 / 2 : ℝ) ^ N₀ :=
      (sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hconst)).symm
    rw [hβ_eq]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
      (Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton _)) N₀)
  · have hhalf : (1 / 2 : ℝ) ∈ recurrenceSignalSubring (X - C 2) := by
      rw [mem_recurrenceSignalSubring_iff_unitTail hdeg]
      simp_rw [unitTailSeq_X_sub_two, Int.cast_pow, Int.cast_ofNat]
      refine (tendsto_add_atTop_iff_nat 1).mp ?_
      have hzero : ∀ n : ℕ, Real.distInt ((1 / 2 : ℝ) * (2 : ℝ) ^ (n + 1)) = 0 := fun n ↦ by
        rw [pow_succ', show (1 / 2 : ℝ) * (2 * (2 : ℝ) ^ n) = ((2 ^ n : ℕ) : ℝ) by push_cast; ring]
        exact Real.distInt_natCast _
      exact tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ (hzero n).symm)
    have hsub : ∀ x ∈ Algebra.adjoin ℤ ({(1 / 2 : ℝ)} : Set ℝ),
        x ∈ recurrenceSignalSubring (X - C 2) := fun x hx ↦
      Algebra.adjoin_induction (fun y hy ↦ by rw [Set.mem_singleton_iff.mp hy]; exact hhalf)
        (fun z ↦ intCast_mem (recurrenceSignalSubring (X - C 2)) z)
        (fun _ _ _ _ ha hb ↦ add_mem ha hb) (fun _ _ _ _ ha hb ↦ mul_mem ha hb) hx
    have hunit := (mem_recurrenceSignalSubring_iff_unitTail hdeg β).mp (hsub β hmem)
    simp only [unitTailSeq_X_sub_two, Int.cast_pow, Int.cast_ofNat] at hunit
    exact hunit

/-- `1 / 2` is not integral over `ℤ`, showing that `P(0) = ±1` is necessary in Theorem 8.2. -/
theorem not_isIntegral_half : ¬ IsIntegral ℤ (1 / 2 : ℝ) := by
  rintro ⟨p, hp_monic, hp_eval⟩
  rw [Polynomial.eval₂_eq_sum_range] at hp_eval
  have hclear : (∑ k ∈ range (p.natDegree + 1),
      (p.coeff k : ℤ) * (2 : ℤ) ^ (p.natDegree - k)) = 0 := by
    apply Int.cast_injective (α := ℝ)
    push_cast
    have h0 := congrArg (· * (2 : ℝ) ^ p.natDegree) hp_eval
    rw [zero_mul, sum_mul] at h0
    refine (sum_congr rfl fun k hk ↦ ?_).trans h0
    have hk_le : k ≤ p.natDegree := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hpow_eq : (1 / 2 : ℝ) ^ k * (2 : ℝ) ^ p.natDegree = (2 : ℝ) ^ (p.natDegree - k) := by
      have h1 : (1 / 2 : ℝ) ^ k * (2 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
      calc (1 / 2 : ℝ) ^ k * (2 : ℝ) ^ p.natDegree
        _ = (1 / 2 : ℝ) ^ k * (2 : ℝ) ^ (k + (p.natDegree - k)) := by
            rw [Nat.add_sub_of_le hk_le]
        _ = ((1 / 2 : ℝ) ^ k * (2 : ℝ) ^ k) * (2 : ℝ) ^ (p.natDegree - k) := by
            rw [pow_add]; ring
        _ = (2 : ℝ) ^ (p.natDegree - k) := by rw [h1, one_mul]
    rw [mul_assoc, hpow_eq]; rfl
  rw [sum_range_succ, Nat.sub_self, pow_zero, mul_one, hp_monic.coeff_natDegree] at hclear
  have hdvd : (2 : ℤ) ∣ ∑ k ∈ range p.natDegree, (p.coeff k : ℤ) * (2 : ℤ) ^ (p.natDegree - k) :=
    dvd_sum fun k hk ↦ dvd_mul_of_dvd_right (dvd_pow_self (2 : ℤ) (by
      have := mem_range.mp hk; omega)) _
  have hdvd1 : (2 : ℤ) ∣ 1 := by
    have heq : (1 : ℤ) = -(∑ k ∈ range p.natDegree,
        (p.coeff k : ℤ) * (2 : ℤ) ^ (p.natDegree - k)) := by linarith
    rw [heq]; exact hdvd.neg_right
  omega
end Papers.arxiv_2206_00750
