module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Bartoli, Giovanni Zini, Ferdinando
   Zullo, "Non-minimum tensor rank Gabidulin codes", arXiv:2201.08242,
   https://arxiv.org/abs/2201.08242, DOI: https://doi.org/10.1016/j.laa.2022.06.012. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.GabidulinTensorRank
public import Papers.arxiv_2201_08242.LowerBound
public import Papers.arxiv_2201_08242.TableWitnesses

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Span.Basic
import TauCeti.FieldTheory.Finite.Frobenius
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Small-Field Tensor Rank Results, Table 1, and Non-Identifiability (Section 5)

This module formalizes Section 5 of `arXiv:2201.08242`, establishing
under standard Lean axioms:

1. **Exact lower bound `12` for $q = 2$, $n = 4$, $k = 2$**: proving
   `12 ≤ RankMetric.codeTensorRank (RankMetric.genGabidulinCode F E b s 2)` when
   `Fintype.card F = 2`, `Module.finrank F E = 4`, and `Nat.Coprime s 4`, via projection onto the
   last two Frobenius coordinates modulo $\mathcal{G}_{1,2}$ and Frobenius injectivity.
2. **All eight rows of Table 1**: exact tensor rank and `RankMetric.IsMTR` status
   (or bounds `∈ {7, 8}` for Rows 2 and 3) transferred via scalar-field isomorphism invariance to
   arbitrary finite fields `F` of matching cardinality and extensions `E / F` of matching degree.
3. **Remark 5.2 (`main.tex:532–534`)**: existence of projectively disjoint rank-one pure-tensor
   decompositions for every generator tensor of the Table 1 exact-rank codes (and 8-term disjoint
   decompositions for Rows 2 and 3), proving non-identifiability.

## Main declarations

* `Papers.arxiv_2201_08242.codeTensorRank_gabidulin_four_two_ge_twelve_of_card_two`:
  lower bound `12 ≤ codeTensorRank (genGabidulinCode F E b s 2)` when `Fintype.card F = 2`.
* `Papers.arxiv_2201_08242.table_row1_n3_k2_q2`,
  `Papers.arxiv_2201_08242.table_row2_n4_k1_q4`,
  `Papers.arxiv_2201_08242.table_row3_n4_k1_q5`,
  `Papers.arxiv_2201_08242.table_row4_n4_k2_q2`,
  `Papers.arxiv_2201_08242.table_row5_n4_k2_q3`,
  `Papers.arxiv_2201_08242.table_row6_n4_k2_q4`,
  `Papers.arxiv_2201_08242.table_row7_n4_k3_q2`,
  `Papers.arxiv_2201_08242.table_row8_n4_k3_q3`: Table 1 rows 1–8.
* `Papers.arxiv_2201_08242.remark_nonidentifiable_exact_rows`,
  `Papers.arxiv_2201_08242.remark_disjoint_decomps_rows_two_three`:
  Remark 5.2 non-identifiability.

## Source correspondence

* `arXiv:2201.08242` (`main.tex`):
  * Section 5 Table 1 (, `main.tex:490–526`):
    `codeTensorRank_gabidulin_four_two_ge_twelve_of_card_two`, `table_row1_n3_k2_q2` through
    `table_row8_n4_k3_q3`
  * Remark 5.2 (`main.tex:532–534`): `remark_nonidentifiable_exact_rows`,
    `remark_disjoint_decomps_rows_two_three`

## Formalization Notes

* Printed index lists `I` in Table 1 Rows 5–7 (`main.tex:508–521`) fail to span their target
  codes (`row5Printed_not_span`–`row7Printed_not_span` in `TableWitnesses.lean`). Rows 5–7 here
  use the verified spanning families `row5I`, `row6I`, and `row7I`.
-/

public section

namespace Papers.arxiv_2201_08242

open RankMetric PiTensorProduct

local instance instFactPrimeFiveSmall : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-! ### 1. Lower Bound `12` for `q = 2`, `n = 4`, `k = 2` -/

section BinaryLowerBound

private lemma frob_apply_sf {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E] (x : E) :
    FiniteField.frobeniusAlgHom F E x = x ^ Fintype.card F := by
  have h := TauCeti.FiniteField.frobeniusAlgHom_pow_apply (K := F) (A := E) 1 x
  rwa [pow_one, pow_one, Nat.card_eq_fintype_card] at h

private lemma pow_card_inj_sf (F : Type*) [Field F] [Fintype F] {E : Type*} [Field E]
    [Algebra F E] {a b : E} (hab : a ^ Fintype.card F = b ^ Fintype.card F) : a = b := by
  apply (FiniteField.frobeniusAlgHom F E).injective
  change FiniteField.frobeniusAlgHom F E a = FiniteField.frobeniusAlgHom F E b
  rwa [frob_apply_sf, frob_apply_sf]

private lemma codeTensorRank_gabidulin_four_one_two_ge_twelve_of_card_two
    {F E ι : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    (hdim : Module.finrank F E = 4) (hq2 : Fintype.card F = 2)
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι F E) :
    12 ≤ codeTensorRank (genGabidulinCode F E b 1 2) := by
  classical
  have : Finite F := Finite.of_fintype F
  have : FiniteDimensional F E := Module.Finite.of_basis b
  have : Finite E := Module.finite_of_finite F
  have hnonempty : Nonempty ι :=
    Fintype.card_pos_iff.mp (by rw [← Module.finrank_eq_card_basis b, hdim]; omega)
  by_contra hlt
  have hle : codeTensorRank (genGabidulinCode F E b 1 2) ≤ 11 := by omega
  obtain ⟨α, β, hne, hGU⟩ := (codeTensorRank_genGabidulinCode_le_iff b).mp hle
  let T : Fin 11 → (E →ₗ[F] E) := fun r ↦ traceRankOneEnd F E (α r) (β r)
  let G : Submodule F (E →ₗ[F] E) := genGabidulinEndSubmodule F E 1 2
  let U : Submodule F (E →ₗ[F] E) := Submodule.span F (Set.range T)
  have hli : LinearIndependent F T := by
    by_contra hdep
    rw [Fintype.linearIndependent_iff] at hdep
    push Not at hdep
    rcases hdep with ⟨c, hcsum, r₀, hr₀⟩
    let α' : Fin 10 → E := fun i ↦ α (r₀.succAbove i)
    let β' : Fin 10 → E := fun i ↦ β (r₀.succAbove i)
    let T' : Fin 10 → (E →ₗ[F] E) := fun i ↦ traceRankOneEnd F E (α' i) (β' i)
    have hTr₀ : T r₀ ∈ Submodule.span F (Set.range T') := by
      have hsplit := Fin.sum_univ_succAbove (fun r ↦ c r • T r) r₀
      rw [hcsum] at hsplit
      have hcr0 : c r₀ • T r₀ = -∑ i : Fin 10, c (r₀.succAbove i) • T' i :=
        eq_neg_of_add_eq_zero_left hsplit.symm
      have hT_eq : T r₀ = ∑ i : Fin 10, (-(c r₀)⁻¹ * c (r₀.succAbove i)) • T' i := by
        calc
          T r₀ = (c r₀)⁻¹ • (c r₀ • T r₀) := by
            rw [smul_smul, inv_mul_cancel₀ hr₀, one_smul]
          _ = (c r₀)⁻¹ • (-∑ i : Fin 10, c (r₀.succAbove i) • T' i) := by rw [hcr0]
          _ = ∑ i : Fin 10, (-(c r₀)⁻¹ * c (r₀.succAbove i)) • T' i := by
            rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [smul_smul, ← neg_smul, neg_mul]
      rw [hT_eq]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have hUT' : U ≤ Submodule.span F (Set.range T') := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨r, rfl⟩
      rcases eq_or_ne r r₀ with rfl | hne_r
      · exact hTr₀
      · obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hne_r
        exact Submodule.subset_span ⟨i, by simp [T', α', β', T, hi]⟩
    have hle10 : codeTensorRank (genGabidulinCode F E b 1 2) ≤ 10 :=
      (codeTensorRank_genGabidulinCode_le_iff b).mpr
        ⟨α', β', fun i ↦ hne (r₀.succAbove i), hGU.trans hUT'⟩
    have hge11 := codeTensorRank_gabidulin_four_two_ge_eleven hdim b (Nat.coprime_one_left 4)
    omega
  have hU_dim : Module.finrank F U = 11 := by
    simpa [U] using finrank_span_eq_card hli
  let i₂ : Fin (Module.finrank F E) := ⟨2, by omega⟩
  let i₃ : Fin (Module.finrank F E) := ⟨3, by omega⟩
  let π : (E →ₗ[F] E) →ₗ[F] E × E :=
    LinearMap.prod
      ((LinearMap.proj i₂).comp (frobCoeffEquiv F E).symm.toLinearMap)
      ((LinearMap.proj i₃).comp (frobCoeffEquiv F E).symm.toLinearMap)
  have hkerπ : LinearMap.ker π = G := by
    ext f
    rw [LinearMap.mem_ker, Prod.ext_iff]
    change (frobCoeffEquiv F E).symm f i₂ = 0 ∧ (frobCoeffEquiv F E).symm f i₃ = 0 ↔ f ∈ G
    rw [mem_genGabidulinEndSubmodule_iff_frobCoeff (by omega) (by rw [hdim]; decide)]
    constructor
    · rintro ⟨h2, h3⟩ i hi
      have h0 := hi ⟨0, by decide⟩
      have h1 := hi ⟨1, by decide⟩
      simp only [one_mul, hdim] at h0 h1
      have hi_lt : i.val < 4 := hdim ▸ i.isLt
      have hi23 : i = i₂ ∨ i = i₃ := by
        rcases show i.val = 2 ∨ i.val = 3 by omega with hv | hv
        · exact Or.inl (Fin.ext hv)
        · exact Or.inr (Fin.ext hv)
      rcases hi23 with rfl | rfl <;> assumption
    · intro hf
      refine ⟨hf i₂ fun j hj ↦ ?_, hf i₃ fun j hj ↦ ?_⟩
      · fin_cases j <;> simp [i₂, hdim] at hj
      · fin_cases j <;> simp [i₃, hdim] at hj
  let πU : U →ₗ[F] E × E := π.comp U.subtype
  let eKer : LinearMap.ker πU ≃ₗ[F] G :=
    { toFun := fun ⟨⟨f, _⟩, hf⟩ ↦ ⟨f, by
        rw [← hkerπ, LinearMap.mem_ker]
        exact LinearMap.mem_ker.mp hf⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun ⟨f, hf⟩ ↦ ⟨⟨f, hGU hf⟩, by
        rw [LinearMap.mem_ker]
        change π f = 0
        rw [← LinearMap.mem_ker, hkerπ]
        exact hf⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hG_dim : Module.finrank F G = 8 := by
    dsimp only [G]
    rw [finrank_genGabidulinEndSubmodule (by omega) (by rw [hdim]; decide), hdim]
  have hker_dim : Module.finrank F (LinearMap.ker πU) = 8 := eKer.finrank_eq.trans hG_dim
  have hnull := LinearMap.finrank_range_add_finrank_ker πU
  have hrng_dim : Module.finrank F (LinearMap.range πU) = 3 := by omega
  let _ : Fintype E := Fintype.ofFinite E
  let _ : Fintype (LinearMap.range πU) := Fintype.ofFinite _
  have hcard_rng : Fintype.card (LinearMap.range πU) = 8 := by
    have hnat := Module.natCard_eq_pow_finrank (K := F) (V := LinearMap.range πU)
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hq2, hrng_dim] at hnat
    simpa using hnat
  let R0 := {y : LinearMap.range πU // y ≠ 0}
  have hcard_R0 : Fintype.card R0 = 7 := by
    have hc := Fintype.card_subtype_compl (fun y : LinearMap.range πU ↦ y = 0)
    simp only [Fintype.card_subtype_eq, hcard_rng] at hc
    exact hc
  have hnz : ∀ r : Fin 11, π (T r) ≠ 0 := fun r h0 ↦ by
    have hmemG : T r ∈ G := by rw [← hkerπ, LinearMap.mem_ker]; exact h0
    have hrng_one : Module.finrank F (LinearMap.range (T r)) = 1 :=
      (finrank_range_traceRankOneEnd_eq_one (α r) (β r)).mpr (hne r)
    have hTr0 : T r ≠ 0 := fun hz ↦ by
      rw [hz, LinearMap.range_zero, finrank_bot] at hrng_one
      omega
    have hker_le := finrank_ker_le_of_mem_genGabidulinEndSubmodule (hk1 := by decide)
      (hkn := by omega) (hs := by rw [hdim]; decide) hmemG hTr0
    have hnull_T := LinearMap.finrank_range_add_finrank_ker (T r)
    rw [hrng_one, hdim] at hnull_T
    omega
  have hinj_πT : Function.Injective (fun r : Fin 11 ↦ π (T r)) := by
    intro r₁ r₂ hπ
    have h2 : (frobCoeffEquiv F E).symm (T r₁) i₂ = (frobCoeffEquiv F E).symm (T r₂) i₂ :=
      congrArg Prod.fst hπ
    have h3 : (frobCoeffEquiv F E).symm (T r₁) i₃ = (frobCoeffEquiv F E).symm (T r₂) i₃ :=
      congrArg Prod.snd hπ
    simp only [T, frobCoeffEquiv_symm_traceRankOneEnd, i₂, i₃, hq2] at h2 h3
    change α r₁ * (β r₁) ^ 4 = α r₂ * (β r₂) ^ 4 at h2
    change α r₁ * (β r₁) ^ 8 = α r₂ * (β r₂) ^ 8 at h3
    have hmul1 : (α r₁ * (β r₁) ^ 4) * (β r₁) ^ 4 = α r₁ * (β r₁) ^ 8 := by ring
    have hmul2 : (α r₂ * (β r₂) ^ 4) * (β r₂) ^ 4 = α r₂ * (β r₂) ^ 8 := by ring
    have hprod_ne : α r₁ * (β r₁) ^ 4 ≠ 0 := mul_ne_zero (hne r₁).1 (pow_ne_zero 4 (hne r₁).2)
    have hβ4 : (β r₁) ^ 4 = (β r₂) ^ 4 := by
      apply mul_left_cancel₀ hprod_ne
      calc
        (α r₁ * (β r₁) ^ 4) * (β r₁) ^ 4 = α r₁ * (β r₁) ^ 8 := hmul1
        _ = α r₂ * (β r₂) ^ 8 := h3
        _ = (α r₂ * (β r₂) ^ 4) * (β r₂) ^ 4 := hmul2.symm
        _ = (α r₁ * (β r₁) ^ 4) * (β r₂) ^ 4 := by rw [h2]
    have hβ2 : (β r₁) ^ Fintype.card F = (β r₂) ^ Fintype.card F := by
      apply pow_card_inj_sf F
      simpa [hq2, ← pow_mul] using hβ4
    have hβ : β r₁ = β r₂ := pow_card_inj_sf F hβ2
    have hα : α r₁ = α r₂ := by
      rw [hβ] at h2
      exact mul_right_cancel₀ (pow_ne_zero 4 (hne r₂).2) h2
    have hTeq : T r₁ = T r₂ := by dsimp only [T]; rw [hα, hβ]
    exact hli.injective hTeq
  let φ : Fin 11 → R0 := fun r ↦
    ⟨⟨π (T r), ⟨T r, Submodule.subset_span ⟨r, rfl⟩⟩, rfl⟩,
      fun h0 ↦ hnz r (congrArg Subtype.val h0)⟩
  have hφ_inj : Function.Injective φ := fun r₁ r₂ h ↦
    hinj_πT (congrArg (fun x : R0 ↦ (x.1 : E × E)) h)
  have hcard_le := Fintype.card_le_of_injective φ hφ_inj
  rw [Fintype.card_fin, hcard_R0] at hcard_le
  omega

/-- For any field `F` of cardinality `2`, degree-four extension `E / F`, `F`-basis `b` of `E`,
and `s : ℕ` coprime to `4`, the generalized Gabidulin code
`RankMetric.genGabidulinCode F E b s 2` has tensor rank at least `12`. -/
theorem codeTensorRank_gabidulin_four_two_ge_twelve_of_card_two {F E ι : Type*}
    [Field F] [Fintype F] [Field E] [Algebra F E] (hdim : Module.finrank F E = 4)
    (hq2 : Fintype.card F = 2) [Fintype ι] [DecidableEq ι] (b : Module.Basis ι F E)
    {s : ℕ} (hs : Nat.Coprime s 4) :
    12 ≤ codeTensorRank (genGabidulinCode F E b s 2) := by
  have hmod : s % 4 = 1 ∨ s % 4 = 3 := by
    have hlt : s % 4 < 4 := Nat.mod_lt s (by decide)
    have h0 : s % 4 ≠ 0 := fun h ↦ by
      have hd := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h) dvd_rfl
      rw [hs.gcd_eq_one] at hd; omega
    have h2 : s % 4 ≠ 2 := fun h ↦ by
      have h2s : 2 ∣ s := ⟨2 * (s / 4) + 1, by omega⟩
      have hd := Nat.dvd_gcd h2s (by decide : 2 ∣ 4)
      rw [hs.gcd_eq_one] at hd; omega
    omega
  rcases hmod with h1 | h3
  · rw [← genGabidulinCode_mod_eq s 2, hdim, h1]
    exact codeTensorRank_gabidulin_four_one_two_ge_twelve_of_card_two hdim hq2 b
  · rw [codeTensorRank_genGabidulinCode_sub b s 2, hdim, h3]
    exact codeTensorRank_gabidulin_four_one_two_ge_twelve_of_card_two hdim hq2 b

end BinaryLowerBound

/-! ### 2. Table 1 Exact Tensor Ranks, Bounds, and MTR Status -/

section Table1Results

private lemma codeTensorRank_le_of_witness {F₀ E₀ F E ι : Type*} [Field F₀] [Fintype F₀]
    [Field E₀] [Algebra F₀ E₀] [FiniteDimensional F₀ E₀] [Field F] [Fintype F] [Field E]
    [Algebra F E] [Fintype ι] [DecidableEq ι] (b : Module.Basis ι F E)
    (hcard : Fintype.card F = Fintype.card F₀)
    (hdim : Module.finrank F E = Module.finrank F₀ E₀)
    {ξ₀ : E₀} {I : List (ℕ × ℕ)} {R k : ℕ} (hI : I.length = R)
    (hspan : genGabidulinEndSubmodule F₀ E₀ 1 k ≤
      Submodule.span F₀ (Set.range (traceEndPairs F₀ E₀ ξ₀ I))) :
    codeTensorRank (genGabidulinCode F E b 1 k) ≤ R := by
  let b₀ := Module.finBasis F₀ E₀
  have heq : codeTensorRank (genGabidulinCode F E b 1 k) =
      codeTensorRank (genGabidulinCode F₀ E₀ b₀ 1 k) :=
    codeTensorRank_genGabidulinCode_ringEquiv b b₀ hcard hdim 1 k
  rw [traceEndPairs_def] at hspan
  rw [← hI, heq, genGabidulinCode_def]
  exact codeTensorRank_map_toMatrix_le_of_span_traceRankOneEnd b₀ hspan

private lemma mod_four_coprime_cases {s : ℕ} (hs : Nat.Coprime s 4) :
    s % 4 = 1 ∨ s % 4 = 3 := by
  have hlt : s % 4 < 4 := Nat.mod_lt s (by decide)
  have h0 : s % 4 ≠ 0 := fun h ↦ by
    have hd := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h) dvd_rfl
    rw [hs.gcd_eq_one] at hd; omega
  have h2 : s % 4 ≠ 2 := fun h ↦ by
    have h2s : 2 ∣ s := ⟨2 * (s / 4) + 1, by omega⟩
    have hd := Nat.dvd_gcd h2s (by decide : 2 ∣ 4)
    rw [hs.gcd_eq_one] at hd; omega
  omega

private lemma codeTensorRank_gabidulin_four_le_of_witness {F₀ E₀ F E ι : Type*} [Field F₀]
    [Fintype F₀] [Field E₀] [Algebra F₀ E₀] [FiniteDimensional F₀ E₀] [Field F] [Fintype F]
    [Field E] [Algebra F E] [Fintype ι] [DecidableEq ι] (b : Module.Basis ι F E)
    (hcard : Fintype.card F = Fintype.card F₀) (hdim₀ : Module.finrank F₀ E₀ = 4)
    (hdim : Module.finrank F E = 4) {ξ₀ : E₀} {I : List (ℕ × ℕ)} {R s k : ℕ}
    (hs : Nat.Coprime s 4) (hI : I.length = R)
    (hspan : genGabidulinEndSubmodule F₀ E₀ 1 k ≤
      Submodule.span F₀ (Set.range (traceEndPairs F₀ E₀ ξ₀ I))) :
    codeTensorRank (genGabidulinCode F E b s k) ≤ R := by
  have h1 := codeTensorRank_le_of_witness b hcard (hdim.trans hdim₀.symm) hI hspan
  rcases mod_four_coprime_cases hs with hm | hm
  · rwa [← genGabidulinCode_mod_eq s k, hdim, hm]
  · rw [codeTensorRank_genGabidulinCode_sub b s k, hdim, hm]
    exact h1

private lemma mod_three_coprime_cases {s : ℕ} (hs : Nat.Coprime s 3) :
    s % 3 = 1 ∨ s % 3 = 2 := by
  have hlt : s % 3 < 3 := Nat.mod_lt s (by decide)
  have h0 : s % 3 ≠ 0 := fun h ↦ by
    have hd := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h) dvd_rfl
    rw [hs.gcd_eq_one] at hd; omega
  omega

private lemma codeTensorRank_gabidulin_three_le_of_witness {F₀ E₀ F E ι : Type*} [Field F₀]
    [Fintype F₀] [Field E₀] [Algebra F₀ E₀] [FiniteDimensional F₀ E₀] [Field F] [Fintype F]
    [Field E] [Algebra F E] [Fintype ι] [DecidableEq ι] (b : Module.Basis ι F E)
    (hcard : Fintype.card F = Fintype.card F₀) (hdim₀ : Module.finrank F₀ E₀ = 3)
    (hdim : Module.finrank F E = 3) {ξ₀ : E₀} {I : List (ℕ × ℕ)} {R s k : ℕ}
    (hs : Nat.Coprime s 3) (hI : I.length = R)
    (hspan : genGabidulinEndSubmodule F₀ E₀ 1 k ≤
      Submodule.span F₀ (Set.range (traceEndPairs F₀ E₀ ξ₀ I))) :
    codeTensorRank (genGabidulinCode F E b s k) ≤ R := by
  have h1 := codeTensorRank_le_of_witness b hcard (hdim.trans hdim₀.symm) hI hspan
  rcases mod_three_coprime_cases hs with hm | hm
  · rwa [← genGabidulinCode_mod_eq s k, hdim, hm]
  · rw [codeTensorRank_genGabidulinCode_sub b s k, hdim, hm]
    exact h1

private lemma isMTR_gabidulin_of_eq {F E ι : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι F E) {s k : ℕ} (hk1 : 1 ≤ k)
    (hkn : k ≤ Module.finrank F E) (hs : Nat.Coprime s (Module.finrank F E))
    (htrk : codeTensorRank (genGabidulinCode F E b s k) =
      k * Module.finrank F E + (Module.finrank F E - k)) :
    IsMTR (genGabidulinCode F E b s k) := by
  rw [isMTR_iff]
  refine ⟨genGabidulinCode_ne_bot hk1 hkn hs, ?_⟩
  rw [finrank_genGabidulinCode hkn hs, minRankDist_genGabidulinCode b hk1 hkn hs, htrk]
  omega

/-- Table 1 Row 1 (`n = 3, k = 2, q = 2`): `codeTensorRank = 7` and `IsMTR`. -/
theorem table_row1_n3_k2_q2 {F E ι : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    (hdim : Module.finrank F E = 3) (hq : Fintype.card F = 2)
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι F E) {s : ℕ} (hs : Nat.Coprime s 3) :
    codeTensorRank (genGabidulinCode F E b s 2) = 7 ∧ IsMTR (genGabidulinCode F E b s 2) := by
  have hhs : Nat.Coprime s (Module.finrank F E) := hdim ▸ hs
  have hge : 7 ≤ codeTensorRank (genGabidulinCode F E b s 2) := by
    have h := kruskal_codeTensorRank_genGabidulinCode b (s := s) (k := 2) (by decide) (by omega) hhs
    rw [hdim] at h; omega
  have hle := codeTensorRank_gabidulin_three_le_of_witness b
    (hq.trans (ZMod.card 2).symm) finrank_E2_3 hdim hs (rfl : row1I.length = 7) row1SpanWitness
  have htrk : codeTensorRank (genGabidulinCode F E b s 2) = 7 := le_antisymm hle hge
  exact ⟨htrk, isMTR_gabidulin_of_eq b (by decide) (by omega) hhs (by rw [htrk, hdim])⟩

/-- Table 1 Row 2 (`n = 4, k = 1, q = 4`): `7 ≤ codeTensorRank ≤ 8`. -/
theorem table_row2_n4_k1_q4 {F E ι : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    (hdim : Module.finrank F E = 4) (hq : Fintype.card F = 4)
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι F E) (s : ℕ) :
    7 ≤ codeTensorRank (genGabidulinCode F E b s 1) ∧
      codeTensorRank (genGabidulinCode F E b s 1) ≤ 8 := by
  rw [genGabidulinCode_one_indep_s b s 1]
  have hge := kruskal_codeTensorRank_genGabidulinCode b (s := 1) (k := 1) le_rfl (by omega)
    (Nat.coprime_one_left _)
  rw [hdim] at hge
  have hle := codeTensorRank_le_of_witness b (hq.trans card_F4.symm)
    (hdim.trans finrank_E4_4.symm) (rfl : row2I.length = 8) row2SpanWitness
  exact ⟨by omega, hle⟩

/-- Table 1 Row 3 (`n = 4, k = 1, q = 5`): `7 ≤ codeTensorRank ≤ 8`. -/
theorem table_row3_n4_k1_q5 {F E ι : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    (hdim : Module.finrank F E = 4) (hq : Fintype.card F = 5)
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι F E) (s : ℕ) :
    7 ≤ codeTensorRank (genGabidulinCode F E b s 1) ∧
      codeTensorRank (genGabidulinCode F E b s 1) ≤ 8 := by
  rw [genGabidulinCode_one_indep_s b s 1]
  have hge := kruskal_codeTensorRank_genGabidulinCode b (s := 1) (k := 1) le_rfl (by omega)
    (Nat.coprime_one_left _)
  rw [hdim] at hge
  have hle := codeTensorRank_le_of_witness b (hq.trans (ZMod.card 5).symm)
    (hdim.trans finrank_E5_4.symm) (rfl : row3I.length = 8) row3SpanWitness
  exact ⟨by omega, hle⟩

/-- Table 1 Row 4 (`n = 4, k = 2, q = 2`): `codeTensorRank = 12` and `¬ IsMTR`. -/
theorem table_row4_n4_k2_q2 {F E ι : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    (hdim : Module.finrank F E = 4) (hq : Fintype.card F = 2)
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι F E) {s : ℕ} (hs : Nat.Coprime s 4) :
    codeTensorRank (genGabidulinCode F E b s 2) = 12 ∧ ¬ IsMTR (genGabidulinCode F E b s 2) := by
  have hge := codeTensorRank_gabidulin_four_two_ge_twelve_of_card_two hdim hq b hs
  have hle := codeTensorRank_gabidulin_four_le_of_witness b (hq.trans (ZMod.card 2).symm)
    finrank_E2_4 hdim hs (rfl : row4I.length = 12) row4SpanWitness
  exact ⟨le_antisymm hle hge, not_isMTR_gabidulin_four_two hdim b hs⟩

/-- Table 1 Row 5 (`n = 4, k = 2, q = 3`): `codeTensorRank = 11` and `¬ IsMTR`. -/
theorem table_row5_n4_k2_q3 {F E ι : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    (hdim : Module.finrank F E = 4) (hq : Fintype.card F = 3)
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι F E) {s : ℕ} (hs : Nat.Coprime s 4) :
    codeTensorRank (genGabidulinCode F E b s 2) = 11 ∧ ¬ IsMTR (genGabidulinCode F E b s 2) := by
  have hge := codeTensorRank_gabidulin_four_two_ge_eleven hdim b hs
  have hle := codeTensorRank_gabidulin_four_le_of_witness b (hq.trans (ZMod.card 3).symm)
    finrank_E3_4 hdim hs (rfl : row5I.length = 11) row5SpanWitness
  exact ⟨le_antisymm hle hge, not_isMTR_gabidulin_four_two hdim b hs⟩

/-- Table 1 Row 6 (`n = 4, k = 2, q = 4`): `codeTensorRank = 11` and `¬ IsMTR`. -/
theorem table_row6_n4_k2_q4 {F E ι : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    (hdim : Module.finrank F E = 4) (hq : Fintype.card F = 4)
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι F E) {s : ℕ} (hs : Nat.Coprime s 4) :
    codeTensorRank (genGabidulinCode F E b s 2) = 11 ∧ ¬ IsMTR (genGabidulinCode F E b s 2) := by
  have hge := codeTensorRank_gabidulin_four_two_ge_eleven hdim b hs
  have hle := codeTensorRank_gabidulin_four_le_of_witness b (hq.trans card_F4.symm)
    finrank_E4_4 hdim hs (rfl : row6I.length = 11) row6SpanWitness
  exact ⟨le_antisymm hle hge, not_isMTR_gabidulin_four_two hdim b hs⟩

/-- Table 1 Row 7 (`n = 4, k = 3, q = 2`): `codeTensorRank = 13` and `IsMTR`. -/
theorem table_row7_n4_k3_q2 {F E ι : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    (hdim : Module.finrank F E = 4) (hq : Fintype.card F = 2)
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι F E) {s : ℕ} (hs : Nat.Coprime s 4) :
    codeTensorRank (genGabidulinCode F E b s 3) = 13 ∧ IsMTR (genGabidulinCode F E b s 3) := by
  have hhs : Nat.Coprime s (Module.finrank F E) := hdim ▸ hs
  have hge : 13 ≤ codeTensorRank (genGabidulinCode F E b s 3) := by
    have h := kruskal_codeTensorRank_genGabidulinCode b (s := s) (k := 3) (by decide) (by omega) hhs
    rw [hdim] at h; omega
  have hle := codeTensorRank_gabidulin_four_le_of_witness b (hq.trans (ZMod.card 2).symm)
    finrank_E2_4 hdim hs (rfl : row7I.length = 13) row7SpanWitness
  have htrk : codeTensorRank (genGabidulinCode F E b s 3) = 13 := le_antisymm hle hge
  exact ⟨htrk, isMTR_gabidulin_of_eq b (by decide) (by omega) hhs (by rw [htrk, hdim])⟩

/-- Table 1 Row 8 (`n = 4, k = 3, q = 3`): `codeTensorRank = 13` and `IsMTR`. -/
theorem table_row8_n4_k3_q3 {F E ι : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    (hdim : Module.finrank F E = 4) (hq : Fintype.card F = 3)
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι F E) {s : ℕ} (hs : Nat.Coprime s 4) :
    codeTensorRank (genGabidulinCode F E b s 3) = 13 ∧ IsMTR (genGabidulinCode F E b s 3) := by
  have hhs : Nat.Coprime s (Module.finrank F E) := hdim ▸ hs
  have hge : 13 ≤ codeTensorRank (genGabidulinCode F E b s 3) := by
    have h := kruskal_codeTensorRank_genGabidulinCode b (s := s) (k := 3) (by decide) (by omega) hhs
    rw [hdim] at h; omega
  have hle := codeTensorRank_gabidulin_four_le_of_witness b (hq.trans (ZMod.card 3).symm)
    finrank_E3_4 hdim hs (rfl : row8I.length = 13) row8SpanWitness
  have htrk : codeTensorRank (genGabidulinCode F E b s 3) = 13 := le_antisymm hle hge
  exact ⟨htrk, isMTR_gabidulin_of_eq b (by decide) (by omega) hhs (by rw [htrk, hdim])⟩

end Table1Results

/-! ### 3. Remark 5.2: Multiple Perfect Bases and Non-Identifiability -/

section NonIdentifiability

private lemma exists_vecMulVec_of_rank_one_sf {K : Type*} [Field K] {ι₁ ι₂ : Type*}
    [Fintype ι₂] {A : Matrix ι₁ ι₂ K} (hA : A.rank = 1) :
    ∃ v : ι₁ → K, ∃ w : ι₂ → K, A = Matrix.vecMulVec v w := by
  obtain ⟨L, R, hmul⟩ := Matrix.exists_eq_mul_fin_rank A
  let e : Fin 1 ≃ Fin A.rank := finCongr hA.symm
  refine ⟨fun i ↦ L i (e 0), fun j ↦ R (e 0) j, Matrix.ext fun i j ↦ ?_⟩
  rw [congrFun (congrFun hmul i) j, Matrix.mul_apply, ← e.sum_comp, Fin.sum_univ_one,
    Matrix.vecMulVec_apply]

private lemma rank_traceEndPairs_eq_one {F E ι : Type*} [Field F] [Finite F] [Field E]
    [Algebra F E] [Fintype ι] [DecidableEq ι] (b : Module.Basis ι F E) {ξ : E} (hξ : ξ ≠ 0)
    (I : List (ℕ × ℕ)) (r : Fin I.length) :
    (LinearMap.toMatrix b b (traceEndPairs F E ξ I r)).rank = 1 := by
  rw [traceEndPairs_apply, rank_toMatrix_traceRankOneEnd_eq_one]
  exact ⟨pow_ne_zero _ hξ, pow_ne_zero _ hξ⟩

private lemma exists_pure_decomp_of_traceEndPairs {F E : Type} [Field F] [Fintype F] [Field E]
    [Algebra F E] {ι₀ ι : Type} [Fintype ι₀] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι F E) {k : ℕ} {ξ : E} (hξ : ξ ≠ 0) {I : List (ℕ × ℕ)}
    (hspan : genGabidulinEndSubmodule F E 1 k ≤
      Submodule.span F (Set.range (traceEndPairs F E ξ I)))
    {X : ι₀ → Matrix ι ι F} (hX : IsGeneratorTensor (genGabidulinCode F E b 1 k) X) :
    ∃ (u : Fin I.length → ι₀ → F) (v w : Fin I.length → ι → F),
      (∀ r : Fin I.length, Matrix.vecMulVec (v r) (w r) =
        LinearMap.toMatrix b b (traceEndPairs F E ξ I r)) ∧
      (threeTensorSliceEquiv F ι₀ ι ι).symm X =
        ∑ r : Fin I.length, pureThreeTensor F (u r) (v r) (w r) := by
  let e : (E →ₗ[F] E) ≃ₗ[F] Matrix ι ι F := LinearMap.toMatrix b b
  let A : Fin I.length → Matrix ι ι F := fun r ↦ e (traceEndPairs F E ξ I r)
  have hArank : ∀ r, (A r).rank = 1 := fun r ↦ rank_traceEndPairs_eq_one b hξ I r
  choose v w hvw using fun r ↦ exists_vecMulVec_of_rank_one_sf (hArank r)
  have hC_span : genGabidulinCode F E b 1 k ≤ Submodule.span F (Set.range A) := by
    rw [genGabidulinCode_def]
    rintro _ ⟨f, hf, rfl⟩
    have hmem := Submodule.mem_map_of_mem (f := e.toLinearMap) (hspan hf)
    rwa [Submodule.map_span, ← Set.range_comp] at hmem
  have hX_sum : ∀ l : ι₀, ∃ c : Fin I.length → F, ∑ r : Fin I.length, c r • A r = X l := by
    intro l
    have hl : X l ∈ Submodule.span F (Set.range A) := by
      apply hC_span
      rw [← (isGeneratorTensor_iff.mp hX).2]
      exact slice_mem_firstSliceSpace X l
    exact (Submodule.mem_span_range_iff_exists_fun F).mp hl
  choose c hc using hX_sum
  refine ⟨fun r l ↦ c l r, v, w, fun r ↦ (hvw r).symm, ?_⟩
  apply (threeTensorSliceEquiv F ι₀ ι ι).injective
  ext l i j
  simp only [LinearEquiv.apply_symm_apply, map_sum, Finset.sum_apply,
    threeTensorSliceEquiv_pureThreeTensor, Matrix.sum_apply, Matrix.smul_apply]
  have hsum_ij := congrFun (congrFun (hc l).symm i) j
  simp only [Matrix.sum_apply, Matrix.smul_apply] at hsum_ij
  simpa only [← hvw] using hsum_ij

private lemma pureThreeTensor_ne_zero_of_minimal_sum {F : Type} [Field F]
    {ι₀ ι : Type} [Fintype ι₀] [Fintype ι] {X : ι₀ → Matrix ι ι F} {R : ℕ}
    (hmin : sliceTensorRank F X = R) {u : Fin R → ι₀ → F} {v w : Fin R → ι → F}
    (hsum : (threeTensorSliceEquiv F ι₀ ι ι).symm X =
      ∑ r : Fin R, pureThreeTensor F (u r) (v r) (w r)) (r₀ : Fin R) :
    pureThreeTensor F (u r₀) (v r₀) (w r₀) ≠ 0 := by
  intro hz
  rcases R with _ | m
  · exact r₀.elim0
  · let u' : Fin m → ι₀ → F := fun j ↦ u (r₀.succAbove j)
    let v' : Fin m → ι → F := fun j ↦ v (r₀.succAbove j)
    let w' : Fin m → ι → F := fun j ↦ w (r₀.succAbove j)
    have hsplit := Fin.sum_univ_succAbove (fun r ↦ pureThreeTensor F (u r) (v r) (w r)) r₀
    rw [hz, zero_add] at hsplit
    have hsum' : (threeTensorSliceEquiv F ι₀ ι ι).symm X =
        ∑ j : Fin m, pureThreeTensor F (u' j) (v' j) (w' j) := hsum.trans hsplit
    have hle : sliceTensorRank F X ≤ m := by
      refine sliceTensorRank_le_iff.mpr ⟨u', v', w', fun l ↦ ?_⟩
      have hcongr := congrFun (congrArg (threeTensorSliceEquiv F ι₀ ι ι) hsum') l
      simp only [LinearEquiv.apply_symm_apply, map_sum, Finset.sum_apply,
        threeTensorSliceEquiv_pureThreeTensor] at hcongr
      exact hcongr
    omega

private lemma pureThreeTensor_disjoint_of_minimal_traceEndPairs {F E : Type} [Field F] [Fintype F]
    [Field E] [Algebra F E] {ι₀ ι : Type} [Fintype ι₀] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι F E) {k R : ℕ} {ξ : E} (hξ : ξ ≠ 0) {I₁ I₂ : List (ℕ × ℕ)}
    {X : ι₀ → Matrix ι ι F} (hX : IsGeneratorTensor (genGabidulinCode F E b 1 k) X)
    (hspan₁ : genGabidulinEndSubmodule F E 1 k ≤
      Submodule.span F (Set.range (traceEndPairs F E ξ I₁)))
    (hspan₂ : genGabidulinEndSubmodule F E 1 k ≤
      Submodule.span F (Set.range (traceEndPairs F E ξ I₂)))
    (hI₁ : I₁.length = R) (hI₂ : I₂.length = R)
    (htrk : codeTensorRank (genGabidulinCode F E b 1 k) = R)
    (hdisj : ∀ (r₁ : Fin I₁.length) (r₂ : Fin I₂.length) (c : F),
      traceEndPairs F E ξ I₁ r₁ ≠ c • traceEndPairs F E ξ I₂ r₂) :
    ∃ (u₁ u₂ : Fin R → ι₀ → F) (v₁ w₁ v₂ w₂ : Fin R → ι → F),
      (threeTensorSliceEquiv F ι₀ ι ι).symm X =
        ∑ r : Fin R, pureThreeTensor F (u₁ r) (v₁ r) (w₁ r) ∧
      (threeTensorSliceEquiv F ι₀ ι ι).symm X =
        ∑ r : Fin R, pureThreeTensor F (u₂ r) (v₂ r) (w₂ r) ∧
      (∀ r : Fin R, pureThreeTensor F (u₁ r) (v₁ r) (w₁ r) ≠ 0) ∧
      (∀ r : Fin R, pureThreeTensor F (u₂ r) (v₂ r) (w₂ r) ≠ 0) ∧
      (∀ (r₁ r₂ : Fin R) (c : F),
        pureThreeTensor F (u₁ r₁) (v₁ r₁) (w₁ r₁) ≠
          c • pureThreeTensor F (u₂ r₂) (v₂ r₂) (w₂ r₂)) := by
  obtain ⟨u₁, v₁, w₁, hvw₁, hsum₁⟩ :=
    exists_pure_decomp_of_traceEndPairs b hξ hspan₁ hX
  obtain ⟨u₂, v₂, w₂, hvw₂, hsum₂⟩ :=
    exists_pure_decomp_of_traceEndPairs b hξ hspan₂ hX
  have hslice_rank : sliceTensorRank F X = codeTensorRank (genGabidulinCode F E b 1 k) :=
    sliceTensorRank_eq_codeTensorRank hX
  have hnz₁ : ∀ r, pureThreeTensor F (u₁ r) (v₁ r) (w₁ r) ≠ 0 :=
    pureThreeTensor_ne_zero_of_minimal_sum (hslice_rank.trans (htrk.trans hI₁.symm)) hsum₁
  have hnz₂ : ∀ r, pureThreeTensor F (u₂ r) (v₂ r) (w₂ r) ≠ 0 :=
    pureThreeTensor_ne_zero_of_minimal_sum (hslice_rank.trans (htrk.trans hI₂.symm)) hsum₂
  let e₁ : Fin R ≃ Fin I₁.length := finCongr hI₁.symm
  let e₂ : Fin R ≃ Fin I₂.length := finCongr hI₂.symm
  refine ⟨fun r ↦ u₁ (e₁ r), fun r ↦ u₂ (e₂ r), fun r ↦ v₁ (e₁ r), fun r ↦ w₁ (e₁ r),
    fun r ↦ v₂ (e₂ r), fun r ↦ w₂ (e₂ r), ?_, ?_, fun r ↦ hnz₁ (e₁ r), fun r ↦ hnz₂ (e₂ r),
    fun r₁ r₂ c hprop ↦ ?_⟩
  · rw [hsum₁]; exact (Equiv.sum_comp e₁ (fun r ↦ pureThreeTensor F (u₁ r) (v₁ r) (w₁ r))).symm
  · rw [hsum₂]; exact (Equiv.sum_comp e₂ (fun r ↦ pureThreeTensor F (u₂ r) (v₂ r) (w₂ r))).symm
  · have hu₁_ne : ∃ l₀ : ι₀, u₁ (e₁ r₁) l₀ ≠ 0 := by
      by_contra! hall
      apply hnz₁ (e₁ r₁)
      apply (threeTensorSliceEquiv F ι₀ ι ι).injective
      ext l i j
      simp [hall l]
    rcases hu₁_ne with ⟨l₀, hl₀⟩
    have hslice := congrFun (congrArg (threeTensorSliceEquiv F ι₀ ι ι) hprop) l₀
    simp only [map_smul, Pi.smul_apply, threeTensorSliceEquiv_pureThreeTensor, hvw₁, hvw₂]
      at hslice
    let e : (E →ₗ[F] E) ≃ₗ[F] Matrix ι ι F := LinearMap.toMatrix b b
    have he_eq : e (traceEndPairs F E ξ I₁ (e₁ r₁)) =
        ((u₁ (e₁ r₁) l₀)⁻¹ * c * u₂ (e₂ r₂) l₀) • e (traceEndPairs F E ξ I₂ (e₂ r₂)) := by
      have hscaled := congrArg (fun M : Matrix ι ι F ↦ (u₁ (e₁ r₁) l₀)⁻¹ • M) hslice
      rw [smul_smul, inv_mul_cancel₀ hl₀, one_smul, smul_smul, smul_smul] at hscaled
      simpa [e, mul_assoc] using hscaled
    have htr_eq : traceEndPairs F E ξ I₁ (e₁ r₁) =
        ((u₁ (e₁ r₁) l₀)⁻¹ * c * u₂ (e₂ r₂) l₀) • traceEndPairs F E ξ I₂ (e₂ r₂) := by
      apply e.injective
      rw [map_smul]
      exact he_eq
    exact hdisj (e₁ r₁) (e₂ r₂) _ htr_eq

/-- For every exact-rank code in Table 1 (Rows 1, 4, 5, 6, 7, and 8), every generator tensor `X`
admits two optimal pure-tensor decompositions whose sets of nonzero pure tensors are completely
disjoint up to nonzero scaling, proving non-identifiability (Remark 5.2, `main.tex:532–534`). -/
theorem remark_nonidentifiable_exact_rows :
    (∀ (b : Module.Basis (Fin 3) (ZMod 2) E2_3) {ι₀ : Type} [Fintype ι₀]
        (X : ι₀ → Matrix (Fin 3) (Fin 3) (ZMod 2)),
      IsGeneratorTensor (genGabidulinCode (ZMod 2) E2_3 b 1 2) X →
      ∃ (u₁ u₂ : Fin 7 → ι₀ → ZMod 2) (v₁ w₁ v₂ w₂ : Fin 7 → Fin 3 → ZMod 2),
        (threeTensorSliceEquiv (ZMod 2) ι₀ (Fin 3) (Fin 3)).symm X =
          ∑ r : Fin 7, pureThreeTensor (ZMod 2) (u₁ r) (v₁ r) (w₁ r) ∧
        (threeTensorSliceEquiv (ZMod 2) ι₀ (Fin 3) (Fin 3)).symm X =
          ∑ r : Fin 7, pureThreeTensor (ZMod 2) (u₂ r) (v₂ r) (w₂ r) ∧
        (∀ r, pureThreeTensor (ZMod 2) (u₁ r) (v₁ r) (w₁ r) ≠ 0) ∧
        (∀ r, pureThreeTensor (ZMod 2) (u₂ r) (v₂ r) (w₂ r) ≠ 0) ∧
        (∀ r₁ r₂ (c : ZMod 2),
          pureThreeTensor (ZMod 2) (u₁ r₁) (v₁ r₁) (w₁ r₁) ≠
            c • pureThreeTensor (ZMod 2) (u₂ r₂) (v₂ r₂) (w₂ r₂))) ∧
    (∀ (b : Module.Basis (Fin 4) (ZMod 2) E2_4) {ι₀ : Type} [Fintype ι₀]
        (X : ι₀ → Matrix (Fin 4) (Fin 4) (ZMod 2)),
      IsGeneratorTensor (genGabidulinCode (ZMod 2) E2_4 b 1 2) X →
      ∃ (u₁ u₂ : Fin 12 → ι₀ → ZMod 2) (v₁ w₁ v₂ w₂ : Fin 12 → Fin 4 → ZMod 2),
        (threeTensorSliceEquiv (ZMod 2) ι₀ (Fin 4) (Fin 4)).symm X =
          ∑ r : Fin 12, pureThreeTensor (ZMod 2) (u₁ r) (v₁ r) (w₁ r) ∧
        (threeTensorSliceEquiv (ZMod 2) ι₀ (Fin 4) (Fin 4)).symm X =
          ∑ r : Fin 12, pureThreeTensor (ZMod 2) (u₂ r) (v₂ r) (w₂ r) ∧
        (∀ r, pureThreeTensor (ZMod 2) (u₁ r) (v₁ r) (w₁ r) ≠ 0) ∧
        (∀ r, pureThreeTensor (ZMod 2) (u₂ r) (v₂ r) (w₂ r) ≠ 0) ∧
        (∀ r₁ r₂ (c : ZMod 2),
          pureThreeTensor (ZMod 2) (u₁ r₁) (v₁ r₁) (w₁ r₁) ≠
            c • pureThreeTensor (ZMod 2) (u₂ r₂) (v₂ r₂) (w₂ r₂))) ∧
    (∀ (b : Module.Basis (Fin 4) (ZMod 3) E3_4) {ι₀ : Type} [Fintype ι₀]
        (X : ι₀ → Matrix (Fin 4) (Fin 4) (ZMod 3)),
      IsGeneratorTensor (genGabidulinCode (ZMod 3) E3_4 b 1 2) X →
      ∃ (u₁ u₂ : Fin 11 → ι₀ → ZMod 3) (v₁ w₁ v₂ w₂ : Fin 11 → Fin 4 → ZMod 3),
        (threeTensorSliceEquiv (ZMod 3) ι₀ (Fin 4) (Fin 4)).symm X =
          ∑ r : Fin 11, pureThreeTensor (ZMod 3) (u₁ r) (v₁ r) (w₁ r) ∧
        (threeTensorSliceEquiv (ZMod 3) ι₀ (Fin 4) (Fin 4)).symm X =
          ∑ r : Fin 11, pureThreeTensor (ZMod 3) (u₂ r) (v₂ r) (w₂ r) ∧
        (∀ r, pureThreeTensor (ZMod 3) (u₁ r) (v₁ r) (w₁ r) ≠ 0) ∧
        (∀ r, pureThreeTensor (ZMod 3) (u₂ r) (v₂ r) (w₂ r) ≠ 0) ∧
        (∀ r₁ r₂ (c : ZMod 3),
          pureThreeTensor (ZMod 3) (u₁ r₁) (v₁ r₁) (w₁ r₁) ≠
            c • pureThreeTensor (ZMod 3) (u₂ r₂) (v₂ r₂) (w₂ r₂))) ∧
    (∀ (b : Module.Basis (Fin 4) F4 E4_4) {ι₀ : Type} [Fintype ι₀]
        (X : ι₀ → Matrix (Fin 4) (Fin 4) F4),
      IsGeneratorTensor (genGabidulinCode F4 E4_4 b 1 2) X →
      ∃ (u₁ u₂ : Fin 11 → ι₀ → F4) (v₁ w₁ v₂ w₂ : Fin 11 → Fin 4 → F4),
        (threeTensorSliceEquiv F4 ι₀ (Fin 4) (Fin 4)).symm X =
          ∑ r : Fin 11, pureThreeTensor F4 (u₁ r) (v₁ r) (w₁ r) ∧
        (threeTensorSliceEquiv F4 ι₀ (Fin 4) (Fin 4)).symm X =
          ∑ r : Fin 11, pureThreeTensor F4 (u₂ r) (v₂ r) (w₂ r) ∧
        (∀ r, pureThreeTensor F4 (u₁ r) (v₁ r) (w₁ r) ≠ 0) ∧
        (∀ r, pureThreeTensor F4 (u₂ r) (v₂ r) (w₂ r) ≠ 0) ∧
        (∀ r₁ r₂ (c : F4),
          pureThreeTensor F4 (u₁ r₁) (v₁ r₁) (w₁ r₁) ≠
            c • pureThreeTensor F4 (u₂ r₂) (v₂ r₂) (w₂ r₂))) ∧
    (∀ (b : Module.Basis (Fin 4) (ZMod 2) E2_4) {ι₀ : Type} [Fintype ι₀]
        (X : ι₀ → Matrix (Fin 4) (Fin 4) (ZMod 2)),
      IsGeneratorTensor (genGabidulinCode (ZMod 2) E2_4 b 1 3) X →
      ∃ (u₁ u₂ : Fin 13 → ι₀ → ZMod 2) (v₁ w₁ v₂ w₂ : Fin 13 → Fin 4 → ZMod 2),
        (threeTensorSliceEquiv (ZMod 2) ι₀ (Fin 4) (Fin 4)).symm X =
          ∑ r : Fin 13, pureThreeTensor (ZMod 2) (u₁ r) (v₁ r) (w₁ r) ∧
        (threeTensorSliceEquiv (ZMod 2) ι₀ (Fin 4) (Fin 4)).symm X =
          ∑ r : Fin 13, pureThreeTensor (ZMod 2) (u₂ r) (v₂ r) (w₂ r) ∧
        (∀ r, pureThreeTensor (ZMod 2) (u₁ r) (v₁ r) (w₁ r) ≠ 0) ∧
        (∀ r, pureThreeTensor (ZMod 2) (u₂ r) (v₂ r) (w₂ r) ≠ 0) ∧
        (∀ r₁ r₂ (c : ZMod 2),
          pureThreeTensor (ZMod 2) (u₁ r₁) (v₁ r₁) (w₁ r₁) ≠
            c • pureThreeTensor (ZMod 2) (u₂ r₂) (v₂ r₂) (w₂ r₂))) ∧
    (∀ (b : Module.Basis (Fin 4) (ZMod 3) E3_4) {ι₀ : Type} [Fintype ι₀]
        (X : ι₀ → Matrix (Fin 4) (Fin 4) (ZMod 3)),
      IsGeneratorTensor (genGabidulinCode (ZMod 3) E3_4 b 1 3) X →
      ∃ (u₁ u₂ : Fin 13 → ι₀ → ZMod 3) (v₁ w₁ v₂ w₂ : Fin 13 → Fin 4 → ZMod 3),
        (threeTensorSliceEquiv (ZMod 3) ι₀ (Fin 4) (Fin 4)).symm X =
          ∑ r : Fin 13, pureThreeTensor (ZMod 3) (u₁ r) (v₁ r) (w₁ r) ∧
        (threeTensorSliceEquiv (ZMod 3) ι₀ (Fin 4) (Fin 4)).symm X =
          ∑ r : Fin 13, pureThreeTensor (ZMod 3) (u₂ r) (v₂ r) (w₂ r) ∧
        (∀ r, pureThreeTensor (ZMod 3) (u₁ r) (v₁ r) (w₁ r) ≠ 0) ∧
        (∀ r, pureThreeTensor (ZMod 3) (u₂ r) (v₂ r) (w₂ r) ≠ 0) ∧
        (∀ r₁ r₂ (c : ZMod 3),
          pureThreeTensor (ZMod 3) (u₁ r₁) (v₁ r₁) (w₁ r₁) ≠
            c • pureThreeTensor (ZMod 3) (u₂ r₂) (v₂ r₂) (w₂ r₂))) := by
  refine ⟨fun b ι₀ _ X hX ↦ ?_, fun b ι₀ _ X hX ↦ ?_, fun b ι₀ _ X hX ↦ ?_,
    fun b ι₀ _ X hX ↦ ?_, fun b ι₀ _ X hX ↦ ?_, fun b ι₀ _ X hX ↦ ?_⟩
  · have h1 := (table_row1_n3_k2_q2 finrank_E2_3 (ZMod.card 2) b (Nat.coprime_one_left 3)).1
    exact pureThreeTensor_disjoint_of_minimal_traceEndPairs b xi2_3_ne_zero hX row1SpanWitness
      row1ShiftSpanWitness rfl (by decide) h1 row1ShiftNonProp
  · have h4 := (table_row4_n4_k2_q2 finrank_E2_4 (ZMod.card 2) b (Nat.coprime_one_left 4)).1
    exact pureThreeTensor_disjoint_of_minimal_traceEndPairs b xi2_4_ne_zero hX row4SpanWitness
      row4ShiftSpanWitness rfl (by decide) h4 row4ShiftNonProp
  · have h5 := (table_row5_n4_k2_q3 finrank_E3_4 (ZMod.card 3) b (Nat.coprime_one_left 4)).1
    exact pureThreeTensor_disjoint_of_minimal_traceEndPairs b xi3_4_ne_zero hX row5SpanWitness
      row5ShiftSpanWitness rfl (by decide) h5 row5ShiftNonProp
  · have h6 := (table_row6_n4_k2_q4 finrank_E4_4 card_F4 b (Nat.coprime_one_left 4)).1
    exact pureThreeTensor_disjoint_of_minimal_traceEndPairs b xi4_4_ne_zero hX row6SpanWitness
      row6ShiftSpanWitness rfl (by decide) h6 row6ShiftNonProp
  · have h7 := (table_row7_n4_k3_q2 finrank_E2_4 (ZMod.card 2) b (Nat.coprime_one_left 4)).1
    exact pureThreeTensor_disjoint_of_minimal_traceEndPairs b xi2_4_ne_zero hX row7SpanWitness
      row7ShiftSpanWitness rfl (by decide) h7 row7ShiftNonProp
  · have h8 := (table_row8_n4_k3_q3 finrank_E3_4 (ZMod.card 3) b (Nat.coprime_one_left 4)).1
    exact pureThreeTensor_disjoint_of_minimal_traceEndPairs b xi3_4_ne_zero hX row8SpanWitness
      row8ShiftSpanWitness rfl (by decide) h8 row8ShiftNonProp

/-- For Table 1 Rows 2 and 3 ($n = 4, k = 1, q \in \{4, 5\}$), every generator tensor `X` admits two
projectively disjoint 8-term pure-tensor decompositions spanning the code. -/
theorem remark_disjoint_decomps_rows_two_three :
    (∀ (b : Module.Basis (Fin 4) F4 E4_4) {ι₀ : Type} [Fintype ι₀]
        (X : ι₀ → Matrix (Fin 4) (Fin 4) F4),
      IsGeneratorTensor (genGabidulinCode F4 E4_4 b 1 1) X →
      ∃ (u₁ u₂ : Fin 8 → ι₀ → F4) (v₁ w₁ v₂ w₂ : Fin 8 → Fin 4 → F4),
        (threeTensorSliceEquiv F4 ι₀ (Fin 4) (Fin 4)).symm X =
          ∑ r : Fin 8, pureThreeTensor F4 (u₁ r) (v₁ r) (w₁ r) ∧
        (threeTensorSliceEquiv F4 ι₀ (Fin 4) (Fin 4)).symm X =
          ∑ r : Fin 8, pureThreeTensor F4 (u₂ r) (v₂ r) (w₂ r) ∧
        (∀ r₁ r₂, (Matrix.vecMulVec (v₁ r₁) (w₁ r₁)).rank = 1 ∧
          (Matrix.vecMulVec (v₂ r₂) (w₂ r₂)).rank = 1 ∧
          ∀ c : F4, Matrix.vecMulVec (v₁ r₁) (w₁ r₁) ≠ c • Matrix.vecMulVec (v₂ r₂) (w₂ r₂))) ∧
    (∀ (b : Module.Basis (Fin 4) (ZMod 5) E5_4) {ι₀ : Type} [Fintype ι₀]
        (X : ι₀ → Matrix (Fin 4) (Fin 4) (ZMod 5)),
      IsGeneratorTensor (genGabidulinCode (ZMod 5) E5_4 b 1 1) X →
      ∃ (u₁ u₂ : Fin 8 → ι₀ → ZMod 5) (v₁ w₁ v₂ w₂ : Fin 8 → Fin 4 → ZMod 5),
        (threeTensorSliceEquiv (ZMod 5) ι₀ (Fin 4) (Fin 4)).symm X =
          ∑ r : Fin 8, pureThreeTensor (ZMod 5) (u₁ r) (v₁ r) (w₁ r) ∧
        (threeTensorSliceEquiv (ZMod 5) ι₀ (Fin 4) (Fin 4)).symm X =
          ∑ r : Fin 8, pureThreeTensor (ZMod 5) (u₂ r) (v₂ r) (w₂ r) ∧
        (∀ r₁ r₂, (Matrix.vecMulVec (v₁ r₁) (w₁ r₁)).rank = 1 ∧
          (Matrix.vecMulVec (v₂ r₂) (w₂ r₂)).rank = 1 ∧
          ∀ c : ZMod 5, Matrix.vecMulVec (v₁ r₁) (w₁ r₁) ≠
            c • Matrix.vecMulVec (v₂ r₂) (w₂ r₂))) := by
  refine ⟨fun b ι₀ _ X hX ↦ ?_, fun b ι₀ _ X hX ↦ ?_⟩
  · obtain ⟨u₁, v₁, w₁, hvw₁, hsum₁⟩ :=
      exists_pure_decomp_of_traceEndPairs b xi4_4_ne_zero row2SpanWitness hX
    obtain ⟨u₂, v₂, w₂, hvw₂, hsum₂⟩ :=
      exists_pure_decomp_of_traceEndPairs b xi4_4_ne_zero row2ShiftSpanWitness hX
    refine ⟨u₁, u₂, v₁, w₁, v₂, w₂, hsum₁, hsum₂, fun r₁ r₂ ↦ ?_⟩
    refine ⟨(hvw₁ r₁).symm ▸ rank_traceEndPairs_eq_one b xi4_4_ne_zero row2I r₁,
      (hvw₂ r₂).symm ▸ rank_traceEndPairs_eq_one b xi4_4_ne_zero (shiftPairs 255 row2I) r₂,
      fun c heq ↦ ?_⟩
    rw [hvw₁ r₁, hvw₂ r₂, ← map_smul] at heq
    exact row2ShiftNonProp r₁ r₂ c ((LinearMap.toMatrix b b).injective heq)
  · obtain ⟨u₁, v₁, w₁, hvw₁, hsum₁⟩ :=
      exists_pure_decomp_of_traceEndPairs b xi5_4_ne_zero row3SpanWitness hX
    obtain ⟨u₂, v₂, w₂, hvw₂, hsum₂⟩ :=
      exists_pure_decomp_of_traceEndPairs b xi5_4_ne_zero row3ShiftSpanWitness hX
    refine ⟨u₁, u₂, v₁, w₁, v₂, w₂, hsum₁, hsum₂, fun r₁ r₂ ↦ ?_⟩
    refine ⟨(hvw₁ r₁).symm ▸ rank_traceEndPairs_eq_one b xi5_4_ne_zero row3I r₁,
      (hvw₂ r₂).symm ▸ rank_traceEndPairs_eq_one b xi5_4_ne_zero (shiftPairs 624 row3I) r₂,
      fun c heq ↦ ?_⟩
    rw [hvw₁ r₁, hvw₂ r₂, ← map_smul] at heq
    exact row3ShiftNonProp r₁ r₂ c ((LinearMap.toMatrix b b).injective heq)

end NonIdentifiability

end Papers.arxiv_2201_08242
