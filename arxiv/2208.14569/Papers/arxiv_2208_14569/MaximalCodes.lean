module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shu Liu, Liming Ma, Ting-Yi Wu, Chaoping
   Xing, "A New Construction of Nonlinear Codes via Algebraic Function Fields",
   arXiv:2208.14569, https://arxiv.org/abs/2208.14569, DOI:
   https://doi.org/10.1109/tit.2023.3280345. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_14569.MaximalFields

/-!
# Nonlinear Codes via Maximal Function Fields: Comparisons (`arXiv:2208.14569`)

Formalization of Subsections 5.1--5.2 (`\label{prop:5.1}` and `\label{prop:5.2}`, compiled lines
715--755) of Shu Liu, Liming Ma, Ting-Yi Wu, and Chaoping Xing, *A new construction of nonlinear
codes via algebraic function fields* (`arXiv:2208.14569v1`), inside `namespace
Papers.arxiv_2208_14569` under standard Lean axioms (`MaximalFields.lean` and
`MaximalExamples.lean` cover the Section 5 setup and Subsection 5.3 examples).

## Source correspondence

* Subsection 5.1 (`\label{prop:5.1}`, lines 715--729): `exists_code_of_le_closedPointCount_gt_pow`,
  `exists_code_maximal_gt_pow`, `exists_code_maximal_gt_goppa_alphabetExtension`,
  `exists_code_maximal_gt_goppaSubcode_alphabetExtension`.
* Subsection 5.2 (`\label{prop:5.2}`, lines 732--754): `maximal_prop5_2_ineq_iff`,
  `exists_code_of_le_closedPointCount_gt_alphabetRestriction`,
  `exists_code_maximal_gt_alphabetRestriction`,
  `exists_code_maximal_gt_alphabetRestriction_of_code`.
* Non-vacuity and sharpness witnesses: `exists_code_maximal_ratFunc_zmod_five_witness`,
  `exists_maximal_elliptic_galoisField_nine`, `exists_code_maximal_elliptic_nine_witness`,
  `not_isMaximalFunctionField_curveX3SubX_zmod_three`.
-/

public section

namespace Papers.arxiv_2208_14569

open scoped BigOperators
open Polynomial TauCeti Coding FunctionField
open TauCeti.AlgebraicGeometry

/-! ### 1. Subsection 5.1 (`\label{prop:5.1}`): comparison with alphabet extension -/

section Prop5_1

private lemma exists_goppaCode_of_degree_sub
    {k F : Type*} [Field k] [Finite k] [DecidableEq k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {n d : ℕ} (hn_high : n ≤ closedPointCount k F 1) (hd_low : 1 ≤ d) (hd_le : d ≤ n)
    (hd_high : d + genus k F ≤ n) :
    ∃ (P : Fin n → Place k F) (hP : ∀ i, (P i).degree = 1) (G : Divisor k F)
      (hG : ∀ i, G.coeff (P i) = 0),
      Function.Injective P ∧
      Divisor.degree G = ((n - d : ℕ) : ℤ) ∧
      n - genus k F + 1 - d ≤ Module.finrank k (Divisor.goppaEvalCode hP hG) ∧
      (2 * (genus k F : ℤ) - 1 ≤ (n : ℤ) - d →
        Module.finrank k (Divisor.goppaEvalCode hP hG) = n - genus k F + 1 - d) ∧
      Divisor.goppaEvalCode hP hG ≠ ⊥ ∧
      d ≤ (Divisor.goppaEvalCode hP hG : Set (Fin n → k)).hammingMinDist := by
  obtain ⟨P, hPinj, hP⟩ := exists_rationalPlaces_embedding hF hn_high
  obtain ⟨R₁, R₂, _, _, hGdeg, hGcoeff⟩ :=
    exists_constructionDivisor hF hex (le_refl (4 * genus k F + 3)) ((n - d : ℕ) : ℤ)
  let G : Divisor k F := ((n - d : ℕ) : ℤ) • (WeilDivisor.ofPoint R₁ - WeilDivisor.ofPoint R₂)
  have hGP : ∀ i, G.coeff (P i) = 0 := fun i ↦ hGcoeff (P i) (hP i)
  have hdeg_lt : Divisor.degree G < Fintype.card (Fin n) := by
    rw [hGdeg, Fintype.card_fin]; omega
  have hfinrank_eq : Module.finrank k (Divisor.goppaEvalCode hP hGP) = G.dim :=
    Divisor.finrank_goppaEvalCode_of_degree_lt hF hPinj hP hGP hdeg_lt
  have hriem := Divisor.degree_add_one_sub_genus_le_dim hF G
  have hfinrank_ge : n - genus k F + 1 - d ≤ Module.finrank k (Divisor.goppaEvalCode hP hGP) := by
    rw [hfinrank_eq]; rw [hGdeg] at hriem; omega
  have hne_bot : Divisor.goppaEvalCode hP hGP ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hfinrank_ge; omega
  have hdist_le : d ≤ (Divisor.goppaEvalCode hP hGP : Set (Fin n → k)).hammingMinDist := by
    have hdist := Divisor.sub_degree_le_hammingMinDist_goppaEvalCode hF hPinj hP hGP hne_bot
    rw [hGdeg, Fintype.card_fin] at hdist; omega
  have hnonspec : 2 * (genus k F : ℤ) - 1 ≤ (n : ℤ) - d →
      Module.finrank k (Divisor.goppaEvalCode hP hGP) = n - genus k F + 1 - d := fun hns ↦ by
    have hns_eq := Divisor.finrank_goppaEvalCode_of_nonspecial hF hex hPinj hP hGP
      (by rw [hGdeg]; omega) hdeg_lt
    rw [hGdeg] at hns_eq; omega
  exact ⟨P, hP, G, hGP, hPinj, hGdeg, hfinrank_ge, hnonspec, hne_bot, hdist_le⟩

private lemma finsetFilter_card_eq_card_pow_finrank
    {k : Type*} [Field k] [Fintype k] {n : ℕ} (C : LinearCode k (Fin n))
    [DecidablePred (· ∈ C)] :
    (Finset.univ.filter (· ∈ C)).card = Nat.card k ^ Module.finrank k C := by
  let C_fin : Finset (Fin n → k) := Finset.univ.filter (· ∈ C)
  have hcoe : (C_fin : Set (Fin n → k)) = (C : Set (Fin n → k)) := by ext x; simp [C_fin]
  have hcard_eq : C_fin.card = Nat.card ↥C := by
    rw [← Set.ncard_coe_finset, hcoe]
    exact (Nat.card_coe_set_eq (C : Set (Fin n → k))).symm
  let _ : Finite ↥C := Subtype.finite
  let _ : Module.Finite k ↥C := Module.Finite.of_finite
  rw [hcard_eq, Module.natCard_eq_pow_finrank (K := k) (V := ↥C)]

private lemma exists_code_exact_dist_of_goppa
    {k F : Type*} [Field k] [Finite k] [DecidableEq k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {n d : ℕ} (hn_pos : 1 ≤ n) (hn_high : n ≤ closedPointCount k F 1)
    (hd_low : 1 ≤ d) (hd_high : d + genus k F ≤ n) :
    ∃ C : Finset (Fin n → Option k),
      2 ≤ C.card ∧
      (C : Set (Fin n → Option k)).hammingMinDist = d ∧
      Nat.card k ^ (n - genus k F + 1 - d) < C.card := by
  classical
  obtain ⟨P, hP, G, hGP, _, _, hfinrank_ge, _, _, hdist_le⟩ :=
    exists_goppaCode_of_degree_sub hF hex hn_high hd_low (by omega) hd_high
  let C_lin := Divisor.goppaEvalCode hP hGP
  let _ : Fintype k := Fintype.ofFinite k
  let C_fin : Finset (Fin n → k) := Finset.univ.filter (· ∈ C_lin)
  have hC_fin_card : C_fin.card = Nat.card k ^ Module.finrank k C_lin :=
    finsetFilter_card_eq_card_pow_finrank C_lin
  have hpow_le : Nat.card k ^ (n - genus k F + 1 - d) ≤ C_fin.card := by
    rw [hC_fin_card]; exact Nat.pow_le_pow_right Finite.card_pos hfinrank_ge
  let wNone : Fin n → Option k := fun _ ↦ none
  let C_some : Finset (Fin n → Option k) := C_fin.image (fun x i ↦ some (x i))
  let C₀ : Finset (Fin n → Option k) := insert wNone C_some
  have hwNone_nmem : wNone ∉ C_some := fun hmem ↦ by
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hmem
    have h0 := congrFun hx ⟨0, hn_pos⟩; simp [wNone] at h0
  have hC₀_card : C₀.card = C_fin.card + 1 := by
    rw [Finset.card_insert_of_notMem hwNone_nmem,
      Finset.card_image_comp_of_injective C_fin (Option.some_injective k)]
  have hC₀_gt : Nat.card k ^ (n - genus k F + 1 - d) < C₀.card := by omega
  have hq2 : 2 ≤ Nat.card k := Finite.one_lt_card
  have hpow2 : 2 ≤ Nat.card k ^ (n - genus k F + 1 - d) := by
    calc 2 = 2 ^ 1 := by ring
      _ ≤ Nat.card k ^ 1 := Nat.pow_le_pow_left hq2 1
      _ ≤ Nat.card k ^ (n - genus k F + 1 - d) := Nat.pow_le_pow_right (by omega) (by omega)
  have hC₀_two : 2 ≤ C₀.card := by omega
  have hC₀_nt : (C₀ : Set (Fin n → Option k)).Nontrivial :=
    Finset.one_lt_card_iff_nontrivial.mp (by omega)
  have hC₀_dist : d ≤ (C₀ : Set (Fin n → Option k)).hammingMinDist := by
    refine (Set.le_hammingMinDist_iff hC₀_nt).mpr fun u hu v hv huv ↦ ?_
    rw [Finset.mem_coe, Finset.mem_insert] at hu hv
    rcases hu with rfl | hu
    · rcases hv with rfl | hv
      · exact absurd rfl huv
      · obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hv
        have hfilt : (Finset.univ.filter fun i : Fin n ↦ wNone i ≠ some (y i)) = Finset.univ := by
          ext i; simp [wNone]
        rw [hammingDist, hfilt, Finset.card_univ, Fintype.card_fin]; omega
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
      rcases hv with rfl | hv
      · have hfilt : (Finset.univ.filter fun i : Fin n ↦ some (x i) ≠ wNone i) = Finset.univ := by
          ext i; simp [wNone]
        rw [hammingDist, hfilt, Finset.card_univ, Fintype.card_fin]; omega
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
        have hxy : x ≠ y := fun h ↦ huv (congrArg (fun z i ↦ some (z i)) h)
        have hcomp : hammingDist (fun i ↦ some (x i)) (fun i ↦ some (y i)) = hammingDist x y :=
          hammingDist_comp (fun _ ↦ Option.some) (fun _ ↦ Option.some_injective k)
        rw [hcomp]
        exact hdist_le.trans
          (Set.hammingMinDist_le (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 hxy)
  obtain ⟨C, hC_eq, hC_dist⟩ :=
    exists_code_card_eq_hammingMinDist_eq_of_le hC₀_two hd_low hC₀_dist
  exact ⟨C, hC_eq ▸ hC₀_two, hC_dist, hC_eq ▸ hC₀_gt⟩

/-- **Code existence beyond Goppa's bound from rational-place count** (general form of
Proposition 5.1 assuming `n ≤ closedPointCount k F 1`): for $q + 1 \le n \le N_1(F / k)$ and
$2 \le d \le n - g$, there exists a $(q + 1)$-ary code of length $n$, exact minimum Hamming
distance $d$, and cardinality strictly exceeding $q^{n - g + 1 - d}$. -/
theorem exists_code_of_le_closedPointCount_gt_pow
    {k F : Type*} [Field k] [Finite k] [DecidableEq k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {n d : ℕ} (hn_low : Nat.card k + 1 ≤ n) (hn_high : n ≤ closedPointCount k F 1)
    (hd_low : 2 ≤ d) (hd_high : d + genus k F ≤ n) :
    ∃ C : Finset (Fin n → Option k),
      2 ≤ C.card ∧
      (C : Set (Fin n → Option k)).hammingMinDist = d ∧
      Nat.card k ^ (n - genus k F + 1 - d) < C.card ∧
      (Nat.card k : ℝ) ^ (n - genus k F + 1 - d) < (C.card : ℝ) := by
  have hq2 : 2 ≤ Nat.card k := Finite.one_lt_card
  have hn_pos : 1 ≤ n := by omega
  suffices hnat : ∃ C : Finset (Fin n → Option k),
      2 ≤ C.card ∧ (C : Set (Fin n → Option k)).hammingMinDist = d ∧
      Nat.card k ^ (n - genus k F + 1 - d) < C.card by
    obtain ⟨C, hC2, hCd, hCgt⟩ := hnat
    exact ⟨C, hC2, hCd, hCgt, by exact_mod_cast hCgt⟩
  by_cases hcase1 : (d : ℤ) ≤ (n : ℤ) - 2 * (genus k F : ℤ) - 1
  · let m_wit : ℤ := max 1 (2 * (genus k F : ℤ) - 1)
    obtain ⟨C, hC2, hCd, hC_nat, _⟩ := exists_code_construction_exact_dist hF hex hn_high
      (m := m_wit) (le_max_left _ _) (le_max_right _ _) hd_low (by omega)
    let m' : ℤ := (n : ℤ) - (d : ℤ) - 2
    have hm'_mem : m' ∈ Finset.Icc (2 * (genus k F : ℤ) - 1) ((n : ℤ) - d) :=
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    let m₀ : ℕ := n - genus k F - d - 1
    have hm₀_eq : (m₀ : ℤ) = m' - (genus k F : ℤ) + 1 := by dsimp only [m₀, m']; omega
    have hbound := hC_nat m' hm'_mem (m₀ := m₀) (s₀ := 1) hm₀_eq (by dsimp only [m']; omega)
    rw [Finset.sum_range_succ, Finset.sum_range_one] at hbound
    have hA0 : Divisor.effectiveDivisorCount k F 0 = 1 := Divisor.effectiveDivisorCount_zero hF
    have hA1 : Divisor.effectiveDivisorCount k F 1 = closedPointCount k F 1 := by
      rw [TauCeti.effectiveDivisorCount_one_eq_rationalPlaceCount hF, closedPointCount_def]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ Iff.rfl)
    rw [pow_zero, one_mul, hA0, mul_one, pow_one, hA1] at hbound
    have hq1 : 1 ≤ Nat.card k := by omega
    have hmul_sq : 1 + (Nat.card k - 1) * (Nat.card k + 1) = Nat.card k ^ 2 := by zify [hq1]; ring
    have hstep1 : Nat.card k ^ 2 ≤ 1 + (Nat.card k - 1) * closedPointCount k F 1 := by
      rw [← hmul_sq]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (hn_low.trans hn_high)) 1
    have hexp_eq : m₀ + 2 = n - genus k F + 1 - d := by dsimp only [m₀]; omega
    have hstep2 :
        Nat.card k ^ (n - genus k F + 1 - d) ≤
          Nat.card k ^ m₀ + (Nat.card k - 1) * Nat.card k ^ m₀ * closedPointCount k F 1 := by
      calc Nat.card k ^ (n - genus k F + 1 - d)
          = Nat.card k ^ m₀ * Nat.card k ^ 2 := by rw [← hexp_eq, pow_add]
        _ ≤ Nat.card k ^ m₀ * (1 + (Nat.card k - 1) * closedPointCount k F 1) :=
            Nat.mul_le_mul_left _ hstep1
        _ = Nat.card k ^ m₀ + (Nat.card k - 1) * Nat.card k ^ m₀ * closedPointCount k F 1 := by ring
    exact ⟨C, hC2, hCd, by omega⟩
  · by_cases hg0 : genus k F = 0
    · have hd_eq : d = n := by omega
      let _ : Fintype k := Fintype.ofFinite k
      let _ : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
      let _ : Nontrivial (Option k) := ⟨none, some 0, by simp⟩
      let C : Finset (Fin n → Option k) := repetitionFinset (Fin n) (Option k)
      have hcard : C.card = Nat.card k + 1 := by
        rw [card_repetitionFinset, Fintype.card_option, Nat.card_eq_fintype_card]
      have hdist : (C : Set (Fin n → Option k)).hammingMinDist = d := by
        rw [hammingMinDist_repetitionFinset, Fintype.card_fin, hd_eq]
      have hexp1 : n - genus k F + 1 - d = 1 := by omega
      refine ⟨C, by omega, hdist, ?_⟩
      rw [hexp1, pow_one, hcard]; omega
    · exact exists_code_exact_dist_of_goppa hF hex hn_pos hn_high (by omega) hd_high

/-- **Proposition 5.1 (`\label{prop:5.1}`, full range $2 \le d \le n - g$)**: for a maximal
function field $F / k$ of genus $g$ over an exact finite constant field $k$ of cardinality $q$,
every block length $q + 1 \le n \le q + 1 + 2 g \sqrt{q}$ and minimum distance $2 \le d \le n - g$
admits a $(q + 1)$-ary nonlinear code $C \subseteq (\mathrm{Option}\; k)^n$ of exact minimum
Hamming distance $d$ and cardinality $|C| > q^{n - g + 1 - d}$. -/
theorem exists_code_maximal_gt_pow
    {k F : Type*} [Field k] [Finite k] [DecidableEq k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hmax : IsMaximalFunctionField k F)
    {n d : ℕ} (hn_low : Nat.card k + 1 ≤ n)
    (hn_high : (n : ℝ) ≤ (Nat.card k : ℝ) + 1 + 2 * (genus k F : ℝ) * Real.sqrt (Nat.card k))
    (hd_low : 2 ≤ d) (hd_high : d + genus k F ≤ n) :
    ∃ C : Finset (Fin n → Option k),
      2 ≤ C.card ∧
      (C : Set (Fin n → Option k)).hammingMinDist = d ∧
      Nat.card k ^ (n - genus k F + 1 - d) < C.card ∧
      (Nat.card k : ℝ) ^ (n - genus k F + 1 - d) < (C.card : ℝ) := by
  have hn := (le_closedPointCount_iff_of_isMaximalFunctionField hmax n).mpr hn_high
  exact exists_code_of_le_closedPointCount_gt_pow hF hex hn_low hn hd_low hd_high

/-- **Direct comparison with alphabet extension of nonspecial AG Goppa codes**: when
$2g - 1 \le n - d$ (in addition to $q + 1 \le n \le q + 1 + 2g\sqrt{q}$ and $2 \le d \le n - g$),
there exist rational places $P$ and an auxiliary divisor $G$ avoiding $P$ such that the functional
Goppa code $C_L(P, G)$ is an $[n, n - g + 1 - d, \ge d]$-linear code whose alphabet extension via
`exists_code_alphabetExtension` to `Option k` has strictly fewer codewords than the maximal
nonlinear code of exact distance $d$. -/
theorem exists_code_maximal_gt_goppa_alphabetExtension
    {k F : Type*} [Field k] [Finite k] [DecidableEq k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hmax : IsMaximalFunctionField k F)
    {n d : ℕ} (hn_low : Nat.card k + 1 ≤ n)
    (hn_high : (n : ℝ) ≤ (Nat.card k : ℝ) + 1 + 2 * (genus k F : ℝ) * Real.sqrt (Nat.card k))
    (hd_low : 2 ≤ d) (hd_high : d + genus k F ≤ n)
    (hm_nonspec : 2 * (genus k F : ℤ) - 1 ≤ (n : ℤ) - d) :
    ∃ (P : Fin n → Place k F) (hP : ∀ i, (P i).degree = 1) (G : Divisor k F)
      (hG : ∀ i, G.coeff (P i) = 0),
      Function.Injective P ∧
      Module.finrank k (Divisor.goppaEvalCode hP hG) = n - genus k F + 1 - d ∧
      d ≤ (Divisor.goppaEvalCode hP hG : Set (Fin n → k)).hammingMinDist ∧
      ∃ C_ext : Finset (Fin n → Option k),
        C_ext.card = Nat.card k ^ (n - genus k F + 1 - d) ∧
        (C_ext : Set (Fin n → Option k)).hammingMinDist =
          (Divisor.goppaEvalCode hP hG : Set (Fin n → k)).hammingMinDist ∧
        ∃ C : Finset (Fin n → Option k),
          2 ≤ C.card ∧
          (C : Set (Fin n → Option k)).hammingMinDist = d ∧
          C_ext.card < C.card := by
  classical
  have hn := (le_closedPointCount_iff_of_isMaximalFunctionField hmax n).mpr hn_high
  obtain ⟨P, hP, G, hG, hPinj, _, _, hns, _, hdist⟩ :=
    exists_goppaCode_of_degree_sub hF hex hn (by omega) (by omega) hd_high
  have hdim := hns hm_nonspec
  let C_AG := Divisor.goppaEvalCode hP hG
  let _ : Fintype k := Fintype.ofFinite k
  let C_fin : Finset (Fin n → k) := Finset.univ.filter (· ∈ C_AG)
  have hC_fin_coe : (C_fin : Set (Fin n → k)) = (C_AG : Set (Fin n → k)) := by ext x; simp [C_fin]
  have hC_fin_card : C_fin.card = Nat.card k ^ (n - genus k F + 1 - d) := by
    rw [← hdim]; exact finsetFilter_card_eq_card_pow_finrank C_AG
  have hcard_opt : Fintype.card k ≤ Fintype.card (Option k) := by rw [Fintype.card_option]; omega
  obtain ⟨C_ext, hC_ext_card, hC_ext_dist⟩ := exists_code_alphabetExtension hcard_opt C_fin
  obtain ⟨C, hC2, hCd, hCgt, _⟩ :=
    exists_code_maximal_gt_pow hF hex hmax hn_low hn_high hd_low hd_high
  refine ⟨P, hP, G, hG, hPinj, hdim, hdist, C_ext, hC_ext_card.trans hC_fin_card, ?_, C, hC2, hCd,
    ?_⟩
  · simpa only [hC_fin_coe] using hC_ext_dist
  · rw [hC_ext_card, hC_fin_card]; exact hCgt

/-- **General comparison with alphabet extension of AG Goppa subcodes** across the full range
$2 \le d \le n - g$: extracting an $(n - g + 1 - d)$-dimensional linear subcode $W \le C_L(P, G)$
and extending its alphabet via `exists_code_alphabetExtension` yields a $(q + 1)$-ary code of size
$q^{n - g + 1 - d}$ and distance at least $d$, strictly beaten by the maximal nonlinear code. -/
theorem exists_code_maximal_gt_goppaSubcode_alphabetExtension
    {k F : Type*} [Field k] [Finite k] [DecidableEq k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hmax : IsMaximalFunctionField k F)
    {n d : ℕ} (hn_low : Nat.card k + 1 ≤ n)
    (hn_high : (n : ℝ) ≤ (Nat.card k : ℝ) + 1 + 2 * (genus k F : ℝ) * Real.sqrt (Nat.card k))
    (hd_low : 2 ≤ d) (hd_high : d + genus k F ≤ n) :
    ∃ (P : Fin n → Place k F) (hP : ∀ i, (P i).degree = 1) (G : Divisor k F)
      (hG : ∀ i, G.coeff (P i) = 0) (W : LinearCode k (Fin n)),
      Function.Injective P ∧
      W ≤ Divisor.goppaEvalCode hP hG ∧
      Module.finrank k W = n - genus k F + 1 - d ∧
      d ≤ (W : Set (Fin n → k)).hammingMinDist ∧
      ∃ C_ext : Finset (Fin n → Option k),
        C_ext.card = Nat.card k ^ (n - genus k F + 1 - d) ∧
        (C_ext : Set (Fin n → Option k)).hammingMinDist =
          (W : Set (Fin n → k)).hammingMinDist ∧
        ∃ C : Finset (Fin n → Option k),
          2 ≤ C.card ∧
          (C : Set (Fin n → Option k)).hammingMinDist = d ∧
          C_ext.card < C.card := by
  classical
  have hn := (le_closedPointCount_iff_of_isMaximalFunctionField hmax n).mpr hn_high
  obtain ⟨P, hP, G, hG, hPinj, _, hdim_ge, _, _, hdist_AG⟩ :=
    exists_goppaCode_of_degree_sub hF hex hn (by omega) (by omega) hd_high
  let C_AG := Divisor.goppaEvalCode hP hG
  let b := Module.finBasis k C_AG
  let r₀ : ℕ := n - genus k F + 1 - d
  let v : Fin r₀ → Fin n → k := fun i ↦ (b (Fin.castLE hdim_ge i) : Fin n → k)
  let W : LinearCode k (Fin n) := Submodule.span k (Set.range v)
  have hW_le : W ≤ C_AG := Submodule.span_le.mpr fun _ ⟨i, h⟩ ↦ h ▸ (b (Fin.castLE hdim_ge i)).2
  have hv_li : LinearIndependent k v :=
    (b.linearIndependent.map' C_AG.subtype (Submodule.ker_subtype C_AG)).comp
      (Fin.castLE hdim_ge) (Fin.castLE_injective hdim_ge)
  have hW_dim : Module.finrank k W = r₀ := by rw [finrank_span_eq_card hv_li, Fintype.card_fin]
  have hW_nt : (W : Set (Fin n → k)).Nontrivial := by
    have hr₀_pos : 1 ≤ r₀ := by dsimp only [r₀]; omega
    have hW_ne : W ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hW_dim; omega
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne
    exact ⟨0, W.zero_mem, w, hw, hw0.symm⟩
  have hW_dist : d ≤ (W : Set (Fin n → k)).hammingMinDist :=
    hdist_AG.trans (Set.hammingMinDist_le_of_subset hW_nt hW_le)
  let _ : Fintype k := Fintype.ofFinite k
  let W_fin : Finset (Fin n → k) := Finset.univ.filter (· ∈ W)
  have hW_fin_coe : (W_fin : Set (Fin n → k)) = (W : Set (Fin n → k)) := by ext x; simp [W_fin]
  have hW_fin_card : W_fin.card = Nat.card k ^ r₀ := by
    rw [← hW_dim]; exact finsetFilter_card_eq_card_pow_finrank W
  have hcard_opt : Fintype.card k ≤ Fintype.card (Option k) := by rw [Fintype.card_option]; omega
  obtain ⟨C_ext, hC_ext_card, hC_ext_dist⟩ := exists_code_alphabetExtension hcard_opt W_fin
  obtain ⟨C, hC2, hCd, hCgt, _⟩ :=
    exists_code_maximal_gt_pow hF hex hmax hn_low hn_high hd_low hd_high
  refine ⟨P, hP, G, hG, W, hPinj, hW_le, hW_dim, hW_dist, C_ext, hC_ext_card.trans hW_fin_card,
    ?_, C, hC2, hCd, ?_⟩
  · simpa only [hW_fin_coe] using hC_ext_dist
  · rw [hC_ext_card, hW_fin_card]; exact hCgt

end Prop5_1

/-! ### 2. Subsection 5.2 (`\label{prop:5.2}`): comparison with alphabet restriction -/

section Prop5_2

/-- Algebraic equivalence underlying Proposition 5.2 (`\label{prop:5.2}`): for $q > 1$ and
$n \ge 1$,
$$q^{n - g - d - 1} [1 + (q - 1)n] \ge \frac{(q + 1)^n}{(q + 2)^{d + g - 1}} \iff
\left(\frac{q + 2}{q}\right)^{d + g - 1} \ge \left(\frac{q + 1}{q}\right)^n \cdot
\frac{q^2}{1 + (q - 1)n}.$$ -/
theorem maximal_prop5_2_ineq_iff {q : ℝ} (hq : 1 < q) {n : ℕ} (hn : 1 ≤ n) (g d : ℤ) :
    ((q + 1) ^ n / (q + 2) ^ (d + g - 1) ≤
        q ^ ((n : ℤ) - g - d - 1) * (1 + (q - 1) * (n : ℝ))) ↔
      ((q + 1) / q) ^ n * (q ^ 2 / (1 + (q - 1) * (n : ℝ))) ≤
        ((q + 2) / q) ^ (d + g - 1) := by
  have hq_pos : 0 < q := by linarith
  have hq_ne : q ≠ 0 := hq_pos.ne'
  have hq2_pos : 0 < q + 2 := by linarith
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden_pos : 0 < 1 + (q - 1) * (n : ℝ) := by nlinarith
  have hqn_pos : 0 < q ^ n := pow_pos hq_pos n
  have hq2p_pos : 0 < q ^ 2 := pow_pos hq_pos 2
  have hq2_zpow_pos : 0 < (q + 2) ^ (d + g - 1) := zpow_pos hq2_pos _
  have hq_zpow_pos : 0 < q ^ (d + g - 1) := zpow_pos hq_pos _
  have hdecomp : q ^ ((n : ℤ) - g - d - 1) = q ^ n / (q ^ (d + g - 1) * q ^ 2) := by
    have hexp : (n : ℤ) - g - d - 1 = (n : ℤ) + (-(d + g - 1) + (-2 : ℤ)) := by ring
    rw [hexp, zpow_add₀ hq_ne, zpow_add₀ hq_ne, zpow_natCast, zpow_neg, zpow_neg,
      show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
    ring
  rw [hdecomp, div_pow, div_zpow, div_le_iff₀ hq2_zpow_pos, le_div_iff₀ hq_zpow_pos]
  have hmul_iff :
      (q + 1) ^ n * q ^ 2 * q ^ (d + g - 1) ≤
          (q + 2) ^ (d + g - 1) * q ^ n * (1 + (q - 1) * (n : ℝ)) ↔
        (q + 1) ^ n ≤
          (q ^ n / (q ^ (d + g - 1) * q ^ 2)) * (1 + (q - 1) * (n : ℝ)) *
            (q + 2) ^ (d + g - 1) := by
    have hden2 : 0 < q ^ (d + g - 1) * q ^ 2 := mul_pos hq_zpow_pos hq2p_pos
    have hrhs :
        (q ^ n / (q ^ (d + g - 1) * q ^ 2)) * (1 + (q - 1) * (n : ℝ)) * (q + 2) ^ (d + g - 1) =
          ((q + 2) ^ (d + g - 1) * q ^ n * (1 + (q - 1) * (n : ℝ))) /
            (q ^ (d + g - 1) * q ^ 2) := by ring
    rw [hrhs, le_div_iff₀ hden2]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hlhs_iff :
      ((q + 1) ^ n / q ^ n * (q ^ 2 / (1 + (q - 1) * (n : ℝ)))) * q ^ (d + g - 1) ≤
          (q + 2) ^ (d + g - 1) ↔
        (q + 1) ^ n * q ^ 2 * q ^ (d + g - 1) ≤
          (q + 2) ^ (d + g - 1) * q ^ n * (1 + (q - 1) * (n : ℝ)) := by
    have hden3 : 0 < q ^ n * (1 + (q - 1) * (n : ℝ)) := mul_pos hqn_pos hden_pos
    have hlhs :
        ((q + 1) ^ n / q ^ n * (q ^ 2 / (1 + (q - 1) * (n : ℝ)))) * q ^ (d + g - 1) =
          ((q + 1) ^ n * q ^ 2 * q ^ (d + g - 1)) / (q ^ n * (1 + (q - 1) * (n : ℝ))) := by
      field_simp [hq_ne, hden_pos.ne']
    rw [hlhs, div_le_iff₀ hden3]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  exact (hlhs_iff.trans hmul_iff).symm

private lemma div_pow_le_pow_of_log_ineq
    {q : ℝ} (hq : 1 < q) {n d g : ℕ} (hd_low : 2 ≤ d) (hd_high : d + g ≤ n)
    (hd_log : (1 : ℝ) - (g : ℝ) +
      (n : ℝ) * (Real.log (1 + 1 / q) / Real.log (1 + 2 / q)) ≤ (d : ℝ)) :
    (q + 1) ^ n / (q + 2) ^ (d + g - 1) ≤ q ^ (n - g + 1 - d) := by
  have hq_pos : 0 < q := by linarith
  have hq_ne : q ≠ 0 := hq_pos.ne'
  have h12_gt1 : 1 < 1 + 2 / q := by linarith [div_pos two_pos hq_pos]
  have hlog2_pos : 0 < Real.log (1 + 2 / q) := Real.log_pos h12_gt1
  have hlog_mul :
      (n : ℝ) * Real.log (1 + 1 / q) ≤ ((d + g - 1 : ℕ) : ℝ) * Real.log (1 + 2 / q) := by
    have hcast : ((d + g - 1 : ℕ) : ℝ) = (d : ℝ) + (g : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ d + g), Nat.cast_add, Nat.cast_one]
    rw [hcast]
    have hdiv :
        (n : ℝ) * (Real.log (1 + 1 / q) / Real.log (1 + 2 / q)) ≤ (d : ℝ) + (g : ℝ) - 1 := by
      linarith
    have hmul := mul_le_mul_of_nonneg_right hdiv hlog2_pos.le
    rwa [mul_assoc, div_mul_cancel₀ _ hlog2_pos.ne'] at hmul
  have hid1 : 1 + 1 / q = (q + 1) / q := by field_simp [hq_ne]
  have hid2 : 1 + 2 / q = (q + 2) / q := by field_simp [hq_ne]
  rw [hid1, hid2, ← Real.log_pow, ← Real.log_pow] at hlog_mul
  have hpow_le : ((q + 1) / q) ^ n ≤ ((q + 2) / q) ^ (d + g - 1) :=
    (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog_mul
  rw [div_pow, div_pow] at hpow_le
  have hqn_pos : 0 < q ^ n := pow_pos hq_pos n
  have hqdg_pos : 0 < q ^ (d + g - 1) := pow_pos hq_pos (d + g - 1)
  have hq2dg_pos : 0 < (q + 2) ^ (d + g - 1) := pow_pos (by linarith) (d + g - 1)
  have hq_split : q ^ n = q ^ (n - g + 1 - d) * q ^ (d + g - 1) := by
    rw [← pow_add, show (n - g + 1 - d) + (d + g - 1) = n by omega]
  have hcross : (q + 1) ^ n * q ^ (d + g - 1) ≤ (q + 2) ^ (d + g - 1) * q ^ n :=
    (div_le_div_iff₀ hqn_pos hqdg_pos).mp hpow_le
  rw [hq_split] at hcross
  exact (div_le_iff₀ hq2dg_pos).mpr (by nlinarith)

/-- **Alphabet-restriction comparison from rational-place count**: for $q + 1 \le n \le N_1(F/k)$,
$1 \le d \le n$, and $d \ge 1 - g + n \frac{\ln(1 + 1/q)}{\ln(1 + 2/q)}$, there exists a
$(q + 1)$-ary code of length $n$, exact minimum Hamming distance $d$, and cardinality strictly
exceeding $(q + 1)^n / (q + 2)^{d + g - 1}$. -/
theorem exists_code_of_le_closedPointCount_gt_alphabetRestriction
    {k F : Type*} [Field k] [Finite k] [DecidableEq k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {n d : ℕ} (hn_low : Nat.card k + 1 ≤ n) (hn_high : n ≤ closedPointCount k F 1)
    (hd_low : 1 ≤ d) (hd_high : d ≤ n)
    (hd_log : (1 : ℝ) - (genus k F : ℝ) +
      (n : ℝ) * (Real.log (1 + 1 / (Nat.card k : ℝ)) / Real.log (1 + 2 / (Nat.card k : ℝ))) ≤
      (d : ℝ)) :
    ∃ C : Finset (Fin n → Option k),
      2 ≤ C.card ∧
      (C : Set (Fin n → Option k)).hammingMinDist = d ∧
      ((Nat.card k : ℝ) + 1) ^ n / ((Nat.card k : ℝ) + 2) ^ (d + genus k F - 1) < (C.card : ℝ) := by
  have hq2 : 2 ≤ Nat.card k := Finite.one_lt_card
  have hq1_lt : (1 : ℝ) < (Nat.card k : ℝ) := by exact_mod_cast hq2
  have hq_pos : (0 : ℝ) < (Nat.card k : ℝ) := by linarith
  have hn_pos : 1 ≤ n := by omega
  rcases eq_or_lt_of_le hd_low with rfl | hd2
  · have hg_pos : 1 ≤ genus k F := by
      by_contra hg0
      have hge0 : genus k F = 0 := by omega
      rw [hge0, Nat.cast_zero, sub_zero] at hd_log
      have h11 : (1 : ℝ) < 1 + 1 / (Nat.card k : ℝ) := by linarith [div_pos one_pos hq_pos]
      have h12 : (1 : ℝ) < 1 + 2 / (Nat.card k : ℝ) := by linarith [div_pos two_pos hq_pos]
      have hprod : 0 < (n : ℝ) * (Real.log (1 + 1 / (Nat.card k : ℝ)) /
          Real.log (1 + 2 / (Nat.card k : ℝ))) :=
        mul_pos (Nat.cast_pos.mpr hn_pos) (div_pos (Real.log_pos h11) (Real.log_pos h12))
      linarith
    let _ : Fintype k := Fintype.ofFinite k
    let _ : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
    let _ : Nontrivial (Option k) := ⟨none, some 0, by simp⟩
    let C : Finset (Fin n → Option k) := Finset.univ
    have hC_card : C.card = (Nat.card k + 1) ^ n := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_option,
        Nat.card_eq_fintype_card]
    have hC2 : 2 ≤ C.card := by
      rw [hC_card]
      calc 2 ≤ Nat.card k + 1 := by omega
        _ = (Nat.card k + 1) ^ 1 := (pow_one _).symm
        _ ≤ (Nat.card k + 1) ^ n := Nat.pow_le_pow_right (by omega) hn_pos
    have hC_card_R : (C.card : ℝ) = ((Nat.card k : ℝ) + 1) ^ n := by exact_mod_cast hC_card
    have hden_gt1 : (1 : ℝ) < ((Nat.card k : ℝ) + 2) ^ (1 + genus k F - 1) :=
      one_lt_pow₀ (by linarith) (by omega)
    have hlt : ((Nat.card k : ℝ) + 1) ^ n / ((Nat.card k : ℝ) + 2) ^ (1 + genus k F - 1) <
        ((Nat.card k : ℝ) + 1) ^ n :=
      div_lt_self (by positivity) hden_gt1
    exact ⟨C, hC2, hammingMinDist_finsetUniv, hC_card_R ▸ hlt⟩
  · by_cases hd_mid : d + genus k F ≤ n
    · obtain ⟨C, hC2, hCd, _, hCgtR⟩ :=
        exists_code_of_le_closedPointCount_gt_pow hF hex hn_low hn_high hd2 hd_mid
      exact ⟨C, hC2, hCd, (div_pow_le_pow_of_log_ineq hq1_lt hd2 hd_mid hd_log).trans_lt hCgtR⟩
    · have hexp_ge : n ≤ d + genus k F - 1 := by omega
      let _ : Fintype k := Fintype.ofFinite k
      let _ : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
      let _ : Nontrivial (Option k) := ⟨none, some 0, by simp⟩
      let C₀ : Finset (Fin n → Option k) := repetitionFinset (Fin n) (Option k)
      have hC₀_card : C₀.card = Nat.card k + 1 := by
        rw [card_repetitionFinset, Fintype.card_option, Nat.card_eq_fintype_card]
      have hC₀_dist : (C₀ : Set (Fin n → Option k)).hammingMinDist = n := by
        rw [hammingMinDist_repetitionFinset, Fintype.card_fin]
      obtain ⟨C, hC_eq, hCd⟩ := exists_code_card_eq_hammingMinDist_eq_of_le
        (by rw [hC₀_card]; omega) hd_low (by rw [hC₀_dist]; exact hd_high)
      have hC_card_R : (C.card : ℝ) = (Nat.card k : ℝ) + 1 := by
        exact_mod_cast hC_eq.trans hC₀_card
      have hnum_lt : ((Nat.card k : ℝ) + 1) ^ n < ((Nat.card k : ℝ) + 2) ^ (d + genus k F - 1) :=
        (pow_lt_pow_left₀ (by linarith) (by positivity) (by omega)).trans_le
          (pow_le_pow_right₀ (by linarith) hexp_ge)
      have hfrac_lt : ((Nat.card k : ℝ) + 1) ^ n / ((Nat.card k : ℝ) + 2) ^ (d + genus k F - 1) <
          1 := (div_lt_one (by positivity)).mpr hnum_lt
      exact ⟨C, by rw [hC_eq, hC₀_card]; omega, hCd, hfrac_lt.trans (by rw [hC_card_R]; linarith)⟩

/-- **Proposition 5.2 (`\label{prop:5.2}`, full range $1 \le d \le n$)**: for a maximal function
field $F / k$ of genus $g$ over an exact finite constant field $k$ of cardinality $q$, block
length $q + 1 \le n \le q + 1 + 2 g \sqrt{q}$, and minimum distance $1 \le d \le n$ satisfying
$$d \ge 1 - g + n \cdot \frac{\ln(1 + 1/q)}{\ln(1 + 2/q)},$$
there exists a $(q + 1)$-ary nonlinear code $C \subseteq (\mathrm{Option}\; k)^n$ of exact minimum
Hamming distance $d$ and cardinality $|C| > \frac{(q + 1)^n}{(q + 2)^{d + g - 1}}$. -/
theorem exists_code_maximal_gt_alphabetRestriction
    {k F : Type*} [Field k] [Finite k] [DecidableEq k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hmax : IsMaximalFunctionField k F)
    {n d : ℕ} (hn_low : Nat.card k + 1 ≤ n)
    (hn_high : (n : ℝ) ≤ (Nat.card k : ℝ) + 1 + 2 * (genus k F : ℝ) * Real.sqrt (Nat.card k))
    (hd_low : 1 ≤ d) (hd_high : d ≤ n)
    (hd_log : (1 : ℝ) - (genus k F : ℝ) +
      (n : ℝ) * (Real.log (1 + 1 / (Nat.card k : ℝ)) / Real.log (1 + 2 / (Nat.card k : ℝ))) ≤
      (d : ℝ)) :
    ∃ C : Finset (Fin n → Option k),
      2 ≤ C.card ∧
      (C : Set (Fin n → Option k)).hammingMinDist = d ∧
      ((Nat.card k : ℝ) + 1) ^ n / ((Nat.card k : ℝ) + 2) ^ (d + genus k F - 1) < (C.card : ℝ) := by
  have hn := (le_closedPointCount_iff_of_isMaximalFunctionField hmax n).mpr hn_high
  exact exists_code_of_le_closedPointCount_gt_alphabetRestriction
    hF hex hn_low hn hd_low hd_high hd_log

/-- **Direct comparison with `exists_code_alphabetRestriction`**: given any $(q + 2)$-ary code
`C_base` over `ZMod (q + 2)` of length $n$, pairwise distance at least $d$, and cardinality at most
$(q + 2)^{n - d - g + 1}$, applying `exists_code_alphabetRestriction` along the canonical embedding
`Option k ↪ ZMod (q + 2)` yields a restricted $(q + 1)$-ary code `C_res` satisfying the averaging
lower bound $|C_{\mathrm{base}}| \bigl(\frac{q + 1}{q + 2}\bigr)^n \le |C_{\mathrm{res}}|$,
while under the logarithmic threshold of Proposition 5.2 the maximal nonlinear code strictly
exceeds that averaging lower bound. -/
theorem exists_code_maximal_gt_alphabetRestriction_of_code
    {k F : Type*} [Field k] [Finite k] [DecidableEq k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hmax : IsMaximalFunctionField k F)
    {n d : ℕ} (hn_low : Nat.card k + 1 ≤ n)
    (hn_high : (n : ℝ) ≤ (Nat.card k : ℝ) + 1 + 2 * (genus k F : ℝ) * Real.sqrt (Nat.card k))
    (hd_low : 1 ≤ d) (hd_high : d ≤ n)
    (hd_log : (1 : ℝ) - (genus k F : ℝ) +
      (n : ℝ) * (Real.log (1 + 1 / (Nat.card k : ℝ)) / Real.log (1 + 2 / (Nat.card k : ℝ))) ≤
      (d : ℝ))
    (C_base : Finset (Fin n → ZMod (Nat.card k + 2)))
    (hC_card : (C_base.card : ℝ) ≤
      ((Nat.card k : ℝ) + 2) ^ ((n : ℤ) - (d : ℤ) - (genus k F : ℤ) + 1))
    (hC_dist : ∀ x ∈ C_base, ∀ y ∈ C_base, x ≠ y → d ≤ hammingDist x y) :
    (∃ (C_res : Finset (Fin n → Option k)) (d' : ℕ),
      d ≤ d' ∧
      (C_base.card : ℝ) * (((Nat.card k : ℝ) + 1) / ((Nat.card k : ℝ) + 2)) ^ n ≤
        (C_res.card : ℝ) ∧
      (∀ x ∈ C_res, ∀ y ∈ C_res, x ≠ y → d' ≤ hammingDist x y)) ∧
    (∃ C : Finset (Fin n → Option k),
      2 ≤ C.card ∧
      (C : Set (Fin n → Option k)).hammingMinDist = d ∧
      (C_base.card : ℝ) * (((Nat.card k : ℝ) + 1) / ((Nat.card k : ℝ) + 2)) ^ n <
        (C.card : ℝ)) := by
  let _ : Fintype k := Fintype.ofFinite k
  have hcard_opt : Fintype.card (Option k) = Nat.card k + 1 := by
    rw [Fintype.card_option, Nat.card_eq_fintype_card]
  have hcard_zmod : Fintype.card (ZMod (Nat.card k + 2)) = Nat.card k + 2 := ZMod.card _
  have hle_card : Fintype.card (Option k) ≤ Fintype.card (ZMod (Nat.card k + 2)) := by omega
  let emb : Option k ↪ ZMod (Nat.card k + 2) :=
    (Fintype.equivFin (Option k)).toEmbedding.trans
      ((Fin.castLEEmb hle_card).trans (Fintype.equivFin (ZMod (Nat.card k + 2))).symm.toEmbedding)
  have hopt_gt1 : 1 < Fintype.card (Option k) := by
    have : 2 ≤ Nat.card k := Finite.one_lt_card
    omega
  have hopt_le_s : Fintype.card (Option k) ≤ Nat.card k + 2 := by omega
  obtain ⟨C_res, d', hd_le, _, hres_real, hres_dist, _⟩ :=
    exists_code_alphabetRestriction hopt_gt1 hopt_le_s emb C_base d hC_dist
  have hopt_cast : ((Fintype.card (Option k) : ℝ) / ((Nat.card k + 2 : ℕ) : ℝ)) =
      ((Nat.card k : ℝ) + 1) / ((Nat.card k : ℝ) + 2) := by rw [hcard_opt]; push_cast; rfl
  rw [Fintype.card_fin, hopt_cast] at hres_real
  obtain ⟨C, hC2, hCd, hCgt⟩ :=
    exists_code_maximal_gt_alphabetRestriction hF hex hmax hn_low hn_high hd_low hd_high hd_log
  have hq2_pos : (0 : ℝ) < (Nat.card k : ℝ) + 2 := by positivity
  have hq2_ne : (Nat.card k : ℝ) + 2 ≠ 0 := hq2_pos.ne'
  have hexp_eq : ((n : ℤ) - (d : ℤ) - (genus k F : ℤ) + 1) =
      (n : ℤ) - ((d + genus k F - 1 : ℕ) : ℤ) := by
    rw [Int.ofNat_sub (by omega : 1 ≤ d + genus k F), Nat.cast_add, Nat.cast_one]; ring
  have hbase_le :
      (C_base.card : ℝ) * (((Nat.card k : ℝ) + 1) / ((Nat.card k : ℝ) + 2)) ^ n ≤
        ((Nat.card k : ℝ) + 1) ^ n / ((Nat.card k : ℝ) + 2) ^ (d + genus k F - 1) := by
    calc (C_base.card : ℝ) * (((Nat.card k : ℝ) + 1) / ((Nat.card k : ℝ) + 2)) ^ n
        ≤ ((Nat.card k : ℝ) + 2) ^ ((n : ℤ) - (d : ℤ) - (genus k F : ℤ) + 1) *
            (((Nat.card k : ℝ) + 1) / ((Nat.card k : ℝ) + 2)) ^ n :=
          mul_le_mul_of_nonneg_right hC_card (by positivity)
      _ = ((Nat.card k : ℝ) + 1) ^ n / ((Nat.card k : ℝ) + 2) ^ (d + genus k F - 1) := by
          rw [hexp_eq, zpow_sub₀ hq2_ne, zpow_natCast, zpow_natCast, div_pow]
          field_simp [hq2_ne]
  exact ⟨⟨C_res, d', hd_le, hres_real, hres_dist⟩, ⟨C, hC2, hCd, hbase_le.trans_lt hCgt⟩⟩

end Prop5_2

/-! ### 3. Concrete non-vacuity and sharpness witnesses -/

section Witnesses

/-- Genus-$0$ non-vacuity witness on `RatFunc (ZMod 5)` ($q = 5$, $g = 0$, $n = 6$): realizes
`exists_code_maximal_gt_pow` at both $d = 6 = n$ (repetition regime, $|C| > 5$) and $d = 5$
(shell regime, $|C| > 25$), and realizes `exists_code_maximal_gt_alphabetRestriction` at $d = 5$
($|C| > 6^6 / 7^4$). -/
theorem exists_code_maximal_ratFunc_zmod_five_witness :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    (∃ C : Finset (Fin 6 → Option (ZMod 5)),
      2 ≤ C.card ∧
      (C : Set (Fin 6 → Option (ZMod 5))).hammingMinDist = 6 ∧
      5 ^ 1 < C.card) ∧
    (∃ C : Finset (Fin 6 → Option (ZMod 5)),
      2 ≤ C.card ∧
      (C : Set (Fin 6 → Option (ZMod 5))).hammingMinDist = 5 ∧
      5 ^ 2 < C.card ∧
      ((6 : ℝ) ^ 6 / (7 : ℝ) ^ 4 < (C.card : ℝ))) ∧
    (∃ C : Finset (Fin 6 → Option (ZMod 5)),
      2 ≤ C.card ∧
      (C : Set (Fin 6 → Option (ZMod 5))).hammingMinDist = 5 ∧
      ((6 : ℝ) ^ 6 / (7 : ℝ) ^ 4 < (C.card : ℝ))) := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hF := IsFunctionField.ratFunc (ZMod 5)
  have hex : IsIntegrallyClosedIn (ZMod 5) (RatFunc (ZMod 5)) := isIntegrallyClosedIn_ratFunc
  have hmax := isMaximalFunctionField_ratFunc (ZMod 5)
  have hg : genus (ZMod 5) (RatFunc (ZMod 5)) = 0 := genus_ratFunc (ZMod 5)
  have hcard : Nat.card (ZMod 5) = 5 := Nat.card_zmod 5
  have hn_low : Nat.card (ZMod 5) + 1 ≤ 6 := by rw [hcard]
  have hn_high : (6 : ℝ) ≤
      (Nat.card (ZMod 5) : ℝ) + 1 +
        2 * (genus (ZMod 5) (RatFunc (ZMod 5)) : ℝ) * Real.sqrt (Nat.card (ZMod 5)) := by
    rw [hcard, hg]; norm_num
  obtain ⟨C6, hC6_2, hC6_d, hC6_gt, _⟩ :=
    exists_code_maximal_gt_pow hF hex hmax hn_low hn_high (d := 6) (by decide) (by rw [hg])
  rw [hg, hcard] at hC6_gt
  have hlog : (1 : ℝ) - (genus (ZMod 5) (RatFunc (ZMod 5)) : ℝ) +
      (6 : ℝ) * (Real.log (1 + 1 / (Nat.card (ZMod 5) : ℝ)) /
        Real.log (1 + 2 / (Nat.card (ZMod 5) : ℝ))) ≤ (5 : ℝ) := by
    rw [hg, hcard, Nat.cast_zero, sub_zero, Nat.cast_ofNat]
    have hlog2_pos : 0 < Real.log (1 + 2 / (5 : ℝ)) := Real.log_pos (by norm_num)
    have hlog_pow : Real.log ((1 + 1 / (5 : ℝ)) ^ 6) ≤ Real.log ((1 + 2 / (5 : ℝ)) ^ 4) :=
      Real.log_le_log (by positivity) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at hlog_pow
    have hdiv : (6 : ℝ) * (Real.log (1 + 1 / (5 : ℝ)) / Real.log (1 + 2 / (5 : ℝ))) ≤ 4 := by
      rw [← mul_div_assoc, div_le_iff₀ hlog2_pos]; simpa using hlog_pow
    linarith
  obtain ⟨C5, hC5_2, hC5_d, hC5_gt, _⟩ :=
    exists_code_maximal_gt_pow hF hex hmax hn_low hn_high (d := 5) (by decide) (by rw [hg]; decide)
  obtain ⟨C5', hC5'_2, hC5'_d, hC5'_gtR⟩ :=
    exists_code_maximal_gt_alphabetRestriction hF hex hmax hn_low hn_high (d := 5)
      (by decide) (by decide) hlog
  rw [hg, hcard] at hC5_gt hC5'_gtR
  norm_num at hC6_gt hC5_gt
  have hC5_gtR : (25 : ℝ) < (C5.card : ℝ) := by
    exact_mod_cast (by simpa using hC5_gt : 25 < C5.card)
  have hC5_67 : (6 : ℝ) ^ 6 / (7 : ℝ) ^ 4 < (C5.card : ℝ) := by
    linarith [show (6 : ℝ) ^ 6 / (7 : ℝ) ^ 4 ≤ (25 : ℝ) by norm_num]
  have hC5'_gt67 : (6 : ℝ) ^ 6 / (7 : ℝ) ^ 4 < (C5'.card : ℝ) := by
    convert hC5'_gtR using 2 <;> norm_num
  exact ⟨⟨C6, hC6_2, hC6_d, by simpa using hC6_gt⟩,
    ⟨C5, hC5_2, hC5_d, by simpa using hC5_gt, hC5_67⟩,
    ⟨C5', hC5'_2, hC5'_d, hC5'_gt67⟩⟩

/-- Existence of a positive-genus ($g = 1$) maximal function field over `GaloisField 3 2`
($q = 9$, $N_1(F / k) = 16$, $L_{F/k}(T) = (1 + 3 T)^2$). -/
theorem exists_maximal_elliptic_galoisField_nine :
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    ∃ (W : WeierstrassCurve (GaloisField 3 2)),
      W.IsElliptic ∧
      IsFunctionField (GaloisField 3 2) W.toAffine.FunctionField ∧
      IsIntegrallyClosedIn (GaloisField 3 2) W.toAffine.FunctionField ∧
      genus (GaloisField 3 2) W.toAffine.FunctionField = 1 ∧
      closedPointCount (GaloisField 3 2) W.toAffine.FunctionField 1 = 16 ∧
      IsMaximalFunctionField (GaloisField 3 2) W.toAffine.FunctionField ∧
      zetaPolynomial (GaloisField 3 2) W.toAffine.FunctionField = (1 + C (3 : ℤ) * X) ^ 2 := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  let k := GaloisField 3 2
  have hcard : Nat.card k = 9 := by rw [GaloisField.card 3 2 (by decide)]; norm_num
  obtain ⟨W, hEll, hcnt⟩ :=
    exists_elliptic_closedPointCount_eq_ellipticMaxRationalPlaceBound (k := k)
  let _ : W.toAffine.IsElliptic := hEll
  rw [hcard, ellipticMaxRationalPlaceBound_nine] at hcnt
  have hF := W.toAffine.isFunctionField
  have hex := W.toAffine.isIntegrallyClosedIn_functionField
  have hg := W.toAffine.genus_functionField
  have hmax : IsMaximalFunctionField k W.toAffine.FunctionField := by
    rw [isMaximalFunctionField_iff, hcnt, hcard, hg]
    have hsqrt9 : Real.sqrt (9 : ℝ) = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num [hsqrt9]
  have hL := zetaPolynomial_eq_pow_of_isMaximalFunctionField hF hex hmax (r := 3)
    (by rw [hcard]; norm_num)
  rw [hg, mul_one] at hL
  exact ⟨W, hEll, hF, hex, hg, hcnt, hmax, hL⟩

/-- Positive-genus non-vacuity witness on a maximal elliptic function field over `GaloisField 3 2`
($q = 9$, $g = 1$, $n = 16$): realizes `exists_code_maximal_gt_pow` across both the Goppa regime
($d = 15 = n - g$, $|C| > 9$) and the shell regime ($d = 13 = n - 2g - 1$, $|C| > 9^3$), and
realizes `exists_code_maximal_gt_alphabetRestriction` at $d = 10$ ($|C| > 10^{16} / 11^{10}$). -/
theorem exists_code_maximal_elliptic_nine_witness :
    let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    let _ : DecidableEq (GaloisField 3 2) := Classical.decEq _
    ∃ (n : ℕ) (_ : n = 16),
      (∃ C : Finset (Fin 16 → Option (GaloisField 3 2)),
        2 ≤ C.card ∧
        (C : Set (Fin 16 → Option (GaloisField 3 2))).hammingMinDist = 15 ∧
        9 ^ 1 < C.card) ∧
      (∃ C : Finset (Fin 16 → Option (GaloisField 3 2)),
        2 ≤ C.card ∧
        (C : Set (Fin 16 → Option (GaloisField 3 2))).hammingMinDist = 13 ∧
        9 ^ 3 < C.card) ∧
      (∃ C : Finset (Fin 16 → Option (GaloisField 3 2)),
        2 ≤ C.card ∧
        (C : Set (Fin 16 → Option (GaloisField 3 2))).hammingMinDist = 10 ∧
        (10 : ℝ) ^ 16 / (11 : ℝ) ^ 10 < (C.card : ℝ)) := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  let _ : DecidableEq (GaloisField 3 2) := Classical.decEq _
  let k := GaloisField 3 2
  have hcard : Nat.card k = 9 := by rw [GaloisField.card 3 2 (by decide)]; norm_num
  obtain ⟨W, _, hF, hex, hg, _, hmax, _⟩ := exists_maximal_elliptic_galoisField_nine
  have hn_low : Nat.card k + 1 ≤ 16 := by rw [hcard]; decide
  have hn_high : (16 : ℝ) ≤
      (Nat.card k : ℝ) + 1 +
        2 * (genus k W.toAffine.FunctionField : ℝ) * Real.sqrt (Nat.card k) := by
    rw [hcard, hg]
    have hsqrt9 : Real.sqrt (9 : ℝ) = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num [hsqrt9]
  obtain ⟨C15, hC15_2, hC15_d, hC15_gt, _⟩ :=
    exists_code_maximal_gt_pow hF hex hmax hn_low hn_high (d := 15) (by decide) (by rw [hg])
  rw [hg, hcard] at hC15_gt
  obtain ⟨C13, hC13_2, hC13_d, hC13_gt, _⟩ :=
    exists_code_maximal_gt_pow hF hex hmax hn_low hn_high (d := 13) (by decide) (by rw [hg]; decide)
  rw [hg, hcard] at hC13_gt
  have hlog : (1 : ℝ) - (genus k W.toAffine.FunctionField : ℝ) +
      (16 : ℝ) * (Real.log (1 + 1 / (Nat.card k : ℝ)) /
        Real.log (1 + 2 / (Nat.card k : ℝ))) ≤ (10 : ℝ) := by
    rw [hg, hcard, Nat.cast_one, sub_self, zero_add, Nat.cast_ofNat]
    have hlog2_pos : 0 < Real.log (1 + 2 / (9 : ℝ)) := Real.log_pos (by norm_num)
    have hlog_pow : Real.log ((1 + 1 / (9 : ℝ)) ^ 16) ≤ Real.log ((1 + 2 / (9 : ℝ)) ^ 10) :=
      Real.log_le_log (by positivity) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at hlog_pow
    rw [← mul_div_assoc, div_le_iff₀ hlog2_pos]; simpa using hlog_pow
  obtain ⟨C10, hC10_2, hC10_d, hC10_gt⟩ :=
    exists_code_maximal_gt_alphabetRestriction hF hex hmax hn_low hn_high (d := 10)
      (by decide) (by decide) hlog
  rw [hg, hcard] at hC10_gt; norm_num at hC15_gt hC13_gt
  have hC10_gt1011 : (10 : ℝ) ^ 16 / (11 : ℝ) ^ 10 < (C10.card : ℝ) := by
    convert hC10_gt using 2 <;> norm_num
  exact ⟨16, rfl, ⟨C15, hC15_2, hC15_d, by simpa using hC15_gt⟩,
    ⟨C13, hC13_2, hC13_d, by simpa using hC13_gt⟩,
    ⟨C10, hC10_2, hC10_d, hC10_gt1011⟩⟩

/-- Negative witness: `CurveX3SubX` over `ZMod 3` has genus $1$ and $4$ rational places, so it is
not a maximal function field. -/
theorem not_isMaximalFunctionField_curveX3SubX_zmod_three :
    ¬ IsMaximalFunctionField (ZMod 3) (CurveX3SubX.curve (ZMod 3)).toAffine.FunctionField := by
  let _ : NeZero (2 : ZMod 3) := ⟨by decide⟩
  let _ : (CurveX3SubX.curve (ZMod 3)).toAffine.IsElliptic :=
    inferInstanceAs (CurveX3SubX.curve (ZMod 3)).IsElliptic
  intro hmax
  exact not_isSerreMaximal_curveX3SubX_zmod_three
    (isSerreMaximal_of_isMaximalFunctionField
      (CurveX3SubX.curve (ZMod 3)).toAffine.isFunctionField
      (CurveX3SubX.curve (ZMod 3)).toAffine.isIntegrallyClosedIn_functionField hmax)

end Witnesses

end Papers.arxiv_2208_14569
