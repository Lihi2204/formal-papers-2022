module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hung Viet Chu, "On Weighted Greedy-type
   Bases", arXiv:2205.06839 (v1), https://arxiv.org/abs/2205.06839. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_06839.C0Criteria

/-!
# `ω`-Semi-Greedy Bases and Superdemocracy Equivalences

Equivalence of `ω`-semi-greedy and `ω`-almost greedy bases for structured weights, `c₀` dichotomy
criteria, the `ω`-semi-greedy to quasi-greedy + `ω`-superdemocratic implication, the converse from
quasi-greediness and `ω`-disjoint superdemocracy for general set weights, and the equivalence of
`ω`-superdemocracy with `ω`-disjoint superdemocracy for structured weights in Lean with standard
axioms.

## Main declarations

- `omegaSemiGreedy_bound_of_le_limsup`, `isEquivalentToC0_of_omegaSemiGreedy_iSup_or_tsum`,
  `hasSubseqEquivalentToC0_of_omegaSemiGreedy_iInf_zero` (Proposition 4.3).
- `disjointSuperDemocratic_bound_of_le_limsup`,
  `isEquivalentToC0_of_omegaDisjointSuperDemocratic_iSup_or_tsum`,
  `hasSubseqEquivalentToC0_of_omegaDisjointSuperDemocratic_iInf_zero` (Remark 4.4).
- `IsOmegaSemiGreedy.isQuasiGreedy_and_isOmegaSuperDemocratic` (Theorem 4.5).
- `IsOmegaSemiGreedyWith.of_suppressionQuasiGreedy_and_omegaDisjointSuperDemocratic`,
  `isOmegaSemiGreedy_of_isQuasiGreedy_and_isOmegaDisjointSuperDemocratic` (Theorem 4.6).
- `isOmegaSemiGreedy_iff_isOmegaAlmostGreedy` (Theorem 4.2).
- `isOmegaSuperDemocratic_iff_isOmegaDisjointSuperDemocratic` (Proposition 6.1).

## Source correspondence

Corresponds to `main.tex` (lines 437–563, 663–680, 716–745):
- Theorem 4.2 (`\label{m8}`, lines 437–439, 561–563): `isOmegaSemiGreedy_iff_isOmegaAlmostGreedy`.
- Proposition 4.3 (`\label{p42}`, lines 443–483): `omegaSemiGreedy_bound_of_le_limsup`,
  `isEquivalentToC0_of_omegaSemiGreedy_iSup_or_tsum`,
  `hasSubseqEquivalentToC0_of_omegaSemiGreedy_iInf_zero`.
- Remark 4.4 (`\label{r1}`, lines 454–456): `disjointSuperDemocratic_bound_of_le_limsup`,
  `isEquivalentToC0_of_omegaDisjointSuperDemocratic_iSup_or_tsum`,
  `hasSubseqEquivalentToC0_of_omegaDisjointSuperDemocratic_iInf_zero`.
- Theorem 4.5 (`\label{m10}`, lines 491–551):
  `IsOmegaSemiGreedy.isQuasiGreedy_and_isOmegaSuperDemocratic`.
- Theorem 4.6 (`\label{h1}`, lines 555–557, 716–745):
  `IsOmegaSemiGreedyWith.of_suppressionQuasiGreedy_and_omegaDisjointSuperDemocratic`,
  `isOmegaSemiGreedy_of_isQuasiGreedy_and_isOmegaDisjointSuperDemocratic`.
- Proposition 6.1 (`\label{p50}`, lines 663–680):
  `isOmegaSuperDemocratic_iff_isOmegaDisjointSuperDemocratic`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Filter Finset Function Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2205_06839

/-! ### Section 1: Private structured-weight, coordinate, and basis projection helpers -/

section Helpers

private lemma tsum_finset_eq_sum (g : ℕ → ℝ≥0∞) (S : Finset ℕ) :
    (∑' n : (↑S : Set ℕ), g ↑n) = ∑ n ∈ S, g n := by
  rw [tsum_fintype]
  exact (Finset.sum_subtype S (fun _ ↦ Iff.rfl) g).symm

private lemma eq_empty_of_weight_le_empty {ω : Set ℕ → ℝ≥0∞} (hω : IsSetWeight ω)
    {A B : Finset ℕ} (hw : ω (↑A : Set ℕ) ≤ ω (↑B : Set ℕ)) (hB : B = ∅) : A = ∅ := by
  have hω' := (isSetWeight_iff ω).mp hω
  rw [hB, Finset.coe_empty, hω'.1] at hw
  by_contra hAne
  exact not_lt_of_ge hw
    (hω'.2 _ (Finset.coe_nonempty.mpr (Finset.nonempty_iff_ne_empty.mpr hAne)))

private lemma limsup_eq_top_of_iSup_eq_top {ω : Set ℕ → ℝ≥0∞} (hω : IsStructuredWeight ω)
    (hsup : (⨆ n : ℕ, ω {n}) = ⊤) :
    Filter.limsup (fun n : ℕ ↦ ω {n}) Filter.atTop = ⊤ := by
  have hfin := ((isStructuredWeight_def ω).mp hω).2.1
  rw [Filter.limsup_eq_iInf_iSup_of_nat]
  have htail : ∀ N : ℕ, (⨆ i, ⨆ (_ : i ≥ N), ω {i}) = ⊤ := fun N ↦ by
    by_contra hne
    let pre : ℝ≥0∞ := (Finset.range N).sup (fun n ↦ ω {n})
    have hlt2 : pre < ⊤ :=
      (Finset.sup_lt_iff ENNReal.zero_lt_top).mpr fun n _ ↦ hfin {n} (Set.finite_singleton n)
    have hle : (⨆ n : ℕ, ω {n}) ≤ max pre (⨆ i, ⨆ (_ : i ≥ N), ω {i}) := iSup_le fun n ↦ by
      by_cases hn : n < N
      · exact (Finset.le_sup (f := fun k ↦ ω {k}) (Finset.mem_range.mpr hn)).trans
          (le_max_left _ _)
      · exact (le_iSup (fun (_ : n ≥ N) ↦ ω {n}) (not_lt.mp hn) |>.trans
          (le_iSup (fun i ↦ ⨆ (_ : i ≥ N), ω {i}) n)).trans (le_max_right _ _)
    rw [hsup] at hle
    exact not_lt_of_ge hle (max_lt hlt2 (lt_top_iff_ne_top.mpr hne))
  simp only [htail, ciInf_const]

private lemma exists_gt_pair_of_le_limsup {ω : Set ℕ → ℝ≥0∞} (hω : IsStructuredWeight ω)
    (B : Finset ℕ) (hB : ω (↑B : Set ℕ) ≤ Filter.limsup (fun n : ℕ ↦ ω {n}) Filter.atTop) :
    ∃ N₁ N₂ : ℕ, (B.sup id + 1 ≤ N₁) ∧ (∀ b ∈ B, b < N₁) ∧ N₁ < N₂ ∧
      ω (↑B : Set ℕ) < ω ({N₁, N₂} : Set ℕ) := by
  have hω' := (isStructuredWeight_def ω).mp hω
  let M : ℕ := B.sup id + 1
  obtain ⟨N₁, hMN₁, ε, hε, hN₁⟩ := hω'.2.2.2.2.2 M
  have hB_lt : ∀ b ∈ B, b < N₁ := fun b hb ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) hb)) hMN₁
  let L : ℝ≥0∞ := Filter.limsup (fun n : ℕ ↦ ω {n}) Filter.atTop
  by_cases hLtop : L = ⊤
  · have hBL : ω (↑B : Set ℕ) < L := by
      rw [hLtop]; exact hω'.2.1 (↑B : Set ℕ) B.finite_toSet
    obtain ⟨N₂, hN₁₂, hBN₂⟩ :=
      Filter.frequently_atTop.mp (Filter.frequently_lt_of_lt_limsup (h := hBL)) (N₁ + 1)
    exact ⟨N₁, N₂, hMN₁, hB_lt, by omega,
      hBN₂.trans ((le_self_add : ω {N₂} ≤ ω {N₂} + ENNReal.ofReal ε).trans_lt
        (hN₁ N₂ (by omega)))⟩
  · by_cases hL0 : L = 0
    · have hB0 : ω (↑B : Set ℕ) = 0 := le_antisymm (hB.trans (le_of_eq hL0)) bot_le
      exact ⟨N₁, N₁ + 1, hMN₁, hB_lt, Nat.lt_succ_self N₁,
        hB0 ▸ hω'.2.2.1 _ (Set.insert_nonempty _ _)⟩
    · let δ : ℝ≥0∞ := ENNReal.ofReal (ε / 2)
      have hδ_pos : 0 < δ := ENNReal.ofReal_pos.mpr (half_pos hε)
      have hL_lt : L - δ < L := ENNReal.sub_lt_self hLtop hL0 hδ_pos.ne'
      obtain ⟨N₂, hN₁₂, hN₂_gt⟩ :=
        Filter.frequently_atTop.mp (Filter.frequently_lt_of_lt_limsup (h := hL_lt)) (N₁ + 1)
      have h2 := ENNReal.add_lt_add_right (ENNReal.ofReal_ne_top : δ ≠ ⊤) hN₂_gt
      have h3 := add_le_add (le_refl (ω {N₂})) (ENNReal.ofReal_le_ofReal (half_le_self hε.le))
      exact ⟨N₁, N₂, hMN₁, hB_lt, by omega,
        (hB.trans le_tsub_add).trans_lt (h2.trans_le h3 |>.trans (hN₁ N₂ (by omega)))⟩

private lemma exists_tail_lt_of_tsum_lt_top {f : ℕ → ℝ≥0∞} (hf : (∑' n : ℕ, f n) < ⊤)
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ E : Finset ℕ, (∀ n ∈ E, N ≤ n) → (∑' n : (↑E : Set ℕ), f ↑n) < δ := by
  let S : ℝ≥0∞ := ∑' n : ℕ, f n
  have hN_ex : ∃ N : ℕ, 1 ≤ N ∧ (∑' k : ℕ, f (k + N)) < δ := by
    by_cases hS0 : S = 0
    · refine ⟨1, le_rfl, ?_⟩
      have hle : ∑' k : ℕ, f (k + 1) ≤ S :=
        le_add_self.trans
          (Summable.sum_add_tsum_nat_add' (k := 1) CompleteLattice.summable (f := f)).le
      rw [hS0] at hle; exact hle.trans_lt hδ
    · let δ' : ℝ≥0∞ := min 1 (δ / 2)
      have hδ'_pos : 0 < δ' := lt_min zero_lt_one (ENNReal.half_pos hδ.ne')
      have hδ'_ne : δ' ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _)
      have hδ'_lt : δ' < δ := by
        by_cases htop : δ = ⊤
        · rw [htop]; exact (min_le_left _ _).trans_lt ENNReal.one_lt_top
        · exact (min_le_right _ _).trans_lt (ENNReal.half_lt_self hδ.ne' htop)
      have hsub_lt : S - δ' < ⨆ n : ℕ, ∑ i ∈ Finset.range n, f i := by
        simpa only [← ENNReal.tsum_eq_iSup_nat] using ENNReal.sub_lt_self hf.ne hS0 hδ'_pos.ne'
      obtain ⟨N₀, hN₀⟩ := lt_iSup_iff.mp hsub_lt
      let N : ℕ := max 1 N₀
      have hpre : S - δ' < ∑ i ∈ Finset.range N, f i :=
        hN₀.trans_le (Finset.sum_le_sum_of_subset (Finset.range_mono (le_max_right 1 N₀)))
      have htail_lt : (∑' k : ℕ, f (k + N)) < δ' := lt_of_not_ge fun hle ↦ by
        have hsplit : ∑ i ∈ Finset.range N, f i + ∑' k : ℕ, f (k + N) = S :=
          Summable.sum_add_tsum_nat_add' (k := N) CompleteLattice.summable (f := f)
        have hlt : S < S := (le_tsub_add : S ≤ (S - δ') + δ').trans_lt
          ((ENNReal.add_lt_add_right hδ'_ne hpre).trans_le
            ((add_le_add le_rfl hle).trans_eq hsplit))
        exact lt_irrefl S hlt
      exact ⟨N, le_max_left 1 N₀, htail_lt.trans hδ'_lt⟩
  obtain ⟨N, hN1, htail⟩ := hN_ex
  refine ⟨N, hN1, fun E hE ↦ ?_⟩
  rw [tsum_finset_eq_sum f E]
  let M : ℕ := E.sup id + 1
  have hsub : E ⊆ (Finset.range M).image (· + N) := fun n hnE ↦ by
    have hNn : N ≤ n := hE n hnE
    have hnM : n < M := Nat.lt_succ_of_le (Finset.le_sup (f := id) hnE)
    exact Finset.mem_image.mpr ⟨n - N, Finset.mem_range.mpr (by omega), by omega⟩
  have hsum_le : ∑ n ∈ E, f n ≤ ∑ k ∈ Finset.range M, f (k + N) :=
    (Finset.sum_le_sum_of_subset hsub).trans_eq (Finset.sum_image fun _ _ _ _ h ↦ by omega)
  exact (hsum_le.trans (Summable.sum_le_tsum (Finset.range M) (fun _ _ ↦ bot_le)
    CompleteLattice.summable)).trans_lt htail

private lemma exists_strictMono_tsum_lt_top {ω : Set ℕ → ℝ≥0∞} (hω : IsStructuredWeight ω)
    (hinf : (⨅ n : ℕ, ω {n}) = 0) :
    ∃ (u : ℕ → ℕ) (_ : StrictMono u), (∑' k : ℕ, ω {u k}) < ⊤ := by
  classical
  have hω' := (isStructuredWeight_def ω).mp hω
  have hex : ∀ (N : ℕ) (ε : ℝ≥0∞), 0 < ε → ∃ n : ℕ, N ≤ n ∧ ω {n} < ε := by
    intro N ε hε
    let δ : ℝ≥0∞ := if hN : N = 0 then ε
      else min ε ((Finset.range N).inf' (Finset.nonempty_range_iff.mpr hN) (fun j ↦ ω {j}))
    have hδ : 0 < δ := by
      dsimp only [δ]; split_ifs with hN
      · exact hε
      · exact lt_min hε ((Finset.lt_inf'_iff _).mpr fun j _ ↦
          hω'.2.2.1 {j} (Set.singleton_nonempty j))
    have hnot : ¬ ∀ n : ℕ, δ ≤ ω {n} := fun hall ↦
      not_lt_of_ge ((le_ciInf hall).trans_eq hinf) hδ
    push Not at hnot
    obtain ⟨n, hn⟩ := hnot
    have hNn : N ≤ n := by
      by_contra hlt
      have hNne : N ≠ 0 := by omega
      have hle_j : δ ≤ ω {n} := by
        dsimp only [δ]; rw [dite_eq_right hNne]
        exact (min_le_right _ _).trans
          (Finset.inf'_le _ (Finset.mem_range.mpr (lt_of_not_ge hlt)))
      exact not_lt_of_ge hle_j hn
    refine ⟨n, hNn, ?_⟩
    dsimp only [δ] at hn; split_ifs at hn with hN
    · exact hn
    · exact hn.trans_le (min_le_left _ _)
  have hpow : ∀ m : ℕ, (0 : ℝ≥0∞) < 2⁻¹ ^ m := fun m ↦ ENNReal.pow_pos (by norm_num) m
  let u : ℕ → ℕ := Nat.rec (Classical.choose (hex 0 (2⁻¹ ^ 1) (hpow 1)))
    fun k uk ↦ Classical.choose (hex (uk + 1) (2⁻¹ ^ (k + 2)) (hpow (k + 2)))
  have hu : StrictMono u := strictMono_nat_of_lt_succ fun k ↦
    (Classical.choose_spec (hex (u k + 1) (2⁻¹ ^ (k + 2)) (hpow (k + 2)))).1
  have hu_wt : ∀ k : ℕ, ω {u k} ≤ (2⁻¹ : ℝ≥0∞) ^ (k + 1) := fun k ↦ by
    cases k with
    | zero => exact (Classical.choose_spec (hex 0 (2⁻¹ ^ 1) (hpow 1))).2.le
    | succ k =>
      exact (Classical.choose_spec (hex (u k + 1) (2⁻¹ ^ (k + 2)) (hpow (k + 2)))).2.le
  have htsum_le : ∑' k : ℕ, ω {u k} ≤ ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k := tsum_le_tsum fun k ↦
    (hu_wt k).trans (pow_le_pow_right_of_le_one' (by norm_num) (Nat.le_succ k))
  have hgeom : (∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k) < ⊤ := by
    rw [ENNReal.tsum_geometric]; exact ENNReal.inv_lt_top.mpr (by norm_num)
  exact ⟨u, hu, htsum_le.trans_lt hgeom⟩

private lemma exists_interval_pair_of_limsup_lt {ω : Set ℕ → ℝ≥0∞} (hω : IsStructuredWeight ω)
    (htsum : (∑' n : ℕ, ω {n}) = ⊤) (M : ℕ) {T : Finset ℕ}
    (hT : Filter.limsup (fun n : ℕ ↦ ω {n}) Filter.atTop < ω (↑T : Set ℕ)) :
    ∃ N k : ℕ, M ≤ N ∧ ω (↑(Finset.Icc N (N + k)) : Set ℕ) ≤ ω (↑T : Set ℕ) ∧
      ω (↑T : Set ℕ) < ω (↑(Finset.Icc N (N + k + 1)) : Set ℕ) := by
  classical
  have hω' := (isStructuredWeight_def ω).mp hω
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (Filter.eventually_lt_of_limsup_lt hT)
  let N : ℕ := max M N₁
  have hN_lt : ω {N} < ω (↑T : Set ℕ) := hN₁ N (le_max_right M N₁)
  have hT_ne : ω (↑T : Set ℕ) ≠ ⊤ := (hω'.2.1 (↑T : Set ℕ) T.finite_toSet).ne
  let m_real : ℝ := (ω (↑T : Set ℕ)).toReal + 1
  have hT_lt_m : ω (↑T : Set ℕ) < ENNReal.ofReal m_real := by
    rw [← ENNReal.ofReal_toReal hT_ne]
    exact (ENNReal.ofReal_lt_ofReal_iff (by dsimp only [m_real]; positivity)).mpr
      (by dsimp only [m_real]; linarith)
  obtain ⟨K, hK⟩ := hω'.2.2.2.2.1 m_real
  have htail_top : (∑' k : ℕ, ω {k + N}) = ⊤ := by
    by_contra hne
    have hpre_ne : (∑ i ∈ Finset.range N, ω {i}) ≠ ⊤ :=
      (ENNReal.sum_lt_top.mpr fun i _ ↦ hω'.2.1 {i} (Set.finite_singleton i)).ne
    have hsplit := Summable.sum_add_tsum_nat_add' (k := N) CompleteLattice.summable
      (f := fun i ↦ ω {i})
    rw [htsum] at hsplit
    exact ENNReal.add_ne_top.mpr ⟨hpre_ne, hne⟩ hsplit
  have hK_lt : ENNReal.ofReal K < ⨆ t : ℕ, ∑ i ∈ Finset.range t, ω {i + N} := by
    rw [← ENNReal.tsum_eq_iSup_nat, htail_top]; exact ENNReal.ofReal_lt_top
  obtain ⟨t₀, ht₀⟩ := lt_iSup_iff.mp hK_lt
  have hIcc_image : ∀ t : ℕ, Finset.Icc N (N + t) = (Finset.range (t + 1)).image (· + N) :=
    fun t ↦ by
      ext x; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨x - N, by omega, by omega⟩, fun ⟨i, hi, heq⟩ ↦ by omega⟩
  have hS0_le : ENNReal.ofReal K ≤ ∑' n : (↑(Finset.Icc N (N + t₀)) : Set ℕ), ω {↑n} := by
    rw [tsum_finset_eq_sum (fun n ↦ ω {n}) (Finset.Icc N (N + t₀)), hIcc_image t₀,
      Finset.sum_image fun _ _ _ _ h ↦ by omega]
    exact ht₀.le.trans (Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_succ t₀)))
  have hex : ∃ t : ℕ, ω (↑T : Set ℕ) < ω (↑(Finset.Icc N (N + t)) : Set ℕ) :=
    ⟨t₀, hT_lt_m.trans_le (hK _ hS0_le)⟩
  let m : ℕ := Nat.find hex
  have hm0 : m ≠ 0 := fun h0 ↦ by
    have hspec : ω (↑T : Set ℕ) < ω (↑(Finset.Icc N (N + m)) : Set ℕ) := Nat.find_spec hex
    rw [h0, add_zero, Finset.Icc_self, Finset.coe_singleton] at hspec
    exact lt_asymm hN_lt hspec
  refine ⟨N, m - 1, le_max_left M N₁, not_lt.mp (Nat.find_min hex (by omega : m - 1 < m)), ?_⟩
  have hspec := Nat.find_spec hex
  rwa [show N + (m - 1) + 1 = N + m by omega]

section BasisHelpers

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma coord_basis (b : SchauderBasis 𝕜 X) (n k : ℕ) :
    b.coord n (b k) = if n = k then 1 else 0 := by
  simp [b.ortho, Pi.single_apply]

private lemma coord_sum_eq_ite (b : SchauderBasis 𝕜 X) (A : Finset ℕ) (a : ℕ → 𝕜) (n : ℕ) :
    b.coord n (∑ i ∈ A, a i • b i) = if n ∈ A then a n else 0 := by
  classical
  rw [map_sum]
  simp [map_smul, coord_basis, Finset.sum_ite_eq]

private lemma coord_signedIndicatorVec (b : SchauderBasis 𝕜 X) (ε : ℕ → 𝕜) (A : Finset ℕ)
    (n : ℕ) : b.coord n (signedIndicatorVec b ε A) = if n ∈ A then ε n else 0 := by
  rw [signedIndicatorVec_def, coord_sum_eq_ite]

private lemma coord_indicatorVec (b : SchauderBasis 𝕜 X) (A : Finset ℕ) (n : ℕ) :
    b.coord n (indicatorVec b A) = if n ∈ A then 1 else 0 := by
  rw [← signedIndicatorVec_const_one, coord_signedIndicatorVec]

private lemma proj_eq_zero_of_supp_ge (b : SchauderBasis 𝕜 X) (M : ℕ) {w : X}
    (hge : ∀ n ∈ supp b w, M ≤ n) : b.proj M w = 0 := by
  rw [SchauderBasis.proj_apply]
  refine Finset.sum_eq_zero fun n hn ↦ ?_
  have hnM : n < M := Finset.mem_range.mp hn
  have h0 : b.coord n w = 0 := by
    by_contra hne
    exact absurd (hge n ((mem_supp b).mpr hne)) (not_le_of_gt hnM)
  rw [h0, zero_smul]

private lemma proj_eq_self_of_supp_lt (b : SchauderBasis 𝕜 X) (M : ℕ) {w : X}
    (hlt : ∀ n ∈ supp b w, n < M) : b.proj M w = w := by
  rw [proj_eq_finsetProj_range]
  exact (supp_subset_iff_eq_finsetProj b w (Finset.range M)).mp fun n hn ↦
    Finset.mem_coe.mpr (Finset.mem_range.mpr (hlt n hn))

private lemma supp_signedIndicatorVec_subset (b : SchauderBasis 𝕜 X) (ε : ℕ → 𝕜) (S : Finset ℕ) :
    supp b (signedIndicatorVec b ε S) ⊆ (S : Set ℕ) :=
  (supp_subset_iff_exists_sum b (signedIndicatorVec b ε S) S).mpr ⟨ε, signedIndicatorVec_def b ε S⟩

private lemma supp_indicatorVec_subset (b : SchauderBasis 𝕜 X) (S : Finset ℕ) :
    supp b (indicatorVec b S) ⊆ (S : Set ℕ) := by
  rw [← signedIndicatorVec_const_one]
  exact supp_signedIndicatorVec_subset b _ S

private lemma supp_smul_subset (b : SchauderBasis 𝕜 X) (c : 𝕜) (w : X) :
    supp b (c • w) ⊆ supp b w := by
  intro n hn; rw [mem_supp] at hn ⊢; intro h0
  rw [map_smul, h0, smul_zero] at hn; exact hn rfl

private lemma supp_proj_subset (b : SchauderBasis 𝕜 X) (M : ℕ) (x : X) :
    supp b (b.proj M x) ⊆ (Finset.range M : Set ℕ) := fun n hn ↦ by
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra hnot
  have hnotR : n ∉ Finset.range M := fun h ↦ hnot (Finset.mem_range.mp h)
  rw [mem_supp, SchauderBasis.proj_apply, coord_sum_eq_ite, ite_eq_right hnotR] at hn
  exact hn rfl

private lemma isGreedySet_proj (b : SchauderBasis 𝕜 X) {x : X} {m M : ℕ} {Λ : Finset ℕ}
    (hΛ : IsGreedySet b x m Λ) (hΛM : ∀ n ∈ Λ, n < M) :
    IsGreedySet b (b.proj M x) m Λ := by
  have hΛ' := (isGreedySet_iff b x m Λ).mp hΛ
  refine (isGreedySet_iff b (b.proj M x) m Λ).mpr ⟨hΛ'.1, fun n hnΛ k hkΛ ↦ ?_⟩
  rw [SchauderBasis.proj_apply, coord_sum_eq_ite, coord_sum_eq_ite,
    ite_eq_left (Finset.mem_range.mpr (hΛM n hnΛ))]
  split_ifs
  · exact hΛ'.2 n hnΛ k hkΛ
  · simp

private lemma isGreedySet_signedIndicator_add (b : SchauderBasis 𝕜 X) {A S : Finset ℕ}
    {ε δ : ℕ → 𝕜} (hdisj : Disjoint A S) (hε : IsSignSeq ε) (hδ : IsSignSeq δ) :
    IsGreedySet b (signedIndicatorVec b ε A + signedIndicatorVec b δ S) S.card S := by
  refine (isGreedySet_iff _ _ _ _).mpr ⟨rfl, fun n hn k hk ↦ ?_⟩
  have hnA : n ∉ A := Finset.disjoint_right.mp hdisj hn
  have hn1 : ‖b.coord n (signedIndicatorVec b ε A + signedIndicatorVec b δ S)‖ = 1 := by
    rw [map_add, coord_signedIndicatorVec, coord_signedIndicatorVec,
      ite_eq_right hnA, ite_eq_left hn, zero_add]
    exact (isSignSeq_iff δ).mp hδ n
  have hk1 :
      ‖b.coord k (signedIndicatorVec b ε A + signedIndicatorVec b δ S)‖ ≤ 1 := by
    rw [map_add, coord_signedIndicatorVec, coord_signedIndicatorVec, ite_eq_right hk, add_zero]
    split_ifs
    · exact ((isSignSeq_iff ε).mp hε k).le
    · simp
  exact hk1.trans_eq hn1.symm

private lemma finsetProj_proj_eq (b : SchauderBasis 𝕜 X) {A : Finset ℕ} {M : ℕ}
    (hAM : ∀ n ∈ A, n < M) (x : X) :
    finsetProj b A (b.proj M x) = finsetProj b A x := by
  rw [finsetProj_apply, finsetProj_apply]
  refine Finset.sum_congr rfl fun n hnA ↦ ?_
  rw [SchauderBasis.proj_apply, coord_sum_eq_ite, ite_eq_left (Finset.mem_range.mpr (hAM n hnA))]

private lemma omegaSigmaError_le_norm (b : SchauderBasis 𝕜 X) (ω : Set ℕ → ℝ≥0∞)
    (P A : Finset ℕ) (x : X) (a : ℕ → 𝕜)
    (hw : ω (↑(A \ P) : Set ℕ) ≤ ω (↑(P \ A) : Set ℕ)) :
    omegaSigmaError b ω P x ≤ ‖x - ∑ n ∈ A, a n • b n‖ := by
  rw [omegaSigmaError_def]
  exact csInf_le ⟨0, fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ norm_nonneg _⟩ ⟨A, a, hw, rfl⟩

private lemma omegaSigmaError_le_of_disjoint (b : SchauderBasis 𝕜 X) (ω : Set ℕ → ℝ≥0∞)
    {P A : Finset ℕ} (x : X) (a : ℕ → 𝕜) (hdisj : Disjoint A P)
    (hw : ω (↑A : Set ℕ) ≤ ω (↑P : Set ℕ)) :
    omegaSigmaError b ω P x ≤ ‖x - ∑ n ∈ A, a n • b n‖ := by
  refine omegaSigmaError_le_norm b ω P A x a ?_
  rwa [Finset.sdiff_eq_self_iff_disjoint.mpr hdisj,
    Finset.sdiff_eq_self_iff_disjoint.mpr hdisj.symm]

private lemma norm_left_le_of_omegaSemiGreedy (b : SchauderBasis 𝕜 X) [CompleteSpace X]
    {ω : Set ℕ → ℝ≥0∞} {C_s : ℝ} (hsg : IsOmegaSemiGreedyWith b ω C_s)
    {u v : X} {M : ℕ} {G : Finset ℕ} {m : ℕ}
    (hu : ∀ n ∈ supp b u, n < M) (hv : ∀ n ∈ supp b v, M ≤ n)
    (hG : ∀ n ∈ G, M ≤ n) (hGg : IsGreedySet b (u + v) m G)
    {R : ℝ} (hsig : omegaSigmaError b ω G (u + v) ≤ R) :
    ‖u‖ ≤ basisConst b * C_s * R := by
  have hsg' := (isOmegaSemiGreedyWith_iff b ω C_s).mp hsg
  obtain ⟨cg, hcg⟩ := exists_isChebyshevGreedySum b (u + v) G
  have hcg' := (isChebyshevGreedySum_iff b (u + v) G cg).mp hcg
  have hproj : b.proj M ((u + v) - cg) = u := by
    rw [map_sub, map_add, proj_eq_self_of_supp_lt b M hu, proj_eq_zero_of_supp_ge b M hv,
      proj_eq_zero_of_supp_ge b M fun n hn ↦ hG n (Finset.mem_coe.mp (hcg'.1 hn)),
      add_zero, sub_zero]
  have hKb0 : 0 ≤ basisConst b := zero_le_one.trans (one_le_basisConst b)
  calc ‖u‖ = ‖b.proj M ((u + v) - cg)‖ := by rw [hproj]
    _ ≤ basisConst b * ‖(u + v) - cg‖ := norm_proj_le_basisConst b M _
    _ ≤ basisConst b * (C_s * omegaSigmaError b ω G (u + v)) :=
        mul_le_mul_of_nonneg_left (hsg'.2 (u + v) m G cg hGg hcg) hKb0
    _ ≤ basisConst b * (C_s * R) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsig (zero_le_one.trans hsg'.1)) hKb0
    _ = basisConst b * C_s * R := by ring

private lemma norm_right_le_of_omegaSemiGreedy (b : SchauderBasis 𝕜 X) [CompleteSpace X]
    {ω : Set ℕ → ℝ≥0∞} {C_s : ℝ} (hsg : IsOmegaSemiGreedyWith b ω C_s)
    {u v : X} {M : ℕ} {G : Finset ℕ} {m : ℕ}
    (hu : ∀ n ∈ supp b u, n < M) (hv : ∀ n ∈ supp b v, M ≤ n)
    (hG : ∀ n ∈ G, n < M) (hGg : IsGreedySet b (u + v) m G)
    {R : ℝ} (hsig : omegaSigmaError b ω G (u + v) ≤ R) :
    ‖v‖ ≤ (basisConst b + 1) * C_s * R := by
  have hsg' := (isOmegaSemiGreedyWith_iff b ω C_s).mp hsg
  obtain ⟨cg, hcg⟩ := exists_isChebyshevGreedySum b (u + v) G
  have hcg' := (isChebyshevGreedySum_iff b (u + v) G cg).mp hcg
  have hproj : b.proj M ((u + v) - cg) = u - cg := by
    rw [map_sub, map_add, proj_eq_self_of_supp_lt b M hu, proj_eq_zero_of_supp_ge b M hv,
      proj_eq_self_of_supp_lt b M fun n hn ↦ hG n (Finset.mem_coe.mp (hcg'.1 hn)), add_zero]
  have hv_eq : v = ((u + v) - cg) - b.proj M ((u + v) - cg) := by rw [hproj]; abel
  have hKb0 : 0 ≤ basisConst b := zero_le_one.trans (one_le_basisConst b)
  calc ‖v‖ = ‖((u + v) - cg) - b.proj M ((u + v) - cg)‖ := by conv_lhs => rw [hv_eq]
    _ ≤ ‖(u + v) - cg‖ + ‖b.proj M ((u + v) - cg)‖ := norm_sub_le _ _
    _ ≤ ‖(u + v) - cg‖ + basisConst b * ‖(u + v) - cg‖ :=
        add_le_add le_rfl (norm_proj_le_basisConst b M _)
    _ = (basisConst b + 1) * ‖(u + v) - cg‖ := by ring
    _ ≤ (basisConst b + 1) * (C_s * omegaSigmaError b ω G (u + v)) :=
        mul_le_mul_of_nonneg_left (hsg'.2 (u + v) m G cg hGg hcg) (by linarith)
    _ ≤ (basisConst b + 1) * (C_s * R) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hsig (zero_le_one.trans hsg'.1)) (by linarith)
    _ = (basisConst b + 1) * C_s * R := by ring

private lemma norm_signedIndicatorVec_le_card_mul (b : SchauderBasis 𝕜 X)
    (hb : b.IsSeminormalized) (ε : ℕ → 𝕜) (hε : IsSignSeq ε) (F : Finset ℕ) :
    ‖signedIndicatorVec b ε F‖ ≤ (F.card : ℝ) * basisUpperConst b := by
  have hed1 := ed1_bounds hb
  rw [signedIndicatorVec_def]
  calc ‖∑ n ∈ F, ε n • b n‖ ≤ ∑ n ∈ F, ‖ε n • b n‖ := norm_sum_le _ _
    _ = ∑ n ∈ F, ‖b n‖ := Finset.sum_congr rfl fun n _ ↦ by
        rw [norm_smul, (isSignSeq_iff ε).mp hε n, one_mul]
    _ ≤ ∑ _ ∈ F, basisUpperConst b := Finset.sum_le_sum fun n _ ↦ (hed1.2.1 n).2
    _ = (F.card : ℝ) * basisUpperConst b := by rw [Finset.sum_const, nsmul_eq_mul]

private lemma basisLowerConst_div_basisConst_le_norm_signedIndicator (b : SchauderBasis 𝕜 X)
    [CompleteSpace X] (hb : b.IsSeminormalized) {B : Finset ℕ} (hB : B.Nonempty)
    {δ : ℕ → 𝕜} (hδ : IsSignSeq δ) :
    basisLowerConst b / basisConst b ≤ ‖signedIndicatorVec b δ B‖ := by
  have hed1 := ed1_bounds hb
  have hKb_pos : 0 < basisConst b := zero_lt_one.trans_le (one_le_basisConst b)
  let j : ℕ := B.min' hB
  have hproj : b.proj (j + 1) (signedIndicatorVec b δ B) = δ j • b j := by
    rw [SchauderBasis.proj_apply, Finset.sum_eq_single j]
    · rw [coord_signedIndicatorVec, ite_eq_left (Finset.min'_mem B hB)]
    · intro i hi hne
      have hi_lt : i < j + 1 := Finset.mem_range.mp hi
      have hnot : i ∉ B := fun hmem ↦ by have := Finset.min'_le B i hmem; omega
      rw [coord_signedIndicatorVec, ite_eq_right hnot, zero_smul]
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_self j)))
  have hnorm_j : basisLowerConst b ≤ ‖δ j • b j‖ := by
    rw [norm_smul, (isSignSeq_iff δ).mp hδ j, one_mul]; exact (hed1.2.1 j).1
  rw [div_le_iff₀ hKb_pos]
  calc basisLowerConst b ≤ ‖b.proj (j + 1) (signedIndicatorVec b δ B)‖ := by rwa [hproj]
    _ ≤ basisConst b * ‖signedIndicatorVec b δ B‖ := norm_proj_le_basisConst b (j + 1) _
    _ = ‖signedIndicatorVec b δ B‖ * basisConst b := mul_comm _ _

private lemma norm_signedIndicator_le_of_bound_and_nonempty (b : SchauderBasis 𝕜 X)
    [CompleteSpace X] (hb : b.IsSeminormalized) {A B : Finset ℕ} (hB : B.Nonempty)
    {ε δ : ℕ → 𝕜} (hδ : IsSignSeq δ) {K : ℝ} (hK : 0 ≤ K)
    (hA : ‖signedIndicatorVec b ε A‖ ≤ K) :
    ‖signedIndicatorVec b ε A‖ ≤
      (K * basisConst b / basisLowerConst b) * ‖signedIndicatorVec b δ B‖ := by
  have hed1 := ed1_bounds hb
  have hKb1 : 1 ≤ basisConst b := one_le_basisConst b
  have hB_low := basisLowerConst_div_basisConst_le_norm_signedIndicator b hb hB hδ
  have h1 : K = (K * basisConst b / basisLowerConst b) * (basisLowerConst b / basisConst b) := by
    field_simp [hed1.1.ne', (zero_lt_one.trans_le hKb1).ne']
  have hC0 : 0 ≤ K * basisConst b / basisLowerConst b :=
    div_nonneg (mul_nonneg hK (zero_le_one.trans hKb1)) hed1.1.le
  exact (hA.trans_eq h1).trans (mul_le_mul_of_nonneg_left hB_low hC0)

private lemma isOmegaDisjointSuperDemocratic_of_isOmegaSuperDemocratic (b : SchauderBasis 𝕜 X)
    {ω : Set ℕ → ℝ≥0∞} (hfull : IsOmegaSuperDemocratic b ω) :
    IsOmegaDisjointSuperDemocratic b ω := by
  obtain ⟨C, hC⟩ := (isOmegaSuperDemocratic_iff b ω).mp hfull
  have hC' := (isOmegaSuperDemocraticWith_iff b ω C).mp hC
  exact (isOmegaDisjointSuperDemocratic_iff b ω).mpr
    ⟨C, (isOmegaDisjointSuperDemocraticWith_iff b ω C).mpr
      ⟨hC'.1, fun A B ε δ hw _ hε hδ ↦ hC'.2 A B ε δ hw hε hδ⟩⟩

private lemma norm_indicatorVec_Icc_succ_le (b : SchauderBasis 𝕜 X) [CompleteSpace X]
    (hb : b.IsSeminormalized) (N k : ℕ) :
    ‖indicatorVec b (Finset.Icc N (N + k + 1))‖ ≤
      (basisUpperConst b / basisLowerConst b * basisConst b + 1) *
        ‖indicatorVec b (Finset.Icc N (N + k))‖ := by
  have hed1 := ed1_bounds hb
  let E : Finset ℕ := Finset.Icc N (N + k)
  let F : Finset ℕ := Finset.Icc N (N + k + 1)
  have hF_ins : F = insert (N + k + 1) E := by
    ext x; simp only [F, E, Finset.mem_insert, Finset.mem_Icc]; omega
  have hF_vec : indicatorVec b F = b (N + k + 1) + indicatorVec b E := by
    rw [indicatorVec_def, hF_ins, Finset.sum_insert (by simp [E]), ← indicatorVec_def]
  have hproj : b.proj (N + 1) (indicatorVec b E) = b N := by
    rw [SchauderBasis.proj_apply, Finset.sum_eq_single N]
    · rw [coord_indicatorVec, ite_eq_left (Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_add_right N k⟩),
        one_smul]
    · intro i hi hne
      have hi_lt : i < N + 1 := Finset.mem_range.mp hi
      have hnotE : i ∉ E := by simp only [E, Finset.mem_Icc]; omega
      rw [coord_indicatorVec, ite_eq_right hnotE, zero_smul]
    · intro hnotR; exact False.elim (hnotR (Finset.mem_range.mpr (Nat.lt_succ_self N)))
  have hnorm_N : basisLowerConst b ≤ basisConst b * ‖indicatorVec b E‖ := by
    calc basisLowerConst b ≤ ‖b N‖ := (hed1.2.1 N).1
      _ = ‖b.proj (N + 1) (indicatorVec b E)‖ := by rw [hproj]
      _ ≤ basisConst b * ‖indicatorVec b E‖ := norm_proj_le_basisConst b (N + 1) _
  have hnorm_succ : ‖b (N + k + 1)‖ ≤
      (basisUpperConst b / basisLowerConst b * basisConst b) * ‖indicatorVec b E‖ := by
    calc ‖b (N + k + 1)‖ ≤ basisUpperConst b := (hed1.2.1 (N + k + 1)).2
      _ = (basisUpperConst b / basisLowerConst b) * basisLowerConst b := by
          field_simp [hed1.1.ne']
      _ ≤ (basisUpperConst b / basisLowerConst b) * (basisConst b * ‖indicatorVec b E‖) :=
          mul_le_mul_of_nonneg_left hnorm_N (div_nonneg (hed1.1.le.trans hed1.2.2) hed1.1.le)
      _ = (basisUpperConst b / basisLowerConst b * basisConst b) * ‖indicatorVec b E‖ := by ring
  calc ‖indicatorVec b F‖ = ‖b (N + k + 1) + indicatorVec b E‖ := by rw [hF_vec]
    _ ≤ ‖b (N + k + 1)‖ + ‖indicatorVec b E‖ := norm_add_le _ _
    _ ≤ (basisUpperConst b / basisLowerConst b * basisConst b) * ‖indicatorVec b E‖ +
          ‖indicatorVec b E‖ := add_le_add hnorm_succ le_rfl
    _ = (basisUpperConst b / basisLowerConst b * basisConst b + 1) * ‖indicatorVec b E‖ := by ring

end BasisHelpers

end Helpers

/-! ### Section 2: Proposition 4.3 and Remark 4.4 -/

section Prop43AndRemark44

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma norm_signedIndicator_lt_singleton_of_omegaSemiGreedy (b : SchauderBasis 𝕜 X)
    [CompleteSpace X] (hb : b.IsSeminormalized) {ω : Set ℕ → ℝ≥0∞} {C_s : ℝ}
    (hsg : IsOmegaSemiGreedyWith b ω C_s) {k₀ : ℕ} {B₂ : Finset ℕ}
    (hk₀ : ∀ n ∈ B₂, k₀ < n) (hwt : ω (↑B₂ : Set ℕ) ≤ ω {k₀}) {ε : ℕ → 𝕜}
    (hε : IsSignSeq ε) :
    ‖signedIndicatorVec b ε B₂‖ ≤ (basisConst b + 1) * C_s * basisUpperConst b := by
  have hed1 := ed1_bounds hb
  have hk₀_not : k₀ ∉ B₂ := fun hmem ↦ lt_irrefl _ (hk₀ k₀ hmem)
  have hsing : b k₀ = signedIndicatorVec b (fun _ ↦ 1) {k₀} := by
    rw [signedIndicatorVec_def, Finset.sum_singleton, one_smul]
  let x : X := b k₀ + signedIndicatorVec b ε B₂
  have hdisj : Disjoint B₂ {k₀} := Finset.disjoint_singleton_right.mpr hk₀_not
  have hk₀g : IsGreedySet b x 1 {k₀} := by
    have hx_eq : x = signedIndicatorVec b ε B₂ + signedIndicatorVec b (fun _ ↦ 1) {k₀} := by
      dsimp only [x]; rw [← hsing, add_comm]
    rw [hx_eq]
    simpa only [Finset.card_singleton] using
      isGreedySet_signedIndicator_add b hdisj hε isSignSeq_const_one
  have hsig : omegaSigmaError b ω {k₀} x ≤ basisUpperConst b := by
    have hsub : x - ∑ n ∈ B₂, ε n • b n = b k₀ := by
      dsimp only [x]; rw [← signedIndicatorVec_def]; abel
    calc omegaSigmaError b ω {k₀} x ≤ ‖x - ∑ n ∈ B₂, ε n • b n‖ :=
          omegaSigmaError_le_of_disjoint b ω x ε hdisj (by simpa only [Finset.coe_singleton])
      _ = ‖b k₀‖ := by rw [hsub]
      _ ≤ basisUpperConst b := (hed1.2.1 k₀).2
  refine norm_right_le_of_omegaSemiGreedy b hsg (u := b k₀) (v := signedIndicatorVec b ε B₂)
    (M := k₀ + 1) (G := {k₀}) (m := 1) ?_
    (fun n hn ↦ hk₀ n (Finset.mem_coe.mp (supp_signedIndicatorVec_subset b ε B₂ hn)))
    (fun n hn ↦ by rw [Finset.mem_singleton.mp hn]; exact Nat.lt_succ_self k₀) hk₀g hsig
  intro n hn; rw [mem_supp, coord_basis] at hn; by_cases hnk : n = k₀ <;> simp [hnk] at hn ⊢

private lemma exists_bound_signedIndicator_image_of_tsum_lt_top (b : SchauderBasis 𝕜 X)
    (hb : b.IsSeminormalized) {ω : Set ℕ → ℝ≥0∞} (hω : IsStructuredWeight ω)
    (u : ℕ → ℕ) (hu : StrictMono u) (htsum : (∑' k : ℕ, ω {u k}) < ⊤)
    {C_tail : ℝ} (hC_tail0 : 0 ≤ C_tail)
    (htail_bd : ∀ (B₂ : Finset ℕ) (ε' : ℕ → 𝕜),
      (∀ n ∈ B₂, u 0 < n) → ω (↑B₂ : Set ℕ) < ω {u 0} → IsSignSeq ε' →
      ‖signedIndicatorVec b ε' B₂‖ ≤ C_tail) :
    ∃ C_bd : ℝ, 0 ≤ C_bd ∧ ∀ (F : Finset ℕ) (ε' : ℕ → 𝕜), IsSignSeq ε' →
      ‖signedIndicatorVec b ε' (F.image u)‖ ≤ C_bd := by
  classical
  have hω' := (isStructuredWeight_def ω).mp hω
  have hed1 := ed1_bounds hb
  have hc₂0 : 0 ≤ basisUpperConst b := hed1.1.le.trans hed1.2.2
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    hω'.2.2.2.1 (ω {u 0}) (hω'.2.2.1 {u 0} (Set.singleton_nonempty (u 0)))
  obtain ⟨N, hN1, htail⟩ := exists_tail_lt_of_tsum_lt_top htsum hδ_pos
  refine ⟨(N : ℝ) * basisUpperConst b + C_tail, by positivity, fun F ε' hε' ↦ ?_⟩
  let F₁ : Finset ℕ := F.filter (· < N)
  let F₂ : Finset ℕ := F.filter (N ≤ ·)
  let B₁ : Finset ℕ := F₁.image u
  let B₂ : Finset ℕ := F₂.image u
  have hB_split : signedIndicatorVec b ε' (F.image u) =
      signedIndicatorVec b ε' B₁ + signedIndicatorVec b ε' B₂ := by
    simp only [signedIndicatorVec_def, B₁, B₂]
    have hdisj : Disjoint (F₁.image u) (F₂.image u) :=
      (Finset.disjoint_image hu.injective).mpr (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega)
    have hunion : F₁.image u ∪ F₂.image u = F.image u := by
      rw [← Finset.image_union]; congr 1
      ext k; by_cases hk : k ∈ F <;> simp [F₁, F₂, hk]; omega
    rw [← Finset.sum_union hdisj, hunion]
  have hB₁_le : ‖signedIndicatorVec b ε' B₁‖ ≤ (N : ℝ) * basisUpperConst b := by
    have hcard : B₁.card ≤ N := by
      calc B₁.card ≤ F₁.card := Finset.card_image_le
        _ ≤ (Finset.range N).card :=
            Finset.card_le_card fun k hk ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
        _ = N := Finset.card_range N
    exact (norm_signedIndicatorVec_le_card_mul b hb ε' hε' B₁).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hc₂0)
  have hF₂_ge : ∀ k ∈ F₂, N ≤ k := fun k hk ↦ (Finset.mem_filter.mp hk).2
  have hu0_gt : ∀ n ∈ B₂, u 0 < n := fun n hn ↦ by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hn
    exact hu (lt_of_lt_of_le hN1 (hF₂_ge k hk))
  have hB₂_wt : ω (↑B₂ : Set ℕ) < ω {u 0} := by
    refine hδ (↑B₂ : Set ℕ) ?_
    rw [tsum_finset_eq_sum (fun n ↦ ω {n}) B₂, Finset.sum_image fun _ _ _ _ h ↦ hu.injective h,
      ← tsum_finset_eq_sum (fun k ↦ ω {u k}) F₂]
    exact htail F₂ hF₂_ge
  calc ‖signedIndicatorVec b ε' (F.image u)‖
      = ‖signedIndicatorVec b ε' B₁ + signedIndicatorVec b ε' B₂‖ := by rw [hB_split]
    _ ≤ ‖signedIndicatorVec b ε' B₁‖ + ‖signedIndicatorVec b ε' B₂‖ := norm_add_le _ _
    _ ≤ (N : ℝ) * basisUpperConst b + C_tail :=
        add_le_add hB₁_le (htail_bd B₂ ε' hu0_gt hB₂_wt hε')

private lemma hasSubseqEquivalentToC0_of_image_bounded (b : SchauderBasis 𝕜 X) [CompleteSpace X]
    (hb : b.IsSeminormalized) (u : ℕ → ℕ) (hu : StrictMono u) {C_bd : ℝ} (hC0 : 0 ≤ C_bd)
    (hbd : ∀ (F : Finset ℕ) (ε' : ℕ → 𝕜), IsSignSeq ε' →
      ‖signedIndicatorVec b ε' (F.image u)‖ ≤ C_bd) :
    HasSubseqEquivalentToC0 b := by
  let subSpan := (Submodule.span 𝕜 (Set.range fun i ↦ b (u i))).topologicalClosure
  have : CompleteSpace subSpan := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hsub_semi : (b.subsequence u hu).IsSeminormalized := isSeminormalized_subsequence hb u hu
  refine (hasSubseqEquivalentToC0_iff b).mpr ⟨u, hu,
    (isEquivalentToC0_iff (b.subsequence u hu)).mp
      (isEquivalentToC0_of_bounded_signedIndicator (b.subsequence u hu) hsub_semi hC0
        fun F ε hε ↦ ?_)⟩
  classical
  let ε' : ℕ → 𝕜 := Function.extend u ε (fun _ ↦ 1)
  have hε'_u : ∀ k : ℕ, ε' (u k) = ε k := fun k ↦ hu.injective.extend_apply ε (fun _ ↦ 1) k
  have hε' : IsSignSeq ε' := (isSignSeq_iff ε').mpr fun n ↦ by
    by_cases h : ∃ k : ℕ, u k = n
    · obtain ⟨k, rfl⟩ := h; rw [hε'_u k]; exact (isSignSeq_iff ε).mp hε k
    · dsimp only [ε']; rw [Function.extend_apply' _ _ _ h, norm_one]
  have hcoe_eq : ((signedIndicatorVec (b.subsequence u hu) ε F : subSpan) : X) =
      signedIndicatorVec b ε' (F.image u) := by
    rw [signedIndicatorVec_def, signedIndicatorVec_def, Submodule.coe_sum,
      Finset.sum_image (fun _ _ _ _ hij ↦ hu.injective hij)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Submodule.coe_smul_of_tower, SchauderBasis.coe_subsequence_apply, hε'_u k]
  calc ‖signedIndicatorVec (b.subsequence u hu) ε F‖
      = ‖((signedIndicatorVec (b.subsequence u hu) ε F : subSpan) : X)‖ :=
          (Submodule.norm_coe _).symm
    _ = ‖signedIndicatorVec b ε' (F.image u)‖ := by rw [hcoe_eq]
    _ ≤ C_bd := hbd F ε' hε'

/-- If `b` is `C_s`-`ω`-semi-greedy for a structured weight `ω` and `ω B ≤ limsup_n ω {n}`, then
`‖signedIndicatorVec b ε B‖ ≤ 2 * basisConst b * C_s * basisUpperConst b` for every sign
sequence `ε`. -/
theorem omegaSemiGreedy_bound_of_le_limsup (b : SchauderBasis 𝕜 X) [CompleteSpace X]
    (hb : b.IsSeminormalized) {ω : Set ℕ → ℝ≥0∞} (hω : IsStructuredWeight ω)
    {C_s : ℝ} (hsg : IsOmegaSemiGreedyWith b ω C_s) {B : Finset ℕ}
    (hB : ω (↑B : Set ℕ) ≤ Filter.limsup (fun n : ℕ ↦ ω {n}) Filter.atTop)
    {ε : ℕ → 𝕜} (hε : IsSignSeq ε) :
    ‖signedIndicatorVec b ε B‖ ≤ 2 * basisConst b * C_s * basisUpperConst b := by
  have hed1 := ed1_bounds hb
  obtain ⟨N₁, N₂, hMN₁, hB_lt, hN₁₂, hwt⟩ := exists_gt_pair_of_le_limsup hω B hB
  let P : Finset ℕ := {N₁, N₂}
  have hdisj : Disjoint B P := Finset.disjoint_right.mpr fun n hn hnB ↦ by
    rcases Finset.mem_insert.mp hn with rfl | hn2
    · exact lt_irrefl _ (hB_lt n hnB)
    · rw [Finset.mem_singleton.mp hn2] at hnB; exact lt_asymm hN₁₂ (hB_lt N₂ hnB)
  have hP_vec : b N₁ + b N₂ = signedIndicatorVec b (fun _ ↦ 1) P := by
    rw [signedIndicatorVec_def, Finset.sum_pair hN₁₂.ne, one_smul, one_smul]
  let x : X := signedIndicatorVec b ε B + (b N₁ + b N₂)
  have hPg : IsGreedySet b x 2 P := by
    have hx_eq : x = signedIndicatorVec b ε B + signedIndicatorVec b (fun _ ↦ 1) P := by
      dsimp only [x]; rw [hP_vec]
    have hP_card : P.card = 2 := Finset.card_pair hN₁₂.ne
    rw [hx_eq, ← hP_card]
    exact isGreedySet_signedIndicator_add b hdisj hε isSignSeq_const_one
  have hsig_le : omegaSigmaError b ω P x ≤ 2 * basisUpperConst b := by
    have hsub : x - ∑ n ∈ B, ε n • b n = b N₁ + b N₂ := by
      dsimp only [x]; rw [← signedIndicatorVec_def]; abel
    have hwP : ω (↑B : Set ℕ) ≤ ω (↑P : Set ℕ) := by
      simpa only [P, Finset.coe_insert, Finset.coe_singleton] using hwt.le
    calc omegaSigmaError b ω P x ≤ ‖x - ∑ n ∈ B, ε n • b n‖ :=
          omegaSigmaError_le_of_disjoint b ω x ε hdisj hwP
      _ = ‖b N₁ + b N₂‖ := by rw [hsub]
      _ ≤ ‖b N₁‖ + ‖b N₂‖ := norm_add_le _ _
      _ ≤ basisUpperConst b + basisUpperConst b := add_le_add (hed1.2.1 N₁).2 (hed1.2.1 N₂).2
      _ = 2 * basisUpperConst b := by ring
  have hres := norm_left_le_of_omegaSemiGreedy b hsg (u := signedIndicatorVec b ε B)
    (v := b N₁ + b N₂) (M := B.sup id + 1) (G := P) (m := 2)
    (fun n hn ↦ Nat.lt_succ_of_le
      (Finset.le_sup (f := id) (Finset.mem_coe.mp (supp_signedIndicatorVec_subset b ε B hn))))
    (fun n hn ↦ by
      rw [mem_supp, map_add, coord_basis, coord_basis] at hn
      by_cases h1 : n = N₁ <;> by_cases h2 : n = N₂ <;> simp [h1, h2] at hn <;> omega)
    (fun n hn ↦ by
      rcases Finset.mem_insert.mp hn with rfl | hn2
      · exact hMN₁
      · rw [Finset.mem_singleton.mp hn2]; exact hMN₁.trans hN₁₂.le)
    hPg hsig_le
  linarith

private lemma exists_bound_image_of_omegaSemiGreedy_tsum (b : SchauderBasis 𝕜 X) [CompleteSpace X]
    (hb : b.IsSeminormalized) {ω : Set ℕ → ℝ≥0∞} (hω : IsStructuredWeight ω)
    {C_s : ℝ} (hsg : IsOmegaSemiGreedyWith b ω C_s) (u : ℕ → ℕ) (hu : StrictMono u)
    (htsum : (∑' k : ℕ, ω {u k}) < ⊤) :
    ∃ C_bd : ℝ, 0 ≤ C_bd ∧ ∀ (F : Finset ℕ) (ε' : ℕ → 𝕜), IsSignSeq ε' →
      ‖signedIndicatorVec b ε' (F.image u)‖ ≤ C_bd := by
  have hsg' := (isOmegaSemiGreedyWith_iff b ω C_s).mp hsg
  have hed1 := ed1_bounds hb
  have hKb0 : 0 ≤ basisConst b := zero_le_one.trans (one_le_basisConst b)
  have hCs0 : 0 ≤ C_s := zero_le_one.trans hsg'.1
  have hc₂0 : 0 ≤ basisUpperConst b := hed1.1.le.trans hed1.2.2
  exact exists_bound_signedIndicator_image_of_tsum_lt_top b hb hω u hu htsum
    (C_tail := (basisConst b + 1) * C_s * basisUpperConst b) (by positivity)
    fun B₂ ε' hk₀ hwt hε' ↦
      norm_signedIndicator_lt_singleton_of_omegaSemiGreedy b hb hsg hk₀ hwt.le hε'

/-- If `b` is `ω`-semi-greedy for a structured weight `ω` and either `⨆ n, ω {n} = ⊤` or
`∑' n, ω {n} < ⊤`, then `b` is equivalent to the canonical basis of `c₀`. -/
theorem isEquivalentToC0_of_omegaSemiGreedy_iSup_or_tsum (b : SchauderBasis 𝕜 X) [CompleteSpace X]
    (hb : b.IsSeminormalized) {ω : Set ℕ → ℝ≥0∞} (hω : IsStructuredWeight ω)
    (hsg : IsOmegaSemiGreedy b ω)
    (hcase : (⨆ n : ℕ, ω {n}) = ⊤ ∨ (∑' n : ℕ, ω {n}) < ⊤) :
    IsEquivalentToC0 b := by
  obtain ⟨C_s, hC_s⟩ := (isOmegaSemiGreedy_iff b ω).mp hsg
  have hsg' := (isOmegaSemiGreedyWith_iff b ω C_s).mp hC_s
  have hed1 := ed1_bounds hb
  have hKb0 : 0 ≤ basisConst b := zero_le_one.trans (one_le_basisConst b)
  have hCs0 : 0 ≤ C_s := zero_le_one.trans hsg'.1
  have hc₂0 : 0 ≤ basisUpperConst b := hed1.1.le.trans hed1.2.2
  rcases hcase with hsup | htsum
  · refine isEquivalentToC0_of_bounded_signedIndicator b hb
      (C := 2 * basisConst b * C_s * basisUpperConst b) (by positivity) fun B ε hε ↦ ?_
    refine omegaSemiGreedy_bound_of_le_limsup b hb hω hC_s ?_ hε
    rw [limsup_eq_top_of_iSup_eq_top hω hsup]; exact le_top
  · obtain ⟨C_bd, hC_bd0, hbd⟩ := exists_bound_image_of_omegaSemiGreedy_tsum b hb hω hC_s
      id strictMono_id (by simpa only [id_eq] using htsum)
    refine isEquivalentToC0_of_bounded_signedIndicator b hb hC_bd0 fun B ε hε ↦ ?_
    simpa only [Finset.image_id] using hbd B ε hε

/-- If `b` is `ω`-semi-greedy for a structured weight `ω` and `⨅ n, ω {n} = 0`, then `b` has a
subsequence equivalent to the canonical basis of `c₀`. -/
theorem hasSubseqEquivalentToC0_of_omegaSemiGreedy_iInf_zero (b : SchauderBasis 𝕜 X)
    [CompleteSpace X] (hb : b.IsSeminormalized) {ω : Set ℕ → ℝ≥0∞}
    (hω : IsStructuredWeight ω) (hsg : IsOmegaSemiGreedy b ω)
    (hinf : (⨅ n : ℕ, ω {n}) = 0) :
    HasSubseqEquivalentToC0 b := by
  obtain ⟨C_s, hC_s⟩ := (isOmegaSemiGreedy_iff b ω).mp hsg
  obtain ⟨u, hu, htsum⟩ := exists_strictMono_tsum_lt_top hω hinf
  obtain ⟨C_bd, hC_bd0, hbd⟩ := exists_bound_image_of_omegaSemiGreedy_tsum b hb hω hC_s u hu htsum
  exact hasSubseqEquivalentToC0_of_image_bounded b hb u hu hC_bd0 hbd

/-- If `b` is `C_sd`-`ω`-disjoint superdemocratic for a structured weight `ω` and
`ω B ≤ limsup_n ω {n}`, then `‖signedIndicatorVec b ε B‖ ≤ 2 * C_sd * basisUpperConst b` for
every sign sequence `ε`. -/
theorem disjointSuperDemocratic_bound_of_le_limsup (b : SchauderBasis 𝕜 X)
    (hb : b.IsSeminormalized) {ω : Set ℕ → ℝ≥0∞} (hω : IsStructuredWeight ω)
    {C_sd : ℝ} (hsd : IsOmegaDisjointSuperDemocraticWith b ω C_sd) {B : Finset ℕ}
    (hB : ω (↑B : Set ℕ) ≤ Filter.limsup (fun n : ℕ ↦ ω {n}) Filter.atTop)
    {ε : ℕ → 𝕜} (hε : IsSignSeq ε) :
    ‖signedIndicatorVec b ε B‖ ≤ 2 * C_sd * basisUpperConst b := by
  have hsd' := (isOmegaDisjointSuperDemocraticWith_iff b ω C_sd).mp hsd
  have hed1 := ed1_bounds hb
  obtain ⟨N₁, N₂, _, hB_lt, hN₁₂, hwt⟩ := exists_gt_pair_of_le_limsup hω B hB
  let P : Finset ℕ := {N₁, N₂}
  have hdisj : Disjoint B P := Finset.disjoint_right.mpr fun n hn hnB ↦ by
    rcases Finset.mem_insert.mp hn with rfl | hn2
    · exact lt_irrefl _ (hB_lt n hnB)
    · rw [Finset.mem_singleton.mp hn2] at hnB; exact lt_asymm hN₁₂ (hB_lt N₂ hnB)
  have hw_le : ω (↑B : Set ℕ) ≤ ω (↑P : Set ℕ) := by
    simpa only [P, Finset.coe_insert, Finset.coe_singleton] using hwt.le
  have hP_norm : ‖signedIndicatorVec b (fun _ ↦ 1) P‖ ≤ 2 * basisUpperConst b := by
    rw [signedIndicatorVec_def, Finset.sum_pair hN₁₂.ne, one_smul, one_smul]
    calc ‖b N₁ + b N₂‖ ≤ ‖b N₁‖ + ‖b N₂‖ := norm_add_le _ _
      _ ≤ basisUpperConst b + basisUpperConst b := add_le_add (hed1.2.1 N₁).2 (hed1.2.1 N₂).2
      _ = 2 * basisUpperConst b := by ring
  calc ‖signedIndicatorVec b ε B‖
      ≤ C_sd * ‖signedIndicatorVec b (fun _ ↦ 1) P‖ :=
        hsd'.2 B P ε (fun _ ↦ 1) hw_le hdisj hε isSignSeq_const_one
    _ ≤ C_sd * (2 * basisUpperConst b) :=
        mul_le_mul_of_nonneg_left hP_norm (zero_le_one.trans hsd'.1)
    _ = 2 * C_sd * basisUpperConst b := by ring

private lemma exists_bound_image_of_disjointSD_tsum (b : SchauderBasis 𝕜 X)
    (hb : b.IsSeminormalized) {ω : Set ℕ → ℝ≥0∞} (hω : IsStructuredWeight ω)
    {C_sd : ℝ} (hsd : IsOmegaDisjointSuperDemocraticWith b ω C_sd) (u : ℕ → ℕ)
    (hu : StrictMono u) (htsum : (∑' k : ℕ, ω {u k}) < ⊤) :
    ∃ C_bd : ℝ, 0 ≤ C_bd ∧ ∀ (F : Finset ℕ) (ε' : ℕ → 𝕜), IsSignSeq ε' →
      ‖signedIndicatorVec b ε' (F.image u)‖ ≤ C_bd := by
  have hsd' := (isOmegaDisjointSuperDemocraticWith_iff b ω C_sd).mp hsd
  have hed1 := ed1_bounds hb
  refine exists_bound_signedIndicator_image_of_tsum_lt_top b hb hω u hu htsum
    (C_tail := C_sd * basisUpperConst b)
    (mul_nonneg (zero_le_one.trans hsd'.1) (hed1.1.le.trans hed1.2.2))
    fun B₂ ε' hk₀ hwt hε' ↦ ?_
  have hdisj : Disjoint B₂ {u 0} :=
    Finset.disjoint_singleton_right.mpr fun h ↦ lt_irrefl _ (hk₀ _ h)
  have h1 := hsd'.2 B₂ {u 0} ε' (fun _ ↦ 1) (by simpa only [Finset.coe_singleton] using hwt.le)
    hdisj hε' isSignSeq_const_one
  conv at h1 => rhs; rw [signedIndicatorVec_def, Finset.sum_singleton, one_smul]
  exact h1.trans (mul_le_mul_of_nonneg_left (hed1.2.1 (u 0)).2 (zero_le_one.trans hsd'.1))

/-- If `b` is `ω`-disjoint superdemocratic for a structured weight `ω` and either
`⨆ n, ω {n} = ⊤` or `∑' n, ω {n} < ⊤`, then `b` is equivalent to the canonical basis of `c₀`. -/
theorem isEquivalentToC0_of_omegaDisjointSuperDemocratic_iSup_or_tsum (b : SchauderBasis 𝕜 X)
    [CompleteSpace X] (hb : b.IsSeminormalized) {ω : Set ℕ → ℝ≥0∞}
    (hω : IsStructuredWeight ω) (hsd : IsOmegaDisjointSuperDemocratic b ω)
    (hcase : (⨆ n : ℕ, ω {n}) = ⊤ ∨ (∑' n : ℕ, ω {n}) < ⊤) :
    IsEquivalentToC0 b := by
  obtain ⟨C_sd, hCsd⟩ := (isOmegaDisjointSuperDemocratic_iff b ω).mp hsd
  have hsd' := (isOmegaDisjointSuperDemocraticWith_iff b ω C_sd).mp hCsd
  have hed1 := ed1_bounds hb
  have hCsd0 : 0 ≤ C_sd := zero_le_one.trans hsd'.1
  have hc₂0 : 0 ≤ basisUpperConst b := hed1.1.le.trans hed1.2.2
  rcases hcase with hsup | htsum
  · refine isEquivalentToC0_of_bounded_signedIndicator b hb
      (C := 2 * C_sd * basisUpperConst b) (by positivity) fun B ε hε ↦ ?_
    refine disjointSuperDemocratic_bound_of_le_limsup b hb hω hCsd ?_ hε
    rw [limsup_eq_top_of_iSup_eq_top hω hsup]; exact le_top
  · obtain ⟨C_bd, hC_bd0, hbd⟩ := exists_bound_image_of_disjointSD_tsum b hb hω hCsd
      id strictMono_id (by simpa only [id_eq] using htsum)
    refine isEquivalentToC0_of_bounded_signedIndicator b hb hC_bd0 fun B ε hε ↦ ?_
    simpa only [Finset.image_id] using hbd B ε hε

/-- If `b` is `ω`-disjoint superdemocratic for a structured weight `ω` and `⨅ n, ω {n} = 0`, then
`b` has a subsequence equivalent to the canonical basis of `c₀`. -/
theorem hasSubseqEquivalentToC0_of_omegaDisjointSuperDemocratic_iInf_zero (b : SchauderBasis 𝕜 X)
    [CompleteSpace X] (hb : b.IsSeminormalized) {ω : Set ℕ → ℝ≥0∞}
    (hω : IsStructuredWeight ω) (hsd : IsOmegaDisjointSuperDemocratic b ω)
    (hinf : (⨅ n : ℕ, ω {n}) = 0) :
    HasSubseqEquivalentToC0 b := by
  obtain ⟨C_sd, hCsd⟩ := (isOmegaDisjointSuperDemocratic_iff b ω).mp hsd
  obtain ⟨u, hu, htsum⟩ := exists_strictMono_tsum_lt_top hω hinf
  obtain ⟨C_bd, hC_bd0, hbd⟩ := exists_bound_image_of_disjointSD_tsum b hb hω hCsd u hu htsum
  exact hasSubseqEquivalentToC0_of_image_bounded b hb u hu hC_bd0 hbd

end Prop43AndRemark44

/-! ### Section 3: Theorem 4.5 -/

section Theorem45

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma isQuasiGreedy_of_omegaSemiGreedy_finite_case2
    (b : SchauderBasis 𝕜 X) [CompleteSpace X] (hb : b.IsSeminormalized)
    {ω : Set ℕ → ℝ≥0∞} (hω : IsStructuredWeight ω) {C_s : ℝ}
    (hsg : IsOmegaSemiGreedyWith b ω C_s) (htsum : (∑' n : ℕ, ω {n}) = ⊤)
    {x : X} {M_x m : ℕ} {A : Finset ℕ} (hsupp : supp b x ⊆ (Finset.range M_x : Set ℕ))
    (hAg : IsGreedySet b x m A)
    (hlim_lt : Filter.limsup (fun n : ℕ ↦ ω {n}) Filter.atTop < ω (↑A : Set ℕ)) :
    ‖x - finsetProj b A x‖ ≤
      (basisConst b * C_s * (1 + (basisConst b + 1) * C_s +
        basisUpperConst b * coordUpperConst b)) * ‖x‖ := by
  classical
  have hω' := (isStructuredWeight_def ω).mp hω
  have hsg' := (isOmegaSemiGreedyWith_iff b ω C_s).mp hsg
  have hed1 := ed1_bounds hb
  have hed2 := ed2_bounds hb
  have hKb0 : 0 ≤ basisConst b := zero_le_one.trans (one_le_basisConst b)
  have hCs0 : 0 ≤ C_s := zero_le_one.trans hsg'.1
  have hc₂0 : 0 ≤ basisUpperConst b := hed1.1.le.trans hed1.2.2
  have hc₂s0 : 0 ≤ coordUpperConst b := hed2.1.le.trans hed2.2.2
  have hAne : A.Nonempty := by
    by_contra hAe
    rw [Finset.not_nonempty_iff_eq_empty.mp hAe, Finset.coe_empty, hω'.1] at hlim_lt
    exact not_lt_of_ge bot_le hlim_lt
  have hAg' := (isGreedySet_iff b x m A).mp hAg
  let α : ℝ := A.inf' hAne (fun n ↦ ‖b.coord n x‖)
  by_cases hα0 : α = 0
  · have hsubA : supp b x ⊆ (A : Set ℕ) := fun k hk ↦ by
      rw [Finset.mem_coe]
      by_contra hkA
      have hle : ‖b.coord k x‖ ≤ α :=
        (Finset.le_inf'_iff hAne _).mpr fun n hn ↦ hAg'.2 n hn k hkA
      rw [hα0] at hle; exact (mem_supp b).mp hk (norm_le_zero_iff.mp hle)
    rw [(supp_subset_iff_eq_finsetProj b x A).mp hsubA, sub_self, norm_zero]; positivity
  · have hα : 0 < α :=
      lt_of_le_of_ne ((Finset.le_inf'_iff hAne _).mpr fun _ _ ↦ norm_nonneg _) (Ne.symm hα0)
    let M₀ : ℕ := max M_x (A.sup id + 1)
    obtain ⟨N, k, hM₀N, hE_le, hF_gt⟩ := exists_interval_pair_of_limsup_lt hω htsum M₀ hlim_lt
    let E : Finset ℕ := Finset.Icc N (N + k)
    let F : Finset ℕ := Finset.Icc N (N + k + 1)
    have hF_ins : F = insert (N + k + 1) E := by
      ext i; simp only [F, E, Finset.mem_insert, Finset.mem_Icc]; omega
    have hF_vec : indicatorVec b F = indicatorVec b E + b (N + k + 1) := by
      rw [indicatorVec_def, hF_ins, Finset.sum_insert (by simp [E]), ← indicatorVec_def, add_comm]
    have hA_lt : ∀ n ∈ A, n < M₀ := fun n hn ↦
      lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn)) (le_max_right _ _)
    have hx_lt : ∀ n ∈ supp b x, n < M₀ := fun n hn ↦
      lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_coe.mp (hsupp hn))) (le_max_left _ _)
    have hF_ge : ∀ n ∈ F, M₀ ≤ n := fun n hn ↦ hM₀N.trans (Finset.mem_Icc.mp hn).1
    have hE_ge : ∀ n ∈ E, M₀ ≤ n := fun n hn ↦ hM₀N.trans (Finset.mem_Icc.mp hn).1
    have hdisj_AF : Disjoint A F := Finset.disjoint_left.mpr fun n hnA hnF ↦
      lt_irrefl _ (lt_of_lt_of_le (hA_lt n hnA) (hF_ge n hnF))
    have hdisj_AE : Disjoint A E := Finset.disjoint_left.mpr fun n hnA hnE ↦
      lt_irrefl _ (lt_of_lt_of_le (hA_lt n hnA) (hE_ge n hnE))
    let y : X := (x - finsetProj b A x) + ((α : ℝ) : 𝕜) • indicatorVec b F
    have hy_coord : ∀ n : ℕ, b.coord n y =
        (if n ∈ A then 0 else b.coord n x) + (if n ∈ F then ((α : ℝ) : 𝕜) else 0) := fun n ↦ by
      dsimp only [y]
      rw [map_add, map_sub, map_smul, finsetProj_apply, coord_sum_eq_ite, coord_indicatorVec,
        smul_eq_mul, mul_ite, mul_one, mul_zero]
      split_ifs <;> ring
    have hFg : IsGreedySet b y F.card F := by
      refine (isGreedySet_iff b y F.card F).mpr ⟨rfl, fun n hnF r hrF ↦ ?_⟩
      have hnA : n ∉ A := Finset.disjoint_right.mp hdisj_AF hnF
      have hnx0 : b.coord n x = 0 := by
        by_contra hne; exact absurd (hx_lt n ((mem_supp b).mpr hne)) (not_lt_of_ge (hF_ge n hnF))
      have hn_norm : ‖b.coord n y‖ = α := by
        rw [hy_coord n, ite_eq_right hnA, ite_eq_left hnF, hnx0, zero_add,
          RCLike.norm_ofReal, abs_of_pos hα]
      have hr_norm : ‖b.coord r y‖ ≤ α := by
        rw [hy_coord r, ite_eq_right hrF, add_zero]
        split_ifs with hrA
        · rw [norm_zero]; exact hα.le
        · exact (Finset.le_inf'_iff hAne _).mpr fun q hqA ↦ hAg'.2 q hqA r hrA
      exact hr_norm.trans_eq hn_norm.symm
    have hsupp_sub : ∀ n ∈ supp b (x - finsetProj b A x), n < M₀ := fun n hn ↦ by
      rw [mem_supp, map_sub, finsetProj_apply, coord_sum_eq_ite] at hn
      by_cases hnA : n ∈ A
      · simp [hnA] at hn
      · rw [ite_eq_right hnA, sub_zero] at hn; exact hx_lt n ((mem_supp b).mpr hn)
    have hsig_y : omegaSigmaError b ω F y ≤ ‖x + ((α : ℝ) : 𝕜) • indicatorVec b F‖ := by
      have hsub : y - ∑ n ∈ A, (-b.coord n x) • b n = x + ((α : ℝ) : 𝕜) • indicatorVec b F := by
        have hneg : ∑ n ∈ A, (-b.coord n x) • b n = -finsetProj b A x := by
          rw [finsetProj_apply, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun n _ ↦ neg_smul _ _
        dsimp only [y]; rw [hneg]; abel
      exact (omegaSigmaError_le_of_disjoint b ω y _ hdisj_AF hF_gt.le).trans_eq (by rw [hsub])
    have hstep_y_raw := norm_left_le_of_omegaSemiGreedy b hsg (u := x - finsetProj b A x)
      (v := ((α : ℝ) : 𝕜) • indicatorVec b F) (M := M₀) (G := F) (m := F.card) hsupp_sub
      (fun n hn ↦ hF_ge n
        (Finset.mem_coe.mp (supp_indicatorVec_subset b F (supp_smul_subset _ _ _ hn))))
      hF_ge hFg hsig_y
    have hy_tri : ‖x + ((α : ℝ) : 𝕜) • indicatorVec b F‖ ≤
        ‖x‖ + α * ‖indicatorVec b E‖ + α * ‖b (N + k + 1)‖ := by
      rw [hF_vec, smul_add]
      calc ‖x + (((α : ℝ) : 𝕜) • indicatorVec b E + ((α : ℝ) : 𝕜) • b (N + k + 1))‖
          ≤ ‖x‖ + (‖((α : ℝ) : 𝕜) • indicatorVec b E‖ +
              ‖((α : ℝ) : 𝕜) • b (N + k + 1)‖) := (norm_add_le _ _).trans
              (add_le_add le_rfl (norm_add_le _ _))
        _ = ‖x‖ + α * ‖indicatorVec b E‖ + α * ‖b (N + k + 1)‖ := by
            rw [norm_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos hα]; ring
    have hstep_single : α * ‖b (N + k + 1)‖ ≤ basisUpperConst b * coordUpperConst b * ‖x‖ := by
      obtain ⟨j, hjA⟩ := hAne
      have hα_le : α ≤ coordUpperConst b * ‖x‖ := (Finset.inf'_le _ hjA).trans
        (((b.coord j).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hed2.2.1 j).2
          (norm_nonneg x)))
      exact (mul_le_mul hα_le (hed1.2.1 (N + k + 1)).2 (norm_nonneg _)
        (mul_nonneg hc₂s0 (norm_nonneg x))).trans_eq (by ring)
    let z : X := x + ((α : ℝ) : 𝕜) • indicatorVec b E
    have hz_coord : ∀ n : ℕ, b.coord n z =
        b.coord n x + (if n ∈ E then ((α : ℝ) : 𝕜) else 0) := fun n ↦ by
      dsimp only [z]
      rw [map_add, map_smul, coord_indicatorVec, smul_eq_mul, mul_ite, mul_one, mul_zero]
    have hAg_z : IsGreedySet b z m A := by
      refine (isGreedySet_iff b z m A).mpr ⟨hAg'.1, fun n hnA r hrA ↦ ?_⟩
      rw [hz_coord n, ite_eq_right (Finset.disjoint_left.mp hdisj_AE hnA), add_zero]
      by_cases hrE : r ∈ E
      · have hrx0 : b.coord r x = 0 := by
          by_contra hne; exact absurd (hx_lt r ((mem_supp b).mpr hne)) (not_lt_of_ge (hE_ge r hrE))
        rw [hz_coord r, ite_eq_left hrE, hrx0, zero_add, RCLike.norm_ofReal, abs_of_pos hα]
        exact Finset.inf'_le _ hnA
      · rw [hz_coord r, ite_eq_right hrE, add_zero]; exact hAg'.2 n hnA r hrA
    have hsig_z : omegaSigmaError b ω A z ≤ ‖x‖ := by
      have hsub : z - ∑ n ∈ E, ((α : ℝ) : 𝕜) • b n = x := by
        dsimp only [z]; rw [indicatorVec_def, Finset.smul_sum]; abel
      exact (omegaSigmaError_le_of_disjoint b ω z _ hdisj_AE.symm hE_le).trans_eq (by rw [hsub])
    have hstep_E_raw := norm_right_le_of_omegaSemiGreedy b hsg (u := x)
      (v := ((α : ℝ) : 𝕜) • indicatorVec b E) (M := M₀) (G := A) (m := m) hx_lt
      (fun n hn ↦ hE_ge n
        (Finset.mem_coe.mp (supp_indicatorVec_subset b E (supp_smul_subset _ _ _ hn))))
      hA_lt hAg_z hsig_z
    have hstep_E : α * ‖indicatorVec b E‖ ≤ (basisConst b + 1) * C_s * ‖x‖ := by
      rwa [norm_smul, RCLike.norm_ofReal, abs_of_pos hα] at hstep_E_raw
    calc ‖x - finsetProj b A x‖
        ≤ basisConst b * C_s * ‖x + ((α : ℝ) : 𝕜) • indicatorVec b F‖ := hstep_y_raw
      _ ≤ basisConst b * C_s * (‖x‖ + α * ‖indicatorVec b E‖ + α * ‖b (N + k + 1)‖) :=
          mul_le_mul_of_nonneg_left hy_tri (mul_nonneg hKb0 hCs0)
      _ ≤ basisConst b * C_s *
            (‖x‖ + (basisConst b + 1) * C_s * ‖x‖ + basisUpperConst b * coordUpperConst b * ‖x‖) :=
          mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl hstep_E) hstep_single)
            (mul_nonneg hKb0 hCs0)
      _ = (basisConst b * C_s * (1 + (basisConst b + 1) * C_s +
            basisUpperConst b * coordUpperConst b)) * ‖x‖ := by ring

private lemma isQuasiGreedy_of_omegaSemiGreedy_non_c0 (b : SchauderBasis 𝕜 X) [CompleteSpace X]
    (hb : b.IsSeminormalized) {ω : Set ℕ → ℝ≥0∞} (hω : IsStructuredWeight ω)
    {C_s : ℝ} (hsg : IsOmegaSemiGreedyWith b ω C_s) (htsum : (∑' n : ℕ, ω {n}) = ⊤) :
    IsQuasiGreedy b := by
  have hsg' := (isOmegaSemiGreedyWith_iff b ω C_s).mp hsg
  have hed1 := ed1_bounds hb
  have hed2 := ed2_bounds hb
  have hKb0 : 0 ≤ basisConst b := zero_le_one.trans (one_le_basisConst b)
  have hCs0 : 0 ≤ C_s := zero_le_one.trans hsg'.1
  have hc₂0 : 0 ≤ basisUpperConst b := hed1.1.le.trans hed1.2.2
  have hc₂s0 : 0 ≤ coordUpperConst b := hed2.1.le.trans hed2.2.2
  let C₁ : ℝ := 1 + 2 * basisConst b * C_s * basisUpperConst b * coordUpperConst b
  let C₂ : ℝ := basisConst b * C_s *
    (1 + (basisConst b + 1) * C_s + basisUpperConst b * coordUpperConst b)
  let C_qg : ℝ := max C₁ C₂
  have hC₁_ge : 1 ≤ C₁ := le_add_of_nonneg_right (by positivity)
  have hfin : ∀ (x : X) (M_x m : ℕ) (A : Finset ℕ),
      supp b x ⊆ (Finset.range M_x : Set ℕ) → IsGreedySet b x m A →
      ‖x - finsetProj b A x‖ ≤ C_qg * ‖x‖ := by
    intro x M_x m A hsupp hAg
    by_cases hle : ω (↑A : Set ℕ) ≤ Filter.limsup (fun n : ℕ ↦ ω {n}) Filter.atTop
    · have hproj_le : ‖finsetProj b A x‖ ≤
          (coordUpperConst b * ‖x‖) * (2 * basisConst b * C_s * basisUpperConst b) := by
        rw [finsetProj_apply]
        refine norm_sum_le_mul_sup_signedIndicator b A (fun n ↦ b.coord n x)
          (fun n _ ↦ ((b.coord n).le_opNorm x).trans
            (mul_le_mul_of_nonneg_right (hed2.2.1 n).2 (norm_nonneg x)))
          (mul_nonneg hc₂s0 (norm_nonneg x))
          fun δ hδ ↦ omegaSemiGreedy_bound_of_le_limsup b hb hω hsg hle hδ
      have h1 : ‖x - finsetProj b A x‖ ≤ C₁ * ‖x‖ := by
        calc ‖x - finsetProj b A x‖ ≤ ‖x‖ + ‖finsetProj b A x‖ := norm_sub_le _ _
          _ ≤ ‖x‖ + (coordUpperConst b * ‖x‖) * (2 * basisConst b * C_s * basisUpperConst b) :=
              add_le_add le_rfl hproj_le
          _ = C₁ * ‖x‖ := by dsimp only [C₁]; ring
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg x))
    · exact (isQuasiGreedy_of_omegaSemiGreedy_finite_case2 b hb hω hsg htsum hsupp hAg
        (lt_of_not_ge hle)).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg x))
  refine (isQuasiGreedy_iff b).mpr
    ⟨C_qg, (isSuppressionQuasiGreedyWith_iff b C_qg).mpr
      ⟨hC₁_ge.trans (le_max_left _ _), fun x m A hAg ↦ ?_⟩⟩
  refine le_of_tendsto_of_tendsto ((b.tendsto_proj x).sub tendsto_const_nhds).norm
    (tendsto_const_nhds.mul (b.tendsto_proj x).norm)
    (eventually_atTop.mpr ⟨A.sup id + 1, fun M hM ↦ ?_⟩)
  have hAM : ∀ n ∈ A, n < M := fun n hn ↦
    lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn)) hM
  rw [← finsetProj_proj_eq b hAM x]
  exact hfin (b.proj M x) M m A (supp_proj_subset b M x) (isGreedySet_proj b hAg hAM)

private lemma isOmegaSuperDemocratic_of_omegaSemiGreedy_non_c0 (b : SchauderBasis 𝕜 X)
    [CompleteSpace X] (hb : b.IsSeminormalized) {ω : Set ℕ → ℝ≥0∞}
    (hω : IsStructuredWeight ω) {C_s : ℝ} (hsg : IsOmegaSemiGreedyWith b ω C_s)
    (htsum : (∑' n : ℕ, ω {n}) = ⊤) :
    IsOmegaSuperDemocratic b ω := by
  have hsg' := (isOmegaSemiGreedyWith_iff b ω C_s).mp hsg
  have hed1 := ed1_bounds hb
  have hKb0 : 0 ≤ basisConst b := zero_le_one.trans (one_le_basisConst b)
  have hCs0 : 0 ≤ C_s := zero_le_one.trans hsg'.1
  have hc₂0 : 0 ≤ basisUpperConst b := hed1.1.le.trans hed1.2.2
  let C₁ : ℝ := (2 * basisConst b * C_s * basisUpperConst b) * basisConst b / basisLowerConst b
  let C₂ : ℝ := C_s ^ 2 * basisConst b * (basisConst b + 1) *
    (basisUpperConst b / basisLowerConst b * basisConst b + 1)
  let C_sd : ℝ := max 1 (max C₁ C₂)
  refine (isOmegaSuperDemocratic_iff b ω).mpr
    ⟨C_sd, (isOmegaSuperDemocraticWith_iff b ω C_sd).mpr ⟨le_max_left 1 _,
      fun A B ε δ hw hε hδ ↦ ?_⟩⟩
  by_cases hBne : B.Nonempty
  · by_cases hle : ω (↑B : Set ℕ) ≤ Filter.limsup (fun n : ℕ ↦ ω {n}) Filter.atTop
    · have hA_le := omegaSemiGreedy_bound_of_le_limsup b hb hω hsg (hw.trans hle) hε
      exact (norm_signedIndicator_le_of_bound_and_nonempty b hb hBne hδ (by positivity) hA_le).trans
        (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right 1 _)) (norm_nonneg _))
    · let M₀ : ℕ := (A ∪ B).sup id + 1
      obtain ⟨N, k, hM₀N, hE_le, hF_gt⟩ :=
        exists_interval_pair_of_limsup_lt hω htsum M₀ (lt_of_not_ge hle)
      let E : Finset ℕ := Finset.Icc N (N + k)
      let F : Finset ℕ := Finset.Icc N (N + k + 1)
      have hA_lt : ∀ n ∈ A, n < M₀ := fun n hn ↦
        Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_union_left B hn))
      have hB_lt : ∀ n ∈ B, n < M₀ := fun n hn ↦
        Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_union_right A hn))
      have hF_ge : ∀ n ∈ F, M₀ ≤ n := fun n hn ↦ hM₀N.trans (Finset.mem_Icc.mp hn).1
      have hE_ge : ∀ n ∈ E, M₀ ≤ n := fun n hn ↦ hM₀N.trans (Finset.mem_Icc.mp hn).1
      have hdisj_AF : Disjoint A F := Finset.disjoint_left.mpr fun n hnA hnF ↦
        lt_irrefl _ (lt_of_lt_of_le (hA_lt n hnA) (hF_ge n hnF))
      have hdisj_BE : Disjoint B E := Finset.disjoint_left.mpr fun n hnB hnE ↦
        lt_irrefl _ (lt_of_lt_of_le (hB_lt n hnB) (hE_ge n hnE))
      let x : X := signedIndicatorVec b ε A + indicatorVec b F
      have hFg : IsGreedySet b x F.card F := by
        dsimp only [x]; rw [← signedIndicatorVec_const_one]
        exact isGreedySet_signedIndicator_add b hdisj_AF hε isSignSeq_const_one
      have hsig_x : omegaSigmaError b ω F x ≤ ‖indicatorVec b F‖ := by
        have hsub : x - ∑ n ∈ A, ε n • b n = indicatorVec b F := by
          dsimp only [x]; rw [← signedIndicatorVec_def]; abel
        exact (omegaSigmaError_le_of_disjoint b ω x ε hdisj_AF (hw.trans hF_gt.le)).trans_eq
          (by rw [hsub])
      have hA_le_F := norm_left_le_of_omegaSemiGreedy b hsg (u := signedIndicatorVec b ε A)
        (v := indicatorVec b F) (M := M₀) (G := F) (m := F.card)
        (fun n hn ↦ hA_lt n (Finset.mem_coe.mp (supp_signedIndicatorVec_subset b ε A hn)))
        (fun n hn ↦ hF_ge n (Finset.mem_coe.mp (supp_indicatorVec_subset b F hn)))
        hF_ge hFg hsig_x
      let y : X := signedIndicatorVec b δ B + indicatorVec b E
      have hBg : IsGreedySet b y B.card B := by
        dsimp only [y]; rw [add_comm, ← signedIndicatorVec_const_one]
        exact isGreedySet_signedIndicator_add b hdisj_BE.symm isSignSeq_const_one hδ
      have hsig_y : omegaSigmaError b ω B y ≤ ‖signedIndicatorVec b δ B‖ := by
        have hsub : y - ∑ n ∈ E, (1 : 𝕜) • b n = signedIndicatorVec b δ B := by
          dsimp only [y]; rw [indicatorVec_def]; simp only [one_smul, add_sub_cancel_right]
        exact (omegaSigmaError_le_of_disjoint b ω y _ hdisj_BE.symm hE_le).trans_eq (by rw [hsub])
      have hE_le_B := norm_right_le_of_omegaSemiGreedy b hsg (u := signedIndicatorVec b δ B)
        (v := indicatorVec b E) (M := M₀) (G := B) (m := B.card)
        (fun n hn ↦ hB_lt n (Finset.mem_coe.mp (supp_signedIndicatorVec_subset b δ B hn)))
        (fun n hn ↦ hE_ge n (Finset.mem_coe.mp (supp_indicatorVec_subset b E hn)))
        hB_lt hBg hsig_y
      have hratio0 : 0 ≤ basisUpperConst b / basisLowerConst b * basisConst b + 1 :=
        add_nonneg (mul_nonneg (div_nonneg hc₂0 hed1.1.le) hKb0) zero_le_one
      have hC₂_bound : ‖signedIndicatorVec b ε A‖ ≤ C₂ * ‖signedIndicatorVec b δ B‖ := calc
        ‖signedIndicatorVec b ε A‖ ≤ basisConst b * C_s * ‖indicatorVec b F‖ := hA_le_F
        _ ≤ basisConst b * C_s * ((basisUpperConst b / basisLowerConst b * basisConst b + 1) *
              ‖indicatorVec b E‖) := mul_le_mul_of_nonneg_left
            (norm_indicatorVec_Icc_succ_le b hb N k) (mul_nonneg hKb0 hCs0)
        _ ≤ basisConst b * C_s * ((basisUpperConst b / basisLowerConst b * basisConst b + 1) *
              ((basisConst b + 1) * C_s * ‖signedIndicatorVec b δ B‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE_le_B hratio0)
              (mul_nonneg hKb0 hCs0)
        _ = C₂ * ‖signedIndicatorVec b δ B‖ := by dsimp only [C₂]; ring
      exact hC₂_bound.trans (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_right 1 _)) (norm_nonneg _))
  · rw [eq_empty_of_weight_le_empty hω.isSetWeight hw (Finset.not_nonempty_iff_eq_empty.mp hBne),
      signedIndicatorVec_empty, norm_zero]
    exact mul_nonneg (zero_le_one.trans (le_max_left 1 _)) (norm_nonneg _)

/-- Every `ω`-semi-greedy semi-normalized Schauder basis of a Banach space for a structured weight
`ω` is quasi-greedy and `ω`-superdemocratic. -/
theorem IsOmegaSemiGreedy.isQuasiGreedy_and_isOmegaSuperDemocratic (b : SchauderBasis 𝕜 X)
    [CompleteSpace X] (hb : b.IsSeminormalized) {ω : Set ℕ → ℝ≥0∞}
    (hω : IsStructuredWeight ω) (hsg : IsOmegaSemiGreedy b ω) :
    IsQuasiGreedy b ∧ IsOmegaSuperDemocratic b ω := by
  by_cases hcase : (⨆ n : ℕ, ω {n}) = ⊤ ∨ (∑' n : ℕ, ω {n}) < ⊤
  · have hc0 : IsEquivalentToC0 b :=
      isEquivalentToC0_of_omegaSemiGreedy_iSup_or_tsum b hb hω hsg hcase
    exact ⟨hc0.isQuasiGreedy, hc0.isOmegaSuperDemocratic hω.isSetWeight⟩
  · push Not at hcase
    have htsum : (∑' n : ℕ, ω {n}) = ⊤ := top_le_iff.mp hcase.2
    obtain ⟨C_s, hC_s⟩ := (isOmegaSemiGreedy_iff b ω).mp hsg
    exact ⟨isQuasiGreedy_of_omegaSemiGreedy_non_c0 b hb hω hC_s htsum,
      isOmegaSuperDemocratic_of_omegaSemiGreedy_non_c0 b hb hω hC_s htsum⟩

end Theorem45

/-! ### Section 4: Theorem 4.6, Theorem 4.2, and Proposition 6.1 -/

section Theorem46AndMain

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

private lemma omegaSemiGreedy_rem_bound (b : SchauderBasis 𝕜 X) [CompleteSpace X]
    (hb : b.IsSeminormalized) {ω : Set ℕ → ℝ≥0∞} (hω : IsSetWeight ω) {C_ℓ C_sd : ℝ}
    (hq : IsSuppressionQuasiGreedyWith b C_ℓ)
    (hsd : IsOmegaDisjointSuperDemocraticWith b ω C_sd)
    {x : X} {Λ : Finset ℕ} {A F : Finset ℕ} {a : ℕ → 𝕜} (hΛF : Λ ⊆ F)
    (hw : ω (↑(A \ Λ) : Set ℕ) ≤ ω (↑(Λ \ A) : Set ℕ))
    {α : ℝ} (hα_pos : 0 < α) (hα_out : ∀ n : ℕ, n ∉ Λ → ‖b.coord n x‖ ≤ α)
    (hsupp_u_F : supp b (x - ∑ n ∈ A, a n • b n) ⊆ (F : Set ℕ))
    (hα_le_out : ∀ n ∈ Λ \ A, α ≤ ‖b.coord n x‖) :
    ‖∑ n ∈ A \ Λ, (b.coord n x - truncScalar α (b.coord n (x - ∑ k ∈ A, a k • b k))) • b n‖ ≤
      4 * C_sd * C_ℓ ^ 2 * ‖x - ∑ n ∈ A, a n • b n‖ := by
  classical
  have hq' := (isSuppressionQuasiGreedyWith_iff b C_ℓ).mp hq
  have hsd' := (isOmegaDisjointSuperDemocraticWith_iff b ω C_sd).mp hsd
  have hCl0 : 0 ≤ C_ℓ := zero_le_one.trans hq'.1
  have hCsd0 : 0 ≤ C_sd := zero_le_one.trans hsd'.1
  let y : X := ∑ n ∈ A, a n • b n
  let u : X := x - y
  by_cases hLA : (Λ \ A).Nonempty
  · let η : ℕ → 𝕜 := fun n ↦ scalarSign (b.coord n u)
    have hη : IsSignSeq η := (isSignSeq_iff η).mpr fun n ↦ norm_scalarSign _
    let β : ℝ := (Λ \ A).inf' hLA (fun n ↦ ‖b.coord n u‖)
    have hα_le_β : α ≤ β := (Finset.le_inf'_iff hLA _).mpr fun n hn ↦ by
      have hny : b.coord n y = 0 := by
        dsimp only [y]; rw [coord_sum_eq_ite, ite_eq_right (Finset.mem_sdiff.mp hn).2]
      have hnu : b.coord n u = b.coord n x := by dsimp only [u]; rw [map_sub, hny, sub_zero]
      rw [hnu]; exact hα_le_out n hn
    have hβ_pos : 0 < β := hα_pos.trans_le hα_le_β
    let B : Finset ℕ := F.filter (fun n ↦ β ≤ ‖b.coord n u‖)
    have hLA_B : Λ \ A ⊆ B := fun n hn ↦
      Finset.mem_filter.mpr ⟨hΛF (Finset.mem_sdiff.mp hn).1, Finset.inf'_le _ hn⟩
    have hBne : B.Nonempty := hLA.mono hLA_B
    have hBg : IsGreedySet b u B.card B := by
      refine (isGreedySet_iff b u B.card B).mpr ⟨rfl, fun n hnB k hkB ↦ ?_⟩
      have hk_lt : ‖b.coord k u‖ < β := by
        by_cases hkF : k ∈ F
        · by_contra hge; exact hkB (Finset.mem_filter.mpr ⟨hkF, not_lt.mp hge⟩)
        · have hk0 : b.coord k u = 0 := by
            by_contra hne; exact hkF (Finset.mem_coe.mp (hsupp_u_F ((mem_supp b).mpr hne)))
          rw [hk0, norm_zero]; exact hβ_pos
      exact hk_lt.le.trans (Finset.mem_filter.mp hnB).2
    have hLA_le_B : ‖signedIndicatorVec b η (Λ \ A)‖ ≤ C_ℓ * ‖signedIndicatorVec b η B‖ := by
      let v : X := signedIndicatorVec b η B
      let G : Finset ℕ := B \ (Λ \ A)
      have hv_eq : v = signedIndicatorVec b η (Λ \ A) + signedIndicatorVec b η G := by
        dsimp only [v, G]; rw [signedIndicatorVec_def, signedIndicatorVec_def,
          signedIndicatorVec_def, ← Finset.sum_sdiff hLA_B, add_comm]
      have hGv : IsGreedySet b v G.card G := by
        rw [hv_eq]; exact isGreedySet_signedIndicator_add b disjoint_sdiff_self_right hη hη
      have hprojG : finsetProj b G v = signedIndicatorVec b η G := by
        rw [finsetProj_apply, signedIndicatorVec_def]
        refine Finset.sum_congr rfl fun n hnG ↦ ?_
        dsimp only [v]; rw [coord_signedIndicatorVec, ite_eq_left (Finset.mem_sdiff.mp hnG).1]
      rw [← show v - finsetProj b G v = signedIndicatorVec b η (Λ \ A) by
        rw [hprojG, hv_eq, add_sub_cancel_right]]
      exact hq'.2 v G.card G hGv
    have hmin_B : α * ‖signedIndicatorVec b η B‖ ≤ 2 * C_ℓ * ‖u‖ :=
      (mul_le_mul_of_nonneg_right (hα_le_β.trans
        ((Finset.le_inf'_iff hBne _).mpr fun _ hnB ↦ (Finset.mem_filter.mp hnB).2))
        (norm_nonneg _)).trans (min_coord_mul_signedIndicator_le b hb hq u hBg hBne)
    have hdisj : Disjoint (A \ Λ) (Λ \ A) := Finset.disjoint_left.mpr fun _ h1 h2 ↦
      (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
    have hM_bound : ∀ n ∈ A \ Λ, ‖b.coord n x - truncScalar α (b.coord n u)‖ ≤ 2 * α :=
      fun n hn ↦ by
        calc ‖b.coord n x - truncScalar α (b.coord n u)‖
            ≤ ‖b.coord n x‖ + ‖truncScalar α (b.coord n u)‖ := norm_sub_le _ _
          _ ≤ α + α :=
              add_le_add (hα_out n (Finset.mem_sdiff.mp hn).2) (norm_truncScalar_le hα_pos.le _)
          _ = 2 * α := by ring
    have hC_bound : ∀ δ : ℕ → 𝕜, IsSignSeq δ →
        ‖signedIndicatorVec b δ (A \ Λ)‖ ≤ (2 * C_sd * C_ℓ ^ 2 * ‖u‖) / α := fun δ hδ ↦ by
      rw [le_div_iff₀ hα_pos]
      calc ‖signedIndicatorVec b δ (A \ Λ)‖ * α
          = α * ‖signedIndicatorVec b δ (A \ Λ)‖ := mul_comm _ _
        _ ≤ α * (C_sd * ‖signedIndicatorVec b η (Λ \ A)‖) :=
            mul_le_mul_of_nonneg_left (hsd'.2 (A \ Λ) (Λ \ A) δ η hw hdisj hδ hη) hα_pos.le
        _ ≤ α * (C_sd * (C_ℓ * ‖signedIndicatorVec b η B‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLA_le_B hCsd0) hα_pos.le
        _ = C_sd * C_ℓ * (α * ‖signedIndicatorVec b η B‖) := by ring
        _ ≤ C_sd * C_ℓ * (2 * C_ℓ * ‖u‖) :=
            mul_le_mul_of_nonneg_left hmin_B (mul_nonneg hCsd0 hCl0)
        _ = 2 * C_sd * C_ℓ ^ 2 * ‖u‖ := by ring
    have hsum_le := norm_sum_le_mul_sup_signedIndicator b (A \ Λ)
      (fun n ↦ b.coord n x - truncScalar α (b.coord n u)) hM_bound (by positivity) hC_bound
    exact (hsum_le.trans_eq (by field_simp [hα_pos.ne']; ring))
  · rw [eq_empty_of_weight_le_empty hω hw (Finset.not_nonempty_iff_eq_empty.mp hLA),
      Finset.sum_empty, norm_zero]
    positivity

private lemma omegaSemiGreedy_finite_supp_bound (b : SchauderBasis 𝕜 X) [CompleteSpace X]
    (hb : b.IsSeminormalized) {ω : Set ℕ → ℝ≥0∞} (hω : IsSetWeight ω) {C_ℓ C_sd : ℝ}
    (hq : IsSuppressionQuasiGreedyWith b C_ℓ)
    (hsd : IsOmegaDisjointSuperDemocraticWith b ω C_sd)
    {x : X} {M_x m : ℕ} {Λ : Finset ℕ} {cg : X}
    (hsupp : supp b x ⊆ (Finset.range M_x : Set ℕ)) (hΛg : IsGreedySet b x m Λ)
    (hcg : IsChebyshevGreedySum b x Λ cg) {A : Finset ℕ} {a : ℕ → 𝕜}
    (hw : ω (↑(A \ Λ) : Set ℕ) ≤ ω (↑(Λ \ A) : Set ℕ)) :
    ‖x - cg‖ ≤ C_ℓ * (1 + 4 * C_sd * C_ℓ) * ‖x - ∑ n ∈ A, a n • b n‖ := by
  classical
  have hq' := (isSuppressionQuasiGreedyWith_iff b C_ℓ).mp hq
  have hsd' := (isOmegaDisjointSuperDemocraticWith_iff b ω C_sd).mp hsd
  have hΛg' := (isGreedySet_iff b x m Λ).mp hΛg
  have hcg' := (isChebyshevGreedySum_iff b x Λ cg).mp hcg
  have hCl0 : 0 ≤ C_ℓ := zero_le_one.trans hq'.1
  have hCsd0 : 0 ≤ C_sd := zero_le_one.trans hsd'.1
  let y : X := ∑ n ∈ A, a n • b n
  let u : X := x - y
  by_cases hsub : supp b x ⊆ (Λ : Set ℕ)
  · obtain ⟨c, hc⟩ := (supp_subset_iff_exists_sum b x Λ).mp hsub
    have h0 : ‖x - cg‖ ≤ 0 := by
      have h1 := hcg'.2 c; rwa [← hc, sub_self, norm_zero] at h1
    exact h0.trans (mul_nonneg (mul_nonneg hCl0 (by positivity)) (norm_nonneg u))
  · rw [Set.not_subset] at hsub
    obtain ⟨n₀, hn₀_supp, hn₀_not⟩ := hsub
    have hn₀_range : n₀ ∈ Finset.range M_x \ Λ :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_coe.mp (hsupp hn₀_supp), hn₀_not⟩
    have hS_ne : (Finset.range M_x \ Λ).Nonempty := ⟨n₀, hn₀_range⟩
    let α : ℝ := (Finset.range M_x \ Λ).sup' hS_ne (fun n ↦ ‖b.coord n x‖)
    have hα_pos : 0 < α := lt_of_lt_of_le (norm_pos_iff.mpr ((mem_supp b).mp hn₀_supp))
      (Finset.le_sup' (fun n ↦ ‖b.coord n x‖) hn₀_range)
    have hα_out : ∀ n : ℕ, n ∉ Λ → ‖b.coord n x‖ ≤ α := fun n hnΛ ↦ by
      by_cases hnR : n ∈ Finset.range M_x
      · exact Finset.le_sup' (fun k ↦ ‖b.coord k x‖) (Finset.mem_sdiff.mpr ⟨hnR, hnΛ⟩)
      · have hx0 : b.coord n x = 0 := by
          by_contra hne; exact hnR (Finset.mem_coe.mp (hsupp ((mem_supp b).mpr hne)))
        rw [hx0, norm_zero]; exact hα_pos.le
    let F : Finset ℕ := Finset.range M_x ∪ Λ ∪ A
    have hΛF : Λ ⊆ F := Finset.subset_union_right.trans Finset.subset_union_left
    have hAF : A ⊆ F := Finset.subset_union_right
    have hsupp_x_F : supp b x ⊆ (F : Set ℕ) :=
      hsupp.trans (Finset.coe_subset.mpr (Finset.subset_union_left.trans Finset.subset_union_left))
    have hsupp_u_F : supp b u ⊆ (F : Set ℕ) := fun n hn ↦ by
      rw [Finset.mem_coe]; by_contra hnF
      have hnR : n ∉ Finset.range M_x :=
        fun h ↦ hnF (Finset.mem_union_left _ (Finset.mem_union_left _ h))
      have hnA : n ∉ A := fun h ↦ hnF (Finset.mem_union_right _ h)
      have hnx : b.coord n x = 0 := by
        by_contra hne; exact hnR (Finset.mem_coe.mp (hsupp ((mem_supp b).mpr hne)))
      have hny : b.coord n y = 0 := by dsimp only [y]; rw [coord_sum_eq_ite, ite_eq_right hnA]
      exact (mem_supp b).mp hn (by dsimp only [u]; rw [map_sub, hnx, hny, sub_zero])
    let z : X := ∑ n ∈ Λ, truncScalar α (b.coord n u) • b n + (x - finsetProj b Λ x)
    have hcg_le_z : ‖x - cg‖ ≤ ‖z‖ := by
      have hxz : x - z = ∑ n ∈ Λ, (b.coord n x - truncScalar α (b.coord n u)) • b n := by
        rw [show x - z = finsetProj b Λ x - ∑ n ∈ Λ, truncScalar α (b.coord n u) • b n by
          dsimp only [z]; abel, finsetProj_apply, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun n _ ↦ (sub_smul _ _ _).symm
      have h1 := hcg'.2 (fun n ↦ b.coord n x - truncScalar α (b.coord n u))
      rwa [show x - ∑ n ∈ Λ, (b.coord n x - truncScalar α (b.coord n u)) • b n = z by
        rw [← hxz]; abel] at h1
    have hz_decomp : z = truncOp b hb α hα_pos u +
        ∑ n ∈ A \ Λ, (b.coord n x - truncScalar α (b.coord n u)) • b n := by
      have htrunc_u : truncOp b hb α hα_pos u = ∑ n ∈ F, truncScalar α (b.coord n u) • b n :=
        truncOp_eq_sum_of_supp_subset b hb hα_pos hsupp_u_F
      have hxF : finsetProj b F x = x := (supp_subset_iff_eq_finsetProj b x F).mp hsupp_x_F
      have hdiff_Λ : x - finsetProj b Λ x = ∑ n ∈ F \ Λ, b.coord n x • b n := by
        conv_lhs => arg 1; rw [← hxF]
        simp only [finsetProj_apply, ← Finset.sum_sdiff hΛF, add_sub_cancel_right]
      have hsub : A \ Λ ⊆ F \ Λ := Finset.sdiff_subset_sdiff hAF Finset.Subset.rfl
      have hsdiff : (F \ Λ) \ (A \ Λ) = F \ (A ∪ Λ) := by
        ext n; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
      have hF_diff_split : ∑ n ∈ F \ Λ, b.coord n x • b n =
          ∑ n ∈ F \ (A ∪ Λ), b.coord n x • b n + ∑ n ∈ A \ Λ, b.coord n x • b n := by
        rw [← Finset.sum_sdiff hsub, hsdiff, add_comm]
      have houtside : ∑ n ∈ F \ (A ∪ Λ), b.coord n x • b n =
          ∑ n ∈ F \ (A ∪ Λ), truncScalar α (b.coord n u) • b n := by
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hnA : n ∉ A := fun h ↦ (Finset.mem_sdiff.mp hn).2 (Finset.mem_union_left Λ h)
        have hnΛ : n ∉ Λ := fun h ↦ (Finset.mem_sdiff.mp hn).2 (Finset.mem_union_right A h)
        have hny : b.coord n y = 0 := by dsimp only [y]; rw [coord_sum_eq_ite, ite_eq_right hnA]
        have hnu : b.coord n u = b.coord n x := by dsimp only [u]; rw [map_sub, hny, sub_zero]
        rw [hnu, truncScalar_of_norm_le (hα_out n hnΛ)]
      have htrunc_split : ∑ n ∈ F, truncScalar α (b.coord n u) • b n =
          (∑ n ∈ Λ, truncScalar α (b.coord n u) • b n +
            ∑ n ∈ F \ (A ∪ Λ), truncScalar α (b.coord n u) • b n) +
            ∑ n ∈ A \ Λ, truncScalar α (b.coord n u) • b n := by
        rw [← Finset.sum_sdiff hΛF, ← Finset.sum_sdiff hsub, hsdiff]; abel
      have hsub_add : ∑ n ∈ A \ Λ, b.coord n x • b n =
          ∑ n ∈ A \ Λ, truncScalar α (b.coord n u) • b n +
            ∑ n ∈ A \ Λ, (b.coord n x - truncScalar α (b.coord n u)) • b n := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun n _ ↦ by rw [← add_smul, add_sub_cancel]
      rw [htrunc_u, htrunc_split]; dsimp only [z]
      rw [hdiff_Λ, hF_diff_split, houtside, hsub_add]; abel
    have hα_le_out : ∀ n ∈ Λ \ A, α ≤ ‖b.coord n x‖ := fun n hn ↦
      Finset.sup'_le hS_ne _ fun k hk ↦
        hΛg'.2 n (Finset.mem_sdiff.mp hn).1 k (Finset.mem_sdiff.mp hk).2
    have hnorm_rem := omegaSemiGreedy_rem_bound b hb hω hq hsd hΛF hw
      hα_pos hα_out hsupp_u_F hα_le_out
    calc ‖x - cg‖ ≤ ‖z‖ := hcg_le_z
      _ ≤ ‖truncOp b hb α hα_pos u‖ +
            ‖∑ n ∈ A \ Λ, (b.coord n x - truncScalar α (b.coord n u)) • b n‖ := by
          rw [hz_decomp]; exact norm_add_le _ _
      _ ≤ C_ℓ * ‖u‖ + 4 * C_sd * C_ℓ ^ 2 * ‖u‖ :=
          add_le_add (norm_truncOp_le b hb hq hα_pos u) hnorm_rem
      _ = C_ℓ * (1 + 4 * C_sd * C_ℓ) * ‖x - ∑ n ∈ A, a n • b n‖ := by dsimp only [u, y]; ring

/-- If `b` is `C_ℓ`-suppression quasi-greedy and `C_sd`-`ω`-disjoint superdemocratic for a set
weight `ω`, then `b` is `(C_ℓ * (1 + 4 * C_sd * C_ℓ))`-`ω`-semi-greedy. -/
theorem IsOmegaSemiGreedyWith.of_suppressionQuasiGreedy_and_omegaDisjointSuperDemocratic
    (b : SchauderBasis 𝕜 X) [CompleteSpace X] (hb : b.IsSeminormalized)
    {ω : Set ℕ → ℝ≥0∞} (hω : IsSetWeight ω) {C_ℓ C_sd : ℝ}
    (hq : IsSuppressionQuasiGreedyWith b C_ℓ)
    (hsd : IsOmegaDisjointSuperDemocraticWith b ω C_sd) :
    IsOmegaSemiGreedyWith b ω (C_ℓ * (1 + 4 * C_sd * C_ℓ)) := by
  have hω' := (isSetWeight_iff ω).mp hω
  have hq' := (isSuppressionQuasiGreedyWith_iff b C_ℓ).mp hq
  have hsd' := (isOmegaDisjointSuperDemocraticWith_iff b ω C_sd).mp hsd
  have hCl0 : 0 ≤ C_ℓ := zero_le_one.trans hq'.1
  have hCsd0 : 0 ≤ C_sd := zero_le_one.trans hsd'.1
  let C : ℝ := C_ℓ * (1 + 4 * C_sd * C_ℓ)
  have hC1 : 1 ≤ C :=
    one_le_mul_of_one_le_of_one_le hq'.1 (by linarith [show 0 ≤ 4 * C_sd * C_ℓ by positivity])
  have hCpos : 0 < C := zero_lt_one.trans_le hC1
  refine (isOmegaSemiGreedyWith_iff b ω C).mpr ⟨hC1, fun x m Λ cg hΛg hcg ↦ ?_⟩
  rw [mul_comm C, ← div_le_iff₀ hCpos, omegaSigmaError_def]
  refine le_csInf ⟨‖x‖, ∅, fun _ ↦ 0, by simp [hω'.1]⟩ fun _ ⟨A, a, hw, hr⟩ ↦ ?_
  rw [hr, div_le_iff₀ hCpos, mul_comm _ C]
  have hlim : Tendsto (fun M : ℕ ↦
      ‖x - b.proj M x‖ + C * ‖b.proj M x - ∑ n ∈ A, a n • b n‖) atTop
      (𝓝 (0 + C * ‖x - ∑ n ∈ A, a n • b n‖)) := by
    refine Tendsto.add ?_ (tendsto_const_nhds.mul ((b.tendsto_proj x).sub tendsto_const_nhds).norm)
    simpa only [sub_self, norm_zero] using
      (tendsto_const_nhds (x := x) |>.sub (b.tendsto_proj x)).norm
  rw [zero_add] at hlim
  refine ge_of_tendsto hlim (eventually_atTop.mpr ⟨Λ.sup id + 1, fun M hM ↦ ?_⟩)
  have hΛM : ∀ n ∈ Λ, n < M := fun n hn ↦
    lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn)) hM
  obtain ⟨cg_M, hcg_M⟩ := exists_isChebyshevGreedySum b (b.proj M x) Λ
  obtain ⟨c_M, hc_M⟩ := (supp_subset_iff_exists_sum b cg_M Λ).mp
    ((isChebyshevGreedySum_iff b (b.proj M x) Λ cg_M).mp hcg_M).1
  have hcg_le : ‖x - cg‖ ≤ ‖x - cg_M‖ := by
    have h1 := ((isChebyshevGreedySum_iff b x Λ cg).mp hcg).2 c_M; rwa [← hc_M] at h1
  have hM_bound := omegaSemiGreedy_finite_supp_bound b hb hω hq hsd
    (supp_proj_subset b M x) (isGreedySet_proj b hΛg hΛM) hcg_M (A := A) (a := a) hw
  calc ‖x - cg‖ ≤ ‖x - cg_M‖ := hcg_le
    _ = ‖(x - b.proj M x) + (b.proj M x - cg_M)‖ := by congr 1; abel
    _ ≤ ‖x - b.proj M x‖ + ‖b.proj M x - cg_M‖ := norm_add_le _ _
    _ ≤ ‖x - b.proj M x‖ + C * ‖b.proj M x - ∑ n ∈ A, a n • b n‖ := by
        simpa only [C] using add_le_add le_rfl hM_bound

/-- Every quasi-greedy, `ω`-disjoint superdemocratic semi-normalized Schauder basis of a Banach
space for a set weight `ω` is `ω`-semi-greedy. -/
theorem isOmegaSemiGreedy_of_isQuasiGreedy_and_isOmegaDisjointSuperDemocratic
    (b : SchauderBasis 𝕜 X) [CompleteSpace X] (hb : b.IsSeminormalized)
    {ω : Set ℕ → ℝ≥0∞} (hω : IsSetWeight ω) (hq : IsQuasiGreedy b)
    (hsd : IsOmegaDisjointSuperDemocratic b ω) :
    IsOmegaSemiGreedy b ω := by
  obtain ⟨C_ℓ, hC_ℓ⟩ := (isQuasiGreedy_iff b).mp hq
  obtain ⟨C_sd, hC_sd⟩ := (isOmegaDisjointSuperDemocratic_iff b ω).mp hsd
  exact (isOmegaSemiGreedy_iff b ω).mpr ⟨C_ℓ * (1 + 4 * C_sd * C_ℓ),
    IsOmegaSemiGreedyWith.of_suppressionQuasiGreedy_and_omegaDisjointSuperDemocratic
      b hb hω hC_ℓ hC_sd⟩

/-- For a structured weight `ω`, a semi-normalized Schauder basis of a Banach space is
`ω`-semi-greedy if and only if it is `ω`-almost greedy. -/
theorem isOmegaSemiGreedy_iff_isOmegaAlmostGreedy (b : SchauderBasis 𝕜 X) [CompleteSpace X]
    (hb : b.IsSeminormalized) {ω : Set ℕ → ℝ≥0∞} (hω : IsStructuredWeight ω) :
    IsOmegaSemiGreedy b ω ↔ IsOmegaAlmostGreedy b ω := by
  have h13 : IsOmegaAlmostGreedy b ω ↔ IsQuasiGreedy b ∧ IsOmegaDisjointSuperDemocratic b ω :=
    (isOmegaAlmostGreedy_tfae b hb hω.isSetWeight).out 1 3
  constructor
  · intro hsg
    obtain ⟨hq, hsd_full⟩ := hsg.isQuasiGreedy_and_isOmegaSuperDemocratic b hb hω
    exact h13.mpr ⟨hq, isOmegaDisjointSuperDemocratic_of_isOmegaSuperDemocratic b hsd_full⟩
  · intro hag
    obtain ⟨hq, hsd⟩ := h13.mp hag
    exact isOmegaSemiGreedy_of_isQuasiGreedy_and_isOmegaDisjointSuperDemocratic
      b hb hω.isSetWeight hq hsd

/-- For a structured weight `ω`, a semi-normalized Schauder basis of a Banach space is
`ω`-superdemocratic if and only if it is `ω`-disjoint superdemocratic. -/
theorem isOmegaSuperDemocratic_iff_isOmegaDisjointSuperDemocratic (b : SchauderBasis 𝕜 X)
    [CompleteSpace X] (hb : b.IsSeminormalized) {ω : Set ℕ → ℝ≥0∞}
    (hω : IsStructuredWeight ω) :
    IsOmegaSuperDemocratic b ω ↔ IsOmegaDisjointSuperDemocratic b ω := by
  constructor
  · exact isOmegaDisjointSuperDemocratic_of_isOmegaSuperDemocratic b
  · intro hsd
    by_cases hcase : (⨆ n : ℕ, ω {n}) = ⊤ ∨ (∑' n : ℕ, ω {n}) < ⊤
    · exact (isEquivalentToC0_of_omegaDisjointSuperDemocratic_iSup_or_tsum b hb hω hsd hcase)
        |>.isOmegaSuperDemocratic hω.isSetWeight
    · push Not at hcase
      have htsum : (∑' n : ℕ, ω {n}) = ⊤ := top_le_iff.mp hcase.2
      obtain ⟨C_sd, hCsd⟩ := (isOmegaDisjointSuperDemocratic_iff b ω).mp hsd
      have hsd' := (isOmegaDisjointSuperDemocraticWith_iff b ω C_sd).mp hCsd
      have hed1 := ed1_bounds hb
      have hKb0 : 0 ≤ basisConst b := zero_le_one.trans (one_le_basisConst b)
      have hCsd0 : 0 ≤ C_sd := zero_le_one.trans hsd'.1
      have hc₂0 : 0 ≤ basisUpperConst b := hed1.1.le.trans hed1.2.2
      let C₁ : ℝ := (2 * C_sd * basisUpperConst b) * basisConst b / basisLowerConst b
      let C₂ : ℝ := C_sd ^ 2 * (basisUpperConst b / basisLowerConst b * basisConst b + 1)
      let C : ℝ := max 1 (max C₁ C₂)
      refine (isOmegaSuperDemocratic_iff b ω).mpr
        ⟨C, (isOmegaSuperDemocraticWith_iff b ω C).mpr ⟨le_max_left 1 _,
          fun A B ε δ hw hε hδ ↦ ?_⟩⟩
      by_cases hBne : B.Nonempty
      · by_cases hle : ω (↑A : Set ℕ) ≤ Filter.limsup (fun n : ℕ ↦ ω {n}) Filter.atTop
        · have hA_le := disjointSuperDemocratic_bound_of_le_limsup b hb hω hCsd hle hε
          exact (norm_signedIndicator_le_of_bound_and_nonempty b hb hBne hδ (by positivity)
            hA_le).trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right 1 _))
              (norm_nonneg _))
        · let M₀ : ℕ := (A ∪ B).sup id + 1
          obtain ⟨N, k, hM₀N, hE_le, hF_gt⟩ :=
            exists_interval_pair_of_limsup_lt hω htsum M₀ (lt_of_not_ge hle)
          let E : Finset ℕ := Finset.Icc N (N + k)
          let F : Finset ℕ := Finset.Icc N (N + k + 1)
          have hdisj_AF : Disjoint A F := Finset.disjoint_left.mpr fun n hnA hnF ↦
            lt_irrefl _ (lt_of_lt_of_le (Nat.lt_succ_of_le
              (Finset.le_sup (f := id) (Finset.mem_union_left B hnA)))
              (hM₀N.trans (Finset.mem_Icc.mp hnF).1))
          have hdisj_EB : Disjoint E B := Finset.disjoint_left.mpr fun n hnE hnB ↦
            lt_irrefl _ (lt_of_lt_of_le (Nat.lt_succ_of_le
              (Finset.le_sup (f := id) (Finset.mem_union_right A hnB)))
              (hM₀N.trans (Finset.mem_Icc.mp hnE).1))
          have hA_le_F : ‖signedIndicatorVec b ε A‖ ≤ C_sd * ‖indicatorVec b F‖ := by
            simpa only [signedIndicatorVec_const_one] using
              hsd'.2 A F ε (fun _ ↦ 1) hF_gt.le hdisj_AF hε isSignSeq_const_one
          have hE_le_B : ‖indicatorVec b E‖ ≤ C_sd * ‖signedIndicatorVec b δ B‖ := by
            simpa only [signedIndicatorVec_const_one] using
              hsd'.2 E B (fun _ ↦ 1) δ (hE_le.trans hw) hdisj_EB isSignSeq_const_one hδ
          have hratio0 : 0 ≤ basisUpperConst b / basisLowerConst b * basisConst b + 1 :=
            add_nonneg (mul_nonneg (div_nonneg hc₂0 hed1.1.le) hKb0) zero_le_one
          have hC₂_bound : ‖signedIndicatorVec b ε A‖ ≤ C₂ * ‖signedIndicatorVec b δ B‖ := calc
            ‖signedIndicatorVec b ε A‖ ≤ C_sd * ‖indicatorVec b F‖ := hA_le_F
            _ ≤ C_sd * ((basisUpperConst b / basisLowerConst b * basisConst b + 1) *
                  ‖indicatorVec b E‖) :=
                mul_le_mul_of_nonneg_left (norm_indicatorVec_Icc_succ_le b hb N k) hCsd0
            _ ≤ C_sd * ((basisUpperConst b / basisLowerConst b * basisConst b + 1) *
                  (C_sd * ‖signedIndicatorVec b δ B‖)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE_le_B hratio0) hCsd0
            _ = C₂ * ‖signedIndicatorVec b δ B‖ := by dsimp only [C₂]; ring
          exact hC₂_bound.trans (mul_le_mul_of_nonneg_right
            ((le_max_right _ _).trans (le_max_right 1 _)) (norm_nonneg _))
      · rw [eq_empty_of_weight_le_empty hω.isSetWeight hw
            (Finset.not_nonempty_iff_eq_empty.mp hBne), signedIndicatorVec_empty, norm_zero]
        exact mul_nonneg (zero_le_one.trans (le_max_left 1 _)) (norm_nonneg _)

end Theorem46AndMain

end Papers.arxiv_2205_06839
