module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John T. Griesmer, Anh N. Le, Thái Hoàng Lê,
   "Bohr sets in sumsets II: countable abelian groups", arXiv:2207.04150 (v3),
   https://arxiv.org/abs/2207.04150, DOI: https://doi.org/10.1017/fms.2023.49. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BohrRank.Basic
public import PaperLib.Dynamics.Ergodic.AbelianKronecker
public import TauCeti.GroupTheory.Amenable.Abelian

import TauCeti.GroupTheory.Amenable.DiscreteFoelner
import TauCeti.GroupTheory.Amenable.Sequence
import TauCeti.MeasureTheory.Group.Foelner.Int

/-!
# Følner Sequences, Upper Banach Density, Uniform Cesàro Limits, and Finite Embeddability

Discrete ergodic-theoretic and combinatorial foundations on countable abelian groups for
Griesmer–Le–Lê, *Bohr sets in sumsets II: countable abelian groups* (`arXiv:2207.04150v3`).

## Main declarations
* `Papers.arxiv_2207_04150.translateFinset`, `Papers.arxiv_2207_04150.IsFolnerSeq`,
  `Papers.arxiv_2207_04150.isFolnerSeq_iff_isAddFolnerSeq`,
  `Papers.arxiv_2207_04150.exists_isFolnerSeq`: additive Følner sequences and bridge to
  `MeasureTheory.IsAddFolnerSeq`.
* `Papers.arxiv_2207_04150.folnerAvg`, `Papers.arxiv_2207_04150.folnerDensity`,
  `Papers.arxiv_2207_04150.folnerUpperDensity`, `Papers.arxiv_2207_04150.upperBanachDensity`,
  `Papers.arxiv_2207_04150.exists_isFolnerSeq_tendsto_upperBanachDensity`,
  `Papers.arxiv_2207_04150.exists_invariantMean_apply_eq_upperBanachDensity`,
  `Papers.arxiv_2207_04150.upperBanachDensity_eq_sSup_invariantMean`,
  `Papers.arxiv_2207_04150.upperBanachDensity_int_eq_limsup_iSup_Ico`,
  `Papers.arxiv_2207_04150.one_div_bohrCoverBound_le_upperBanachDensity`: Følner/Banach
  densities, attainment, invariant-mean duality, subadditivity, integer formula, and Bohr bounds.
* `Papers.arxiv_2207_04150.HasUCLim`, `Papers.arxiv_2207_04150.hasUCLim_iff_hasAddUCLim`,
  `Papers.arxiv_2207_04150.isLeftInvariant_apply_eq_of_hasUCLim`,
  `Papers.arxiv_2207_04150.IsFinitelyEmbeddable`,
  `Papers.arxiv_2207_04150.upperBanachDensity_le_of_isFinitelyEmbeddable`: uniform Cesàro
  limits, invariant-mean evaluation, finite embeddability, and Banach density monotonicity.

## Source correspondence
`main.tex` §§1.2, 2.1–2.5, 4, 9 (`\label{sec:Folner_sequence}`, `\eqref{eq:density3}`).
-/

public section
noncomputable section

namespace Papers.arxiv_2207_04150

open Filter Finset MeasureTheory Set Topology
open scoped BoundedContinuousFunction ENNReal Pointwise symmDiff

/-! ### Part 1: Følner Sequences on Countable Abelian Groups -/

private def DiscreteCopy (G : Type*) : Type _ := G
private instance instAddCommGroupDC {G : Type*} [AddCommGroup G] :
    AddCommGroup (DiscreteCopy G) := inferInstanceAs (AddCommGroup G)
private instance instCountableDC {G : Type*} [Countable G] :
    Countable (DiscreteCopy G) := inferInstanceAs (Countable G)
private instance instTopDC {G : Type*} : TopologicalSpace (DiscreteCopy G) := ⊥
private instance instDiscDC {G : Type*} : DiscreteTopology (DiscreteCopy G) := ⟨rfl⟩

section FolnerSeq
variable {G : Type*} [AddCommGroup G]

/-- Translate `s : Finset G` on the left by `g : G` via `Finset.map`. -/
def translateFinset (g : G) (s : Finset G) : Finset G := s.map ⟨(g + ·), add_right_injective g⟩
/-- Definitional unfolding of `translateFinset`. -/
theorem translateFinset_def (g : G) (s : Finset G) :
    translateFinset g s = s.map ⟨(g + ·), add_right_injective g⟩ := by rfl
@[simp] theorem mem_translateFinset {g x : G} {s : Finset G} :
    x ∈ translateFinset g s ↔ -g + x ∈ s := by
  simp only [translateFinset_def, Finset.mem_map, Function.Embedding.coeFn_mk]
  exact ⟨by rintro ⟨y, hy, rfl⟩; simpa using hy, fun h ↦ ⟨-g + x, h, by abel⟩⟩
@[simp] theorem card_translateFinset (g : G) (s : Finset G) :
    (translateFinset g s).card = s.card := by rw [translateFinset_def]; exact Finset.card_map _
@[simp] theorem sum_translateFinset {M : Type*} [AddCommMonoid M] (g : G) (s : Finset G)
    (f : G → M) : ∑ x ∈ translateFinset g s, f x = ∑ x ∈ s, f (g + x) := by
  simp [translateFinset_def]
@[simp] theorem coe_translateFinset (g : G) (s : Finset G) :
    (translateFinset g s : Set G) = g +ᵥ (s : Set G) := by
  ext x; simp [mem_vadd_set_iff_neg_vadd_mem]
/-- Translating a nonempty finite set yields a nonempty finite set. -/
theorem translateFinset_nonempty {g : G} {s : Finset G} (hs : s.Nonempty) :
    (translateFinset g s).Nonempty := by rw [translateFinset_def]; exact hs.map

/-- A sequence `F : ℕ → Finset G` is a Følner sequence if every `F N` is nonempty and
`|(g +ᵥ F N) ∆ F N| / |F N| → 0` for every `g : G`. -/
def IsFolnerSeq (F : ℕ → Finset G) : Prop :=
  (∀ N, (F N).Nonempty) ∧ ∀ g : G,
    Tendsto (fun N ↦ (Nat.card ↥((g +ᵥ (F N : Set G)) ∆ (F N : Set G)) : ℝ) / ((F N).card : ℝ))
      atTop (𝓝 0)
/-- Definitional unfolding of `IsFolnerSeq`. -/
theorem isFolnerSeq_def (F : ℕ → Finset G) :
    IsFolnerSeq F ↔ (∀ N, (F N).Nonempty) ∧ ∀ g : G,
      Tendsto (fun N ↦ (Nat.card ↥((g +ᵥ (F N : Set G)) ∆ (F N : Set G)) : ℝ) / ((F N).card : ℝ))
        atTop (𝓝 0) := by rfl
/-- Equivalence between `IsFolnerSeq` and `MeasureTheory.IsAddFolnerSeq`. -/
@[simp] theorem isFolnerSeq_iff_isAddFolnerSeq (F : ℕ → Finset G) :
    IsFolnerSeq F ↔ MeasureTheory.IsAddFolnerSeq F := by
  rw [isFolnerSeq_def, MeasureTheory.isAddFolnerSeq_iff]
/-- Every stage of a Følner sequence is nonempty. -/
theorem IsFolnerSeq.nonempty {F : ℕ → Finset G} (hF : IsFolnerSeq F) (N : ℕ) : (F N).Nonempty :=
  hF.1 N
/-- Every stage of a Følner sequence has positive cardinality. -/
theorem IsFolnerSeq.card_pos {F : ℕ → Finset G} (hF : IsFolnerSeq F) (N : ℕ) : 0 < (F N).card :=
  (hF.nonempty N).card_pos
/-- Every stage of a Følner sequence has positive real-cast cardinality. -/
theorem IsFolnerSeq.cast_card_pos {F : ℕ → Finset G} (hF : IsFolnerSeq F) (N : ℕ) :
    (0 : ℝ) < ((F N).card : ℝ) := Nat.cast_pos.mpr (hF.card_pos N)

private theorem natCard_vadd_symmDiff_eq_card [DecidableEq G] (g : G) (s : Finset G) :
    Nat.card ↥((g +ᵥ (s : Set G)) ∆ (s : Set G)) = ((translateFinset g s) ∆ s).card := by
  rw [← coe_translateFinset, ← Finset.coe_symmDiff, Nat.card_coe_set_eq, Set.ncard_coe_finset]

/-- Cardinality characterization of `IsFolnerSeq` using `translateFinset`. -/
theorem isFolnerSeq_iff_card_map_symmDiff [DecidableEq G] (F : ℕ → Finset G) :
    IsFolnerSeq F ↔ (∀ N, (F N).Nonempty) ∧ ∀ g : G,
      Tendsto (fun N ↦ (((translateFinset g (F N)) ∆ F N).card : ℝ) / ((F N).card : ℝ))
        atTop (𝓝 0) := by simp only [isFolnerSeq_def, natCard_vadd_symmDiff_eq_card]
/-- Cardinality characterization of `IsFolnerSeq` using `Finset.image (g + ·)`. -/
theorem isFolnerSeq_iff_card_image_symmDiff [DecidableEq G] (F : ℕ → Finset G) :
    IsFolnerSeq F ↔ (∀ N, (F N).Nonempty) ∧ ∀ g : G,
      Tendsto (fun N ↦ ((((F N).image (g + ·)) ∆ F N).card : ℝ) / ((F N).card : ℝ))
        atTop (𝓝 0) := by
  rw [isFolnerSeq_iff_isAddFolnerSeq, MeasureTheory.isAddFolnerSeq_iff_card_image_symmDiff]
/-- Intersection-ratio characterization of `IsFolnerSeq`. -/
theorem isFolnerSeq_iff_card_inter_div_card [DecidableEq G] (F : ℕ → Finset G) :
    IsFolnerSeq F ↔ (∀ N, (F N).Nonempty) ∧ ∀ g : G,
      Tendsto (fun N ↦ ((((F N).image (g + ·)) ∩ F N).card : ℝ) / ((F N).card : ℝ))
        atTop (𝓝 1) := by
  rw [isFolnerSeq_iff_card_image_symmDiff]
  refine and_congr_right fun hne ↦ forall_congr' fun g ↦ ?_
  have hrel (N : ℕ) : ((((F N).image (g + ·)) ∆ F N).card : ℝ) / ((F N).card : ℝ) =
      2 * (1 - ((((F N).image (g + ·)) ∩ F N).card : ℝ) / ((F N).card : ℝ)) := by
    set S := (F N).image (g + ·)
    have hSc : S.card = (F N).card := Finset.card_image_of_injective _ (add_right_injective g)
    have h1 := Finset.card_sdiff_add_card_inter S (F N)
    have h2 := Finset.inter_comm (F N) S ▸ Finset.card_sdiff_add_card_inter (F N) S
    have hc : ((S ∆ F N).card : ℝ) + 2 * ((S ∩ F N).card : ℝ) = 2 * ((F N).card : ℝ) := by
      exact_mod_cast (by
        rw [Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]; omega :
          (S ∆ F N).card + 2 * (S ∩ F N).card = 2 * (F N).card)
    field_simp [Nat.cast_ne_zero.mpr (hne N).card_pos.ne']; linarith
  simp_rw [hrel]
  exact ⟨fun h ↦ by
    simpa only [sub_sub_cancel, sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (by simpa using h.const_mul (2⁻¹ : ℝ) : Tendsto (fun N ↦
        1 - ((((F N).image (g + ·)) ∩ F N).card : ℝ) / ((F N).card : ℝ)) atTop (𝓝 0)),
    fun h ↦ by simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h).const_mul (2 : ℝ)⟩
/-- Translating each stage `F N` of a Følner sequence by `t N : G` yields a Følner sequence. -/
theorem IsFolnerSeq.translate {F : ℕ → Finset G} (hF : IsFolnerSeq F) (t : ℕ → G) :
    IsFolnerSeq (fun N ↦ translateFinset (t N) (F N)) := by
  simpa only [translateFinset_def] using (isFolnerSeq_iff_isAddFolnerSeq _).mpr
    (((isFolnerSeq_iff_isAddFolnerSeq F).mp hF).translate t)
/-- Extracting a subsequence along `φ → ∞` preserves `IsFolnerSeq`. -/
theorem IsFolnerSeq.subseq {F : ℕ → Finset G} (hF : IsFolnerSeq F) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) : IsFolnerSeq (F ∘ φ) :=
  (isFolnerSeq_iff_isAddFolnerSeq _).mpr (((isFolnerSeq_iff_isAddFolnerSeq F).mp hF).subseq hφ)
end FolnerSeq

/-- Every countable additive abelian group admits a Følner sequence. -/
theorem exists_isFolnerSeq (G : Type*) [AddCommGroup G] [Countable G] :
    ∃ F : ℕ → Finset G, IsFolnerSeq F :=
  let ⟨F, hF⟩ := MeasureTheory.exists_isAddFolnerSeq G
  ⟨F, (isFolnerSeq_iff_isAddFolnerSeq F).mpr hF⟩

/-! ### Part 2: Følner Densities, Upper Banach Density, and Invariant-Mean Duality -/

private theorem isCoboundedUnder_of_forall_le {f : ℕ → ℝ} (c : ℝ) (h : ∀ N, c ≤ f N) :
    IsCoboundedUnder (· ≤ ·) atTop f :=
  ⟨c, fun _ ha ↦ let ⟨N, hN⟩ := (eventually_map.mp ha).exists; (h N).trans hN⟩
private theorem eventually_forall_lt {P : ℕ → ℕ → Prop} (h : ∀ i, ∀ᶠ N in atTop, P i N) :
    ∀ m, ∀ᶠ N in atTop, ∀ i < m, P i N
  | 0 => Eventually.of_forall fun _ _ hi ↦ absurd hi (Nat.not_lt_zero _)
  | m + 1 => by
    filter_upwards [eventually_forall_lt h m, h m] with N hlt hm i hi
    exact (Nat.lt_succ_iff_lt_or_eq.mp hi).elim (hlt i) (fun hEq ↦ hEq ▸ hm)

section RawDensity
variable {G : Type*}

/-- Finite average `(∑ x ∈ F N, f x) / |F N|` of `f : G → ℝ` over stage `N` of `F`. -/
def folnerAvg (F : ℕ → Finset G) (f : G → ℝ) (N : ℕ) : ℝ := (∑ x ∈ F N, f x) / ((F N).card : ℝ)
/-- Definitional unfolding of `folnerAvg`. -/
theorem folnerAvg_def (F : ℕ → Finset G) (f : G → ℝ) (N : ℕ) :
    folnerAvg F f N = (∑ x ∈ F N, f x) / ((F N).card : ℝ) := by rfl
/-- Finite density `|A ∩ F N| / |F N|` of `A : Set G` at stage `N` of `F`. -/
def folnerDensity (F : ℕ → Finset G) (A : Set G) (N : ℕ) : ℝ := folnerAvg F (A.indicator 1) N
/-- Definitional unfolding of `folnerDensity`. -/
theorem folnerDensity_def (F : ℕ → Finset G) (A : Set G) (N : ℕ) :
    folnerDensity F A N = (∑ x ∈ F N, A.indicator (1 : G → ℝ) x) / ((F N).card : ℝ) := by rfl
/-- Subsequence composition identity for `folnerDensity`. -/
theorem folnerDensity_comp (F : ℕ → Finset G) (φ : ℕ → ℕ) (A : Set G) :
    folnerDensity (F ∘ φ) A = folnerDensity F A ∘ φ := by rfl
/-- Cardinality-ratio expression for `folnerDensity` under `[DecidablePred (· ∈ A)]`. -/
theorem folnerDensity_eq_card_filter_div (F : ℕ → Finset G) (A : Set G)
    [DecidablePred (· ∈ A)] (N : ℕ) :
    folnerDensity F A N = (((F N).filter (· ∈ A)).card : ℝ) / ((F N).card : ℝ) := by
  simp [folnerDensity_def, Set.indicator_apply, Finset.sum_boole]
/-- Upper Følner density `limsup_{N → ∞} |A ∩ F N| / |F N|`. -/
def folnerUpperDensity (F : ℕ → Finset G) (A : Set G) : ℝ := Filter.limsup (folnerDensity F A) atTop
/-- Definitional unfolding of `folnerUpperDensity`. -/
theorem folnerUpperDensity_def (F : ℕ → Finset G) (A : Set G) :
    folnerUpperDensity F A = Filter.limsup (folnerDensity F A) atTop := by rfl
/-- Finite Følner densities are nonnegative. -/
theorem folnerDensity_nonneg (F : ℕ → Finset G) (A : Set G) (N : ℕ) : 0 ≤ folnerDensity F A N := by
  rw [folnerDensity_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    (Nat.cast_nonneg _)
/-- Finite Følner densities are at most `1`. -/
theorem folnerDensity_le_one (F : ℕ → Finset G) (A : Set G) (N : ℕ) : folnerDensity F A N ≤ 1 := by
  rcases (F N).eq_empty_or_nonempty with hempty | hne
  · simp [folnerDensity_def, hempty]
  · rw [folnerDensity_def, div_le_one (Nat.cast_pos.mpr hne.card_pos)]
    exact (Finset.sum_le_sum fun x _ ↦ Set.indicator_le_self' (fun _ _ ↦ zero_le_one) x).trans_eq
      (by simp)
/-- `folnerDensity F A` is bounded above along `atTop`. -/
theorem isBoundedUnder_folnerDensity (F : ℕ → Finset G) (A : Set G) :
    IsBoundedUnder (· ≤ ·) atTop (folnerDensity F A) :=
  ⟨1, eventually_map.mpr (Eventually.of_forall (folnerDensity_le_one F A))⟩
/-- `folnerDensity F A` is cobounded below along `atTop`. -/
theorem isCoboundedUnder_folnerDensity (F : ℕ → Finset G) (A : Set G) :
    IsCoboundedUnder (· ≤ ·) atTop (folnerDensity F A) :=
  isCoboundedUnder_of_forall_le 0 (folnerDensity_nonneg F A)
/-- Upper Følner density is nonnegative. -/
theorem folnerUpperDensity_nonneg (F : ℕ → Finset G) (A : Set G) : 0 ≤ folnerUpperDensity F A := by
  rw [folnerUpperDensity_def]
  exact le_limsup_of_frequently_le (Frequently.of_forall (folnerDensity_nonneg F A))
    (isBoundedUnder_folnerDensity F A)
/-- Upper Følner density is at most `1`. -/
theorem folnerUpperDensity_le_one (F : ℕ → Finset G) (A : Set G) : folnerUpperDensity F A ≤ 1 := by
  rw [folnerUpperDensity_def]
  exact limsup_le_of_le (isCoboundedUnder_folnerDensity F A)
    (Eventually.of_forall (folnerDensity_le_one F A))
@[simp] theorem folnerUpperDensity_empty (F : ℕ → Finset G) :
    folnerUpperDensity F (∅ : Set G) = 0 := by
  rw [folnerUpperDensity_def,
    show folnerDensity F (∅ : Set G) = fun _ ↦ 0 from funext fun _ ↦ by simp [folnerDensity_def]]
  exact tendsto_const_nhds.limsup_eq
/-- Monotonicity of `folnerUpperDensity` in the subset argument. -/
theorem folnerUpperDensity_mono (F : ℕ → Finset G) {A B : Set G} (hAB : A ⊆ B) :
    folnerUpperDensity F A ≤ folnerUpperDensity F B := by
  rw [folnerUpperDensity_def, folnerUpperDensity_def]
  exact limsup_le_limsup (Eventually.of_forall fun N ↦ by
    rw [folnerDensity_def, folnerDensity_def]
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun x _ ↦ Set.indicator_le_indicator_of_subset hAB (fun _ ↦ zero_le_one) x)
      (Nat.cast_nonneg _)) (isCoboundedUnder_folnerDensity F A) (isBoundedUnder_folnerDensity F B)
end RawDensity

section GroupDensity
variable {G : Type*} [AddCommGroup G]

/-- Upper Banach density `sup { folnerUpperDensity F A | IsFolnerSeq F }` on an abelian group. -/
def upperBanachDensity (A : Set G) : ℝ :=
  sSup {r : ℝ | ∃ F : ℕ → Finset G, IsFolnerSeq F ∧ folnerUpperDensity F A = r}
/-- Definitional unfolding of `upperBanachDensity`. -/
theorem upperBanachDensity_def (A : Set G) :
    upperBanachDensity A =
      sSup {r : ℝ | ∃ F : ℕ → Finset G, IsFolnerSeq F ∧ folnerUpperDensity F A = r} := by rfl
/-- Boundedness above of translate densities at a fixed stage `N`. -/
theorem bddAbove_translate_folnerDensity (F₀ : ℕ → Finset G) (A : Set G) (N : ℕ) :
    BddAbove (Set.range fun a : G ↦ folnerDensity (fun M ↦ translateFinset a (F₀ M)) A N) :=
  ⟨1, by rintro _ ⟨a, rfl⟩; exact folnerDensity_le_one _ A N⟩
/-- Along any Følner sequence, `Set.univ` has upper Følner density `1`. -/
theorem folnerUpperDensity_univ {F : ℕ → Finset G} (hF : IsFolnerSeq F) :
    folnerUpperDensity F (Set.univ : Set G) = 1 := by
  have heq : folnerDensity F (Set.univ : Set G) = fun _ ↦ 1 := funext fun N ↦ by
    simp [folnerDensity_def, (hF.cast_card_pos N).ne']
  rw [folnerUpperDensity_def, heq]; exact tendsto_const_nhds.limsup_eq
/-- Every Følner sequence upper density of `A` is bounded above by `upperBanachDensity A`. -/
theorem folnerUpperDensity_le_upperBanachDensity {F : ℕ → Finset G} (hF : IsFolnerSeq F)
    (A : Set G) : folnerUpperDensity F A ≤ upperBanachDensity A := by
  rw [upperBanachDensity_def]
  exact le_csSup ⟨1, by rintro _ ⟨F', -, rfl⟩; exact folnerUpperDensity_le_one F' A⟩ ⟨F, hF, rfl⟩

/-- Upper bound for `limsup_{N → ∞} sup_{a : G} |A ∩ (a + F₀ N)| / |F₀ N|` by
`upperBanachDensity A`. -/
theorem limsup_iSup_folnerDensity_le_upperBanachDensity {F₀ : ℕ → Finset G}
    (hF₀ : IsFolnerSeq F₀) (A : Set G) :
    Filter.limsup (fun N ↦ ⨆ a : G, folnerDensity (fun M ↦ translateFinset a (F₀ M)) A N) atTop ≤
      upperBanachDensity A := by
  let s : ℕ → ℝ := fun N ↦ ⨆ a : G, folnerDensity (fun M ↦ translateFinset a (F₀ M)) A N
  choose t ht using fun N : ℕ ↦
    exists_lt_of_lt_ciSup (sub_lt_self (s N) (by positivity : (0 : ℝ) < 1 / ((N : ℝ) + 1)))
  let F' : ℕ → Finset G := fun N ↦ translateFinset (t N) (F₀ N)
  have hcb : IsCoboundedUnder (· ≤ ·) atTop s := isCoboundedUnder_of_forall_le 0 fun N ↦
    (folnerDensity_nonneg (fun M ↦ translateFinset 0 (F₀ M)) A N).trans
      (le_ciSup (bddAbove_translate_folnerDensity F₀ A N) 0)
  have hle : Filter.limsup s atTop ≤ folnerUpperDensity F' A := by
    by_contra hlt; set ε := (Filter.limsup s atTop - folnerUpperDensity F' A) / 2 with hε_def
    have hε : 0 < ε := half_pos (sub_pos.mpr (not_le.mp hlt))
    have h1 := tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds (half_pos hε))
    have h2 := eventually_lt_of_limsup_lt (by rw [folnerUpperDensity_def]; linarith :
        Filter.limsup (folnerDensity F' A) atTop < folnerUpperDensity F' A + ε / 2)
      (isBoundedUnder_folnerDensity F' A)
    have hbd : Filter.limsup s atTop ≤ folnerUpperDensity F' A + ε := limsup_le_of_le hcb <| by
      filter_upwards [h1, h2] with N hn1 hn2
      have htN : s N - 1 / ((N : ℝ) + 1) < folnerDensity F' A N := ht N; linarith
    linarith [hε_def]
  exact hle.trans (folnerUpperDensity_le_upperBanachDensity (hF₀.translate t) A)
end GroupDensity

section CountableGroup
variable {G : Type*} [AddCommGroup G] [Countable G]

/-- Universal upper-bound criterion for `upperBanachDensity A`. -/
theorem upperBanachDensity_le_of_forall {A : Set G} {c : ℝ}
    (h : ∀ F : ℕ → Finset G, IsFolnerSeq F → folnerUpperDensity F A ≤ c) :
    upperBanachDensity A ≤ c := by
  obtain ⟨F₀, hF₀⟩ := exists_isFolnerSeq G; rw [upperBanachDensity_def]
  exact csSup_le ⟨folnerUpperDensity F₀ A, F₀, hF₀, rfl⟩ (by rintro _ ⟨F, hF, rfl⟩; exact h F hF)
/-- Upper Banach density is nonnegative on countable abelian groups. -/
theorem upperBanachDensity_nonneg (A : Set G) : 0 ≤ upperBanachDensity A :=
  let ⟨F, hF⟩ := exists_isFolnerSeq G
  (folnerUpperDensity_nonneg F A).trans (folnerUpperDensity_le_upperBanachDensity hF A)
/-- Upper Banach density is at most `1` on countable abelian groups. -/
theorem upperBanachDensity_le_one (A : Set G) : upperBanachDensity A ≤ 1 :=
  upperBanachDensity_le_of_forall fun F _ ↦ folnerUpperDensity_le_one F A
@[simp] theorem upperBanachDensity_empty : upperBanachDensity (∅ : Set G) = 0 :=
  le_antisymm (upperBanachDensity_le_of_forall fun F _ ↦ by simp) (upperBanachDensity_nonneg ∅)
@[simp] theorem upperBanachDensity_univ : upperBanachDensity (Set.univ : Set G) = 1 :=
  let ⟨_, hF⟩ := exists_isFolnerSeq G
  le_antisymm (upperBanachDensity_le_one Set.univ)
    (by simpa [folnerUpperDensity_univ hF] using folnerUpperDensity_le_upperBanachDensity hF univ)
/-- Monotonicity of `upperBanachDensity` under set inclusion. -/
theorem upperBanachDensity_mono {A B : Set G} (hAB : A ⊆ B) :
    upperBanachDensity A ≤ upperBanachDensity B :=
  upperBanachDensity_le_of_forall fun F hF ↦
    (folnerUpperDensity_mono F hAB).trans (folnerUpperDensity_le_upperBanachDensity hF B)
@[simp] theorem upperBanachDensity_vadd (t : G) (A : Set G) :
    upperBanachDensity (t +ᵥ A) = upperBanachDensity A := by
  have hle (s : G) (B : Set G) : upperBanachDensity (s +ᵥ B) ≤ upperBanachDensity B :=
    upperBanachDensity_le_of_forall fun F hF ↦ by
      have hdens : folnerDensity F (s +ᵥ B) =
          folnerDensity (fun N ↦ translateFinset (-s) (F N)) B := funext fun N ↦ by
        simp only [folnerDensity_def, sum_translateFinset, card_translateFinset]
        congr 1; exact Finset.sum_congr rfl fun x _ ↦ by
          by_cases hx : -s + x ∈ B <;> simp [mem_vadd_set_iff_neg_vadd_mem, hx]
      rw [folnerUpperDensity_def, hdens, ← folnerUpperDensity_def]
      exact folnerUpperDensity_le_upperBanachDensity (hF.translate fun _ ↦ -s) B
  exact le_antisymm (hle t A) (by simpa [neg_vadd_vadd] using hle (-t) (t +ᵥ A))
/-- Every `A ⊆ G` admits a Følner sequence converging in density to `upperBanachDensity A`. -/
theorem exists_isFolnerSeq_tendsto_upperBanachDensity (A : Set G) :
    ∃ F : ℕ → Finset G,
      IsFolnerSeq F ∧ Tendsto (folnerDensity F A) atTop (𝓝 (upperBanachDensity A)) := by
  obtain ⟨e, he⟩ := exists_surjective_nat G; set d := upperBanachDensity A
  obtain ⟨F₀, hF₀⟩ := exists_isFolnerSeq G
  let S : Set ℝ := {r : ℝ | ∃ F : ℕ → Finset G, IsFolnerSeq F ∧ folnerUpperDensity F A = r}
  have hex (k : ℕ) : ∃ s : Finset G, s.Nonempty ∧ (∀ i < k + 1,
      (Nat.card ↥((e i +ᵥ (s : Set G)) ∆ (s : Set G)) : ℝ) / (s.card : ℝ) < 1 / ((k : ℝ) + 1)) ∧
      d - 1 / ((k : ℝ) + 1) ≤ (∑ x ∈ s, A.indicator (1 : G → ℝ) x) / (s.card : ℝ) := by
    have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨_, ⟨Fk, hFk, rfl⟩, hr⟩ := exists_lt_of_lt_csSup (s := S) ⟨_, F₀, hF₀, rfl⟩
      (by rw [← upperBanachDensity_def]; exact sub_lt_self d hk)
    rw [folnerUpperDensity_def] at hr
    obtain ⟨N, hNd, hNf⟩ := ((frequently_lt_of_lt_limsup (isCoboundedUnder_folnerDensity Fk A) hr)
      |>.and_eventually (eventually_forall_lt (fun i ↦
        (hFk.2 (e i)).eventually (gt_mem_nhds hk)) (k + 1))).exists
    exact ⟨Fk N, hFk.1 N, hNf, hNd.le⟩
  choose H hH_ne hH_fol hH_dens using hex
  have hH : IsFolnerSeq H := ⟨hH_ne, fun g ↦ by
    obtain ⟨i₀, rfl⟩ := he g
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_
      tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [eventually_ge_atTop i₀] with k hk
    exact (hH_fol k i₀ (Nat.lt_succ_of_le hk)).le⟩
  obtain ⟨L, -, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.tendsto_subseq
    (fun k ↦ ⟨folnerDensity_nonneg H A k, folnerDensity_le_one H A k⟩)
  have hF : IsFolnerSeq (H ∘ φ) := hH.subseq hφ_mono.tendsto_atTop
  have hlow : Tendsto (fun k ↦ d - 1 / ((φ k : ℝ) + 1)) atTop (𝓝 d) := by
    have h := (tendsto_const_nhds (x := d)).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop)
    rwa [sub_zero] at h
  have hle : L ≤ d := by
    have := folnerUpperDensity_le_upperBanachDensity hF A
    rwa [folnerUpperDensity_def, folnerDensity_comp, hφ_lim.limsup_eq] at this
  have hge : d ≤ L := le_of_tendsto_of_tendsto hlow hφ_lim (Eventually.of_forall fun k ↦ by
    rw [Function.comp_apply, folnerDensity_def]; exact hH_dens (φ k))
  exact ⟨H ∘ φ, hF, by rwa [folnerDensity_comp, ← le_antisymm hle hge]⟩
/-- Every `A ⊆ G` attains `upperBanachDensity A` along some Følner sequence. -/
theorem exists_isFolnerSeq_folnerUpperDensity_eq (A : Set G) :
    ∃ F : ℕ → Finset G, IsFolnerSeq F ∧ folnerUpperDensity F A = upperBanachDensity A := by
  obtain ⟨F, hF, hlim⟩ := exists_isFolnerSeq_tendsto_upperBanachDensity A
  exact ⟨F, hF, by rw [folnerUpperDensity_def]; exact hlim.limsup_eq⟩
end CountableGroup

section InvariantMeanDuality
variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [DiscreteTopology G]

/-- Indicator of `A : Set G` viewed inside `TauCeti.UCB (Multiplicative G)` for discrete `G`. -/
def setIndicatorUCB (A : Set G) : TauCeti.UCB (Multiplicative G) :=
  (TauCeti.UCB.discreteAlgEquiv (Multiplicative G)).symm
    (BoundedContinuousFunction.indicator (Multiplicative.toAdd ⁻¹' A) (isClopen_discrete _))
/-- Definitional unfolding of `setIndicatorUCB`. -/
theorem setIndicatorUCB_def (A : Set G) :
    setIndicatorUCB A = (TauCeti.UCB.discreteAlgEquiv (Multiplicative G)).symm
      (BoundedContinuousFunction.indicator (Multiplicative.toAdd ⁻¹' A) (isClopen_discrete _)) := by
  rfl
@[simp] theorem setIndicatorUCB_apply (A : Set G) (x : Multiplicative G) :
    (setIndicatorUCB A : Multiplicative G →ᵇ ℝ) x = A.indicator 1 (Multiplicative.toAdd x) := by
  by_cases hx : Multiplicative.toAdd x ∈ A <;>
    simp [setIndicatorUCB_def, TauCeti.UCB.coe_discreteAlgEquiv_symm, hx]

private def ucbTranslateAvg (s : Finset G) (u : TauCeti.UCB (Multiplicative G)) :
    TauCeti.UCB (Multiplicative G) :=
  ((s.card : ℝ)⁻¹) • ∑ x ∈ s, TauCeti.UCB.leftTranslation (Multiplicative.ofAdd (-x)) u
private theorem invMean_ucbTranslateAvg {ν : TauCeti.Mean (Multiplicative G)}
    (hν : ν.IsLeftInvariant) {s : Finset G} (hs : s.Nonempty) (u : TauCeti.UCB (Multiplicative G)) :
    ν (ucbTranslateAvg s u) = ν u := by
  rw [ucbTranslateAvg, map_smul, map_sum]; simp_rw [hν.apply_leftTranslation]
  simp [smul_eq_mul, (Nat.cast_pos.mpr hs.card_pos : (0 : ℝ) < s.card).ne']
private theorem ucbTranslateAvg_apply (s : Finset G) (u : TauCeti.UCB (Multiplicative G))
    (y : Multiplicative G) : (ucbTranslateAvg s u : Multiplicative G →ᵇ ℝ) y =
      ((s.card : ℝ)⁻¹) * ∑ x ∈ s, (u : Multiplicative G →ᵇ ℝ)
        (Multiplicative.ofAdd (Multiplicative.toAdd y + x)) := by
  rw [ucbTranslateAvg, ← TauCeti.UCB.discreteAlgEquiv_apply, map_smul, map_sum, smul_apply,
    FunLike.coe_sum, Finset.sum_apply, smul_eq_mul]
  simp only [TauCeti.UCB.discreteAlgEquiv_apply]; congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [TauCeti.UCB.leftTranslation_apply]; congr 1; apply Multiplicative.toAdd.injective
  change -(-x) + Multiplicative.toAdd y = Multiplicative.toAdd y + x; abel
private theorem isLeftInvariant_apply_setIndicatorUCB_le_limsup_iSup
    {ν : TauCeti.Mean (Multiplicative G)} (hν : ν.IsLeftInvariant) {F₀ : ℕ → Finset G}
    (hF₀ : IsFolnerSeq F₀) (A : Set G) :
    ν (setIndicatorUCB A) ≤ Filter.limsup
      (fun N ↦ ⨆ a : G, folnerDensity (fun M ↦ translateFinset a (F₀ M)) A N) atTop := by
  refine le_limsup_of_frequently_le (Frequently.of_forall fun N ↦ ?_) ⟨1, eventually_map.mpr <|
    Eventually.of_forall fun N ↦ ciSup_le fun _ ↦ folnerDensity_le_one _ A N⟩
  rw [← invMean_ucbTranslateAvg hν (hF₀.1 N)]; refine ν.apply_le_of_forall_le fun y ↦ ?_
  rw [ucbTranslateAvg_apply]
  have hval : (((F₀ N).card : ℝ)⁻¹) * ∑ x ∈ F₀ N, (setIndicatorUCB A : Multiplicative G →ᵇ ℝ)
      (Multiplicative.ofAdd (Multiplicative.toAdd y + x)) =
      folnerDensity (fun M ↦ translateFinset (Multiplicative.toAdd y) (F₀ M)) A N := by
    simp [folnerDensity_def, div_eq_inv_mul]
  rw [hval]; exact le_ciSup (bddAbove_translate_folnerDensity F₀ A N) (Multiplicative.toAdd y)

/-- Every left-invariant mean evaluates `setIndicatorUCB A` to at most `upperBanachDensity A`. -/
theorem isLeftInvariant_apply_setIndicatorUCB_le_upperBanachDensity [Countable G]
    {ν : TauCeti.Mean (Multiplicative G)} (hν : ν.IsLeftInvariant) (A : Set G) :
    ν (setIndicatorUCB A) ≤ upperBanachDensity A :=
  let ⟨_, hF₀⟩ := exists_isFolnerSeq G
  (isLeftInvariant_apply_setIndicatorUCB_le_limsup_iSup hν hF₀ A).trans
    (limsup_iSup_folnerDensity_le_upperBanachDensity hF₀ A)

/-- Existence of a left-invariant mean attaining `upperBanachDensity A`. -/
theorem exists_invariantMean_apply_eq_upperBanachDensity [Countable G] (A : Set G) :
    ∃ ν : TauCeti.Mean (Multiplicative G),
      ν.IsLeftInvariant ∧ ν (setIndicatorUCB A) = upperBanachDensity A := by
  classical
  obtain ⟨F, hF, hlim⟩ := exists_isFolnerSeq_tendsto_upperBanachDensity A
  let ofG : G ↪ Multiplicative G := ⟨Multiplicative.ofAdd, Multiplicative.ofAdd.injective⟩
  let Fm : ℕ → Finset (Multiplicative G) := fun N ↦ (F N).map ofG
  have hmem (s : Finset G) (y : Multiplicative G) : y ∈ s.map ofG ↔ Multiplicative.toAdd y ∈ s :=
    ⟨by rintro hy; rcases Finset.mem_map.mp hy with ⟨_, hz, rfl⟩; exact hz,
      fun hy ↦ Finset.mem_map.mpr ⟨Multiplicative.toAdd y, hy, rfl⟩⟩
  let ms : ℕ → TauCeti.Mean (Multiplicative G) := fun N ↦ TauCeti.Mean.average (Fm N) (hF.1 N).map
  have happrox (g : Multiplicative G) (f : TauCeti.UCB (Multiplicative G)) :
      Tendsto (fun N ↦ ms N (TauCeti.UCB.leftTranslation g f) - ms N f) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun N ↦ by simpa only [Real.norm_eq_abs, mul_div_assoc] using
      TauCeti.Mean.abs_average_leftTranslation_sub_le (F := Fm N) (hF.1 N).map g f) ?_
    have hcard (N : ℕ) : (((g⁻¹ • Fm N) ∆ Fm N).card : ℝ) / ((Fm N).card : ℝ) =
        (Nat.card ↥(((-Multiplicative.toAdd g) +ᵥ (F N : Set G)) ∆ (F N : Set G)) : ℝ) /
          ((F N).card : ℝ) := by
      rw [natCard_vadd_symmDiff_eq_card]
      have hsmul (y : Multiplicative G) :
          y ∈ g⁻¹ • Fm N ↔ -(-Multiplicative.toAdd g) + Multiplicative.toAdd y ∈ F N := by
        rw [Finset.mem_smul_finset]
        exact ⟨by rintro ⟨_, hz, rfl⟩; simpa [toAdd_mul, toAdd_inv, Fm, hmem] using hz, fun h ↦
          ⟨g * y, by simpa [toAdd_mul, Fm, hmem] using h, inv_mul_cancel_left g y⟩⟩
      have hmap : (g⁻¹ • Fm N) ∆ Fm N =
          (translateFinset (-Multiplicative.toAdd g) (F N) ∆ F N).map ofG := by
        ext y; simp only [Finset.mem_symmDiff, hmem, mem_translateFinset, hsmul, Fm]
      rw [hmap, Finset.card_map, Finset.card_map]
    simp_rw [hcard]; simpa only [mul_zero] using (hF.2 (-Multiplicative.toAdd g)).const_mul ‖f‖
  obtain ⟨ν, hcl, hν_inv⟩ := TauCeti.Mean.exists_mapClusterPt_isLeftInvariant happrox
  have hmsA : (fun N ↦ ms N (setIndicatorUCB A)) = folnerDensity F A := funext fun N ↦ by
    dsimp only [ms, Fm, ofG]
    rw [TauCeti.Mean.average_apply_eq_sum_div_card, Finset.sum_map, Finset.card_map,
      folnerDensity_def]
    congr 1; exact Finset.sum_congr rfl fun x _ ↦ by simp
  have hcl_val : MapClusterPt (ν (setIndicatorUCB A)) atTop (folnerDensity F A) :=
    hmsA ▸ MapClusterPt.continuousAt_comp
      (continuous_eval_const (setIndicatorUCB A)).continuousAt hcl
  exact ⟨ν, hν_inv, eq_of_nhds_neBot (ClusterPt.mono hcl_val hlim).neBot⟩

/-- Invariant-mean duality: `upperBanachDensity A = sup {ν (setIndicatorUCB A)}`. -/
theorem upperBanachDensity_eq_sSup_invariantMean [Countable G] (A : Set G) :
    upperBanachDensity A = sSup {r : ℝ | ∃ ν : TauCeti.Mean (Multiplicative G),
      ν.IsLeftInvariant ∧ ν (setIndicatorUCB A) = r} := by
  obtain ⟨ν₀, hν₀, hν₀_eq⟩ := exists_invariantMean_apply_eq_upperBanachDensity A
  refine le_antisymm (hν₀_eq ▸ le_csSup ⟨1, ?_⟩ ⟨ν₀, hν₀, rfl⟩)
    (csSup_le ⟨ν₀ (setIndicatorUCB A), ν₀, hν₀, rfl⟩ fun _ ⟨_, hν, h⟩ ↦
      h ▸ isLeftInvariant_apply_setIndicatorUCB_le_upperBanachDensity hν A)
  rintro _ ⟨ν, -, rfl⟩
  exact ν.apply_le_of_forall_le fun x ↦ by
    rw [setIndicatorUCB_apply]; exact Set.indicator_le_self' (fun _ _ ↦ zero_le_one) _
end InvariantMeanDuality

/-- Finite subadditivity of `upperBanachDensity` on countable abelian groups. -/
theorem upperBanachDensity_union_le {G : Type*} [AddCommGroup G] [Countable G] (A B : Set G) :
    upperBanachDensity (A ∪ B) ≤ upperBanachDensity A + upperBanachDensity B := by
  let Ad : Set (DiscreteCopy G) := A; let Bd : Set (DiscreteCopy G) := B
  obtain ⟨ν, hν, hνAB⟩ := exists_invariantMean_apply_eq_upperBanachDensity (Ad ∪ Bd)
  have h0 : 0 ≤ ν ((setIndicatorUCB Ad + setIndicatorUCB Bd) - setIndicatorUCB (Ad ∪ Bd)) :=
    ν.map_nonneg fun x ↦ by
      change 0 ≤ ((setIndicatorUCB Ad : _ →ᵇ ℝ) x + (setIndicatorUCB Bd : _ →ᵇ ℝ) x) -
        (setIndicatorUCB (Ad ∪ Bd) : _ →ᵇ ℝ) x
      by_cases hxA : Multiplicative.toAdd x ∈ Ad <;>
        by_cases hxB : Multiplicative.toAdd x ∈ Bd <;> simp [hxA, hxB]
  rw [map_sub, map_add] at h0
  change upperBanachDensity (Ad ∪ Bd) ≤ upperBanachDensity Ad + upperBanachDensity Bd
  linarith [hνAB, h0, isLeftInvariant_apply_setIndicatorUCB_le_upperBanachDensity hν Ad,
    isLeftInvariant_apply_setIndicatorUCB_le_upperBanachDensity hν Bd]
/-- Finite indexed union subadditivity of `upperBanachDensity` on countable abelian groups. -/
theorem upperBanachDensity_biUnion_finset_le {G ι : Type*} [AddCommGroup G] [Countable G]
    (S : Finset ι) (A : ι → Set G) :
    upperBanachDensity (⋃ i ∈ S, A i) ≤ ∑ i ∈ S, upperBanachDensity (A i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (upperBanachDensity_union_le _ _).trans (add_le_add le_rfl ih)
/-- In any finite cover `⋃ i ∈ S, A i = univ`, some cell has positive upper Banach density. -/
theorem exists_upperBanachDensity_pos_of_biUnion_eq_univ {G ι : Type*} [AddCommGroup G]
    [Countable G] {S : Finset ι} {A : ι → Set G} (hcov : (⋃ i ∈ S, A i) = Set.univ) :
    ∃ i ∈ S, 0 < upperBanachDensity (A i) := by
  by_contra hall; push Not at hall
  have h1 : (1 : ℝ) ≤ ∑ i ∈ S, upperBanachDensity (A i) := by
    rw [← upperBanachDensity_univ (G := G), ← hcov]; exact upperBanachDensity_biUnion_finset_le S A
  linarith [Finset.sum_nonpos hall]
/-- In any `[Finite ι]` cover `⋃ i, A i = univ`, some cell has positive upper Banach density. -/
theorem exists_upperBanachDensity_pos_of_iUnion_eq_univ {G ι : Type*} [AddCommGroup G]
    [Countable G] [Finite ι] {A : ι → Set G} (hcov : (⋃ i, A i) = Set.univ) :
    ∃ i : ι, 0 < upperBanachDensity (A i) := by
  have := Fintype.ofFinite ι
  obtain ⟨i, -, hi⟩ := exists_upperBanachDensity_pos_of_biUnion_eq_univ (S := Finset.univ) (A := A)
    (by simpa using hcov)
  exact ⟨i, hi⟩
/-- Fixed-Følner formula: `d*(A) = limsup_N sup_a |A ∩ (a + F₀ N)| / |F₀ N|`. -/
theorem upperBanachDensity_eq_limsup_iSup_folnerDensity {G : Type*} [AddCommGroup G] [Countable G]
    {F₀ : ℕ → Finset G} (hF₀ : IsFolnerSeq F₀) (A : Set G) :
    upperBanachDensity A = Filter.limsup
      (fun N ↦ ⨆ a : G, folnerDensity (fun M ↦ translateFinset a (F₀ M)) A N) atTop := by
  let A' : Set (DiscreteCopy G) := A
  obtain ⟨ν, hν, hν_eq⟩ := exists_invariantMean_apply_eq_upperBanachDensity A'
  refine le_antisymm ?_ (limsup_iSup_folnerDensity_le_upperBanachDensity hF₀ A)
  change upperBanachDensity A' ≤ _; rw [← hν_eq]
  exact isLeftInvariant_apply_setIndicatorUCB_le_limsup_iSup hν hF₀ A'

/-- Integer intervals `Ico (a N) (b N)` with `a N < b N` and `b N - a N → ∞` are Følner on `ℤ`. -/
theorem isFolnerSeq_int_Ico {a b : ℕ → ℤ} (hlt : ∀ N, a N < b N)
    (hlen : Tendsto (fun N ↦ b N - a N) atTop atTop) :
    IsFolnerSeq (fun N ↦ Finset.Ico (a N) (b N)) := by
  rw [isFolnerSeq_iff_card_image_symmDiff]
  refine ⟨fun N ↦ Finset.nonempty_Ico.mpr (hlt N), fun k ↦ ?_⟩
  have hIco (N : ℕ) : Finset.Ico (a N) (b N) = Finset.Icc (a N) (b N - 1) := by ext x; simp
  refine squeeze_zero (g := fun N ↦ ((2 * k.natAbs : ℕ) : ℝ) / ((Finset.Ico (a N) (b N)).card : ℝ))
    (fun _ ↦ by positivity) (fun N ↦ div_le_div_of_nonneg_right (by
      rw [hIco N]
      exact Nat.cast_le.mpr (Int.card_image_add_left_Icc_symmDiff_le k (a N) (b N - 1)))
      (by positivity)) ?_
  have hcard (N : ℕ) : ((Finset.Ico (a N) (b N)).card : ℝ) = ((b N - a N : ℤ) : ℝ) := by
    rw [Int.card_Ico]; exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr (hlt N).le)
  simp_rw [hcard]; simpa [div_eq_mul_inv] using
    (tendsto_inv_atTop_zero.comp (tendsto_intCast_atTop_atTop.comp hlen)).const_mul
      ((2 * k.natAbs : ℕ) : ℝ)
/-- Canonical integer Følner sequence `[0, N + 1)` on `ℤ`. -/
theorem isFolnerSeq_Ico_zero_nat : IsFolnerSeq (fun N : ℕ ↦ Finset.Ico (0 : ℤ) ((N : ℤ) + 1)) :=
  isFolnerSeq_int_Ico (fun _ ↦ by omega) <| by
    simpa [sub_zero] using tendsto_atTop_add_const_right atTop (1 : ℤ) tendsto_natCast_atTop_atTop
/-- On `ℤ`, `upperBanachDensity A` equals `limsup_{N → ∞} sup_{a : ℤ} |A ∩ [a, a + N)| / N`. -/
theorem upperBanachDensity_int_eq_limsup_iSup_Ico (A : Set ℤ) [DecidablePred (· ∈ A)] :
    upperBanachDensity A = Filter.limsup (fun N : ℕ ↦
      ⨆ a : ℤ, (((Finset.Ico a (a + (N : ℤ))).filter (· ∈ A)).card : ℝ) / (N : ℝ)) atTop := by
  rw [upperBanachDensity_eq_limsup_iSup_folnerDensity isFolnerSeq_Ico_zero_nat A]
  let g : ℕ → ℝ := fun N ↦
    ⨆ a : ℤ, (((Finset.Ico a (a + (N : ℤ))).filter (· ∈ A)).card : ℝ) / (N : ℝ)
  have hshift (N : ℕ) :
      (⨆ a : ℤ, folnerDensity (fun M ↦ translateFinset a (Finset.Ico (0 : ℤ) ((M : ℤ) + 1))) A N) =
        g (N + 1) := by
    refine congrArg sSup (Set.ext fun r ↦ exists_congr fun a ↦ ?_); dsimp only [g]
    have htr : translateFinset a (Finset.Ico (0 : ℤ) ((N : ℤ) + 1)) =
        Finset.Ico a (a + ((N + 1 : ℕ) : ℤ)) := by
      ext x; simp only [mem_translateFinset, Finset.mem_Ico, Nat.cast_add, Nat.cast_one]; omega
    rw [folnerDensity_eq_card_filter_div, htr, Int.card_Ico]; simp [Nat.cast_add]
  simp_rw [hshift]; exact Filter.limsup_nat_add g 1

/-- A set containing a Bohr-`(k, η)` set covers `G` with `≤ bohrCoverBound k η` translates. -/
theorem exists_finset_translates_cover_of_containsBohrSetOfRank {G : Type*} [AddCommGroup G]
    [TopologicalSpace G] {k : ℕ} {η : ℝ} {B : Set G}
    (hB : TopologicalAddGroup.ContainsBohrSetOfRank k η B) :
    ∃ S : Finset G, S.card ≤ TopologicalAddGroup.bohrCoverBound k η ∧
      (S : Set G) + B = Set.univ := by
  obtain ⟨B₀, hB₀, hB₀B⟩ := TopologicalAddGroup.containsBohrSetOfRank_iff_exists_subset.mp hB
  obtain ⟨S, hScard, hScov⟩ := hB₀.exists_finset_translates_cover
  refine ⟨S, hScard, Set.eq_univ_iff_forall.mpr fun x ↦ ?_⟩
  rcases Set.mem_iUnion₂.mp (by rw [hScov]; trivial :
    x ∈ ⋃ t ∈ S, (fun y : G ↦ t + y) '' B₀) with ⟨t, htS, y, hyB₀, rfl⟩
  exact Set.add_mem_add htS (hB₀B hyB₀)

private theorem bohrCoverBound_pos_of_contains {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    {k : ℕ} {η : ℝ} {B : Set G} (hB : TopologicalAddGroup.ContainsBohrSetOfRank k η B) :
    (0 : ℝ) < (TopologicalAddGroup.bohrCoverBound k η : ℝ) := by
  obtain ⟨S, hScard, hScov⟩ := exists_finset_translates_cover_of_containsBohrSetOfRank hB
  rcases Set.mem_add.mp (by rw [hScov]; trivial : (0 : G) ∈ (S : Set G) + B) with ⟨s, hs, -, -, -⟩
  exact Nat.cast_pos.mpr ((Finset.card_pos.mpr ⟨s, hs⟩).trans_le hScard)

/-- Quantitative lower bound `1 / bohrCoverBound k η ≤ upperBanachDensity B` for sets containing a
Bohr-`(k, η)` set in a countable topological abelian group. -/
theorem one_div_bohrCoverBound_le_upperBanachDensity {G : Type*} [AddCommGroup G]
    [TopologicalSpace G] [Countable G] {k : ℕ} {η : ℝ} {B : Set G}
    (hB : TopologicalAddGroup.ContainsBohrSetOfRank k η B) :
    1 / (TopologicalAddGroup.bohrCoverBound k η : ℝ) ≤ upperBanachDensity B := by
  obtain ⟨S, hScard, hScov⟩ := exists_finset_translates_cover_of_containsBohrSetOfRank hB
  have hunion : (⋃ t ∈ S, t +ᵥ B) = Set.univ := by
    rw [← hScov]; ext x; simp [Set.mem_add, mem_vadd_set]
  have h1 : (1 : ℝ) ≤ (TopologicalAddGroup.bohrCoverBound k η : ℝ) * upperBanachDensity B := calc
    (1 : ℝ) = upperBanachDensity (⋃ t ∈ S, t +ᵥ B) := by rw [hunion, upperBanachDensity_univ]
    _ ≤ ∑ t ∈ S, upperBanachDensity (t +ᵥ B) := upperBanachDensity_biUnion_finset_le S _
    _ = (S.card : ℝ) * upperBanachDensity B := by simp [upperBanachDensity_vadd]
    _ ≤ (TopologicalAddGroup.bohrCoverBound k η : ℝ) * upperBanachDensity B :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hScard) (upperBanachDensity_nonneg B)
  exact (div_le_iff₀ (bohrCoverBound_pos_of_contains hB)).mpr (by linarith)

/-- Any subset containing a Bohr-`(k, η)` set has positive upper Banach density. -/
theorem upperBanachDensity_pos_of_containsBohrSetOfRank {G : Type*} [AddCommGroup G]
    [TopologicalSpace G] [Countable G] {k : ℕ} {η : ℝ} {B : Set G}
    (hB : TopologicalAddGroup.ContainsBohrSetOfRank k η B) : 0 < upperBanachDensity B :=
  (one_div_pos.mpr (bohrCoverBound_pos_of_contains hB)).trans_le
    (one_div_bohrCoverBound_le_upperBanachDensity hB)
/-- Any subset containing a Bohr set has positive upper Banach density. -/
theorem upperBanachDensity_pos_of_containsBohrSet {G : Type*} [AddCommGroup G]
    [TopologicalSpace G] [Countable G] {B : Set G} (hB : TopologicalAddGroup.ContainsBohrSet B) :
    0 < upperBanachDensity B :=
  let ⟨_, _, hkη⟩ := (TopologicalAddGroup.containsBohrSet_def B).mp hB
  upperBanachDensity_pos_of_containsBohrSetOfRank hkη

/-! ### Part 3: Uniform Cesàro Limits and Finite Embeddability -/

section UCLim
variable {G E : Type*} [AddCommGroup G] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A function `u : G → E` into a real normed space has uniform Cesàro average `L` if
`|F N|⁻¹ • ∑ g ∈ F N, u g → L` along every Følner sequence `F` on `G`. -/
def HasUCLim (u : G → E) (L : E) : Prop :=
  ∀ F : ℕ → Finset G, IsFolnerSeq F →
    Tendsto (fun N ↦ (((F N).card : ℝ)⁻¹) • ∑ g ∈ F N, u g) atTop (𝓝 L)
/-- Definitional unfolding of `HasUCLim`. -/
theorem hasUCLim_def (u : G → E) (L : E) :
    HasUCLim u L ↔ ∀ F : ℕ → Finset G, IsFolnerSeq F →
      Tendsto (fun N ↦ (((F N).card : ℝ)⁻¹) • ∑ g ∈ F N, u g) atTop (𝓝 L) := by rfl
/-- Equivalence between `HasUCLim` and `MeasureTheory.HasAddUCLim`. -/
@[simp] theorem hasUCLim_iff_hasAddUCLim (u : G → E) (L : E) :
    HasUCLim u L ↔ MeasureTheory.HasAddUCLim u L := by
  simp only [hasUCLim_def, MeasureTheory.hasAddUCLim_iff, isFolnerSeq_iff_isAddFolnerSeq]
/-- Uniqueness of uniform Cesàro limits on countable abelian groups. -/
theorem HasUCLim.unique [Countable G] {u : G → E} {L₁ L₂ : E}
    (h₁ : HasUCLim u L₁) (h₂ : HasUCLim u L₂) : L₁ = L₂ :=
  ((hasUCLim_iff_hasAddUCLim u L₁).mp h₁).unique ((hasUCLim_iff_hasAddUCLim u L₂).mp h₂)
/-- Pointwise congruence for `HasUCLim`. -/
theorem HasUCLim.congr {u v : G → E} {L : E} (hu : HasUCLim u L) (h : ∀ g, u g = v g) :
    HasUCLim v L :=
  (hasUCLim_iff_hasAddUCLim v L).mpr (((hasUCLim_iff_hasAddUCLim u L).mp hu).congr h)
/-- Constant sequences have uniform Cesàro limit equal to the constant. -/
theorem hasUCLim_const (c : E) : HasUCLim (fun _ : G ↦ c) c :=
  (hasUCLim_iff_hasAddUCLim _ c).mpr (MeasureTheory.hasAddUCLim_const c)
/-- Uniform Cesàro limits are closed under addition. -/
theorem HasUCLim.add {u v : G → E} {L₁ L₂ : E} (hu : HasUCLim u L₁) (hv : HasUCLim v L₂) :
    HasUCLim (fun g ↦ u g + v g) (L₁ + L₂) :=
  (hasUCLim_iff_hasAddUCLim _ _).mpr
    (((hasUCLim_iff_hasAddUCLim u L₁).mp hu).add ((hasUCLim_iff_hasAddUCLim v L₂).mp hv))
/-- Uniform Cesàro limits are closed under subtraction. -/
theorem HasUCLim.sub {u v : G → E} {L₁ L₂ : E} (hu : HasUCLim u L₁) (hv : HasUCLim v L₂) :
    HasUCLim (fun g ↦ u g - v g) (L₁ - L₂) :=
  (hasUCLim_iff_hasAddUCLim _ _).mpr
    (((hasUCLim_iff_hasAddUCLim u L₁).mp hu).sub ((hasUCLim_iff_hasAddUCLim v L₂).mp hv))
/-- Uniform Cesàro limits commute with real scalar multiplication. -/
theorem HasUCLim.const_smul {u : G → E} {L : E} (c : ℝ) (hu : HasUCLim u L) :
    HasUCLim (fun g ↦ c • u g) (c • L) := fun F hF ↦ by
  have heq (N : ℕ) : (((F N).card : ℝ)⁻¹) • ∑ g ∈ F N, c • u g =
      c • ((((F N).card : ℝ)⁻¹) • ∑ g ∈ F N, u g) := by rw [← Finset.smul_sum, smul_comm]
  simpa only [heq] using (hu F hF).const_smul c
/-- Uniform Cesàro limits are invariant under group translation. -/
theorem HasUCLim.translate {u : G → E} {L : E} (hu : HasUCLim u L) (t : G) :
    HasUCLim (fun g ↦ u (t + g)) L :=
  (hasUCLim_iff_hasAddUCLim _ L).mpr (((hasUCLim_iff_hasAddUCLim u L).mp hu).translate t)
/-- Averages of a `HasUCLim` sequence along translates of any Følner sequence converge uniformly. -/
theorem HasUCLim.tendsto_uniform_translate {u : G → E} {L : E} (hu : HasUCLim u L)
    {F₀ : ℕ → Finset G} (hF₀ : IsFolnerSeq F₀) :
    ∀ ε > 0, ∀ᶠ N in atTop, ∀ t : G,
      ‖(((F₀ N).card : ℝ)⁻¹) • (∑ x ∈ F₀ N, u (t + x)) - L‖ < ε :=
  ((hasUCLim_iff_hasAddUCLim u L).mp hu).tendsto_uniform_translate
    ((isFolnerSeq_iff_isAddFolnerSeq F₀).mp hF₀)
end UCLim

/-- If `u : Multiplicative G →ᵇ ℝ` has uniform Cesàro limit `L` on a countable discrete abelian
group `G`, then every left-invariant mean `ν` evaluates `u` to `L`. -/
theorem isLeftInvariant_apply_eq_of_hasUCLim {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [DiscreteTopology G] [Countable G] {ν : TauCeti.Mean (Multiplicative G)}
    (hν : ν.IsLeftInvariant) (u : Multiplicative G →ᵇ ℝ) {L : ℝ}
    (hu : HasUCLim (fun g : G ↦ u (Multiplicative.ofAdd g)) L) :
    ν ((TauCeti.UCB.discreteAlgEquiv (Multiplicative G)).symm u) = L := by
  obtain ⟨F₀, hF₀⟩ := exists_isFolnerSeq G
  set u_ucb := (TauCeti.UCB.discreteAlgEquiv (Multiplicative G)).symm u
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  obtain ⟨M, hM⟩ := (hu.tendsto_uniform_translate hF₀ ε hε).exists
  have hpt (y : Multiplicative G) :
      |(ucbTranslateAvg (F₀ M) u_ucb : Multiplicative G →ᵇ ℝ) y - L| ≤ ε := by
    rw [ucbTranslateAvg_apply]
    simpa [u_ucb, TauCeti.UCB.coe_discreteAlgEquiv_symm, Real.norm_eq_abs, smul_eq_mul] using
      (hM (Multiplicative.toAdd y)).le
  have h1 := ν.le_apply_of_forall_le (c := L - ε) fun y ↦ by linarith [(abs_le.mp (hpt y)).1]
  have h2 := ν.apply_le_of_forall_le (c := L + ε) fun y ↦ by linarith [(abs_le.mp (hpt y)).2]
  rw [Real.dist_eq, ← invMean_ucbTranslateAvg hν (hF₀.1 M) u_ucb, abs_le]
  exact ⟨by linarith, by linarith⟩

section Embeddable
variable {G : Type*} [AddCommGroup G]

/-- A set `A ⊆ G` is finitely embeddable in `B ⊆ G` if every finite subset `F ⊆ A` has a
translate `F + {t} ⊆ B`. -/
def IsFinitelyEmbeddable (A B : Set G) : Prop :=
  ∀ F : Finset G, (F : Set G) ⊆ A → ∃ t : G, ∀ x ∈ F, x + t ∈ B
/-- Definitional unfolding of `IsFinitelyEmbeddable`. -/
theorem isFinitelyEmbeddable_def (A B : Set G) :
    IsFinitelyEmbeddable A B ↔ ∀ F : Finset G, (F : Set G) ⊆ A → ∃ t : G, ∀ x ∈ F, x + t ∈ B := by
  rfl
/-- Set-theoretic finite-subset characterization of `IsFinitelyEmbeddable`. -/
theorem isFinitelyEmbeddable_iff_subset_finite (A B : Set G) :
    IsFinitelyEmbeddable A B ↔ ∀ S : Set G, S.Finite → S ⊆ A → ∃ t : G, S + {t} ⊆ B :=
  ⟨fun h S hSfin hSA ↦ let ⟨t, ht⟩ := h hSfin.toFinset (by simpa using hSA)
    ⟨t, by rintro _ ⟨x, hx, _, rfl, rfl⟩; exact ht x (hSfin.mem_toFinset.mpr hx)⟩,
  fun h F hFA ↦ let ⟨t, ht⟩ := h (F : Set G) F.finite_toSet hFA
    ⟨t, fun x hx ↦ ht ⟨x, hx, t, rfl, rfl⟩⟩⟩
/-- Reflexivity of finite embeddability. -/
theorem IsFinitelyEmbeddable.refl (A : Set G) : IsFinitelyEmbeddable A A :=
  fun _ hFA ↦ ⟨0, fun x hx ↦ by simpa using hFA hx⟩
/-- Subset inclusion implies finite embeddability. -/
theorem IsFinitelyEmbeddable.of_subset {A B : Set G} (hAB : A ⊆ B) : IsFinitelyEmbeddable A B :=
  fun _ hFA ↦ ⟨0, fun x hx ↦ by simpa using hAB (hFA hx)⟩
/-- Transitivity of finite embeddability. -/
theorem IsFinitelyEmbeddable.trans {A B C : Set G}
    (hAB : IsFinitelyEmbeddable A B) (hBC : IsFinitelyEmbeddable B C) :
    IsFinitelyEmbeddable A C := fun F hFA ↦ by
  obtain ⟨t₁, ht₁⟩ := hAB F hFA
  obtain ⟨t₂, ht₂⟩ := hBC (translateFinset t₁ F) fun y hy ↦ by
    simpa [add_comm, add_assoc] using ht₁ (-t₁ + y) (mem_translateFinset.mp (Finset.mem_coe.mp hy))
  exact ⟨t₁ + t₂, fun x hx ↦ by
    simpa [add_assoc, add_comm t₁ x] using
      ht₂ (t₁ + x) (mem_translateFinset.mpr (by simpa using hx))⟩
/-- Left translation in the first argument preserves finite embeddability. -/
theorem IsFinitelyEmbeddable.vadd_left {A B : Set G}
    (h : IsFinitelyEmbeddable A B) (s : G) : IsFinitelyEmbeddable (s +ᵥ A) B := fun F hF ↦ by
  obtain ⟨t, ht⟩ := h (translateFinset (-s) F) fun y hy ↦ by
    simpa [vadd_eq_add] using
      mem_vadd_set_iff_neg_vadd_mem.mp (hF (mem_translateFinset.mp (Finset.mem_coe.mp hy)))
  exact ⟨-s + t, fun x hx ↦ by
    simpa [add_assoc, add_comm (-s) x] using
      ht (-s + x) (mem_translateFinset.mpr (by simpa using hx))⟩
/-- Left translation in the second argument preserves finite embeddability. -/
theorem IsFinitelyEmbeddable.vadd_right {A B : Set G}
    (h : IsFinitelyEmbeddable A B) (s : G) : IsFinitelyEmbeddable A (s +ᵥ B) := fun F hF ↦
  let ⟨t, ht⟩ := h F hF
  ⟨s + t, fun x hx ↦ ⟨x + t, ht x hx, by change s + (x + t) = x + (s + t); abel⟩⟩
/-- Monotonicity of `upperBanachDensity` under finite embeddability. -/
theorem upperBanachDensity_le_of_isFinitelyEmbeddable [Countable G]
    {A B : Set G} (h : IsFinitelyEmbeddable A B) : upperBanachDensity A ≤ upperBanachDensity B :=
  upperBanachDensity_le_of_forall fun F hF ↦ by
    have hex (N : ℕ) : ∃ t : G, ∀ x ∈ (F N : Set G) ∩ A, x + t ∈ B := by
      obtain ⟨t, ht⟩ := (isFinitelyEmbeddable_iff_subset_finite A B).mp h
        ((F N : Set G) ∩ A) ((F N).finite_toSet.inter_of_left A) Set.inter_subset_right
      exact ⟨t, fun x hx ↦ ht ⟨x, hx, t, rfl, rfl⟩⟩
    choose t ht using hex
    have hle (N : ℕ) : folnerDensity F A N ≤
        folnerDensity (fun M ↦ translateFinset (t M) (F M)) B N := by
      simp only [folnerDensity_def, sum_translateFinset, card_translateFinset]
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun x hxF ↦ ?_) (Nat.cast_nonneg _)
      by_cases hxA : x ∈ A
      · simp [hxA, show t N + x ∈ B by simpa [add_comm] using ht N x ⟨hxF, hxA⟩]
      · rw [Set.indicator_of_notMem hxA]; exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    exact (limsup_le_limsup (Eventually.of_forall hle) (isCoboundedUnder_folnerDensity F A)
      (isBoundedUnder_folnerDensity _ B)).trans
        (folnerUpperDensity_le_upperBanachDensity (hF.translate t) B)
end Embeddable

end Papers.arxiv_2207_04150
end
