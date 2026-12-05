module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christophe Pittet, Bogdan Stankov, "Coulhon
   Saloff-Coste isoperimetric inequalities for finitely generated groups", arXiv:2211.03227,
   https://arxiv.org/abs/2211.03227. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Growth.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.ENat.Lattice

/-!
# Core Definitions for Coulhon–Saloff-Coste Isoperimetric Inequalities

This module formalizes the basic geometric group theory definitions from Section 3 of
*Coulhon Saloff-Coste isoperimetric inequalities for finitely generated groups*
(`arXiv:2211.03227`): real-radius word balls `wordBallReal`, word spheres `wordSphereReal`,
average word length `avgWordLength` in a ball, generalized growth inverse `growthInverse`
($\Phi_S[v] \in \mathbb{N}^\infty$), inner boundary `innerBoundary` ($\partial_S \Omega$),
Følner function `folnerFn` ($\mathrm{F\o l}_S(n) \in \mathbb{N}^\infty$), and the optimal
multiplicative constants `optimalCSCConst` ($C(G, S) \in \mathbb{R}_{\ge 0}^\infty$) and
`optimalFolnerGrowthConst` ($F(G, S) \in \mathbb{R}_{\ge 0}^\infty$).

## Main declarations

- `Papers.«arxiv-2211.03227».wordBallReal`
- `Papers.«arxiv-2211.03227».wordSphereReal`
- `Papers.«arxiv-2211.03227».avgWordLength`
- `Papers.«arxiv-2211.03227».growthInverse`
- `Papers.«arxiv-2211.03227».innerBoundary`
- `Papers.«arxiv-2211.03227».folnerFn`
- `Papers.«arxiv-2211.03227».cscConstSet`
- `Papers.«arxiv-2211.03227».optimalCSCConst`
- `Papers.«arxiv-2211.03227».folnerGrowthConstSet`
- `Papers.«arxiv-2211.03227».optimalFolnerGrowthConst`

## Source correspondence

- `main.tex` §3.1 (lines 147–176) and §3.2 (lines 230–250),
  `\label{foldef}` (line 238).
-/

@[expose] public section

open scoped ENNReal Pointwise

namespace Papers.arxiv_2211_03227

section WordBalls

variable {G : Type*} [Group G]

/-- Closed ball $B_S(r) = \{x \in G : |x|_S \le r\}$ of real radius $r$ with respect to a
finite symmetric generating set $S$, empty when $r < 0$. -/
noncomputable def wordBallReal (S : Finset G) (r : ℝ) : Finset G :=
  if 0 ≤ r then by classical exact Group.wordBall S ⌊r⌋₊ else ∅

/-- Definitional unfolding of `wordBallReal`. -/
lemma wordBallReal_def (S : Finset G) (r : ℝ) :
    wordBallReal S r =
      if 0 ≤ r then by classical exact Group.wordBall S ⌊r⌋₊ else ∅ := rfl

/-- For negative radii, `wordBallReal S r` is empty. -/
@[simp, grind =] lemma wordBallReal_of_neg {S : Finset G} {r : ℝ} (hr : r < 0) :
    wordBallReal S r = ∅ := by
  rw [wordBallReal_def]
  split_ifs with h
  · exact absurd h hr.not_ge
  · rfl

/-- For `0 ≤ r`, `wordBallReal S r` coincides with `Group.wordBall S ⌊r⌋₊`. -/
@[simp] lemma wordBallReal_of_nonneg [DecidableEq G] {S : Finset G} {r : ℝ} (hr : 0 ≤ r) :
    wordBallReal S r = Group.wordBall S ⌊r⌋₊ := by
  rw [wordBallReal_def]
  split_ifs
  convert rfl

/-- For natural radii `n : ℕ`, `wordBallReal S (n : ℝ)` equals `Group.wordBall S n`. -/
@[grind =] lemma wordBallReal_natCast [DecidableEq G] (S : Finset G) (n : ℕ) :
    wordBallReal S (n : ℝ) = Group.wordBall S n := by
  rw [wordBallReal_of_nonneg (Nat.cast_nonneg n), Nat.floor_natCast]

/-- Membership in `wordBallReal S r` when `Subgroup.closure (S : Set G) = ⊤`. -/
@[simp] lemma mem_wordBallReal_iff (S : Finset G) (hgen : Subgroup.closure (S : Set G) = ⊤)
    (r : ℝ) (x : G) :
    x ∈ wordBallReal S r ↔ (Group.wordLength (S : Set G) x : ℝ) ≤ r := by
  classical
  by_cases hr : 0 ≤ r
  · rw [wordBallReal_of_nonneg hr, Group.mem_wordBall_iff]
    simp only [hgen, Subgroup.mem_top, true_and, Nat.le_floor_iff hr]
  · rw [wordBallReal_of_neg (not_le.mp hr)]
    simp only [Finset.notMem_empty, false_iff, not_le]
    exact (not_le.mp hr).trans_le (Nat.cast_nonneg _)

/-- Cardinality of `wordBallReal S r` for `0 ≤ r` equals `Group.wordGrowth S ⌊r⌋₊`. -/
@[simp] lemma card_wordBallReal_of_nonneg {S : Finset G} {r : ℝ} (hr : 0 ≤ r) :
    (wordBallReal S r).card = Group.wordGrowth S ⌊r⌋₊ := by
  classical
  rw [wordBallReal_of_nonneg hr, Group.card_wordBall]

/-- Cardinality of `wordBallReal S (n : ℝ)` equals `Group.wordGrowth S n`. -/
@[grind =] lemma card_wordBallReal_natCast (S : Finset G) (n : ℕ) :
    (wordBallReal S (n : ℝ)).card = Group.wordGrowth S n := by
  classical
  rw [wordBallReal_natCast, Group.card_wordBall]

/-- Monotonicity of `wordBallReal S r` in the real radius `r`. -/
lemma wordBallReal_mono (S : Finset G) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    wordBallReal S r₁ ⊆ wordBallReal S r₂ := by
  classical
  by_cases h₁ : 0 ≤ r₁
  · rw [wordBallReal_of_nonneg h₁, wordBallReal_of_nonneg (h₁.trans hr)]
    exact Group.wordBall_mono (Nat.floor_mono hr)
  · rw [wordBallReal_of_neg (not_le.mp h₁)]
    exact Finset.empty_subset _

/-- Cardinality of `wordBallReal S r` is monotone in `r`. -/
lemma card_wordBallReal_mono (S : Finset G) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    (wordBallReal S r₁).card ≤ (wordBallReal S r₂).card :=
  Finset.card_le_card (wordBallReal_mono S hr)

/-- For `0 ≤ r`, `1 ∈ wordBallReal S r` and hence `(wordBallReal S r).Nonempty`. -/
lemma one_mem_wordBallReal {S : Finset G} {r : ℝ} (hr : 0 ≤ r) : (1 : G) ∈ wordBallReal S r := by
  classical
  rw [wordBallReal_of_nonneg hr]
  exact Group.one_mem_wordBall S ⌊r⌋₊

/-- For `0 ≤ r`, `1 ≤ (wordBallReal S r).card`. -/
lemma one_le_card_wordBallReal {S : Finset G} {r : ℝ} (hr : 0 ≤ r) :
    1 ≤ (wordBallReal S r).card := by
  rw [card_wordBallReal_of_nonneg hr]
  exact Group.one_le_wordGrowth S ⌊r⌋₊

/-- Word sphere $S(r) = B_S(r) \setminus B_S(r - 1)$ at real radius `r`. -/
noncomputable def wordSphereReal (S : Finset G) (r : ℝ) : Finset G :=
  by classical exact wordBallReal S r \ wordBallReal S (r - 1)

/-- Definitional unfolding of `wordSphereReal`. -/
lemma wordSphereReal_def (S : Finset G) (r : ℝ) :
    wordSphereReal S r = by classical exact wordBallReal S r \ wordBallReal S (r - 1) := rfl

/-- For `n : ℕ`, `wordSphereReal S (n : ℝ)` equals `Group.wordSphereFinset S n`. -/
@[simp] lemma wordSphereReal_natCast [DecidableEq G] (S : Finset G) (n : ℕ) :
    wordSphereReal S (n : ℝ) = Group.wordSphereFinset S n := by
  have hdec : wordSphereReal S (n : ℝ) = wordBallReal S (n : ℝ) \ wordBallReal S ((n : ℝ) - 1) := by
    rw [wordSphereReal_def]
    convert rfl
  rw [hdec]
  cases n with
  | zero =>
    have hneg : ((0 : ℕ) : ℝ) - 1 < 0 := by norm_num
    rw [wordBallReal_natCast, wordBallReal_of_neg hneg]
    simp
  | succ m =>
    have hm : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
    rw [hm, wordBallReal_natCast, wordBallReal_natCast]
    ext g
    simp only [Finset.mem_sdiff, Group.mem_wordBall_iff, Group.mem_wordSphereFinset_iff]
    exact ⟨fun ⟨⟨hcl, hle⟩, hnot⟩ ↦ ⟨hcl, le_antisymm hle (by
        by_contra! hlt
        exact hnot ⟨hcl, Nat.le_of_lt_succ hlt⟩)⟩,
      fun ⟨hcl, heq⟩ ↦ ⟨⟨hcl, heq.le⟩, fun ⟨_, hlem⟩ ↦ by omega⟩⟩

/-- Average word length $\mathbb{E}[|X_r|_S] = |B_S(r)|^{-1} \sum_{g \in B_S(r)} |g|_S$ on a
ball of radius `r`. -/
noncomputable def avgWordLength (S : Finset G) (r : ℕ) : ℝ :=
  (∑ g ∈ by classical exact Group.wordBall S r, (Group.wordLength (S : Set G) g : ℝ)) /
    (Group.wordGrowth S r : ℝ)

/-- Definitional unfolding of `avgWordLength`. -/
lemma avgWordLength_def (S : Finset G) (r : ℕ) :
    avgWordLength S r =
      (∑ g ∈ by classical exact Group.wordBall S r, (Group.wordLength (S : Set G) g : ℝ)) /
        (Group.wordGrowth S r : ℝ) := rfl

/-- Average word length on a ball of radius `r` is non-negative. -/
lemma avgWordLength_nonneg (S : Finset G) (r : ℕ) : 0 ≤ avgWordLength S r := by
  rw [avgWordLength_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Average word length on a ball of radius `r` is at most `r`. -/
lemma avgWordLength_le (S : Finset G) (r : ℕ) : avgWordLength S r ≤ r := by
  classical
  rw [avgWordLength_def]
  have hpos : (0 : ℝ) < (Group.wordGrowth S r : ℝ) := by
    exact_mod_cast Group.wordGrowth_pos S r
  rw [div_le_iff₀ hpos]
  have hball : (by classical exact Group.wordBall S r) = Group.wordBall S r := by convert rfl
  rw [hball]
  calc ∑ g ∈ Group.wordBall S r, (Group.wordLength (S : Set G) g : ℝ)
      ≤ ∑ _g ∈ Group.wordBall S r, (r : ℝ) := by
        refine Finset.sum_le_sum fun g hg ↦ ?_
        exact_mod_cast (Group.mem_wordBall_iff.mp hg).2
    _ = (r : ℝ) * (Group.wordGrowth S r : ℝ) := by
        rw [Finset.sum_const, Group.card_wordBall, nsmul_eq_mul, mul_comm]

/-- For `1 ≤ r`, `avgWordLength S r` is strictly positive whenever `Group.wordGrowth S r > 1`. -/
lemma avgWordLength_pos_of_one_lt_wordGrowth {S : Finset G} {r : ℕ}
    (hgen : Subgroup.closure (S : Set G) = ⊤) (hr : 1 < Group.wordGrowth S r) :
    0 < avgWordLength S r := by
  classical
  rw [avgWordLength_def]
  have hpos : (0 : ℝ) < (Group.wordGrowth S r : ℝ) := by
    exact_mod_cast Group.wordGrowth_pos S r
  refine div_pos ?_ hpos
  have hball : (by classical exact Group.wordBall S r) = Group.wordBall S r := by convert rfl
  rw [hball]
  have hne : ∃ g ∈ Group.wordBall S r, g ≠ 1 := by
    by_contra! hsub
    have hle : (Group.wordBall S r).card ≤ 1 := by
      have hsub' : Group.wordBall S r ⊆ ({1} : Finset G) := fun g hg ↦
        Finset.mem_singleton.mpr (hsub g hg)
      exact (Finset.card_le_card hsub').trans_eq (Finset.card_singleton (1 : G))
    rw [Group.card_wordBall] at hle
    omega
  obtain ⟨g₀, hg₀, hg₀_ne⟩ := hne
  have hg₀_pos : 0 < Group.wordLength (S : Set G) g₀ := by
    rw [Nat.pos_iff_ne_zero]
    intro h0
    exact hg₀_ne ((Group.wordLength_eq_zero_iff (hgen ▸ Subgroup.mem_top g₀)).mp h0)
  have hsingle : (Group.wordLength (S : Set G) g₀ : ℝ) ≤
      ∑ g ∈ Group.wordBall S r, (Group.wordLength (S : Set G) g : ℝ) :=
    Finset.single_le_sum (fun g _ ↦ Nat.cast_nonneg _) hg₀
  exact lt_of_lt_of_le (by exact_mod_cast hg₀_pos) hsingle

end WordBalls

section GrowthInverse

variable {G : Type*} [Group G]

private lemma enat_sInf_image_natCast_mem {s : Set ℕ} (hne : s.Nonempty) :
    sInf ((fun k : ℕ ↦ (k : ℕ∞)) '' s) ∈ (fun k : ℕ ↦ (k : ℕ∞)) '' s := by
  refine ⟨sInf s, Nat.sInf_mem hne,
    le_antisymm (le_sInf ?_) (sInf_le ⟨sInf s, Nat.sInf_mem hne, rfl⟩)⟩
  rintro x ⟨k, hk, rfl⟩
  exact Nat.cast_le.mpr (Nat.sInf_le hk)

/-- Generalized inverse of the growth function:
$\Phi_S[v] = \inf \{r \in \mathbb{N} : |B_S(r)| > v\} \in \mathbb{N}^\infty$. -/
noncomputable def growthInverse (S : Finset G) (v : ℝ) : ℕ∞ :=
  sInf ((fun r : ℕ ↦ (r : ℕ∞)) '' {r : ℕ | v < (Group.wordGrowth S r : ℝ)})

/-- Definitional unfolding of `growthInverse`. -/
lemma growthInverse_def (S : Finset G) (v : ℝ) :
    growthInverse S v =
      sInf ((fun r : ℕ ↦ (r : ℕ∞)) '' {r : ℕ | v < (Group.wordGrowth S r : ℝ)}) := rfl

/-- `growthInverse S v` equals `r : ℕ∞` iff `v < |B_S(r)|` and `|B_S(k)| ≤ v` for `k < r`. -/
lemma growthInverse_eq_coe_iff {S : Finset G} {v : ℝ} {r : ℕ} :
    growthInverse S v = (r : ℕ∞) ↔
      v < (Group.wordGrowth S r : ℝ) ∧ ∀ k < r, (Group.wordGrowth S k : ℝ) ≤ v := by
  rw [growthInverse_def]
  constructor
  · intro h
    have hne : {k : ℕ | v < (Group.wordGrowth S k : ℝ)}.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Set.image_empty, sInf_empty] at h
      exact ENat.top_ne_natCast r h
    have hmem : (r : ℕ∞) ∈ (fun k : ℕ ↦ (k : ℕ∞)) '' {k : ℕ | v < (Group.wordGrowth S k : ℝ)} :=
      h ▸ enat_sInf_image_natCast_mem hne
    obtain ⟨r', hr', hr'_eq⟩ := hmem
    obtain rfl := (ENat.natCast_inj.mp hr'_eq).symm
    refine ⟨hr', fun k hk ↦ ?_⟩
    by_contra! hk_lt
    have hk_le : (r : ℕ∞) ≤ (k : ℕ∞) := by
      rw [← h]
      exact sInf_le ⟨k, hk_lt, rfl⟩
    exact hk.not_ge (ENat.natCast_le_natCast.mp hk_le)
  · rintro ⟨hr, hlt⟩
    refine le_antisymm (sInf_le ⟨r, hr, rfl⟩) (le_sInf ?_)
    rintro x ⟨k, hk, rfl⟩
    by_contra! hkr
    have hk_lt : k < r := ENat.natCast_lt_natCast.mp hkr
    exact (hlt k hk_lt).not_gt hk

/-- `growthInverse S v = ⊤` iff `|B_S(r)| ≤ v` for all `r : ℕ`. -/
@[simp] lemma growthInverse_eq_top_iff {S : Finset G} {v : ℝ} :
    growthInverse S v = ⊤ ↔ ∀ r : ℕ, (Group.wordGrowth S r : ℝ) ≤ v := by
  rw [growthInverse_def, sInf_eq_top]
  simp only [Set.mem_image, Set.mem_ofPred_eq, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, ENat.natCast_ne_top, imp_false, not_lt]

/-- `growthInverse S v < ⊤` iff there exists `r : ℕ` with `v < |B_S(r)|`. -/
lemma growthInverse_lt_top_iff {S : Finset G} {v : ℝ} :
    growthInverse S v < ⊤ ↔ ∃ r : ℕ, v < (Group.wordGrowth S r : ℝ) := by
  rw [lt_top_iff_ne_top, ne_eq, growthInverse_eq_top_iff]
  push Not
  rfl

/-- If `growthInverse S v = (r : ℕ∞)`, then `v < |B_S(r)|`. -/
lemma lt_wordGrowth_of_growthInverse_eq {S : Finset G} {v : ℝ} {r : ℕ}
    (h : growthInverse S v = (r : ℕ∞)) : v < (Group.wordGrowth S r : ℝ) :=
  (growthInverse_eq_coe_iff.mp h).1

/-- If `v < |B_S(r)|`, then `growthInverse S v ≤ (r : ℕ∞)`. -/
lemma growthInverse_le_of_lt {S : Finset G} {v : ℝ} {r : ℕ}
    (h : v < (Group.wordGrowth S r : ℝ)) : growthInverse S v ≤ (r : ℕ∞) := by
  rw [growthInverse_def]
  exact sInf_le ⟨r, h, rfl⟩

/-- If `(k : ℕ∞) < growthInverse S v`, then `|B_S(k)| ≤ v`. -/
lemma wordGrowth_le_of_lt_growthInverse {S : Finset G} {v : ℝ} {k : ℕ}
    (h : (k : ℕ∞) < growthInverse S v) : (Group.wordGrowth S k : ℝ) ≤ v := by
  by_contra! hlt
  exact h.not_ge (growthInverse_le_of_lt hlt)

/-- If `growthInverse S v = (r : ℕ∞)` and `ε > 0`, then `|(wordBallReal S (r - ε)).card| ≤ v`. -/
lemma card_wordBallReal_sub_le_of_growthInverse_eq {S : Finset G} {v : ℝ} {r : ℕ}
    (h : growthInverse S v = (r : ℕ∞)) {ε : ℝ} (hε : 0 < ε) (hv : 0 ≤ v) :
    ((wordBallReal S ((r : ℝ) - ε)).card : ℝ) ≤ v := by
  by_cases hneg : (r : ℝ) - ε < 0
  · rw [wordBallReal_of_neg hneg, Finset.card_empty, Nat.cast_zero]
    exact hv
  · have hnn : 0 ≤ (r : ℝ) - ε := not_lt.mp hneg
    rw [card_wordBallReal_of_nonneg hnn]
    have hfloor : ⌊(r : ℝ) - ε⌋₊ < r := by
      have h1 : (⌊(r : ℝ) - ε⌋₊ : ℝ) ≤ (r : ℝ) - ε := Nat.floor_le hnn
      exact_mod_cast show (⌊(r : ℝ) - ε⌋₊ : ℝ) < (r : ℝ) by linarith
    exact (growthInverse_eq_coe_iff.mp h).2 _ hfloor

/-- `growthInverse S v` is monotone in `v`. -/
lemma growthInverse_mono (S : Finset G) {v₁ v₂ : ℝ} (hv : v₁ ≤ v₂) :
    growthInverse S v₁ ≤ growthInverse S v₂ := by
  rw [growthInverse_def, growthInverse_def]
  refine sInf_le_sInf ?_
  rintro x ⟨r, hr, rfl⟩
  exact ⟨r, hv.trans_lt hr, rfl⟩

/-- If `1 ≤ v`, then `0 < growthInverse S v`. -/
lemma growthInverse_pos_of_one_le (S : Finset G) {v : ℝ} (hv : 1 ≤ v) :
    0 < growthInverse S v := by
  by_cases htop : growthInverse S v = ⊤
  · simp [htop]
  · obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp htop
    rw [← hr]
    have hr0 : 0 < r := Nat.pos_of_ne_zero fun h0 ↦ by
      subst h0
      have hlt := lt_wordGrowth_of_growthInverse_eq hr.symm
      rw [Group.wordGrowth_zero, Nat.cast_one] at hlt
      linarith
    exact_mod_cast hr0

/-- For any generating set `S` of an infinite group `G` and any `v : ℝ`,
`growthInverse S v < ⊤`. -/
lemma growthInverse_lt_top_of_infinite [Infinite G] {S : Finset G}
    (hgen : Subgroup.closure (S : Set G) = ⊤) (v : ℝ) : growthInverse S v < ⊤ := by
  rw [growthInverse_lt_top_iff]
  have hinf : (Subgroup.closure (S : Set G) : Set G).Infinite := by
    rw [hgen]; exact Set.infinite_univ
  obtain ⟨r, hr⟩ := exists_nat_gt v
  refine ⟨r, hr.trans_le ?_⟩
  exact_mod_cast (Nat.le_add_right r 1).trans (Group.add_one_le_wordGrowth_of_infinite hinf r)

/-- Conversely, if `growthInverse S v < ⊤` for every `v : ℝ`, then `G` is infinite. -/
lemma infinite_of_forall_growthInverse_lt_top {S : Finset G}
    (h : ∀ v : ℝ, growthInverse S v < ⊤) : Infinite G := by
  by_contra hnot
  rw [not_infinite_iff_finite] at hnot
  let _ : Fintype G := Fintype.ofFinite G
  obtain ⟨r, hr⟩ := growthInverse_lt_top_iff.mp (h (Fintype.card G : ℝ))
  have hle : Group.wordGrowth S r ≤ Fintype.card G := by
    classical
    rw [← Group.card_wordBall]
    exact Finset.card_le_univ _
  exact hr.not_ge (by exact_mod_cast hle)

/-- `growthInverse S v` is finite for all `v : ℝ` iff `G` is infinite (for generating `S`). -/
theorem forall_growthInverse_lt_top_iff_infinite {S : Finset G}
    (hgen : Subgroup.closure (S : Set G) = ⊤) :
    (∀ v : ℝ, growthInverse S v < ⊤) ↔ Infinite G :=
  ⟨infinite_of_forall_growthInverse_lt_top, fun _ ↦ growthInverse_lt_top_of_infinite hgen⟩

/-- If `|B_S(x)| ≤ v` and `growthInverse S v < ⊤`, then `x ≤ (growthInverse S v).toNat`. -/
lemma le_growthInverse_of_card_wordBallReal_le {S : Finset G} {v x : ℝ}
    (hfin : growthInverse S v < ⊤) (hx : ((wordBallReal S x).card : ℝ) ≤ v) :
    x ≤ ((growthInverse S v).toNat : ℝ) := by
  obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp hfin.ne
  rw [← hr, ENat.toNat_natCast]
  by_contra! hrx
  have hsub : wordBallReal S (r : ℝ) ⊆ wordBallReal S x := wordBallReal_mono S hrx.le
  have hcard : ((wordBallReal S (r : ℝ)).card : ℝ) ≤ v := by
    have hcard_nat : (wordBallReal S (r : ℝ)).card ≤ (wordBallReal S x).card :=
      Finset.card_le_card hsub
    exact (Nat.cast_le.mpr hcard_nat).trans hx
  rw [card_wordBallReal_natCast] at hcard
  exact (lt_wordGrowth_of_growthInverse_eq hr.symm).not_ge hcard

/-- If `0 ≤ x < (growthInverse S v).toNat` and `growthInverse S v < ⊤`,
then `(wordBallReal S x).card ≤ v`. -/
lemma card_wordBallReal_le_of_lt_growthInverse {S : Finset G} {v x : ℝ}
    (hfin : growthInverse S v < ⊤) (hx0 : 0 ≤ x)
    (hx : x < ((growthInverse S v).toNat : ℝ)) :
    ((wordBallReal S x).card : ℝ) ≤ v := by
  obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp hfin.ne
  rw [← hr, ENat.toNat_natCast] at hx
  rw [card_wordBallReal_of_nonneg hx0]
  have hfloor : ⌊x⌋₊ < r := by
    exact_mod_cast (Nat.floor_le hx0).trans_lt hx
  exact (growthInverse_eq_coe_iff.mp hr.symm).2 _ hfloor

end GrowthInverse

section InnerBoundary

variable {G : Type*} [Group G]

/-- Inner boundary
$\partial_S \Omega = \{x \in \Omega : \exists s \in S, xs \in G \setminus \Omega\}$
of a finite subset $\Omega \subseteq G$ with respect to $S$. -/
noncomputable def innerBoundary (S Ω : Finset G) : Finset G :=
  by classical exact Ω.filter fun x ↦ ∃ s ∈ S, x * s ∉ Ω

/-- Definitional unfolding of `innerBoundary`. -/
lemma innerBoundary_def (S Ω : Finset G) :
    innerBoundary S Ω = by classical exact Ω.filter fun x ↦ ∃ s ∈ S, x * s ∉ Ω := rfl

/-- Membership characterization for `innerBoundary S Ω`. -/
@[simp, grind =] lemma mem_innerBoundary_iff {S Ω : Finset G} {x : G} :
    x ∈ innerBoundary S Ω ↔ x ∈ Ω ∧ ∃ s ∈ S, x * s ∉ Ω := by
  classical
  rw [innerBoundary_def]
  exact Finset.mem_filter

/-- `innerBoundary S Ω` is a subset of `Ω`. -/
lemma innerBoundary_subset (S Ω : Finset G) :
    innerBoundary S Ω ⊆ Ω := by
  classical
  rw [innerBoundary_def]
  exact Finset.filter_subset _ _

/-- Equivalence with the distance-1 formulation when `S` is a symmetric generating set. -/
lemma mem_innerBoundary_iff_exists_wordDist_eq_one {S Ω : Finset G}
    (hS : Group.IsSymmetricGeneratingSet (S : Set G)) {x : G} :
    x ∈ innerBoundary S Ω ↔
      x ∈ Ω ∧ ∃ y ∉ Ω, Group.wordDist (S : Set G) x y = 1 := by
  rw [mem_innerBoundary_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨s, hs, hxs⟩
    have hs_ne : s ≠ 1 := fun h1 ↦ by
      subst h1; rw [mul_one] at hxs; contradiction
    refine ⟨x * s, hxs, ?_⟩
    rw [Group.wordDist_def, inv_mul_cancel_left]
    have hlen1 : Group.wordLength (S : Set G) s = 1 := by
      refine le_antisymm (Group.wordLength_le_one_of_mem hs) ?_
      rw [Nat.succ_le_iff, Nat.pos_iff_ne_zero]
      intro h0
      exact hs_ne ((Group.wordLength_eq_zero_iff (hS.closure_eq_top ▸ Subgroup.mem_top s)).mp h0)
    simp [hlen1]
  · rintro ⟨y, hy, hdist⟩
    rw [Group.wordDist_def, Nat.cast_eq_one] at hdist
    have hcl : x⁻¹ * y ∈ Submonoid.closure (Group.symmUnit (S : Set G)) := by
      rw [← SetLike.mem_coe, Group.submonoid_closure_symmUnit_eq_subgroup_closure,
        hS.closure_eq_top]
      trivial
    obtain ⟨w, hw, hlen⟩ := Monoid.exists_isWordOver_length_eq_setWordLength hcl
    have hlen1 : w.length = 1 := by
      rw [hlen, ← Group.wordLength_def]
      exact hdist
    rcases List.length_eq_one_iff.mp hlen1 with ⟨s, rfl⟩
    have hprod : x⁻¹ * y = s := hw.2.symm.trans List.prod_singleton
    have hy_eq : y = x * s := by rw [← hprod, mul_inv_cancel_left]
    have hs_ne : s ≠ 1 := fun h1 ↦ by
      rw [h1] at hprod; rw [hprod, Group.wordLength_one] at hdist; exact one_ne_zero hdist.symm
    have hs_mem : s ∈ S := by
      rcases Group.mem_symmUnit_iff.mp (hw.1 s List.mem_cons_self) with h1 | h2 | h3
      · exact h1
      · have h2' : s ∈ (S : Set G)⁻¹ := by simpa using h2
        rw [hS.inv_eq] at h2'
        exact Finset.mem_coe.mp h2'
      · exact absurd h3 hs_ne
    exact ⟨s, hs_mem, hy_eq ▸ hy⟩

/-- When `S` is a generating set of `G` and `Ω` is nonempty with empty `innerBoundary S Ω`,
every element of `G` belongs to `Ω` (in particular, `G` must be finite). -/
lemma univ_subset_of_innerBoundary_eq_empty {S Ω : Finset G}
    (hgen : Subgroup.closure (S : Set G) = ⊤) (hSymm : (S : Set G)⁻¹ = (S : Set G))
    (hΩ : Ω.Nonempty) (hbd : innerBoundary S Ω = ∅) (g : G) : g ∈ Ω := by
  have hmul : ∀ x ∈ Ω, ∀ s ∈ S, x * s ∈ Ω := by
    intro x hx s hs
    by_contra hxs
    have hmem : x ∈ innerBoundary S Ω := mem_innerBoundary_iff.mpr ⟨hx, s, hs, hxs⟩
    rw [hbd] at hmem
    exact Finset.notMem_empty _ hmem
  have hsub : (Submonoid.closure (S : Set G) : Set G) =
      (Subgroup.closure (S : Set G) : Set G) := by
    rw [← Subgroup.coe_toSubmonoid, Subgroup.closure_toSubmonoid, hSymm, Set.union_self]
  obtain ⟨x₀, hx₀⟩ := hΩ
  have hmon : x₀⁻¹ * g ∈ Submonoid.closure (S : Set G) := by
    rw [← SetLike.mem_coe, hsub, hgen]
    trivial
  have hstep : ∀ y ∈ Submonoid.closure (S : Set G), ∀ x ∈ Ω, x * y ∈ Ω := by
    intro y hy
    induction hy using Submonoid.closure_induction with
    | mem s hs => exact fun x hx ↦ hmul x hx s hs
    | one => exact fun x hx ↦ by simpa using hx
    | mul u v _ _ ihu ihv => exact fun x hx ↦ by rw [← mul_assoc]; exact ihv _ (ihu x hx)
  simpa using hstep (x₀⁻¹ * g) hmon x₀ hx₀

/-- Nonempty finite sets in an infinite group have nonempty inner boundary. -/
lemma innerBoundary_nonempty_of_infinite [Infinite G] {S Ω : Finset G}
    (hS : Group.IsSymmetricGeneratingSet (S : Set G)) (hΩ : Ω.Nonempty) :
    (innerBoundary S Ω).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hbd
  have hall : ∀ g : G, g ∈ Ω :=
    univ_subset_of_innerBoundary_eq_empty hS.closure_eq_top hS.inv_eq hΩ hbd
  have hfin : (Set.univ : Set G).Finite := Ω.finite_toSet.subset fun g _ ↦ hall g
  exact Set.infinite_univ hfin

end InnerBoundary

section FolnerAndConstants

variable {G : Type*} [Group G]

/-- Følner function
$\mathrm{F\o l}_S(n) = \min \{|\Omega| : \Omega \subset G \text{ finite nonempty},\,
|\partial_S \Omega| / |\Omega| \le 1 / n\} \in \mathbb{N}^\infty$ for $n \ge 1$
(with $\mathrm{F\o l}_S(0) = 1$ by convention, while all theorems restrict to $1 \le n$). -/
noncomputable def folnerFn (S : Finset G) (n : ℕ) : ℕ∞ :=
  sInf ((fun Ω : Finset G ↦ (Ω.card : ℕ∞)) ''
    {Ω : Finset G | Ω.Nonempty ∧
      (n : ℝ) * ((innerBoundary S Ω).card : ℝ) ≤ (Ω.card : ℝ)})

/-- Definitional unfolding of `folnerFn`. -/
lemma folnerFn_def (S : Finset G) (n : ℕ) :
    folnerFn S n =
      sInf ((fun Ω : Finset G ↦ (Ω.card : ℕ∞)) ''
        {Ω : Finset G | Ω.Nonempty ∧
          (n : ℝ) * ((innerBoundary S Ω).card : ℝ) ≤ (Ω.card : ℝ)}) := rfl

/-- Characterization of `folnerFn S n` via ratio `|∂_S Ω| / |Ω| ≤ 1 / n` for `1 ≤ n`. -/
lemma folnerFn_eq_sInf_div (S : Finset G) {n : ℕ} (hn : 1 ≤ n) :
    folnerFn S n =
      sInf ((fun Ω : Finset G ↦ (Ω.card : ℕ∞)) ''
        {Ω : Finset G | Ω.Nonempty ∧
          ((innerBoundary S Ω).card : ℝ) / (Ω.card : ℝ) ≤ 1 / (n : ℝ)}) := by
  rw [folnerFn_def]
  congr 1
  ext m
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨Ω, ⟨hΩ, hle⟩, rfl⟩
    refine ⟨Ω, ⟨hΩ, ?_⟩, rfl⟩
    have hΩ_pos : (0 : ℝ) < (Ω.card : ℝ) := by exact_mod_cast hΩ.card_pos
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [div_le_div_iff₀ hΩ_pos hn_pos, one_mul, mul_comm]
    exact hle
  · rintro ⟨Ω, ⟨hΩ, hle⟩, rfl⟩
    refine ⟨Ω, ⟨hΩ, ?_⟩, rfl⟩
    have hΩ_pos : (0 : ℝ) < (Ω.card : ℝ) := by exact_mod_cast hΩ.card_pos
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [div_le_div_iff₀ hΩ_pos hn_pos, one_mul, mul_comm] at hle
    exact hle

/-- At `n = 1`, `folnerFn S 1 = 1` for every `S`. -/
@[simp] lemma folnerFn_one (S : Finset G) : folnerFn S 1 = 1 := by
  rw [folnerFn_def]
  refine le_antisymm (sInf_le ?_) (le_sInf ?_)
  · refine ⟨{1}, ⟨Finset.singleton_nonempty 1, ?_⟩, by simp⟩
    have hsub : (innerBoundary S ({1} : Finset G)).card ≤ ({1} : Finset G).card :=
      Finset.card_le_card (innerBoundary_subset S {1})
    simpa using (show ((innerBoundary S ({1} : Finset G)).card : ℝ) ≤ 1 by exact_mod_cast hsub)
  · rintro x ⟨Ω, ⟨hΩ, _⟩, rfl⟩
    exact Nat.cast_le.mpr hΩ.card_pos

/-- For every `n`, `1 ≤ folnerFn S n`. -/
lemma one_le_folnerFn (S : Finset G) (n : ℕ) : 1 ≤ folnerFn S n := by
  rw [folnerFn_def]
  refine le_sInf ?_
  rintro x ⟨Ω, ⟨hΩ, _⟩, rfl⟩
  exact Nat.cast_le.mpr hΩ.card_pos

/-- Monotonicity of `folnerFn S n` in `n`. -/
lemma folnerFn_mono (S : Finset G) {m n : ℕ} (hmn : m ≤ n) :
    folnerFn S m ≤ folnerFn S n := by
  rw [folnerFn_def, folnerFn_def]
  refine sInf_le_sInf ?_
  rintro x ⟨Ω, ⟨hΩ, hn⟩, rfl⟩
  refine ⟨Ω, ⟨hΩ, le_trans ?_ hn⟩, rfl⟩
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hmn) (Nat.cast_nonneg _)

/-- Upper bound on `folnerFn S n` from an explicit Følner witness `Ω`. -/
lemma folnerFn_le_of_witness {S Ω : Finset G} {n : ℕ}
    (hΩ : Ω.Nonempty) (hle : (n : ℝ) * ((innerBoundary S Ω).card : ℝ) ≤ (Ω.card : ℝ)) :
    folnerFn S n ≤ (Ω.card : ℕ∞) := by
  rw [folnerFn_def]
  exact sInf_le ⟨Ω, ⟨hΩ, hle⟩, rfl⟩

/-- When `folnerFn S n < ⊤`, there exists a witnessing finite nonempty subset `Ω` attaining
the minimum `folnerFn S n = Ω.card`. -/
lemma exists_witness_eq_folnerFn (S : Finset G) {n : ℕ}
    (hfin : folnerFn S n < ⊤) :
    ∃ Ω : Finset G, Ω.Nonempty ∧
      (n : ℝ) * ((innerBoundary S Ω).card : ℝ) ≤ (Ω.card : ℝ) ∧
      folnerFn S n = (Ω.card : ℕ∞) := by
  rw [folnerFn_def] at hfin ⊢
  let A : Set ℕ := (fun Ω : Finset G ↦ Ω.card) ''
    {Ω : Finset G | Ω.Nonempty ∧ (n : ℝ) * ((innerBoundary S Ω).card : ℝ) ≤ (Ω.card : ℝ)}
  have himg : (fun Ω : Finset G ↦ (Ω.card : ℕ∞)) ''
      {Ω : Finset G | Ω.Nonempty ∧ (n : ℝ) * ((innerBoundary S Ω).card : ℝ) ≤ (Ω.card : ℝ)} =
      (fun k : ℕ ↦ (k : ℕ∞)) '' A := by
    ext x; simp [A]
  rw [himg] at hfin ⊢
  have hne : A.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Set.image_empty, sInf_empty] at hfin
    exact lt_irrefl ⊤ hfin
  obtain ⟨k, hkA, hkeq⟩ := enat_sInf_image_natCast_mem hne
  obtain ⟨Ω, hΩ, rfl⟩ := hkA
  exact ⟨Ω, hΩ.1, hΩ.2, hkeq.symm⟩

/-- For any finite nonempty `Ω` with `|∂_S Ω| ≠ 0` and `n` the unique integer with
`1 / n ≥ |∂_S Ω| / |Ω| > 1 / (n + 1)`, we have `1 ≤ n` and `folnerFn S n ≤ Ω.card`. -/
lemma exists_nat_folnerFn_le_card (S : Finset G) {Ω : Finset G}
    (hΩ : Ω.Nonempty) (hbd : (innerBoundary S Ω).Nonempty) :
    ∃ n : ℕ, 1 ≤ n ∧
      (n : ℝ) * ((innerBoundary S Ω).card : ℝ) ≤ (Ω.card : ℝ) ∧
      (Ω.card : ℝ) < ((n + 1 : ℕ) : ℝ) * ((innerBoundary S Ω).card : ℝ) ∧
      folnerFn S n ≤ (Ω.card : ℕ∞) := by
  have hbd_pos : 0 < (innerBoundary S Ω).card := hbd.card_pos
  have hle_card : (innerBoundary S Ω).card ≤ Ω.card :=
    Finset.card_le_card (innerBoundary_subset S Ω)
  let n : ℕ := Ω.card / (innerBoundary S Ω).card
  have hn1 : 1 ≤ n := Nat.div_pos hle_card hbd_pos
  have hdiv_le : n * (innerBoundary S Ω).card ≤ Ω.card := Nat.div_mul_le_self _ _
  have hlt_div : Ω.card < (n + 1) * (innerBoundary S Ω).card := by
    have := Nat.lt_div_mul_add hbd_pos (a := Ω.card)
    simpa [n, Nat.add_mul, Nat.one_mul] using this
  have hle_r : (n : ℝ) * ((innerBoundary S Ω).card : ℝ) ≤ (Ω.card : ℝ) := by exact_mod_cast hdiv_le
  refine ⟨n, hn1, hle_r, by exact_mod_cast hlt_div, folnerFn_le_of_witness hΩ hle_r⟩

/-- The set $\mathcal{C}(G, S)$ of admissible multiplicative outer constants $c \ge 0$ in the
Coulhon–Saloff-Coste inequality (interpreting $c / \infty = 0$ in `ℝ≥0∞`). -/
def cscConstSet (S : Finset G) : Set ℝ≥0∞ :=
  {c : ℝ≥0∞ | c ≠ ⊤ ∧ ∃ α : ℝ, 0 ≤ α ∧ ∀ Ω : Finset G, Ω.Nonempty →
    c / ((growthInverse S ((1 + α) * (Ω.card : ℝ)) : ℕ∞) : ℝ≥0∞) ≤
      ((innerBoundary S Ω).card : ℝ≥0∞) / (Ω.card : ℝ≥0∞)}

/-- Definitional unfolding of `cscConstSet`. -/
lemma cscConstSet_def (S : Finset G) :
    cscConstSet S =
      {c : ℝ≥0∞ | c ≠ ⊤ ∧ ∃ α : ℝ, 0 ≤ α ∧ ∀ Ω : Finset G, Ω.Nonempty →
        c / ((growthInverse S ((1 + α) * (Ω.card : ℝ)) : ℕ∞) : ℝ≥0∞) ≤
          ((innerBoundary S Ω).card : ℝ≥0∞) / (Ω.card : ℝ≥0∞)} := rfl

/-- Zero always belongs to `cscConstSet S`. -/
@[simp] lemma zero_mem_cscConstSet (S : Finset G) : (0 : ℝ≥0∞) ∈ cscConstSet S := by
  refine ⟨ENNReal.zero_ne_top, 0, le_rfl, fun _ _ ↦ ?_⟩
  simp

/-- Optimal multiplicative outer constant
$C(G, S) = \sup \mathcal{C}(G, S) \in \mathbb{R}_{\ge 0}^\infty$. -/
noncomputable def optimalCSCConst (S : Finset G) : ℝ≥0∞ :=
  sSup (cscConstSet S)

/-- Definitional unfolding of `optimalCSCConst`. -/
lemma optimalCSCConst_def (S : Finset G) :
    optimalCSCConst S = sSup (cscConstSet S) := rfl

/-- The set $\mathcal{F}(G, S)$ of admissible multiplicative inner constants $c \ge 0$ in the
ball-growth lower bound on the Følner function $\mathrm{F\o l}_S(n)$. -/
def folnerGrowthConstSet (S : Finset G) : Set ℝ≥0∞ :=
  {c : ℝ≥0∞ | c ≠ ⊤ ∧ ∃ α ρ : ℝ, 0 ≤ α ∧ 0 ≤ ρ ∧ ∀ n : ℕ, 1 ≤ n →
    ((wordBallReal S (c.toReal * (n : ℝ) - ρ)).card : ℝ≥0∞) / ENNReal.ofReal (1 + α) ≤
      ((folnerFn S n : ℕ∞) : ℝ≥0∞)}

/-- Definitional unfolding of `folnerGrowthConstSet`. -/
lemma folnerGrowthConstSet_def (S : Finset G) :
    folnerGrowthConstSet S =
      {c : ℝ≥0∞ | c ≠ ⊤ ∧ ∃ α ρ : ℝ, 0 ≤ α ∧ 0 ≤ ρ ∧ ∀ n : ℕ, 1 ≤ n →
        ((wordBallReal S (c.toReal * (n : ℝ) - ρ)).card : ℝ≥0∞) / ENNReal.ofReal (1 + α) ≤
          ((folnerFn S n : ℕ∞) : ℝ≥0∞)} := rfl

/-- Zero always belongs to `folnerGrowthConstSet S`. -/
@[simp] lemma zero_mem_folnerGrowthConstSet (S : Finset G) :
    (0 : ℝ≥0∞) ∈ folnerGrowthConstSet S := by
  refine ⟨ENNReal.zero_ne_top, 0, 0, le_rfl, le_rfl, fun n _ ↦ ?_⟩
  simp only [ENNReal.toReal_zero, zero_mul, sub_zero, add_zero, ENNReal.ofReal_one, div_one]
  classical
  rw [show (0 : ℝ) = ((0 : ℕ) : ℝ) by norm_num, card_wordBallReal_natCast,
    Group.wordGrowth_zero, Nat.cast_one]
  exact_mod_cast one_le_folnerFn S n

/-- Optimal inner constant $F(G, S) = \sup \mathcal{F}(G, S) \in \mathbb{R}_{\ge 0}^\infty$. -/
noncomputable def optimalFolnerGrowthConst (S : Finset G) : ℝ≥0∞ :=
  sSup (folnerGrowthConstSet S)

/-- Definitional unfolding of `optimalFolnerGrowthConst`. -/
lemma optimalFolnerGrowthConst_def (S : Finset G) :
    optimalFolnerGrowthConst S = sSup (folnerGrowthConstSet S) := rfl

end FolnerAndConstants

end Papers.arxiv_2211_03227
