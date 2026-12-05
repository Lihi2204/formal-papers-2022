module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Barria, Carlos Martinez-Ranero,
   "Autohomeomorphisms of the finite powers of the double arrow", arXiv:2208.00509,
   https://arxiv.org/abs/2208.00509. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_00509.Defs

import Mathlib.Analysis.Real.Cardinality

/-!
# Clopen Box Combinatorics and Order-Topology Helpers on ${}^m\mathbb{A}$

Package-internal geometric and order-topological lemmas for basic clopen intervals and clopen
boxes in finite powers ${}^m\mathbb{A}$ of Alexandroff's double arrow space:

- `ClopenSeg`, `ClopenBox`: nonempty clopen intervals and boxes in ${}^m\mathbb{A}$.
- `diffSeg`, `diffBox`, `splitSeg`, `splitBox`: finite clopen box difference and bisection.
- `not_continuous_injective_prod_doubleArrow`: non-embeddability of $I_0 \times I_1 \subseteq
  \mathbb{A}^2$ into $\mathbb{A}$ via an uncountable discrete anti-diagonal.
- `side_true_of_no_between_in_clopenInterval`, `clopen_ordConnected_eq_clopenInterval`,
  `factor_images_clopenInterval`: order-convexity and factor-image characterization for
  coordinate-decomposable homeomorphisms of ${}^m\mathbb{A}$.
-/

public section

namespace Papers.arxiv_2208_00509

open Filter Set Topology TopologicalSpace

lemma exists_rat_clopenInterval_mem_subset {p : DoubleArrow} {W : Set DoubleArrow}
    (hW : IsOpen W) (hp : p ∈ W) :
    ∃ (lo hi : ℝ) (hlo : 0 ≤ lo) (hlohi : lo < hi) (hhi : hi ≤ 1),
      p ∈ DoubleArrow.clopenInterval lo hi hlo hlohi hhi ∧
      DoubleArrow.clopenInterval lo hi hlo hlohi hhi ⊆ W := by
  rcases DoubleArrow.eq_mkLeft_or_mkRight p with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have hbot : DoubleArrow.mkLeft t ≠ ⊥ := by
      intro h
      have hs : (DoubleArrow.mkLeft t).side = (⊥ : DoubleArrow).side :=
        congrArg DoubleArrow.side h
      rw [DoubleArrow.side_mkLeft, DoubleArrow.bot_eq_mkRight, DoubleArrow.side_mkRight] at hs
      cases hs
    obtain ⟨u, hup, huW⟩ :=
      exists_Ioc_subset_of_mem_nhds (hW.mem_nhds hp) ⟨⊥, bot_lt_iff_ne_bot.mpr hbot⟩
    have hupi : (u.pi : ℝ) < t.1 := by
      rcases DoubleArrow.lt_iff.mp hup with hlt | ⟨_, hs⟩
      · exact hlt
      · rw [DoubleArrow.side_mkLeft] at hs
        cases hsu : u.side <;> rw [hsu] at hs <;> cases hs
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (max_lt hupi (show (0 : ℝ) < t.1 from t.2.1))
    have hq0 : (0 : ℝ) ≤ q := (le_max_right (u.pi : ℝ) (0 : ℝ)).trans hq1.le
    refine ⟨q, t.1, hq0, hq2, t.2.2, ?_, fun z hz ↦ huW ⟨?_, hz.2⟩⟩
    · exact Set.right_mem_Icc.mpr (DoubleArrow.mkRight_lt_mkLeft hq0 hq2 t.2.2).le
    · refine lt_of_lt_of_le (DoubleArrow.lt_iff.mpr (.inl (Subtype.coe_lt_coe.mp ?_))) hz.1
      change (u.pi : ℝ) < (q : ℝ)
      exact (le_max_left (u.pi : ℝ) (0 : ℝ)).trans_lt hq1
  · have htop : DoubleArrow.mkRight t ≠ ⊤ := by
      intro h
      have hs : (DoubleArrow.mkRight t).side = (⊤ : DoubleArrow).side :=
        congrArg DoubleArrow.side h
      rw [DoubleArrow.side_mkRight, DoubleArrow.top_eq_mkLeft, DoubleArrow.side_mkLeft] at hs
      cases hs
    obtain ⟨v, hpv, hvW⟩ :=
      exists_Ico_subset_of_mem_nhds (hW.mem_nhds hp) ⟨⊤, lt_top_iff_ne_top.mpr htop⟩
    have hpvi : t.1 < (v.pi : ℝ) := by
      rcases DoubleArrow.lt_iff.mp hpv with hlt | ⟨_, hs⟩
      · exact hlt
      · rw [DoubleArrow.side_mkRight] at hs
        cases hsv : v.side <;> rw [hsv] at hs <;> cases hs
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (lt_min hpvi (show t.1 < (1 : ℝ) from t.2.2))
    have hr1' : (r : ℝ) ≤ 1 := hr2.le.trans (min_le_right (v.pi : ℝ) (1 : ℝ))
    refine ⟨t.1, r, t.2.1, hr1, hr1', ?_, fun z hz ↦ hvW ⟨hz.1, ?_⟩⟩
    · exact Set.left_mem_Icc.mpr (DoubleArrow.mkRight_lt_mkLeft t.2.1 hr1 hr1').le
    · refine lt_of_le_of_lt hz.2 (DoubleArrow.lt_iff.mpr (.inl (Subtype.coe_lt_coe.mp ?_)))
      change (r : ℝ) < (v.pi : ℝ)
      exact hr2.trans_le (min_le_left (v.pi : ℝ) (1 : ℝ))

lemma exists_clopenBox_mem_subset {m : ℕ} {x : Fin m → DoubleArrow}
    {U : Set (Fin m → DoubleArrow)} (hU : IsOpen U) (hx : x ∈ U) :
    ∃ (lo hi : Fin m → ℝ)
      (hlo : ∀ j, 0 ≤ lo j) (hlohi : ∀ j, lo j < hi j) (hhi : ∀ j, hi j ≤ 1),
      x ∈ Set.pi Set.univ (fun j ↦ DoubleArrow.clopenInterval (lo j) (hi j)
        (hlo j) (hlohi j) (hhi j)) ∧
      Set.pi Set.univ (fun j ↦ DoubleArrow.clopenInterval (lo j) (hi j)
        (hlo j) (hlohi j) (hhi j)) ⊆ U := by
  rw [isOpen_pi_iff] at hU
  obtain ⟨s, W, hW, hsU⟩ := hU x hx
  have hcoord : ∀ j : Fin m, ∃ (lo hi : ℝ) (hlo : 0 ≤ lo) (hlohi : lo < hi) (hhi : hi ≤ 1),
      x j ∈ DoubleArrow.clopenInterval lo hi hlo hlohi hhi ∧
      DoubleArrow.clopenInterval lo hi hlo hlohi hhi ⊆ if j ∈ s then W j else Set.univ := by
    intro j
    by_cases hjs : j ∈ s
    · simpa [hjs] using exists_rat_clopenInterval_mem_subset (hW j hjs).1 (hW j hjs).2
    · refine ⟨0, 1, le_rfl, zero_lt_one, le_rfl, ⟨(x j).bottom_le, (x j).le_top⟩, ?_⟩
      simp [hjs]
  choose lo hi hlo hlohi hhi hxI hIW using hcoord
  refine ⟨lo, hi, hlo, hlohi, hhi, fun j _ ↦ hxI j, fun y hy ↦ hsU fun j hjs ↦ ?_⟩
  have hmem := hIW j (hy j trivial)
  split_ifs at hmem with hjs'
  · exact hmem
  · exact absurd (Finset.mem_coe.mp hjs) hjs'

lemma not_countable_Ioo_real {a b : ℝ} (hab : a < b) : ¬ (Set.Ioo a b).Countable := by
  intro hcnt
  have hba : 0 < b - a := sub_pos.mpr hab
  let f : ℝ → ℝ := fun x ↦ a + (b - a) / 2 + (b - a) / (2 * (1 + |x|)) * x
  have hf_mem : ∀ x : ℝ, f x ∈ Set.Ioo a b := by
    intro x
    have hden : 0 < 2 * (1 + |x|) := by positivity [abs_nonneg x]
    have habs_lt : |x| < 1 + |x| := lt_one_add |x|
    have hbound : |(b - a) / (2 * (1 + |x|)) * x| < (b - a) / 2 := by
      rw [abs_mul, abs_div, abs_of_pos hba, abs_of_pos hden]
      calc (b - a) / (2 * (1 + |x|)) * |x|
          < (b - a) / (2 * (1 + |x|)) * (1 + |x|) :=
            mul_lt_mul_of_pos_left habs_lt (div_pos hba hden)
        _ = (b - a) / 2 := by field_simp [show (1 + |x|) ≠ 0 by positivity]
    rw [abs_lt] at hbound
    exact ⟨by simp only [f]; linarith, by simp only [f]; linarith⟩
  have hcnt_subtype : Countable (Set.Ioo a b) := hcnt.to_subtype
  have hcnt_real : Countable ℝ := by
    refine Function.Injective.countable (f := fun x : ℝ ↦ (⟨f x, hf_mem x⟩ : Set.Ioo a b)) ?_
    intro x y hxy
    have hval : f x = f y := congrArg Subtype.val hxy
    simp only [f, add_right_inj] at hval
    have hdenx : 0 < 1 + |x| := by positivity [abs_nonneg x]
    have hdeny : 0 < 1 + |y| := by positivity [abs_nonneg y]
    have h1 : x / (1 + |x|) = y / (1 + |y|) := by
      have hba_ne : (b - a) / 2 ≠ 0 := by positivity
      have hx' : (b - a) / 2 * (x / (1 + |x|)) = (b - a) / 2 * (y / (1 + |y|)) := by
        calc (b - a) / 2 * (x / (1 + |x|)) = (b - a) / (2 * (1 + |x|)) * x := by
              field_simp [hdenx.ne']
          _ = (b - a) / (2 * (1 + |y|)) * y := hval
          _ = (b - a) / 2 * (y / (1 + |y|)) := by
              field_simp [hdeny.ne']
      exact mul_left_cancel₀ hba_ne hx'
    have hcross : x * (1 + |y|) = y * (1 + |x|) := (div_eq_div_iff hdenx.ne' hdeny.ne').mp h1
    have habs_eq : |x| = |y| := by
      have ha_eq : |x| * (1 + |y|) = |y| * (1 + |x|) := by
        calc |x| * (1 + |y|) = |x * (1 + |y|)| := by rw [abs_mul, abs_of_pos hdeny]
          _ = |y * (1 + |x|)| := by rw [hcross]
          _ = |y| * (1 + |x|) := by rw [abs_mul, abs_of_pos hdenx]
      linarith
    rw [habs_eq] at hcross
    exact mul_right_cancel₀ hdeny.ne' hcross
  exact Cardinal.not_countable_real (Set.to_countable _)

/-- Endpoint specification for a nonempty basic clopen interval
$[\langle a, 1\rangle, \langle b, 0\rangle] \subseteq \mathbb{A}$ with $0 \le a < b \le 1$. -/
structure ClopenSeg where
  /-- Left endpoint $a \in [0, 1)$ in the real projection. -/
  a : ℝ
  /-- Right endpoint $b \in (0, 1]$ in the real projection. -/
  b : ℝ
  ha : 0 ≤ a
  hab : a < b
  hb : b ≤ 1

/-- Underlying nonempty clopen interval $[\langle a, 1\rangle, \langle b, 0\rangle] \subseteq
\mathbb{A}$. -/
@[expose] noncomputable def ClopenSeg.toSet (I : ClopenSeg) : Set DoubleArrow :=
  DoubleArrow.clopenInterval I.a I.b I.ha I.hab I.hb

lemma ClopenSeg.isClopen (I : ClopenSeg) : IsClopen I.toSet :=
  DoubleArrow.isClopen_clopenInterval I.ha I.hab I.hb

lemma ClopenSeg.nonempty (I : ClopenSeg) : I.toSet.Nonempty :=
  DoubleArrow.nonempty_clopenInterval I.ha I.hab I.hb

/-- Endpoint specification for a nonempty basic clopen box $\prod_{j \in \mathrm{Fin}\,m} I_j
\subseteq {}^m\mathbb{A}$. -/
abbrev ClopenBox (m : ℕ) := Fin m → ClopenSeg

/-- Underlying nonempty clopen box $\prod_{j \in \mathrm{Fin}\,m} I_j \subseteq {}^m\mathbb{A}$. -/
@[expose] noncomputable def ClopenBox.toSet {m : ℕ} (B : ClopenBox m) :
    Set (Fin m → DoubleArrow) :=
  Set.pi Set.univ fun j ↦ (B j).toSet

lemma ClopenBox.isClopen {m : ℕ} (B : ClopenBox m) : IsClopen B.toSet :=
  ⟨isClosed_set_pi fun j _ ↦ (B j).isClopen.1,
   isOpen_set_pi Set.finite_univ fun j _ ↦ (B j).isClopen.2⟩

lemma ClopenBox.nonempty {m : ℕ} (B : ClopenBox m) : B.toSet.Nonempty := by
  have hex : ∀ j : Fin m, ∃ p, p ∈ (B j).toSet := fun j ↦ (B j).nonempty
  choose x hx using hex
  exact ⟨x, fun j _ ↦ hx j⟩

lemma pi_le_of_le {p q : DoubleArrow} (h : p ≤ q) : (p.pi : ℝ) ≤ (q.pi : ℝ) := by
  rcases DoubleArrow.le_iff.mp h with hlt | ⟨heq, _⟩
  · exact le_of_lt hlt
  · exact (congrArg Subtype.val heq).le

lemma mkRight_le_of_lt {a : Set.Ico (0 : ℝ) 1} {z : DoubleArrow}
    (h : (a : ℝ) < (z.pi : ℝ)) : DoubleArrow.mkRight a ≤ z :=
  (DoubleArrow.lt_iff.mpr (.inl (by exact h))).le

lemma le_mkLeft_of_lt {b : Set.Ioc (0 : ℝ) 1} {z : DoubleArrow}
    (h : (z.pi : ℝ) < (b : ℝ)) : z ≤ DoubleArrow.mkLeft b :=
  (DoubleArrow.lt_iff.mpr (.inl (by exact h))).le

lemma mkLeft_le_mkRight_of_le {b₁ : Set.Ioc (0 : ℝ) 1} {a₂ : Set.Ico (0 : ℝ) 1}
    (h : (b₁ : ℝ) ≤ (a₂ : ℝ)) : DoubleArrow.mkLeft b₁ ≤ DoubleArrow.mkRight a₂ := by
  rcases lt_or_eq_of_le h with hlt | heq
  · refine (DoubleArrow.lt_iff.mpr (.inl ?_)).le; exact hlt
  · exact DoubleArrow.le_iff.mpr (.inr ⟨Subtype.ext heq, Bool.false_le _⟩)

lemma mkLeft_lt_implies_mkRight_le {t : Set.Ioo (0 : ℝ) 1} {z : DoubleArrow}
    (h : DoubleArrow.mkLeft ⟨t.1, t.2.1, t.2.2.le⟩ < z) :
    DoubleArrow.mkRight ⟨t.1, t.2.1.le, t.2.2⟩ ≤ z := by
  rcases DoubleArrow.lt_iff.mp h with hlt | ⟨heq, hs⟩
  · exact mkRight_le_of_lt hlt
  · refine DoubleArrow.le_iff.mpr (.inr ⟨heq, ?_⟩)
    cases hzs : z.side <;> simp [hzs] at hs ⊢

lemma disjoint_clopenInterval_of_le {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (hab₁ : a₁ < b₁) (hb₁ : b₁ ≤ 1)
    (ha₂ : 0 ≤ a₂) (hab₂ : a₂ < b₂) (hb₂ : b₂ ≤ 1) (h : b₁ ≤ a₂) :
    Disjoint (DoubleArrow.clopenInterval a₁ b₁ ha₁ hab₁ hb₁)
      (DoubleArrow.clopenInterval a₂ b₂ ha₂ hab₂ hb₂) :=
  Set.disjoint_left.mpr fun _ hz₁ hz₂ ↦ by
    have hle : DoubleArrow.mkRight ⟨a₂, ha₂, hab₂.trans_le hb₂⟩ ≤
        DoubleArrow.mkLeft ⟨b₁, ha₁.trans_lt hab₁, hb₁⟩ := hz₂.1.trans hz₁.2
    have heq : a₂ = b₁ := le_antisymm (pi_le_of_le hle) h
    subst heq
    exact not_lt_of_ge hle (DoubleArrow.lt_iff.mpr (.inr ⟨rfl, Bool.false_lt_true⟩))

lemma mem_clopenSeg_iff (I : ClopenSeg) (z : DoubleArrow) :
    z ∈ I.toSet ↔
      (I.a < (z.pi : ℝ) ∨ (I.a = (z.pi : ℝ) ∧ z.side = true)) ∧
      ((z.pi : ℝ) < I.b ∨ ((z.pi : ℝ) = I.b ∧ z.side = false)) := by
  simp only [ClopenSeg.toSet, DoubleArrow.clopenInterval_def, Set.mem_Icc, DoubleArrow.le_iff,
    DoubleArrow.pi_mkRight, DoubleArrow.side_mkRight, DoubleArrow.pi_mkLeft,
    DoubleArrow.side_mkLeft, ← Subtype.coe_lt_coe, Subtype.ext_iff]
  cases z.side <;> simp

/-- Intersection of two basic clopen intervals $I, K \subseteq \mathbb{A}$ as an optional basic
clopen interval (`none` when $I \cap K = \emptyset$). -/
noncomputable def interSegOpt (I K : ClopenSeg) : Option ClopenSeg :=
  by
    classical
    exact if h : max I.a K.a < min I.b K.b then
      some ⟨max I.a K.a, min I.b K.b, I.ha.trans (le_max_left _ _), h,
        (min_le_left _ _).trans I.hb⟩
    else none

lemma interSegOpt_mem_iff (I K : ClopenSeg) (z : DoubleArrow) :
    (∃ M, interSegOpt I K = some M ∧ z ∈ M.toSet) ↔ z ∈ I.toSet ∩ K.toSet := by
  classical
  simp only [interSegOpt]
  split_ifs with h
  · simp only [Option.some.injEq, exists_eq_left', Set.mem_inter_iff, mem_clopenSeg_iff]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · by_cases hlt : I.a < (z.pi : ℝ)
        · exact Or.inl hlt
        · have hle : I.a ≤ max I.a K.a := le_max_left _ _
          rcases h1 with h1 | ⟨heq, hs⟩
          · linarith
          · exact Or.inr ⟨by linarith, hs⟩
      · by_cases hlt : (z.pi : ℝ) < I.b
        · exact Or.inl hlt
        · have hle : min I.b K.b ≤ I.b := min_le_left _ _
          rcases h2 with h2 | ⟨heq, hs⟩
          · linarith
          · exact Or.inr ⟨by linarith, hs⟩
      · by_cases hlt : K.a < (z.pi : ℝ)
        · exact Or.inl hlt
        · have hle : K.a ≤ max I.a K.a := le_max_right _ _
          rcases h1 with h1 | ⟨heq, hs⟩
          · linarith
          · exact Or.inr ⟨by linarith, hs⟩
      · by_cases hlt : (z.pi : ℝ) < K.b
        · exact Or.inl hlt
        · have hle : min I.b K.b ≤ K.b := min_le_right _ _
          rcases h2 with h2 | ⟨heq, hs⟩
          · linarith
          · exact Or.inr ⟨by linarith, hs⟩
    · rintro ⟨⟨hI1, hI2⟩, ⟨hK1, hK2⟩⟩
      refine ⟨?_, ?_⟩
      · rcases le_total I.a K.a with hle | hle
        · rw [max_eq_right hle]; exact hK1
        · rw [max_eq_left hle]; exact hI1
      · rcases le_total I.b K.b with hle | hle
        · rw [min_eq_left hle]; exact hI2
        · rw [min_eq_right hle]; exact hK2
  · simp only [false_and, exists_false, false_iff, Set.mem_inter_iff, mem_clopenSeg_iff]
    rintro ⟨⟨hI1, hI2⟩, ⟨hK1, hK2⟩⟩
    have haI : I.a ≤ (z.pi : ℝ) := hI1.elim le_of_lt (fun h' ↦ h'.1.le)
    have haK : K.a ≤ (z.pi : ℝ) := hK1.elim le_of_lt (fun h' ↦ h'.1.le)
    have hbI : (z.pi : ℝ) ≤ I.b := hI2.elim le_of_lt (fun h' ↦ h'.1.le)
    have hbK : (z.pi : ℝ) ≤ K.b := hK2.elim le_of_lt (fun h' ↦ h'.1.le)
    have hle : max I.a K.a ≤ min I.b K.b := (max_le haI haK).trans (le_min hbI hbK)
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact h hlt
    · have hza : (z.pi : ℝ) = max I.a K.a := le_antisymm (heq ▸ le_min hbI hbK) (max_le haI haK)
      have hzb : (z.pi : ℝ) = min I.b K.b := hza.trans heq
      have hside_true : z.side = true := by
        rcases max_cases I.a K.a with ⟨hm, _⟩ | ⟨hm, _⟩
        · rw [hm] at hza
          rcases hI1 with h1 | ⟨_, hs⟩
          · linarith
          · exact hs
        · rw [hm] at hza
          rcases hK1 with h1 | ⟨_, hs⟩
          · linarith
          · exact hs
      have hside_false : z.side = false := by
        rcases min_cases I.b K.b with ⟨hm, _⟩ | ⟨hm, _⟩
        · rw [hm] at hzb
          rcases hI2 with h1 | ⟨_, hs⟩
          · linarith
          · exact hs
        · rw [hm] at hzb
          rcases hK2 with h1 | ⟨_, hs⟩
          · linarith
          · exact hs
      rw [hside_true] at hside_false
      cases hside_false

/-- Set difference $I \setminus K$ of two basic clopen intervals decomposed into at most two
pairwise disjoint nonempty basic clopen intervals. -/
noncomputable def diffSeg (I K : ClopenSeg) : List ClopenSeg :=
  by
    classical
    exact
      (if h1 : I.a < min I.b K.a then
        [⟨I.a, min I.b K.a, I.ha, h1, (min_le_left _ _).trans I.hb⟩]
      else []) ++
      (if h2 : max I.a K.b < I.b then
        [⟨max I.a K.b, I.b, I.ha.trans (le_max_left _ _), h2, I.hb⟩]
      else [])

lemma diffSeg_mem_iff (I K : ClopenSeg) (z : DoubleArrow) :
    (∃ L ∈ diffSeg I K, z ∈ L.toSet) ↔ z ∈ I.toSet \ K.toSet := by
  classical
  simp only [diffSeg, List.mem_append, List.mem_dite_nil_right, List.mem_singleton,
    Set.mem_sdiff, mem_clopenSeg_iff]
  constructor
  · rintro ⟨L, (⟨h1, rfl⟩ | ⟨h2, rfl⟩), hzL1, hzL2⟩
    · refine ⟨⟨hzL1, ?_⟩, fun ⟨hK1, _⟩ ↦ ?_⟩
      · by_cases hlt : (z.pi : ℝ) < I.b
        · exact Or.inl hlt
        · have hle : min I.b K.a ≤ I.b := min_le_left _ _
          rcases hzL2 with hlt' | ⟨heq, hs⟩
          · linarith
          · exact Or.inr ⟨by linarith, hs⟩
      · rcases hzL2 with hlt | ⟨heq, hs⟩
        · have := lt_of_lt_of_le hlt (min_le_right _ _)
          rcases hK1 with h' | ⟨h', _⟩ <;> linarith
        · have := heq.le.trans (min_le_right _ _)
          rcases hK1 with h' | ⟨h', hs'⟩
          · linarith
          · rw [hs] at hs'; cases hs'
    · refine ⟨⟨?_, hzL2⟩, fun ⟨_, hK2⟩ ↦ ?_⟩
      · by_cases hlt : I.a < (z.pi : ℝ)
        · exact Or.inl hlt
        · have hle : I.a ≤ max I.a K.b := le_max_left _ _
          rcases hzL1 with hlt' | ⟨heq, hs⟩
          · linarith
          · exact Or.inr ⟨by linarith, hs⟩
      · rcases hzL1 with hlt | ⟨heq, hs⟩
        · have := (le_max_right _ _).trans_lt hlt
          rcases hK2 with h' | ⟨h', _⟩ <;> linarith
        · have := (le_max_right _ _).trans heq.le
          rcases hK2 with h' | ⟨h', hs'⟩
          · linarith
          · rw [hs] at hs'; cases hs'
  · rintro ⟨⟨hzI1, hzI2⟩, hnK⟩
    by_cases hltKa : (z.pi : ℝ) < K.a ∨ ((z.pi : ℝ) = K.a ∧ z.side = false)
    · have h1 : I.a < min I.b K.a := by
        refine lt_min I.hab ?_
        rcases hzI1 with h | ⟨heq, hs⟩ <;> rcases hltKa with h' | ⟨heq', hs'⟩ <;>
          try linarith
        rw [hs] at hs'; cases hs'
      refine ⟨⟨I.a, min I.b K.a, I.ha, h1, (min_le_left _ _).trans I.hb⟩, Or.inl ⟨h1, rfl⟩,
        hzI1, ?_⟩
      dsimp only
      rcases le_total I.b K.a with hle | hle
      · rw [min_eq_left hle]; exact hzI2
      · rw [min_eq_right hle]; exact hltKa
    · have hgeKa : K.a < (z.pi : ℝ) ∨ (K.a = (z.pi : ℝ) ∧ z.side = true) := by
        rcases lt_trichotomy (z.pi : ℝ) K.a with h | heq | h
        · exfalso; exact hltKa (Or.inl h)
        · cases hs : z.side
          · exfalso; exact hltKa (Or.inr ⟨heq, hs⟩)
          · exact Or.inr ⟨heq.symm, rfl⟩
        · exact Or.inl h
      have hgtKb : K.b < (z.pi : ℝ) ∨ (K.b = (z.pi : ℝ) ∧ z.side = true) := by
        rcases lt_trichotomy K.b (z.pi : ℝ) with h | heq | h
        · exact Or.inl h
        · cases hs : z.side
          · exfalso; exact hnK ⟨hgeKa, Or.inr ⟨heq.symm, hs⟩⟩
          · exact Or.inr ⟨heq, rfl⟩
        · exfalso; exact hnK ⟨hgeKa, Or.inl h⟩
      have h2 : max I.a K.b < I.b := by
        refine max_lt I.hab ?_
        rcases hzI2 with h | ⟨heq, hs⟩ <;> rcases hgtKb with h' | ⟨heq', hs'⟩ <;>
          try linarith
        rw [hs] at hs'; cases hs'
      refine ⟨⟨max I.a K.b, I.b, I.ha.trans (le_max_left _ _), h2, I.hb⟩, Or.inr ⟨h2, rfl⟩,
        ?_, hzI2⟩
      dsimp only
      rcases le_total I.a K.b with hle | hle
      · rw [max_eq_right hle]; exact hgtKb
      · rw [max_eq_left hle]; exact hzI1

lemma diffSeg_pairwise_disjoint (I K : ClopenSeg) :
    (diffSeg I K).Pairwise (fun A B ↦ Disjoint A.toSet B.toSet) := by
  classical
  simp only [diffSeg]
  split_ifs with h1 h2
  · rw [List.singleton_append, List.pairwise_cons, List.pairwise_cons]
    refine ⟨fun _ h ↦ ?_, ⟨(fun _ h ↦ by cases h), List.Pairwise.nil⟩⟩
    rw [List.mem_singleton] at h
    subst h
    rw [Set.disjoint_left]
    intro z hzL hzR
    have h1' : (z.pi : ℝ) ≤ min I.b K.a := by
      rcases DoubleArrow.le_iff.mp hzL.2 with h | ⟨heq, _⟩
      · exact (show (z.pi : ℝ) < min I.b K.a from h).le
      · exact (congrArg Subtype.val heq).le
    have h2' : max I.a K.b ≤ (z.pi : ℝ) := by
      rcases DoubleArrow.le_iff.mp hzR.1 with h | ⟨heq, _⟩
      · exact (show max I.a K.b < (z.pi : ℝ) from h).le
      · exact (congrArg Subtype.val heq).le
    have hKa : (z.pi : ℝ) ≤ K.a := h1'.trans (min_le_right _ _)
    have hKb : K.b ≤ (z.pi : ℝ) := (le_max_right _ _).trans h2'
    linarith [K.hab]
  · simp
  · simp
  · simp

/-- Iterated difference of a basic clopen interval against a list of basic clopen intervals,
decomposed into pairwise disjoint basic clopen subintervals. -/
noncomputable def diffSegList (I : ClopenSeg) : List ClopenSeg → List ClopenSeg
  | [] => [I]
  | K :: Ks => (diffSeg I K).flatMap (fun L ↦ diffSegList L Ks)

lemma diffSegList_mem_iff (I : ClopenSeg) (Ks : List ClopenSeg) (z : DoubleArrow) :
    (∃ L ∈ diffSegList I Ks, z ∈ L.toSet) ↔ z ∈ I.toSet ∧ ∀ K ∈ Ks, z ∉ K.toSet := by
  induction Ks generalizing I with
  | nil => simp [diffSegList]
  | cons K Ks ih =>
    simp only [diffSegList, List.mem_flatMap, List.mem_cons, forall_eq_or_imp]
    constructor
    · rintro ⟨M, ⟨L, hL, hM⟩, hzM⟩
      obtain ⟨hzL, hzKs⟩ := (ih L).mp ⟨M, hM, hzM⟩
      obtain ⟨hzI, hzK⟩ := (diffSeg_mem_iff I K z).mp ⟨L, hL, hzL⟩
      exact ⟨hzI, hzK, hzKs⟩
    · rintro ⟨hzI, hzK, hzKs⟩
      obtain ⟨L, hL, hzL⟩ := (diffSeg_mem_iff I K z).mpr ⟨hzI, hzK⟩
      obtain ⟨M, hM, hzM⟩ := (ih L).mpr ⟨hzL, hzKs⟩
      exact ⟨M, ⟨L, hL, hM⟩, hzM⟩

lemma diffSegList_pairwise_disjoint (I : ClopenSeg) (Ks : List ClopenSeg) :
    (diffSegList I Ks).Pairwise (fun A B ↦ Disjoint A.toSet B.toSet) := by
  induction Ks generalizing I with
  | nil => simp [diffSegList]
  | cons K Ks ih =>
    simp only [diffSegList]
    rw [List.pairwise_flatMap]
    refine ⟨fun L _ ↦ ih L,
      (diffSeg_pairwise_disjoint I K).imp fun {L₁ L₂} hdisjL M₁ hM₁ M₂ hM₂ ↦ ?_⟩
    rw [Set.disjoint_left] at hdisjL ⊢
    intro z hz₁ hz₂
    have hzL₁ : z ∈ L₁.toSet := ((diffSegList_mem_iff L₁ Ks z).mp ⟨M₁, hM₁, hz₁⟩).1
    have hzL₂ : z ∈ L₂.toSet := ((diffSegList_mem_iff L₂ Ks z).mp ⟨M₂, hM₂, hz₂⟩).1
    exact hdisjL hzL₁ hzL₂

/-- Initial prefix intersection of the first $k$ coordinates of two basic clopen boxes $B, C
\subseteq {}^m\mathbb{A}$, returning `none` if any coordinate intersection is empty. -/
noncomputable def prefixSeg {m : ℕ} (B C : ClopenBox m) :
    ∀ k : ℕ, Option (∀ j : Fin m, j.1 < k → ClopenSeg)
  | 0 => some (fun _ hj ↦ by omega)
  | k + 1 =>
    if hk : k < m then
      match prefixSeg B C k, interSegOpt (B ⟨k, hk⟩) (C ⟨k, hk⟩) with
      | some pref, some M =>
        some (fun j hj ↦ if hjk : j.1 = k then M else pref j (by omega))
      | _, _ => none
    else none

lemma prefixSeg_spec {m : ℕ} (B C : ClopenBox m) (k : ℕ) (hkm : k ≤ m) :
    (∀ pref, prefixSeg B C k = some pref →
      ∀ (j : Fin m) (hj : j.1 < k), (pref j hj).toSet = (B j).toSet ∩ (C j).toSet) ∧
    ((∀ (j : Fin m) (_ : j.1 < k), ((B j).toSet ∩ (C j).toSet).Nonempty) →
      ∃ pref, prefixSeg B C k = some pref) := by
  induction k with
  | zero =>
    refine ⟨fun _ _ j hj ↦ by omega, fun _ ↦ ⟨_, rfl⟩⟩
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih (Nat.le_of_succ_le hkm)
    have hkm' : k < m := hkm
    refine ⟨?_, ?_⟩
    · intro pref hpref j hj
      dsimp only [prefixSeg] at hpref
      split_ifs at hpref
      cases hp : prefixSeg B C k with
      | none => rw [hp] at hpref; cases hpref
      | some pref₀ =>
        cases hm : interSegOpt (B ⟨k, hkm'⟩) (C ⟨k, hkm'⟩) with
        | none => rw [hp, hm] at hpref; cases hpref
        | some M =>
          rw [hp, hm] at hpref
          cases hpref
          dsimp only
          by_cases hjk : j.1 = k
          · rw [dite_eq_left hjk]
            have hjeq : j = ⟨k, hkm'⟩ := Fin.ext hjk
            subst hjeq
            ext z
            exact ⟨fun hz ↦ (interSegOpt_mem_iff _ _ z).mp ⟨M, hm, hz⟩,
              fun hz ↦ by
                obtain ⟨M', hm', hz'⟩ := (interSegOpt_mem_iff _ _ z).mpr hz
                rw [hm] at hm'; cases hm'; exact hz'⟩
          · rw [dite_eq_right hjk]
            exact ih1 pref₀ hp j (by omega)
    · intro hne
      obtain ⟨pref₀, hp⟩ := ih2 (fun j hj ↦ hne j (Nat.lt_succ_of_lt hj))
      obtain ⟨z, hz⟩ := hne ⟨k, hkm'⟩ (Nat.lt_succ_self k)
      obtain ⟨M, hm, _⟩ := (interSegOpt_mem_iff _ _ z).mpr hz
      refine ⟨fun j hj ↦ if hjk : j.1 = k then M else pref₀ j (by omega), ?_⟩
      dsimp only [prefixSeg]
      rw [dite_eq_left hkm', hp, hm]

/-- Slice of the box difference $B \setminus C$ consisting of points agreeing with $B \cap C$
before coordinate $i$ and lying in $B_i \setminus C_i$ at coordinate $i$. -/
noncomputable def diffBoxAt {m : ℕ} (B C : ClopenBox m) (i : Fin m) :
    List (ClopenBox m) :=
  match prefixSeg B C i.1 with
  | none => []
  | some pref =>
    (diffSeg (B i) (C i)).map fun L j ↦
      if hj : j.1 < i.1 then pref j hj else if j = i then L else B j

/-- Decomposition of the box difference $B \setminus C$ into a pairwise disjoint list of
nonempty basic clopen boxes. -/
noncomputable def diffBox {m : ℕ} (B C : ClopenBox m) : List (ClopenBox m) :=
  (List.finRange m).flatMap (diffBoxAt B C)

lemma diffBox_mem_iff {m : ℕ} (B C : ClopenBox m) (x : Fin m → DoubleArrow) :
    (∃ D ∈ diffBox B C, x ∈ D.toSet) ↔ x ∈ B.toSet \ C.toSet := by
  simp only [diffBox, List.mem_flatMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨D, ⟨i, hD⟩, hxD⟩
    simp only [diffBoxAt] at hD
    cases hp : prefixSeg B C i.1 with
    | none => rw [hp] at hD; cases hD
    | some pref =>
      rw [hp] at hD
      simp only [List.mem_map] at hD
      obtain ⟨L, hL, rfl⟩ := hD
      have hpref := (prefixSeg_spec B C i.1 i.2.le).1 pref hp
      refine ⟨fun j _ ↦ ?_, fun hxC ↦ ?_⟩
      · have hxj := hxD j trivial
        dsimp only at hxj
        by_cases hji : j.1 < i.1
        · rw [dite_eq_left hji] at hxj
          rw [hpref j hji] at hxj
          exact hxj.1
        · rw [dite_eq_right hji] at hxj
          split_ifs at hxj with hjeq
          · subst hjeq
            exact ((diffSeg_mem_iff _ _ _).mp ⟨L, hL, hxj⟩).1
          · exact hxj
      · have hxi := hxD i trivial
        dsimp only at hxi
        rw [dite_eq_right (lt_irrefl _)] at hxi
        simp only [↓reduceIte] at hxi
        exact ((diffSeg_mem_iff _ _ _).mp ⟨L, hL, hxi⟩).2 (hxC i trivial)
  · rintro ⟨hxB, hnC⟩
    have hex_not : ∃ i : Fin m, x i ∉ (C i).toSet := by
      by_contra hall
      push Not at hall
      exact hnC fun j _ ↦ hall j
    classical
    let S : Finset (Fin m) := Finset.univ.filter fun j ↦ x j ∉ (C j).toSet
    have hSne : S.Nonempty := by
      obtain ⟨i, hi⟩ := hex_not
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    let i₀ : Fin m := S.min' hSne
    have hi₀_mem : x i₀ ∉ (C i₀).toSet := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
    have hlt_mem : ∀ (j : Fin m), j.1 < i₀.1 → x j ∈ (B j).toSet ∩ (C j).toSet := by
      intro j hj
      refine ⟨hxB j trivial, ?_⟩
      by_contra hjC
      have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjC⟩
      have hle : i₀ ≤ j := Finset.min'_le S j hjS
      exact not_lt_of_ge hle hj
    obtain ⟨pref, hp⟩ := (prefixSeg_spec B C i₀.1 i₀.2.le).2
      (fun j hj ↦ ⟨x j, hlt_mem j hj⟩)
    obtain ⟨L, hL, hxL⟩ := (diffSeg_mem_iff (B i₀) (C i₀) (x i₀)).mpr
      ⟨hxB i₀ trivial, hi₀_mem⟩
    refine ⟨fun j ↦ if hj : j.1 < i₀.1 then pref j hj else if j = i₀ then L else B j,
      ⟨i₀, ?_⟩, ?_⟩
    · simp only [diffBoxAt, hp, List.mem_map]
      exact ⟨L, hL, rfl⟩
    · intro j _
      dsimp only
      by_cases hj : j.1 < i₀.1
      · rw [dite_eq_left hj]
        rw [(prefixSeg_spec B C i₀.1 i₀.2.le).1 pref hp j hj]
        exact hlt_mem j hj
      · rw [dite_eq_right hj]
        split_ifs with hjeq
        · subst hjeq; exact hxL
        · exact hxB j trivial

lemma diffBox_pairwise_disjoint {m : ℕ} (B C : ClopenBox m) :
    (diffBox B C).Pairwise (fun D₁ D₂ ↦ Disjoint D₁.toSet D₂.toSet) := by
  simp only [diffBox]
  rw [List.pairwise_flatMap]
  refine ⟨fun i _ ↦ ?_, ?_⟩
  · simp only [diffBoxAt]
    cases hp : prefixSeg B C i.1 with
    | none => simp
    | some pref =>
      refine (diffSeg_pairwise_disjoint (B i) (C i)).map _ fun L₁ L₂ hdisj ↦ ?_
      rw [Set.disjoint_left] at hdisj ⊢
      intro x hx₁ hx₂
      have h1 := hx₁ i trivial
      have h2 := hx₂ i trivial
      dsimp only at h1 h2
      rw [dite_eq_right (lt_irrefl _)] at h1 h2
      simp only [↓reduceIte] at h1 h2
      exact hdisj h1 h2
  · rw [List.pairwise_iff_get]
    intro k₁ k₂ hlt_k D₁ hD₁ D₂ hD₂
    let i₁ := (List.finRange m)[k₁]
    let i₂ := (List.finRange m)[k₂]
    have hlt : i₁.1 < i₂.1 := by simpa [i₁, i₂] using hlt_k
    change D₁ ∈ diffBoxAt B C i₁ at hD₁
    change D₂ ∈ diffBoxAt B C i₂ at hD₂
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    simp only [diffBoxAt] at hD₁ hD₂
    cases hp₁ : prefixSeg B C i₁.1 with
    | none => rw [hp₁] at hD₁; cases hD₁
    | some pref₁ =>
      rw [hp₁] at hD₁
      simp only [List.mem_map] at hD₁
      obtain ⟨L₁, hL₁, rfl⟩ := hD₁
      have hx₁_i₁ := hx₁ i₁ trivial
      dsimp only at hx₁_i₁
      rw [dite_eq_right (lt_irrefl _)] at hx₁_i₁
      simp only [↓reduceIte] at hx₁_i₁
      have hnotC : x i₁ ∉ (C i₁).toSet :=
        ((diffSeg_mem_iff _ _ _).mp ⟨L₁, hL₁, hx₁_i₁⟩).2
      cases hp₂ : prefixSeg B C i₂.1 with
      | none => rw [hp₂] at hD₂; cases hD₂
      | some pref₂ =>
        rw [hp₂] at hD₂
        simp only [List.mem_map] at hD₂
        obtain ⟨L₂, _, rfl⟩ := hD₂
        have hx₂_i₁ := hx₂ i₁ trivial
        dsimp only at hx₂_i₁
        rw [dite_eq_left hlt] at hx₂_i₁
        rw [(prefixSeg_spec B C i₂.1 i₂.2.le).1 pref₂ hp₂ i₁ hlt] at hx₂_i₁
        exact hnotC hx₂_i₁.2

/-- Bisection of a basic clopen interval $I$ at its midpoint $(I.a + I.b)/2$ into two disjoint
basic clopen subintervals covering $I$. -/
noncomputable def splitSeg (I : ClopenSeg) : ClopenSeg × ClopenSeg :=
  let mid := (I.a + I.b) / 2
  have h1 : I.a < mid := by simp only [mid]; linarith [I.hab]
  have h2 : mid < I.b := by simp only [mid]; linarith [I.hab]
  (⟨I.a, mid, I.ha, h1, h2.le.trans I.hb⟩, ⟨mid, I.b, I.ha.trans h1.le, h2, I.hb⟩)

lemma splitSeg_disjoint (I : ClopenSeg) :
    Disjoint (splitSeg I).1.toSet (splitSeg I).2.toSet := by
  rw [Set.disjoint_left]
  intro z hz1 hz2
  have h1 : 0 < (I.a + I.b) / 2 := I.ha.trans_lt (by linarith [I.hab])
  have h2 : (I.a + I.b) / 2 < 1 := (by linarith [I.hab] : (I.a + I.b) / 2 < I.b).trans_le I.hb
  have hle : z ≤ DoubleArrow.mkLeft ⟨(I.a + I.b) / 2, h1, h2.le⟩ := hz1.2
  have hge : DoubleArrow.mkRight ⟨(I.a + I.b) / 2, h1.le, h2⟩ ≤ z := hz2.1
  have hlt : DoubleArrow.mkLeft ⟨(I.a + I.b) / 2, h1, h2.le⟩ <
      DoubleArrow.mkRight ⟨(I.a + I.b) / 2, h1.le, h2⟩ :=
    DoubleArrow.lt_iff.mpr (.inr ⟨rfl, Bool.false_lt_true⟩)
  exact lt_irrefl _ (hlt.trans_le (hge.trans hle))

lemma splitSeg_union (I : ClopenSeg) :
    (splitSeg I).1.toSet ∪ (splitSeg I).2.toSet = I.toSet := by
  ext z
  simp only [Set.mem_union, ClopenSeg.toSet, splitSeg, DoubleArrow.clopenInterval_def, Set.mem_Icc]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · refine ⟨h1, h2.trans (DoubleArrow.le_iff.mpr (.inl ?_))⟩
      change (I.a + I.b) / 2 < I.b; linarith [I.hab]
    · refine ⟨(DoubleArrow.le_iff.mpr (.inl ?_)).trans h1, h2⟩
      change I.a < (I.a + I.b) / 2; linarith [I.hab]
  · rintro ⟨h1, h2⟩
    rcases lt_or_ge (z.pi : ℝ) ((I.a + I.b) / 2) with hlt | hge
    · exact Or.inl ⟨h1, DoubleArrow.le_iff.mpr (.inl hlt)⟩
    · rcases eq_or_lt_of_le hge with heq | hgt
      · cases hs : z.side
        · exact Or.inl ⟨h1, DoubleArrow.le_iff.mpr (.inr ⟨Subtype.ext heq.symm, by simp [hs]⟩)⟩
        · exact Or.inr ⟨DoubleArrow.le_iff.mpr (.inr ⟨Subtype.ext heq, by simp [hs]⟩), h2⟩
      · exact Or.inr ⟨DoubleArrow.le_iff.mpr (.inl hgt), h2⟩

/-- Bisection of a basic clopen box $B \subseteq {}^m\mathbb{A}$ ($m \ge 1$) along its zeroth
coordinate into two disjoint basic clopen sub-boxes covering $B$. -/
noncomputable def splitBox {m : ℕ} (hm : 1 ≤ m) (B : ClopenBox m) :
    ClopenBox m × ClopenBox m :=
  let i₀ : Fin m := ⟨0, hm⟩
  (Function.update B i₀ (splitSeg (B i₀)).1, Function.update B i₀ (splitSeg (B i₀)).2)

lemma splitBox_disjoint {m : ℕ} (hm : 1 ≤ m) (B : ClopenBox m) :
    Disjoint (splitBox hm B).1.toSet (splitBox hm B).2.toSet := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  let i₀ : Fin m := ⟨0, hm⟩
  have h1 : x i₀ ∈ (splitSeg (B i₀)).1.toSet := by
    simpa [splitBox, i₀] using hx1 i₀ trivial
  have h2 : x i₀ ∈ (splitSeg (B i₀)).2.toSet := by
    simpa [splitBox, i₀] using hx2 i₀ trivial
  exact Set.disjoint_left.mp (splitSeg_disjoint (B i₀)) h1 h2

lemma splitBox_union {m : ℕ} (hm : 1 ≤ m) (B : ClopenBox m) :
    (splitBox hm B).1.toSet ∪ (splitBox hm B).2.toSet = B.toSet := by
  ext x
  let i₀ : Fin m := ⟨0, hm⟩
  simp only [Set.mem_union, ClopenBox.toSet, Set.mem_pi, Set.mem_univ, forall_true_left, splitBox]
  constructor
  · rintro (h1 | h2) j
    · by_cases hji : j = i₀
      · rw [hji]
        have hj := h1 i₀
        dsimp only [i₀] at hj
        simp only [Function.update_self] at hj
        exact splitSeg_union (B i₀) ▸ Or.inl hj
      · dsimp only [i₀] at hji
        simpa [Function.update_of_ne hji] using h1 j
    · by_cases hji : j = i₀
      · rw [hji]
        have hj := h2 i₀
        dsimp only [i₀] at hj
        simp only [Function.update_self] at hj
        exact splitSeg_union (B i₀) ▸ Or.inr hj
      · dsimp only [i₀] at hji
        simpa [Function.update_of_ne hji] using h2 j
  · intro hx
    have hi₀ : x i₀ ∈ (splitSeg (B i₀)).1.toSet ∪ (splitSeg (B i₀)).2.toSet := by
      rw [splitSeg_union]; exact hx i₀
    rcases hi₀ with h1 | h2
    · refine Or.inl fun j ↦ ?_
      by_cases hji : j = i₀
      · subst hji; dsimp only [i₀]; simpa using h1
      · dsimp only [i₀] at hji; simpa [Function.update_of_ne hji] using hx j
    · refine Or.inr fun j ↦ ?_
      by_cases hji : j = i₀
      · subst hji; dsimp only [i₀]; simpa using h2
      · dsimp only [i₀] at hji; simpa [Function.update_of_ne hji] using hx j

lemma splitSeg_fst_a (I : ClopenSeg) : (splitSeg I).1.a = I.a := by simp [splitSeg]

lemma splitSeg_fst_b (I : ClopenSeg) : (splitSeg I).1.b = (I.a + I.b) / 2 := by simp [splitSeg]

lemma splitSeg_snd_a (I : ClopenSeg) : (splitSeg I).2.a = (I.a + I.b) / 2 := by simp [splitSeg]

lemma splitSeg_snd_b (I : ClopenSeg) : (splitSeg I).2.b = I.b := by simp [splitSeg]

lemma splitBox_fst_apply {m : ℕ} (hm : 1 ≤ m) (B : ClopenBox m) :
    (splitBox hm B).1 ⟨0, hm⟩ = (splitSeg (B ⟨0, hm⟩)).1 := by
  simp [splitBox]

lemma splitBox_snd_apply {m : ℕ} (hm : 1 ≤ m) (B : ClopenBox m) :
    (splitBox hm B).2 ⟨0, hm⟩ = (splitSeg (B ⟨0, hm⟩)).2 := by
  simp [splitBox]

/-- No continuous map from the product of two nonempty clopen intervals of $\mathbb{A}$ into
$\mathbb{A}$ can be injective (because $\mathbb{A} \times \mathbb{A}$ contains an uncountable
discrete anti-diagonal subspace whereas $\mathbb{A}$ has a countable basis of clopen
intervals). -/
lemma not_continuous_injective_prod_doubleArrow (I₀ I₁ : ClopenSeg)
    (Φ : DoubleArrow × DoubleArrow → DoubleArrow)
    (hcont : ContinuousOn Φ (I₀.toSet ×ˢ I₁.toSet))
    (hinj : Set.InjOn Φ (I₀.toSet ×ˢ I₁.toSet)) : False := by
  have hba₀ : 0 < I₀.b - I₀.a := sub_pos.mpr I₀.hab
  have hba₁ : 0 < I₁.b - I₁.a := sub_pos.mpr I₁.hab
  let s₀ : Set.Ioo (0 : ℝ) 1 → ℝ := fun t ↦ I₀.a + t.1 * (I₀.b - I₀.a)
  let s₁ : Set.Ioo (0 : ℝ) 1 → ℝ := fun t ↦ I₁.a + (1 - t.1) * (I₁.b - I₁.a)
  have hs₀_gt : ∀ t : Set.Ioo (0 : ℝ) 1, I₀.a < s₀ t := fun t ↦ by
    simp only [s₀]; nlinarith [t.2.1]
  have hs₀_lt : ∀ t : Set.Ioo (0 : ℝ) 1, s₀ t < I₀.b := fun t ↦ by
    simp only [s₀]; nlinarith [t.2.2]
  have hs₁_gt : ∀ t : Set.Ioo (0 : ℝ) 1, I₁.a < s₁ t := fun t ↦ by
    simp only [s₁]; nlinarith [t.2.2]
  have hs₁_lt : ∀ t : Set.Ioo (0 : ℝ) 1, s₁ t < I₁.b := fun t ↦ by
    simp only [s₁]; nlinarith [t.2.1]
  let z : Set.Ioo (0 : ℝ) 1 → DoubleArrow × DoubleArrow := fun t ↦
    (DoubleArrow.mkLeft ⟨s₀ t, I₀.ha.trans_lt (hs₀_gt t), (hs₀_lt t).le.trans I₀.hb⟩,
     DoubleArrow.mkLeft ⟨s₁ t, I₁.ha.trans_lt (hs₁_gt t), (hs₁_lt t).le.trans I₁.hb⟩)
  have hz_mem : ∀ t : Set.Ioo (0 : ℝ) 1, z t ∈ I₀.toSet ×ˢ I₁.toSet := fun t ↦
    ⟨⟨DoubleArrow.le_iff.mpr (.inl (hs₀_gt t)), DoubleArrow.le_iff.mpr (.inl (hs₀_lt t))⟩,
     ⟨DoubleArrow.le_iff.mpr (.inl (hs₁_gt t)), DoubleArrow.le_iff.mpr (.inl (hs₁_lt t))⟩⟩
  let U : Set.Ioo (0 : ℝ) 1 → Set (DoubleArrow × DoubleArrow) := fun t ↦
    Set.Iic (z t).1 ×ˢ Set.Iic (z t).2
  have hU_open : ∀ t : Set.Ioo (0 : ℝ) 1, IsOpen (U t) := fun t ↦
    (DoubleArrow.isClopen_Iic_false _).2.prod (DoubleArrow.isClopen_Iic_false _).2
  have hz_in_U : ∀ t : Set.Ioo (0 : ℝ) 1, z t ∈ U t := fun t ↦
    ⟨le_rfl (a := (z t).1), le_rfl (a := (z t).2)⟩
  have hz_unique : ∀ t t' : Set.Ioo (0 : ℝ) 1, z t' ∈ U t → t' = t := by
    intro t t' hmem
    have h1 : s₀ t' ≤ s₀ t := by
      rcases DoubleArrow.le_iff.mp hmem.1 with h | ⟨heq, _⟩
      · exact (show s₀ t' < s₀ t from h).le
      · exact (congrArg Subtype.val heq).le
    have h2 : s₁ t' ≤ s₁ t := by
      rcases DoubleArrow.le_iff.mp hmem.2 with h | ⟨heq, _⟩
      · exact (show s₁ t' < s₁ t from h).le
      · exact (congrArg Subtype.val heq).le
    have ht1 : t'.1 ≤ t.1 := by
      simp only [s₀] at h1; nlinarith
    have ht2 : t.1 ≤ t'.1 := by
      simp only [s₁] at h2; nlinarith
    exact Subtype.ext (le_antisymm ht1 ht2)
  let K : Set (DoubleArrow × DoubleArrow) := I₀.toSet ×ˢ I₁.toSet
  have hK_comp : IsCompact K :=
    I₀.isClopen.isClosed.isCompact.prod I₁.isClopen.isClosed.isCompact
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  let φ : K → DoubleArrow := fun p ↦ Φ p.1
  have hφ_cont : Continuous φ := hcont.domRestrict
  have hφ_inj : Function.Injective φ := fun p q hpq ↦ Subtype.ext (hinj p.2 q.2 hpq)
  have hφ_ind : Topology.IsInducing φ := (hφ_cont.isClosedEmbedding hφ_inj).isInducing
  have hex_idx : ∀ t : Set.Ioo (0 : ℝ) 1, ∃ idx : ℚ ⊕ ℚ,
      (∀ q : ℚ, idx = Sum.inl q →
        ∃ (hq : (0 : ℝ) ≤ q) (hqt : (q : ℝ) < (Φ (z t)).pi),
          ∀ t' : Set.Ioo (0 : ℝ) 1,
            Φ (z t') ∈ Set.Icc (DoubleArrow.mkRight ⟨q, hq, hqt.trans_le (Φ (z t)).pi.2.2⟩)
              (Φ (z t)) → t' = t) ∧
      (∀ r : ℚ, idx = Sum.inr r →
        ∃ (htr : ((Φ (z t)).pi : ℝ) < r) (hr : (r : ℝ) ≤ 1),
          ∀ t' : Set.Ioo (0 : ℝ) 1,
            Φ (z t') ∈ Set.Icc (Φ (z t))
              (DoubleArrow.mkLeft ⟨r, (Φ (z t)).pi.2.1.trans_lt htr, hr⟩) → t' = t) := by
    intro t
    have hopenK : IsOpen {p : K | p.1 ∈ U t} := (hU_open t).preimage continuous_subtype_val
    rw [hφ_ind.isOpen_iff] at hopenK
    obtain ⟨W, hW_open, hW_eq⟩ := hopenK
    have hzW : Φ (z t) ∈ W := by
      have : (⟨z t, hz_mem t⟩ : K) ∈ φ ⁻¹' W := by rw [hW_eq]; exact hz_in_U t
      exact this
    rcases DoubleArrow.eq_mkLeft_or_mkRight (Φ (z t)) with ⟨s, hs⟩ | ⟨s, hs⟩
    · have hbot : DoubleArrow.mkLeft s ≠ ⊥ := by
        intro h
        have hside : (DoubleArrow.mkLeft s).side = (⊥ : DoubleArrow).side :=
          congrArg DoubleArrow.side h
        rw [DoubleArrow.side_mkLeft, DoubleArrow.bot_eq_mkRight, DoubleArrow.side_mkRight] at hside
        cases hside
      obtain ⟨u, hup, huW⟩ :=
        exists_Ioc_subset_of_mem_nhds (hW_open.mem_nhds (hs ▸ hzW))
          ⟨⊥, bot_lt_iff_ne_bot.mpr hbot⟩
      have hupi : (u.pi : ℝ) < s.1 := by
        rcases DoubleArrow.lt_iff.mp hup with hlt | ⟨_, hside⟩
        · exact hlt
        · rw [DoubleArrow.side_mkLeft] at hside
          cases hsu : u.side <;> rw [hsu] at hside <;> cases hside
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (max_lt hupi (show (0 : ℝ) < s.1 from s.2.1))
      have hq0 : (0 : ℝ) ≤ q := (le_max_right (u.pi : ℝ) (0 : ℝ)).trans hq1.le
      refine ⟨Sum.inl q, (fun q' hqq' ↦ ?_), (fun r hqr ↦ by cases hqr)⟩
      cases hqq'
      have hqt : (q : ℝ) < (Φ (z t)).pi := by rw [hs]; exact hq2
      refine ⟨hq0, hqt, fun t' hmem ↦ ?_⟩
      have hw_Ioc : Φ (z t') ∈ Set.Ioc u (DoubleArrow.mkLeft s) := by
        refine ⟨lt_of_lt_of_le (DoubleArrow.lt_iff.mpr (.inl (Subtype.coe_lt_coe.mp ?_))) hmem.1,
          hs ▸ hmem.2⟩
        change (u.pi : ℝ) < (q : ℝ)
        exact (le_max_left (u.pi : ℝ) (0 : ℝ)).trans_lt hq1
      have hmemK : (⟨z t', hz_mem t'⟩ : K) ∈ φ ⁻¹' W := huW hw_Ioc
      rw [hW_eq] at hmemK
      exact hz_unique t t' hmemK
    · have htop : DoubleArrow.mkRight s ≠ ⊤ := by
        intro h
        have hside : (DoubleArrow.mkRight s).side = (⊤ : DoubleArrow).side :=
          congrArg DoubleArrow.side h
        rw [DoubleArrow.side_mkRight, DoubleArrow.top_eq_mkLeft, DoubleArrow.side_mkLeft] at hside
        cases hside
      obtain ⟨v, hpv, hvW⟩ :=
        exists_Ico_subset_of_mem_nhds (hW_open.mem_nhds (hs ▸ hzW))
          ⟨⊤, lt_top_iff_ne_top.mpr htop⟩
      have hpvi : s.1 < (v.pi : ℝ) := by
        rcases DoubleArrow.lt_iff.mp hpv with hlt | ⟨_, hside⟩
        · exact hlt
        · rw [DoubleArrow.side_mkRight] at hside
          cases hsv : v.side <;> rw [hsv] at hside <;> cases hside
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (lt_min hpvi (show s.1 < (1 : ℝ) from s.2.2))
      have hr1' : (r : ℝ) ≤ 1 := hr2.le.trans (min_le_right (v.pi : ℝ) (1 : ℝ))
      refine ⟨Sum.inr r, (fun q hqr ↦ by cases hqr), (fun r' hrr' ↦ ?_)⟩
      cases hrr'
      have htr : ((Φ (z t)).pi : ℝ) < r := by rw [hs]; exact hr1
      refine ⟨htr, hr1', fun t' hmem ↦ ?_⟩
      have hw_Ico : Φ (z t') ∈ Set.Ico (DoubleArrow.mkRight s) v := by
        refine ⟨hs ▸ hmem.1,
          lt_of_le_of_lt hmem.2 (DoubleArrow.lt_iff.mpr (.inl (Subtype.coe_lt_coe.mp ?_)))⟩
        change (r : ℝ) < (v.pi : ℝ)
        exact hr2.trans_le (min_le_left (v.pi : ℝ) (1 : ℝ))
      have hmemK : (⟨z t', hz_mem t'⟩ : K) ∈ φ ⁻¹' W := hvW hw_Ico
      rw [hW_eq] at hmemK
      exact hz_unique t t' hmemK
  choose idx hidx_l hidx_r using hex_idx
  have hidx_inj : Function.Injective idx := by
    intro t₁ t₂ heq
    cases h1 : idx t₁ with
    | inl q =>
      have h2 : idx t₂ = Sum.inl q := heq.symm.trans h1
      obtain ⟨hq₁, hqt₁, hun₁⟩ := hidx_l t₁ q h1
      obtain ⟨hq₂, hqt₂, hun₂⟩ := hidx_l t₂ q h2
      rcases le_total (Φ (z t₁)) (Φ (z t₂)) with hle | hle
      · exact hun₂ t₁ ⟨DoubleArrow.le_iff.mpr (.inl (Subtype.coe_lt_coe.mp
          (show ((DoubleArrow.mkRight ⟨q, hq₂, hqt₂.trans_le (Φ (z t₂)).pi.2.2⟩).pi : ℝ) <
            ((Φ (z t₁)).pi : ℝ) from hqt₁))), hle⟩
      · exact (hun₁ t₂ ⟨DoubleArrow.le_iff.mpr (.inl (Subtype.coe_lt_coe.mp
          (show ((DoubleArrow.mkRight ⟨q, hq₁, hqt₁.trans_le (Φ (z t₁)).pi.2.2⟩).pi : ℝ) <
            ((Φ (z t₂)).pi : ℝ) from hqt₂))), hle⟩).symm
    | inr r =>
      have h2 : idx t₂ = Sum.inr r := heq.symm.trans h1
      obtain ⟨htr₁, hr₁, hun₁⟩ := hidx_r t₁ r h1
      obtain ⟨htr₂, hr₂, hun₂⟩ := hidx_r t₂ r h2
      rcases le_total (Φ (z t₁)) (Φ (z t₂)) with hle | hle
      · exact (hun₁ t₂ ⟨hle, DoubleArrow.le_iff.mpr (.inl (Subtype.coe_lt_coe.mp
          (show ((Φ (z t₂)).pi : ℝ) <
            ((DoubleArrow.mkLeft ⟨r, (Φ (z t₁)).pi.2.1.trans_lt htr₁, hr₁⟩).pi : ℝ) from
            htr₂)))⟩).symm
      · exact hun₂ t₁ ⟨hle, DoubleArrow.le_iff.mpr (.inl (Subtype.coe_lt_coe.mp
          (show ((Φ (z t₁)).pi : ℝ) <
            ((DoubleArrow.mkLeft ⟨r, (Φ (z t₂)).pi.2.1.trans_lt htr₂, hr₂⟩).pi : ℝ) from
            htr₁)))⟩
  have hcnt_Ioo : (Set.Ioo (0 : ℝ) 1).Countable :=
    (Function.Injective.countable hidx_inj).to_set
  exact not_countable_Ioo_real zero_lt_one hcnt_Ioo

/-- If $x' < x$ lie in a nonempty clopen interval $I \subseteq \mathbb{A}$ with no point of $I$
strictly between them, then $x$ must be a right-hand point ($x.\mathrm{side} = \mathrm{true}$). -/
lemma side_true_of_no_between_in_clopenInterval {I : ClopenSeg} {x' x : DoubleArrow}
    (hx' : x' ∈ I.toSet) (hx : x ∈ I.toSet) (hlt : x' < x)
    (hnobetween : ∀ u ∈ I.toSet, ¬ (x' < u ∧ u < x)) : x.side = true := by
  by_contra hside
  have hfalse : x.side = false := Bool.eq_false_iff.mpr hside
  have hxpi_gt : (x'.pi : ℝ) < (x.pi : ℝ) := by
    rcases DoubleArrow.lt_iff.mp hlt with h1 | ⟨_, hs⟩
    · exact h1
    · rw [hfalse] at hs
      cases hx's : x'.side <;> rw [hx's] at hs <;> cases hs
  have ha_lt : I.a < (x.pi : ℝ) := by
    have ha_le : I.a ≤ (x'.pi : ℝ) := by
      rcases DoubleArrow.le_iff.mp hx'.1 with h1 | ⟨heq, _⟩
      · exact (show I.a < (x'.pi : ℝ) from h1).le
      · exact (congrArg Subtype.val heq).le
    exact ha_le.trans_lt hxpi_gt
  let mid : ℝ := (max I.a (x'.pi : ℝ) + (x.pi : ℝ)) / 2
  have hmid_gt_a : I.a < mid := by
    simp only [mid]; linarith [le_max_left I.a (x'.pi : ℝ), max_lt ha_lt hxpi_gt]
  have hmid_gt_x' : (x'.pi : ℝ) < mid := by
    simp only [mid]; linarith [le_max_right I.a (x'.pi : ℝ), max_lt ha_lt hxpi_gt]
  have hmid_lt_x : mid < (x.pi : ℝ) := by
    simp only [mid]; linarith [max_lt ha_lt hxpi_gt]
  let u := DoubleArrow.mkLeft ⟨mid, I.ha.trans_lt hmid_gt_a, hmid_lt_x.le.trans x.pi.2.2⟩
  have huI : u ∈ I.toSet :=
    ⟨DoubleArrow.le_iff.mpr (.inl hmid_gt_a),
     DoubleArrow.le_iff.mpr (.inl (hmid_lt_x.trans_le (by
       rcases DoubleArrow.le_iff.mp hx.2 with h1 | ⟨heq, _⟩
       · exact (show (x.pi : ℝ) < I.b from h1).le
       · exact (congrArg Subtype.val heq).le)))⟩
  exact hnobetween u huI
    ⟨DoubleArrow.lt_iff.mpr (.inl hmid_gt_x'), DoubleArrow.lt_iff.mpr (.inl hmid_lt_x)⟩

/-- If $K \subseteq \mathbb{A}$ is a nonempty clopen subset such that every point strictly between
the minimum and maximum of $K$ belongs to $K$, then $K$ is a nonempty clopen interval. -/
lemma clopen_ordConnected_eq_clopenInterval {K : Set DoubleArrow}
    (hclopen : IsClopen K) (hne : K.Nonempty)
    (hconv : ∀ y₁ ∈ K, ∀ y₂ ∈ K, ∀ y, y₁ < y → y < y₂ → y ∈ K) :
    ∃ (u v : ℝ) (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1),
      K = DoubleArrow.clopenInterval u v hu huv hv := by
  have hcomp : IsCompact K := hclopen.1.isCompact
  obtain ⟨ymin, hyminK, hymin⟩ := hcomp.exists_isMinOn hne continuousOn_id
  obtain ⟨ymax, hymaxK, hymax⟩ := hcomp.exists_isMaxOn hne continuousOn_id
  have hymin_side : ymin.side = true := by
    by_contra hns
    have hfalse : ymin.side = false := Bool.eq_false_iff.mpr hns
    obtain ⟨q, r, hq, hqr, hr, hyminI, hIK⟩ :=
      exists_rat_clopenInterval_mem_subset hclopen.2 hyminK
    have hqa : (q : ℝ) < (ymin.pi : ℝ) := by
      rcases DoubleArrow.le_iff.mp hyminI.1 with h1 | ⟨_, hs⟩
      · exact h1
      · rw [DoubleArrow.side_mkRight, hfalse] at hs; exact absurd hs (by decide)
    let z := DoubleArrow.mkRight ⟨q, hq, hqr.trans_le hr⟩
    have hzK : z ∈ K := hIK (Set.left_mem_Icc.mpr (DoubleArrow.mkRight_lt_mkLeft hq hqr hr).le)
    exact not_lt_of_ge (hymin hzK) (DoubleArrow.lt_iff.mpr (.inl (Subtype.coe_lt_coe.mp
      (show ((DoubleArrow.mkRight ⟨q, hq, hqr.trans_le hr⟩).pi : ℝ) < (ymin.pi : ℝ) from hqa))))
  have hymax_side : ymax.side = false := by
    by_contra hns
    have htrue : ymax.side = true := by
      cases hys : ymax.side
      · exact absurd hys hns
      · rfl
    obtain ⟨q, r, hq, hqr, hr, hymaxI, hIK⟩ :=
      exists_rat_clopenInterval_mem_subset hclopen.2 hymaxK
    have hrb : (ymax.pi : ℝ) < (r : ℝ) := by
      rcases DoubleArrow.le_iff.mp hymaxI.2 with h1 | ⟨_, hs⟩
      · exact h1
      · rw [DoubleArrow.side_mkLeft, htrue] at hs; exact absurd hs (by decide)
    let z := DoubleArrow.mkLeft ⟨r, hq.trans_lt hqr, hr⟩
    have hzK : z ∈ K := hIK (Set.right_mem_Icc.mpr (DoubleArrow.mkRight_lt_mkLeft hq hqr hr).le)
    exact not_lt_of_ge (hymax hzK) (DoubleArrow.lt_iff.mpr (.inl (Subtype.coe_lt_coe.mp
      (show (ymax.pi : ℝ) < ((DoubleArrow.mkLeft ⟨r, hq.trans_lt hqr, hr⟩).pi : ℝ) from hrb))))
  have hymin_lt1 : (ymin.pi : ℝ) < 1 := by
    rcases DoubleArrow.eq_mkLeft_or_mkRight ymin with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · simp at hymin_side
    · exact t.2.2
  have hymax_pos : 0 < (ymax.pi : ℝ) := by
    rcases DoubleArrow.eq_mkLeft_or_mkRight ymax with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact t.2.1
    · simp at hymax_side
  have hymin_eq : ymin = DoubleArrow.mkRight ⟨ymin.pi, ymin.pi.2.1, hymin_lt1⟩ :=
    DoubleArrow.ext_pi_side rfl hymin_side
  have hymax_eq : ymax = DoubleArrow.mkLeft ⟨ymax.pi, hymax_pos, ymax.pi.2.2⟩ :=
    DoubleArrow.ext_pi_side rfl hymax_side
  have hle : ymin ≤ ymax := hymin hymaxK
  have huv : (ymin.pi : ℝ) < (ymax.pi : ℝ) := by
    rw [hymin_eq, hymax_eq] at hle
    rcases DoubleArrow.le_iff.mp hle with h1 | ⟨_, hs⟩
    · exact h1
    · rw [DoubleArrow.side_mkRight, DoubleArrow.side_mkLeft] at hs; exact absurd hs (by decide)
  refine ⟨ymin.pi, ymax.pi, ymin.pi.2.1, huv, ymax.pi.2.2, ?_⟩
  ext y
  simp only [DoubleArrow.clopenInterval_def, Set.mem_Icc]
  rw [← hymin_eq, ← hymax_eq]
  refine ⟨fun hyK ↦ ⟨hymin hyK, hymax hyK⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  rcases eq_or_lt_of_le h1 with rfl | hlt1
  · exact hyminK
  · rcases eq_or_lt_of_le h2 with rfl | hlt2
    · exact hymaxK
    · exact hconv ymin hyminK ymax hymaxK y hlt1 hlt2

/-- On a clopen box $V \subseteq {}^m\mathbb{A}$, if $h : {}^m\mathbb{A} \simeqₜ {}^m\mathbb{A}$
decomposes as $h(x)(\sigma(j)) = f_j(x(j))$ on $V$ and each image $f_j''[V_j]$ is order-convex,
then each image $f_j''[V_j]$ is a nonempty clopen interval. -/
lemma factor_images_clopenInterval {m : ℕ}
    (h : (Fin m → DoubleArrow) ≃ₜ (Fin m → DoubleArrow))
    (V : ClopenBox m) (σ : Equiv.Perm (Fin m)) (f : Fin m → DoubleArrow → DoubleArrow)
    (hdecomp : ∀ x ∈ V.toSet, ∀ j, h x (σ j) = f j (x j))
    (hconv : ∀ j, ∀ y₁ ∈ f j '' (V j).toSet, ∀ y₂ ∈ f j '' (V j).toSet,
      ∀ y, y₁ < y → y < y₂ → y ∈ f j '' (V j).toSet) :
    ∃ (u v : Fin m → ℝ) (hu : ∀ j, 0 ≤ u j) (huv : ∀ j, u j < v j) (hv : ∀ j, v j ≤ 1),
      ∀ j, f j '' (V j).toSet = DoubleArrow.clopenInterval (u j) (v j) (hu j) (huv j) (hv j) := by
  obtain ⟨x₀, hx₀V⟩ := V.nonempty
  have himg_eq : h '' V.toSet =
      Set.pi Set.univ (fun k ↦ f (σ.symm k) '' (V (σ.symm k)).toSet) := by
    ext y
    simp only [Set.mem_image, Set.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · rintro ⟨x, hxV, rfl⟩ k
      refine ⟨x (σ.symm k), hxV (σ.symm k) trivial, ?_⟩
      simpa using (hdecomp x hxV (σ.symm k)).symm
    · intro hy
      choose g hgV hgf using hy
      refine ⟨fun j ↦ g (σ j), fun j _ ↦ by simpa using hgV (σ j), ?_⟩
      funext k
      have h1 := hdecomp (fun j ↦ g (σ j)) (fun j _ ↦ by simpa using hgV (σ j)) (σ.symm k)
      simpa [hgf k] using h1
  have himg_clopen : IsClopen (h '' V.toSet) :=
    ⟨h.isClosedMap _ V.isClopen.1, h.isOpenMap _ V.isClopen.2⟩
  have hfactor : ∀ j : Fin m, ∃ (u v : ℝ) (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1),
      f j '' (V j).toSet = DoubleArrow.clopenInterval u v hu huv hv := by
    intro j
    let emb : DoubleArrow → (Fin m → DoubleArrow) := Function.update (h x₀) (σ j)
    have hemb_cont : Continuous emb := continuous_pi fun k ↦ by
      by_cases hkj : k = σ j
      · subst hkj; simpa [emb] using continuous_id'
      · simpa [emb, Function.update_of_ne hkj] using continuous_const
    have hpre_eq : emb ⁻¹' (h '' V.toSet) = f j '' (V j).toSet := by
      ext p
      rw [Set.mem_preimage, himg_eq]
      simp only [Set.mem_pi, Set.mem_univ, forall_true_left, emb]
      constructor
      · intro hp
        have hpj := hp (σ j)
        simpa using hpj
      · intro hp k
        by_cases hkj : k = σ j
        · subst hkj; simpa using hp
        · simp only [Function.update_of_ne hkj]
          refine ⟨x₀ (σ.symm k), hx₀V _ trivial, ?_⟩
          simpa using (hdecomp x₀ hx₀V (σ.symm k)).symm
    have hK_clopen : IsClopen (f j '' (V j).toSet) := by
      rw [← hpre_eq]
      exact ⟨himg_clopen.1.preimage hemb_cont, himg_clopen.2.preimage hemb_cont⟩
    have hK_ne : (f j '' (V j).toSet).Nonempty := ⟨f j (x₀ j), x₀ j, hx₀V j trivial, rfl⟩
    exact clopen_ordConnected_eq_clopenInterval hK_clopen hK_ne (hconv j)
  choose u v hu huv hv hf_eq using hfactor
  exact ⟨u, v, hu, huv, hv, hf_eq⟩

end Papers.arxiv_2208_00509
