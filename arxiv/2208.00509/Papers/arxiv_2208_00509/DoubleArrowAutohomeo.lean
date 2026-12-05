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
public import Papers.arxiv_2208_00509.DoubleArrowMonotone

import Papers.arxiv_2208_00509.ClopenBoxHelpers

/-!
# Good Clopen Intervals for Embeddings into ${}^m\mathbb{A}$ (`Lemma 2.5`)

This module proves `Lemma 2.5` (and its internal `Claim`) of `arXiv:2208.00509`:

- `claim_2_5_not_isGδ_of_two_injective`: if a continuous map $h : \mathbb{A} \to {}^m\mathbb{A}$
  has two distinct coordinates injective on a nonempty clopen interval $J$, then $h''[J]$ is not
  $G_\delta$ in ${}^m\mathbb{A}$.
- `lemma_2_5_exists_good_sequence`: every embedding $h : \mathbb{A} \to {}^m\mathbb{A}$ whose
  range is $G_\delta$ admits a pairwise disjoint sequence of good clopen intervals with dense
  union (`Lemma 2.5`).

## Source correspondence

- `main.tex` Section 2 (`lines 169–195`): `claim_2_5_not_isGδ_of_two_injective`,
  `lemma_2_5_exists_good_sequence`.

## Formalization Notes

None (minor coordinate-index notation typos in `main.tex` lines 177, 184–185 are noted in
`Papers/arxiv_2208_00509/README.md`).
-/

public section

namespace Papers.arxiv_2208_00509

open Filter Set Topology TopologicalSpace

private lemma mem_clopenInterval_of_strict_pi {a b s : ℝ} {ha : 0 ≤ a} {hab : a < b} {hb : b ≤ 1}
    (has : a < s) (hsb : s < b) (p : DoubleArrow) (hp : (p.pi : ℝ) = s) :
    p ∈ DoubleArrow.clopenInterval a b ha hab hb := by
  refine ⟨DoubleArrow.le_iff.mpr (.inl ?_), DoubleArrow.le_iff.mpr (.inl ?_)⟩
  · change a < (p.pi : ℝ); linarith
  · change (p.pi : ℝ) < b; linarith

/-! ### `Lemma 2.5`: Good Clopen Intervals for Embeddings with $G_\delta$ Range -/

section Lemma25

/-- Claim inside `Lemma 2.5` (`main.tex` lines 176–185): if a continuous map
$h : \mathbb{A} \to {}^m\mathbb{A}$ has two distinct coordinates injective on a nonempty clopen
interval $J \subseteq \mathbb{A}$, then $h''[J]$ is not a $G_\delta$ subset of ${}^m\mathbb{A}$. -/
theorem claim_2_5_not_isGδ_of_two_injective {m : ℕ}
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (h : DoubleArrow → (Fin m → DoubleArrow)) (hh : Continuous h)
    {j₀ j₁ : Fin m} (hj : j₀ ≠ j₁)
    (hinj₀ : Set.InjOn (fun x ↦ h x j₀) (DoubleArrow.clopenInterval a b ha hab hb))
    (hinj₁ : Set.InjOn (fun x ↦ h x j₁) (DoubleArrow.clopenInterval a b ha hab hb)) :
    ¬ IsGδ (h '' DoubleArrow.clopenInterval a b ha hab hb) := by
  intro hgδ
  set J := DoubleArrow.clopenInterval a b ha hab hb
  obtain ⟨U, hUopen, hUeq⟩ := isGδ_iff_eq_iInter_nat.mp hgδ
  have hXcomp : IsCompact (h '' J) :=
    (DoubleArrow.isClopen_clopenInterval ha hab hb).isClosed.isCompact.image hh
  have hpt : ∀ (n : ℕ) (x : Fin m → DoubleArrow), x ∈ h '' J →
      ∃ (lo hi : Fin m → ℝ)
        (hlo : ∀ j, 0 ≤ lo j) (hlohi : ∀ j, lo j < hi j) (hhi : ∀ j, hi j ≤ 1),
        x ∈ Set.pi Set.univ (fun j ↦ DoubleArrow.clopenInterval (lo j) (hi j)
          (hlo j) (hlohi j) (hhi j)) ∧
        Set.pi Set.univ (fun j ↦ DoubleArrow.clopenInterval (lo j) (hi j)
          (hlo j) (hlohi j) (hhi j)) ⊆ U n := by
    intro n x hx
    have hxU : x ∈ U n := (Set.mem_iInter.mp (hUeq ▸ hx)) n
    exact exists_clopenBox_mem_subset (hUopen n) hxU
  have hcover : ∀ n : ℕ, ∃ (F : Finset (Fin m → DoubleArrow))
      (lo hi : (Fin m → DoubleArrow) → Fin m → ℝ)
      (hlo : ∀ z j, 0 ≤ lo z j) (hlohi : ∀ z j, lo z j < hi z j) (hhi : ∀ z j, hi z j ≤ 1),
      (∀ z ∈ F, Set.pi Set.univ (fun j ↦ DoubleArrow.clopenInterval (lo z j) (hi z j)
        (hlo z j) (hlohi z j) (hhi z j)) ⊆ U n) ∧
      h '' J ⊆ ⋃ z ∈ F, Set.pi Set.univ fun j ↦ DoubleArrow.clopenInterval (lo z j) (hi z j)
        (hlo z j) (hlohi z j) (hhi z j) := by
    intro n
    classical
    have hall : ∀ z : Fin m → DoubleArrow, ∃ (lo hi : Fin m → ℝ)
        (hlo : ∀ j, 0 ≤ lo j) (hlohi : ∀ j, lo j < hi j) (hhi : ∀ j, hi j ≤ 1),
        (z ∈ h '' J → z ∈ Set.pi Set.univ (fun j ↦ DoubleArrow.clopenInterval (lo j) (hi j)
          (hlo j) (hlohi j) (hhi j)) ∧
        Set.pi Set.univ (fun j ↦ DoubleArrow.clopenInterval (lo j) (hi j)
          (hlo j) (hlohi j) (hhi j)) ⊆ U n) := by
      intro z
      by_cases hz : z ∈ h '' J
      · obtain ⟨lo, hi, hlo, hlohi, hhi, h1, h2⟩ := hpt n z hz
        exact ⟨lo, hi, hlo, hlohi, hhi, fun _ ↦ ⟨h1, h2⟩⟩
      · exact ⟨fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ le_rfl, fun _ ↦ zero_lt_one, fun _ ↦ le_rfl,
          fun h' ↦ absurd h' hz⟩
    choose lo hi hlo hlohi hhi hspec using hall
    let Box : (Fin m → DoubleArrow) → Set (Fin m → DoubleArrow) := fun z ↦
      Set.pi Set.univ fun j ↦
        DoubleArrow.clopenInterval (lo z j) (hi z j) (hlo z j) (hlohi z j) (hhi z j)
    have hBoxOpen : ∀ z ∈ h '' J, IsOpen (Box z) := fun z _ ↦
      isOpen_set_pi Set.finite_univ fun j _ ↦
        (DoubleArrow.isClopen_clopenInterval (hlo z j) (hlohi z j) (hhi z j)).2
    obtain ⟨Fset, hFJ, hFfin, hFcov⟩ := hXcomp.elim_finite_subcover_image hBoxOpen fun z hz ↦
      Set.mem_iUnion₂.mpr ⟨z, hz, (hspec z hz).1⟩
    let F : Finset (Fin m → DoubleArrow) := hFfin.toFinset
    refine ⟨F, lo, hi, hlo, hlohi, hhi,
      fun z hzF ↦ (hspec z (hFJ (hFfin.mem_toFinset.mp hzF))).2, fun x hx ↦ ?_⟩
    obtain ⟨z, hz, hxz⟩ := Set.mem_iUnion₂.mp (hFcov hx)
    exact Set.mem_iUnion₂.mpr ⟨z, hFfin.mem_toFinset.mpr hz, hxz⟩
  choose F lo hi hlo hlohi hhi hFU hFcov using hcover
  let A : Set ℝ := ({(0 : ℝ), 1} : Set ℝ) ∪
    ⋃ (n : ℕ), ⋃ z ∈ F n, ⋃ j ∈ ({j₀, j₁} : Finset (Fin m)), {lo n z j, hi n z j}
  have hA_cnt : A.Countable := by
    refine (Set.toFinite _).countable.union (Set.countable_iUnion fun n ↦ ?_)
    refine (F n).countable_toSet.biUnion fun z _ ↦ ?_
    refine ({j₀, j₁} : Finset (Fin m)).countable_toSet.biUnion fun j _ ↦ ?_
    exact (Set.toFinite _).countable
  let mkPt : Set.Ioo a b → DoubleArrow := fun t ↦
    DoubleArrow.mkLeft ⟨t.1, ha.trans_lt t.2.1, t.2.2.le.trans hb⟩
  have hmkPt_mem : ∀ t : Set.Ioo a b, mkPt t ∈ J := fun t ↦
    ⟨DoubleArrow.le_iff.mpr (.inl (show a < t.1 from t.2.1)),
     DoubleArrow.le_iff.mpr (.inl (show t.1 < b from t.2.2))⟩
  let φ : Set.Ioo a b → ℝ := fun t ↦ ((h (mkPt t) j₀).pi : ℝ)
  have hpre_cnt : {t : Set.Ioo a b | φ t ∈ A}.Countable := by
    have heq : {t : Set.Ioo a b | φ t ∈ A} = ⋃ r ∈ A, {t : Set.Ioo a b | φ t = r} := by
      ext t; simp
    rw [heq]
    refine hA_cnt.biUnion fun r _ ↦ Set.Finite.countable ?_
    have hinj_side : Function.Injective (fun t : {t : Set.Ioo a b | φ t = r} ↦
        (h (mkPt t.1) j₀).side) := by
      intro ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ hside
      have hpi : (h (mkPt t₁) j₀).pi = (h (mkPt t₂) j₀).pi := Subtype.ext (ht₁.trans ht₂.symm)
      have heq_da : h (mkPt t₁) j₀ = h (mkPt t₂) j₀ := DoubleArrow.ext_pi_side hpi hside
      have hpt_eq : mkPt t₁ = mkPt t₂ := hinj₀ (hmkPt_mem t₁) (hmkPt_mem t₂) heq_da
      ext
      exact congrArg (fun p : DoubleArrow ↦ (p.pi : ℝ)) hpt_eq
    exact Finite.of_injective _ hinj_side
  have hex_t : ∃ t : Set.Ioo a b, φ t ∉ A := by
    by_contra hall
    push Not at hall
    have huniv : ({t : Set.Ioo a b | φ t ∈ A} : Set (Set.Ioo a b)) = Set.univ := by
      ext t; exact ⟨fun _ ↦ trivial, fun _ ↦ hall t⟩
    rw [huniv] at hpre_cnt
    have hIoo_cnt : (Set.Ioo a b).Countable := Set.countable_univ_iff.mp hpre_cnt
    exact not_countable_Ioo_real hab hIoo_cnt
  obtain ⟨t, htA⟩ := hex_t
  set x := h (mkPt t)
  have hxJ : x ∈ h '' J := ⟨mkPt t, hmkPt_mem t, rfl⟩
  set s : ℝ := φ t
  have hs_ne0 : s ≠ 0 := fun h0 ↦ htA (Or.inl (Or.inl h0))
  have hs_ne1 : s ≠ 1 := fun h1 ↦ htA (Or.inl (Or.inr h1))
  have hs0 : 0 < s := lt_of_le_of_ne (x j₀).pi.2.1 hs_ne0.symm
  have hs1 : s < 1 := lt_of_le_of_ne (x j₀).pi.2.2 hs_ne1
  let y₀ : Fin m → DoubleArrow := Function.update x j₀ (DoubleArrow.mkLeft ⟨s, hs0, hs1.le⟩)
  let y₁ : Fin m → DoubleArrow := Function.update x j₀ (DoubleArrow.mkRight ⟨s, hs0.le, hs1⟩)
  have hy_ne : y₀ ≠ y₁ := by
    intro heq
    have hside : (y₀ j₀).side = (y₁ j₀).side := congrArg (fun z ↦ (z j₀).side) heq
    simp [y₀, y₁] at hside
  have hy_in_U : ∀ n : ℕ, y₀ ∈ U n ∧ y₁ ∈ U n := by
    intro n
    obtain ⟨z, hzF, hxz⟩ := Set.mem_iUnion₂.mp (hFcov n hxJ)
    have hxz₀ := hxz j₀ trivial
    have hlo_le : lo n z j₀ ≤ s := by
      rcases DoubleArrow.le_iff.mp hxz₀.1 with h | ⟨heq, _⟩
      · exact (show lo n z j₀ < s from h).le
      · exact (congrArg Subtype.val heq).le
    have hhi_ge : s ≤ hi n z j₀ := by
      rcases DoubleArrow.le_iff.mp hxz₀.2 with h | ⟨heq, _⟩
      · exact (show s < hi n z j₀ from h).le
      · exact (congrArg Subtype.val heq).le
    have hlo_ne : lo n z j₀ ≠ s := fun heq ↦
      htA (Or.inr (Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion₂.mpr ⟨z, hzF,
        Set.mem_iUnion₂.mpr ⟨j₀, by simp, Or.inl heq.symm⟩⟩⟩))
    have hhi_ne : hi n z j₀ ≠ s := fun heq ↦
      htA (Or.inr (Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion₂.mpr ⟨z, hzF,
        Set.mem_iUnion₂.mpr ⟨j₀, by simp, Or.inr heq.symm⟩⟩⟩))
    have hlo_lt : lo n z j₀ < s := lt_of_le_of_ne hlo_le hlo_ne
    have hhi_gt : s < hi n z j₀ := lt_of_le_of_ne hhi_ge hhi_ne.symm
    refine ⟨hFU n z hzF fun j _ ↦ ?_, hFU n z hzF fun j _ ↦ ?_⟩
    · by_cases hjj : j = j₀
      · subst hjj; simp only [y₀, Function.update_self]
        exact mem_clopenInterval_of_strict_pi hlo_lt hhi_gt _ rfl
      · simp only [y₀, Function.update_of_ne hjj]; exact hxz j trivial
    · by_cases hjj : j = j₀
      · subst hjj; simp only [y₁, Function.update_self]
        exact mem_clopenInterval_of_strict_pi hlo_lt hhi_gt _ rfl
      · simp only [y₁, Function.update_of_ne hjj]; exact hxz j trivial
  have hy₀_mem : y₀ ∈ h '' J := hUeq ▸ Set.mem_iInter.mpr fun n ↦ (hy_in_U n).1
  have hy₁_mem : y₁ ∈ h '' J := hUeq ▸ Set.mem_iInter.mpr fun n ↦ (hy_in_U n).2
  obtain ⟨w₀, hw₀J, hw₀⟩ := hy₀_mem
  obtain ⟨w₁, hw₁J, hw₁⟩ := hy₁_mem
  have hw_ne : w₀ ≠ w₁ := fun h_eq ↦ hy_ne (hw₀ ▸ hw₁ ▸ congrArg h h_eq)
  have hw_j₁ : h w₀ j₁ = h w₁ j₁ := by
    rw [hw₀, hw₁]
    simp [y₀, y₁, Function.update_of_ne hj.symm]
  exact hw_ne (hinj₁ hw₀J hw₁J hw_j₁)

private lemma exists_good_clopenInterval_subset {m : ℕ}
    (h : DoubleArrow → (Fin m → DoubleArrow)) (hembed : Topology.IsEmbedding h)
    (hgdelta : IsGδ (Set.range h))
    {a₀ b₀ : ℝ} (ha₀ : 0 ≤ a₀) (hab₀ : a₀ < b₀) (hb₀ : b₀ ≤ 1) :
    ∃ (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1),
      DoubleArrow.clopenInterval a b ha hab hb ⊆
        DoubleArrow.clopenInterval a₀ b₀ ha₀ hab₀ hb₀ ∧
      IsGood (DoubleArrow.clopenInterval a b ha hab hb) h := by
  have hstep : ∀ k ≤ m, ∃ (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1),
      DoubleArrow.clopenInterval a b ha hab hb ⊆
        DoubleArrow.clopenInterval a₀ b₀ ha₀ hab₀ hb₀ ∧
      ∀ j : Fin m, j.1 < k →
        (∃ c : DoubleArrow, ∀ x ∈ DoubleArrow.clopenInterval a b ha hab hb, h x j = c) ∨
        StrictMonoOn (fun x ↦ h x j) (DoubleArrow.clopenInterval a b ha hab hb) ∨
        StrictAntiOn (fun x ↦ h x j) (DoubleArrow.clopenInterval a b ha hab hb) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨a₀, b₀, ha₀, hab₀, hb₀, Subset.rfl, fun j hj ↦ by omega⟩
    | succ k ih =>
      intro hkm
      obtain ⟨a₁, b₁, ha₁, hab₁, hb₁, hsub₁, hprop₁⟩ := ih (Nat.le_of_succ_le hkm)
      let jk : Fin m := ⟨k, hkm⟩
      obtain ⟨a₂, b₂, ha₂, hab₂, hb₂, hsub₂, hprop₂⟩ :=
        exists_clopenInterval_const_or_strictMono (fun x ↦ h x jk)
          ((continuous_apply jk).comp hembed.continuous) ha₁ hab₁ hb₁
      refine ⟨a₂, b₂, ha₂, hab₂, hb₂, hsub₂.trans hsub₁, fun j hj ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
      · rcases hprop₁ j hlt with ⟨c, hc⟩ | hsm | hsa
        · exact Or.inl ⟨c, fun x hx ↦ hc x (hsub₂ hx)⟩
        · exact Or.inr (Or.inl (hsm.mono hsub₂))
        · exact Or.inr (Or.inr (hsa.mono hsub₂))
      · have hj_eq : j = jk := Fin.ext heq
        subst hj_eq
        exact hprop₂
  obtain ⟨a, b, ha, hab, hb, hsub, hcoord⟩ := hstep m le_rfl
  set J := DoubleArrow.clopenInterval a b ha hab hb
  have hex_nonconst : ∃ j₀ : Fin m,
      StrictMonoOn (fun x ↦ h x j₀) J ∨ StrictAntiOn (fun x ↦ h x j₀) J := by
    by_contra hall_const
    push Not at hall_const
    have hconst : ∀ j : Fin m, ∃ c : DoubleArrow, ∀ x ∈ J, h x j = c := fun j ↦
      (hcoord j j.2).resolve_right (not_or.mpr (hall_const j))
    choose c hc using hconst
    let pL := DoubleArrow.mkRight ⟨a, ha, hab.trans_le hb⟩
    let pR := DoubleArrow.mkLeft ⟨b, ha.trans_lt hab, hb⟩
    have hpL : pL ∈ J := Set.left_mem_Icc.mpr (DoubleArrow.mkRight_lt_mkLeft ha hab hb).le
    have hpR : pR ∈ J := Set.right_mem_Icc.mpr (DoubleArrow.mkRight_lt_mkLeft ha hab hb).le
    have heq_h : h pL = h pR := funext fun j ↦ (hc j pL hpL).trans (hc j pR hpR).symm
    exact (DoubleArrow.mkRight_lt_mkLeft ha hab hb).ne (hembed.injective heq_h)
  obtain ⟨j₀, hj₀⟩ := hex_nonconst
  have hinj₀ : Set.InjOn (fun x ↦ h x j₀) J :=
    hj₀.elim StrictMonoOn.injOn StrictAntiOn.injOn
  have hcl_embed : Topology.IsClosedEmbedding h :=
    hembed.continuous.isClosedEmbedding hembed.injective
  have hJ_gdelta : IsGδ (h '' J) := by
    have hJc_closed : IsClosed (h '' Jᶜ) :=
      hcl_embed.isClosedMap _ (DoubleArrow.isClopen_clopenInterval ha hab hb).2.isClosed_compl
    have heq_inter : h '' J = Set.range h ∩ (h '' Jᶜ)ᶜ := by
      ext y
      simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_range, Set.mem_compl_iff,
        Set.mem_compl_iff]
      constructor
      · rintro ⟨x, hxJ, rfl⟩
        exact ⟨⟨x, rfl⟩, fun ⟨x', hx'J, heq⟩ ↦ hx'J (hembed.injective heq ▸ hxJ)⟩
      · rintro ⟨⟨x, rfl⟩, hnot⟩
        refine ⟨x, ?_, rfl⟩
        by_contra hxJ
        exact hnot ⟨x, hxJ, rfl⟩
    rw [heq_inter]
    exact hgdelta.inter hJc_closed.isOpen_compl.isGδ
  refine ⟨a, b, ha, hab, hb, hsub, isGood_iff.mpr ⟨j₀, isGoodOn_iff.mpr ⟨hj₀, fun j₁ hj₁ ↦ ?_⟩⟩⟩
  rcases hcoord j₁ j₁.2 with hc | hsm | hsa
  · exact hc
  · exfalso
    exact claim_2_5_not_isGδ_of_two_injective ha hab hb h hembed.continuous hj₁.symm hinj₀
      hsm.injOn hJ_gdelta
  · exfalso
    exact claim_2_5_not_isGδ_of_two_injective ha hab hb h hembed.continuous hj₁.symm hinj₀
      hsa.injOn hJ_gdelta

/-- `Lemma 2.5` (`main.tex` lines 169–171): if $h : \mathbb{A} \to {}^m\mathbb{A}$ is an embedding
such that $h''[\mathbb{A}]$ is $G_\delta$ in ${}^m\mathbb{A}$, then there exists a pairwise
disjoint sequence $J_n$ ($n \in \mathbb{N}$) of nonempty clopen intervals such that
$\bigcup_{n \in \mathbb{N}} J_n$ is dense in $\mathbb{A}$ and each $J_n$ is good for $h$. -/
theorem lemma_2_5_exists_good_sequence {m : ℕ}
    (h : DoubleArrow → (Fin m → DoubleArrow)) (hembed : Topology.IsEmbedding h)
    (hgdelta : IsGδ (Set.range h)) :
    ∃ (a b : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (hab : ∀ n, a n < b n) (hb : ∀ n, b n ≤ 1),
      Pairwise (fun i j ↦ Disjoint
        (DoubleArrow.clopenInterval (a i) (b i) (ha i) (hab i) (hb i))
        (DoubleArrow.clopenInterval (a j) (b j) (ha j) (hab j) (hb j))) ∧
      Dense (⋃ n, DoubleArrow.clopenInterval (a n) (b n) (ha n) (hab n) (hb n)) ∧
      ∀ n, IsGood (DoubleArrow.clopenInterval (a n) (b n) (ha n) (hab n) (hb n)) h := by
  classical
  have isGood_mono : ∀ {I J : Set DoubleArrow}, J ⊆ I → IsGood I h → IsGood J h := by
    intro I J hJI hgood
    obtain ⟨j₀, hj₀_on⟩ := isGood_iff.mp hgood
    obtain ⟨hsm, hconst⟩ := isGoodOn_iff.mp hj₀_on
    exact isGood_iff.mpr ⟨j₀, isGoodOn_iff.mpr
      ⟨hsm.elim (fun h1 ↦ Or.inl (h1.mono hJI)) (fun h1 ↦ Or.inr (h1.mono hJI)),
        fun j hj ↦ let ⟨c, hc⟩ := hconst j hj; ⟨c, fun x hx ↦ hc x (hJI hx)⟩⟩⟩
  let rawOpt : ℚ × ℚ → Option ClopenSeg := fun qr ↦
    if hcond : ∃ (h0 : (0 : ℝ) ≤ qr.1) (h12 : (qr.1 : ℝ) < qr.2) (h2 : (qr.2 : ℝ) ≤ 1),
        IsGood (DoubleArrow.clopenInterval qr.1 qr.2 h0 h12 h2) h then
      some ⟨qr.1, qr.2, hcond.choose, hcond.choose_spec.choose,
        hcond.choose_spec.choose_spec.choose⟩
    else none
  obtain ⟨enumQR, henum_surj⟩ := exists_surjective_nat (ℚ × ℚ)
  let hex₀ := exists_good_clopenInterval_subset h hembed hgdelta le_rfl zero_lt_one le_rfl
  let seg₀ : ClopenSeg :=
    ⟨hex₀.choose, hex₀.choose_spec.choose, hex₀.choose_spec.choose_spec.choose,
     hex₀.choose_spec.choose_spec.choose_spec.choose,
     hex₀.choose_spec.choose_spec.choose_spec.choose_spec.choose⟩
  have hgood₀ : IsGood seg₀.toSet h :=
    hex₀.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2
  let stepList : ℕ → List ClopenSeg → List ClopenSeg := fun n prev ↦
    let next := match rawOpt (enumQR n) with
      | none => []
      | some I => diffSegList I prev
    if next.isEmpty then
      match prev.reverse with
      | [] => []
      | K :: Ks => Ks.reverse ++ [(splitSeg K).1, (splitSeg K).2]
    else
      prev ++ next
  let stableList : ℕ → List ClopenSeg := Nat.rec [seg₀] stepList
  have hstable_props : ∀ n : ℕ, n + 1 ≤ (stableList n).length ∧
      (stableList n).Pairwise (fun A B ↦ Disjoint A.toSet B.toSet) ∧
      (∀ I ∈ stableList n, IsGood I.toSet h) ∧
      (∀ k < n, ∀ I, rawOpt (enumQR k) = some I → I.toSet ⊆ ⋃ J ∈ stableList n, J.toSet) := by
    intro n
    induction n with
    | zero =>
      refine ⟨by dsimp [stableList]; omega, by dsimp [stableList]; simp, ?_, fun k hk ↦ by omega⟩
      intro I hI
      change I ∈ [seg₀] at hI
      rw [List.mem_singleton] at hI
      subst hI
      exact hgood₀
    | succ n ih =>
      obtain ⟨hlen, hpw, hgood, hcov⟩ := ih
      have hstep_def : stableList (n + 1) = stepList n (stableList n) := rfl
      rw [hstep_def]
      set prev := stableList n
      dsimp only [stepList]
      set next := match rawOpt (enumQR n) with
        | none => []
        | some I => diffSegList I prev
      by_cases hemp : next.isEmpty
      · simp only [hemp, ↓reduceIte]
        cases hrev : prev.reverse with
        | nil =>
          have hlen0 : prev.length = 0 := by simpa using congrArg List.length hrev
          omega
        | cons K Ks =>
          have hprev_eq : prev = Ks.reverse ++ [K] := by
            have := congrArg List.reverse hrev
            simpa using this
          have hlen_prev : prev.length = Ks.length + 1 := by simp [hprev_eq]
          rw [hprev_eq] at hpw hgood hcov
          refine ⟨by simp; omega, ?_, ?_, ?_⟩
          · obtain ⟨hpw_rev, _, hcross_K⟩ := List.pairwise_append.mp hpw
            refine List.pairwise_append.mpr ⟨hpw_rev, ?_, ?_⟩
            · refine List.pairwise_cons.mpr ⟨fun M hM ↦ ?_, List.pairwise_singleton _ _⟩
              rw [List.mem_singleton] at hM
              subst hM
              exact splitSeg_disjoint K
            · intro A hA B hB
              have hAK : Disjoint A.toSet K.toSet :=
                hcross_K A hA K (List.mem_singleton.mpr rfl)
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
              rcases hB with rfl | rfl
              · exact hAK.mono_right (splitSeg_union K ▸ Set.subset_union_left)
              · exact hAK.mono_right (splitSeg_union K ▸ Set.subset_union_right)
          · intro M hM
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hM
            have hKgood : IsGood K.toSet h := hgood K (by simp)
            rcases hM with hMKs | rfl | rfl
            · exact hgood M (List.mem_append_left _ hMKs)
            · exact isGood_mono (splitSeg_union K ▸ Set.subset_union_left) hKgood
            · exact isGood_mono (splitSeg_union K ▸ Set.subset_union_right) hKgood
          · have hunion_eq : (⋃ J ∈ Ks.reverse ++ [(splitSeg K).1, (splitSeg K).2], J.toSet) =
                ⋃ J ∈ Ks.reverse ++ [K], J.toSet := by
              ext z
              simp only [Set.mem_iUnion, exists_prop, List.mem_append, List.mem_reverse,
                List.mem_cons, List.not_mem_nil, or_false]
              constructor
              · rintro ⟨J, hJ | rfl | rfl, hz⟩
                · exact ⟨J, Or.inl hJ, hz⟩
                · exact ⟨K, Or.inr rfl, (splitSeg_union K).le (Or.inl hz)⟩
                · exact ⟨K, Or.inr rfl, (splitSeg_union K).le (Or.inr hz)⟩
              · rintro ⟨J, hJ | rfl, hz⟩
                · exact ⟨J, Or.inl hJ, hz⟩
                · rcases (splitSeg_union J).ge hz with hz1 | hz2
                  · exact ⟨(splitSeg J).1, Or.inr (Or.inl rfl), hz1⟩
                  · exact ⟨(splitSeg J).2, Or.inr (Or.inr rfl), hz2⟩
            rw [hunion_eq]
            intro k hk I hopt
            rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
            · exact hcov k hlt I hopt
            · have hnext_nil : next = [] := List.isEmpty_iff.mp hemp
              simp only [next, hopt] at hnext_nil
              intro z hzI
              by_cases hz_prev : z ∈ ⋃ J ∈ Ks.reverse ++ [K], J.toSet
              · exact hz_prev
              · simp only [Set.mem_iUnion, exists_prop, not_exists, not_and] at hz_prev
                have hz_prev' : ∀ J ∈ prev, z ∉ J.toSet := by
                  rw [hprev_eq]; exact hz_prev
                obtain ⟨L, hL, _⟩ := (diffSegList_mem_iff I prev z).mpr ⟨hzI, hz_prev'⟩
                rw [hnext_nil] at hL
                cases hL
      · simp only [hemp]
        have hnext_pw : next.Pairwise (fun A B ↦ Disjoint A.toSet B.toSet) := by
          simp only [next]
          cases rawOpt (enumQR n) with
          | none => simp
          | some I => exact diffSegList_pairwise_disjoint I prev
        have hnext_good : ∀ L ∈ next, IsGood L.toSet h := by
          simp only [next]
          cases hopt : rawOpt (enumQR n) with
          | none => simp
          | some I =>
            intro L hL
            have hIgood : IsGood I.toSet h := by
              simp only [rawOpt] at hopt
              split_ifs at hopt with hcond
              cases hopt
              exact hcond.choose_spec.choose_spec.choose_spec
            refine isGood_mono (fun z hzL ↦ ?_) hIgood
            exact ((diffSegList_mem_iff I prev z).mp ⟨L, hL, hzL⟩).1
        have hcross : ∀ A ∈ prev, ∀ B ∈ next, Disjoint A.toSet B.toSet := by
          intro A hA B hB
          rw [Set.disjoint_left]
          intro z hzA hzB
          simp only [next] at hB
          cases hopt : rawOpt (enumQR n) with
          | none => rw [hopt] at hB; cases hB
          | some I =>
            rw [hopt] at hB
            exact ((diffSegList_mem_iff I prev z).mp ⟨B, hB, hzB⟩).2 A hA hzA
        have hne_len : 1 ≤ next.length := by
          cases hnext : next with
          | nil => simp [hnext] at hemp
          | cons _ _ => simp
        refine ⟨by simp; omega, ?_, ?_, ?_⟩
        · exact List.pairwise_append.mpr ⟨hpw, hnext_pw, hcross⟩
        · intro L hL
          rcases List.mem_append.mp hL with h1 | h2
          · exact hgood L h1
          · exact hnext_good L h2
        · intro k hk I hopt z hzI
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
          · have hz := hcov k hlt I hopt hzI
            simp only [Set.mem_iUnion, exists_prop] at hz ⊢
            obtain ⟨J, hJ, hzJ⟩ := hz
            exact ⟨J, List.mem_append_left _ hJ, hzJ⟩
          · by_cases hz_prev : ∃ J ∈ prev, z ∈ J.toSet
            · obtain ⟨J, hJ, hzJ⟩ := hz_prev
              exact Set.mem_iUnion₂.mpr ⟨J, List.mem_append_left _ hJ, hzJ⟩
            · push Not at hz_prev
              have hmem_next : ∃ L ∈ next, z ∈ L.toSet := by
                simp only [next, hopt]
                exact (diffSegList_mem_iff I prev z).mpr ⟨hzI, hz_prev⟩
              obtain ⟨L, hL, hzL⟩ := hmem_next
              exact Set.mem_iUnion₂.mpr ⟨L, List.mem_append_right _ hL, hzL⟩
  have hstable_len_step : ∀ n : ℕ, (stableList n).length + 1 ≤ (stableList (n + 1)).length := by
    intro n
    have hlen_n := (hstable_props n).1
    have hstep_def : stableList (n + 1) = stepList n (stableList n) := rfl
    rw [hstep_def]
    set prev := stableList n
    dsimp only [stepList]
    set next := match rawOpt (enumQR n) with
      | none => []
      | some I => diffSegList I prev
    by_cases hemp : next.isEmpty
    · simp only [hemp, ↓reduceIte]
      cases hrev : prev.reverse with
      | nil =>
        have hlen0 : prev.length = 0 := by simpa using congrArg List.length hrev
        omega
      | cons K Ks =>
        have hprev_eq : prev = Ks.reverse ++ [K] := by
          have := congrArg List.reverse hrev
          simpa using this
        simp [hprev_eq]
    · simp only [hemp]
      have hne_len : 1 ≤ next.length := by
        cases hnext : next with
        | nil => simp [hnext] at hemp
        | cons _ _ => simp
      simp; omega
  have hstable_step_lt : ∀ (n i : ℕ) (hi : i < (stableList n).length - 1),
      (stableList n)[i]'(by omega) =
      (stableList (n + 1))[i]'(by have := hstable_len_step n; omega) := by
    intro n i hi
    have hstep_def : stableList (n + 1) = stepList n (stableList n) := rfl
    set prev := stableList n
    set next := match rawOpt (enumQR n) with
      | none => []
      | some I => diffSegList I prev
    by_cases hemp : next.isEmpty
    · obtain ⟨K, Ks, hrev⟩ : ∃ K Ks, prev.reverse = K :: Ks := by
        cases hrev : prev.reverse with
        | nil =>
          have hlen0 : prev.length = 0 := by simpa using congrArg List.length hrev
          omega
        | cons K Ks => exact ⟨K, Ks, rfl⟩
      have hstep_eq : stableList (n + 1) = Ks.reverse ++ [(splitSeg K).1, (splitSeg K).2] := by
        rw [hstep_def]; dsimp only [stepList]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hemp h), hrev]
      have hprev_eq : prev = Ks.reverse ++ [K] := by
        have := congrArg List.reverse hrev
        simpa using this
      have hlen_Ks : Ks.length + 1 = prev.length := by simp [hprev_eq]
      have hi_Ks : i < Ks.reverse.length := by simp; omega
      simp only [hstep_eq]
      rw [List.getElem_append_left hi_Ks]
      have hprev_i : prev[i]'(by omega) = (Ks.reverse ++ [K])[i]'(by simp; omega) := by
        simp only [hprev_eq]
      rw [hprev_i, List.getElem_append_left hi_Ks]
    · have hstep_eq : stableList (n + 1) = prev ++ next := by
        rw [hstep_def]; dsimp only [stepList]
        exact ite_eq_right_iff.mpr (fun h ↦ absurd h hemp)
      simp only [hstep_eq]
      have hi_prev : i < prev.length := by omega
      rw [List.getElem_append_left hi_prev]
  have hstable_len_add : ∀ (n d : ℕ), (stableList n).length + d ≤ (stableList (n + d)).length := by
    intro n d
    induction d with
    | zero => simp
    | succ d ihd =>
      have h1 := hstable_len_step (n + d)
      have h2 : n + (d + 1) = n + d + 1 := by omega
      rw [h2]
      omega
  have hstable_mono_lt : ∀ (n k : ℕ) (hnk : n ≤ k) (i : ℕ) (hi : i < (stableList n).length - 1),
      (stableList n)[i]'(by omega) =
      (stableList k)[i]'(by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnk
        have := hstable_len_add n d
        omega) := by
    intro n k hnk i hi
    induction hnk with
    | refl => rfl
    | @step m hnm ih =>
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
      have := hstable_len_add n d
      exact ih.trans (hstable_step_lt (n + d) i (by omega))
  let seg : ℕ → ClopenSeg := fun n ↦
    (stableList (n + 1))[n]'(by have := (hstable_props (n + 1)).1; omega)
  have hfreeze_eq : ∀ (m i : ℕ) (hi : i < (stableList m).length - 1),
      (stableList m)[i]'(by omega) = seg i := by
    intro m i hi
    have hlen_i1 := (hstable_props (i + 1)).1
    let M := max m (i + 1)
    have h1 := hstable_mono_lt m M (le_max_left _ _) i hi
    have h2 := hstable_mono_lt (i + 1) M (le_max_right _ _) i (by omega)
    exact h1.trans h2.symm
  refine ⟨fun n ↦ (seg n).a, fun n ↦ (seg n).b, fun n ↦ (seg n).ha,
    fun n ↦ (seg n).hab, fun n ↦ (seg n).hb, ?_, ?_, ?_⟩
  · intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
    have hpw := (hstable_props (j + 1)).2.1
    have hleni := (hstable_props (i + 1)).1
    have hlenj := (hstable_props (j + 1)).1
    have hseg_i : seg i = (stableList (j + 1))[i]'(by omega) :=
      hstable_mono_lt (i + 1) (j + 1) (by omega) i (by omega)
    change Disjoint (seg i).toSet (seg j).toSet
    rw [hseg_i]
    exact (List.pairwise_iff_getElem.mp hpw) i j (by omega) (by omega) hlt
  · rw [dense_iff_inter_open]
    intro U hU hUne
    by_contra hdisj_U
    rw [Set.not_nonempty_iff_eq_empty] at hdisj_U
    have hno_seg : ∀ (n : ℕ) (z : DoubleArrow), z ∈ (seg n).toSet → z ∉ U := by
      intro n z hz hzU
      have : z ∈ U ∩ ⋃ m, DoubleArrow.clopenInterval (seg m).a (seg m).b
          (seg m).ha (seg m).hab (seg m).hb :=
        ⟨hzU, Set.mem_iUnion.mpr ⟨n, hz⟩⟩
      rw [hdisj_U] at this
      exact this
    obtain ⟨p, hpU⟩ := hUne
    obtain ⟨q₀, r₀, hq₀, hqr₀, hr₀, hp₀, hsub₀⟩ := exists_rat_clopenInterval_mem_subset hU hpU
    obtain ⟨a₁, b₁, ha₁, hab₁, hb₁, hsub₁, hgood₁⟩ :=
      exists_good_clopenInterval_subset h hembed hgdelta hq₀ hqr₀ hr₀
    obtain ⟨q, r, hq, hqr, hr, hsub₂⟩ :=
      DoubleArrow.exists_rat_clopenInterval_subset
        (DoubleArrow.isClopen_clopenInterval ha₁ hab₁ hb₁).2
        (DoubleArrow.nonempty_clopenInterval ha₁ hab₁ hb₁)
    have hgood_qr : IsGood (DoubleArrow.clopenInterval q r hq hqr hr) h :=
      isGood_mono hsub₂ hgood₁
    obtain ⟨k, henum⟩ := henum_surj (q, r)
    let Iqr : ClopenSeg := ⟨q, r, hq, hqr, hr⟩
    have hopt : rawOpt (enumQR k) = some Iqr := by
      have hex_good : ∃ (h0 : (0 : ℝ) ≤ q) (h12 : (q : ℝ) < r) (h2 : (r : ℝ) ≤ 1),
          IsGood (DoubleArrow.clopenInterval q r h0 h12 h2) h :=
        ⟨hq, hqr, hr, hgood_qr⟩
      change (if hcond : ∃ (h0 : (0 : ℝ) ≤ (enumQR k).1)
          (h12 : ((enumQR k).1 : ℝ) < (enumQR k).2) (h2 : ((enumQR k).2 : ℝ) ≤ 1),
          IsGood (DoubleArrow.clopenInterval (enumQR k).1 (enumQR k).2 h0 h12 h2) h then
        some ⟨(enumQR k).1, (enumQR k).2, hcond.choose, hcond.choose_spec.choose,
          hcond.choose_spec.choose_spec.choose⟩
      else none) = some Iqr
      rw [henum]
      split_ifs with hcond
      · rfl
      · exact absurd hex_good hcond
    have hcov_k := (hstable_props (k + 1)).2.2.2 k (Nat.lt_succ_self k) Iqr hopt
    let p₁ : DoubleArrow := DoubleArrow.mkRight ⟨q, hq, hqr.trans_le hr⟩
    let p₂ : DoubleArrow := DoubleArrow.mkLeft ⟨r, hq.trans_lt hqr, hr⟩
    have hp₁I : p₁ ∈ Iqr.toSet :=
      Set.left_mem_Icc.mpr (DoubleArrow.mkRight_lt_mkLeft hq hqr hr).le
    have hp₂I : p₂ ∈ Iqr.toSet :=
      Set.right_mem_Icc.mpr (DoubleArrow.mkRight_lt_mkLeft hq hqr hr).le
    have hp₁U : p₁ ∈ U := hsub₀ (hsub₁ (hsub₂ hp₁I))
    have hp₂U : p₂ ∈ U := hsub₀ (hsub₁ (hsub₂ hp₂I))
    have hlast_prop : ∀ d : ℕ,
        let L := (stableList (k + 1 + d))[(stableList (k + 1 + d)).length - 1]'(by
          have := (hstable_props (k + 1 + d)).1; omega)
        p₁ ∈ L.toSet ∧ p₂ ∈ L.toSet ∧
        (L.b - L.a) * (2 : ℝ) ^ d ≤
          ((stableList (k + 1))[(stableList (k + 1)).length - 1]'(by
            have := (hstable_props (k + 1)).1; omega)).b -
          ((stableList (k + 1))[(stableList (k + 1)).length - 1]'(by
            have := (hstable_props (k + 1)).1; omega)).a := by
      intro d
      induction d with
      | zero =>
        dsimp only
        refine ⟨?_, ?_, by simp⟩
        · have hz_u := hcov_k hp₁I
          simp only [Set.mem_iUnion, exists_prop] at hz_u
          obtain ⟨J, hJmem, hzJ⟩ := hz_u
          obtain ⟨i, hi_len, rfl⟩ := List.getElem_of_mem hJmem
          by_cases hi_lt : i < (stableList (k + 1)).length - 1
          · exact False.elim (hno_seg i p₁ (hfreeze_eq (k + 1) i hi_lt ▸ hzJ) hp₁U)
          · have hi_eq : i = (stableList (k + 1)).length - 1 := by omega
            subst hi_eq
            exact hzJ
        · have hz_u := hcov_k hp₂I
          simp only [Set.mem_iUnion, exists_prop] at hz_u
          obtain ⟨J, hJmem, hzJ⟩ := hz_u
          obtain ⟨i, hi_len, rfl⟩ := List.getElem_of_mem hJmem
          by_cases hi_lt : i < (stableList (k + 1)).length - 1
          · exact False.elim (hno_seg i p₂ (hfreeze_eq (k + 1) i hi_lt ▸ hzJ) hp₂U)
          · have hi_eq : i = (stableList (k + 1)).length - 1 := by omega
            subst hi_eq
            exact hzJ
      | succ d ihd =>
        dsimp only at ihd ⊢
        obtain ⟨hp₁L, hp₂L, hdiamL⟩ := ihd
        set m := k + 1 + d
        have hlen_m := (hstable_props m).1
        have hlen_m1 := (hstable_props (m + 1)).1
        have hstep_m : m + 1 = k + 1 + (d + 1) := by omega
        have hstep_def : stableList (m + 1) = stepList m (stableList m) := rfl
        set prev := stableList m
        set next := match rawOpt (enumQR m) with
          | none => []
          | some I => diffSegList I prev
        by_cases hemp : next.isEmpty
        · obtain ⟨K, Ks, hrev⟩ : ∃ K Ks, prev.reverse = K :: Ks := by
            cases hrev : prev.reverse with
            | nil =>
              have hlen0 : prev.length = 0 := by simpa using congrArg List.length hrev
              omega
            | cons K Ks => exact ⟨K, Ks, rfl⟩
          have hstep_m1_eq : stableList (m + 1) =
              Ks.reverse ++ [(splitSeg K).1, (splitSeg K).2] := by
            rw [hstep_def]; dsimp only [stepList]
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd hemp h), hrev]
          have hL_eq : stableList (k + 1 + (d + 1)) =
              Ks.reverse ++ [(splitSeg K).1, (splitSeg K).2] := by
            rw [← hstep_m, hstep_m1_eq]
          simp only [hL_eq]
          have hprev_eq : prev = Ks.reverse ++ [K] := by
            have := congrArg List.reverse hrev
            simpa using this
          have hK_eq : prev[prev.length - 1]'(by omega) = K := by
            simp only [hprev_eq, List.length_append, List.length_reverse, List.length_singleton]
            simp
          have hnext_last :
              (Ks.reverse ++ [(splitSeg K).1, (splitSeg K).2])[(Ks.reverse ++
                [(splitSeg K).1, (splitSeg K).2]).length - 1]'(by simp) =
              (splitSeg K).2 := by
            simp only [List.length_append, List.length_reverse, List.length_cons,
              List.length_nil]
            rw [List.getElem_append_right (by simp)]
            simp
          rw [hnext_last]
          rw [hK_eq] at hp₁L hp₂L
          have hstep_len := hstable_len_step m
          change prev.length + 1 ≤ (stableList (m + 1)).length at hstep_len
          have hsplit1_eq : (splitSeg K).1 =
              (stableList (m + 1))[prev.length - 1]'(by omega) := by
            simp only [hstep_m1_eq, hprev_eq, List.length_append, List.length_reverse,
              List.length_singleton]
            simp
          have hsplit1_freeze : (splitSeg K).1 = seg (prev.length - 1) := by
            rw [hsplit1_eq]
            exact hfreeze_eq (m + 1) (prev.length - 1) (by omega)
          have hp₁_not1 : p₁ ∉ (splitSeg K).1.toSet := fun h1 ↦
            hno_seg (prev.length - 1) p₁ (hsplit1_freeze ▸ h1) hp₁U
          have hp₂_not1 : p₂ ∉ (splitSeg K).1.toSet := fun h2 ↦
            hno_seg (prev.length - 1) p₂ (hsplit1_freeze ▸ h2) hp₂U
          have hp₁_2 : p₁ ∈ (splitSeg K).2.toSet :=
            ((splitSeg_union K ▸ hp₁L :
              p₁ ∈ (splitSeg K).1.toSet ∪ (splitSeg K).2.toSet)).resolve_left hp₁_not1
          have hp₂_2 : p₂ ∈ (splitSeg K).2.toSet :=
            ((splitSeg_union K ▸ hp₂L :
              p₂ ∈ (splitSeg K).1.toSet ∪ (splitSeg K).2.toSet)).resolve_left hp₂_not1
          refine ⟨hp₁_2, hp₂_2, ?_⟩
          have hhalf : ((splitSeg K).2.b - (splitSeg K).2.a) * 2 = K.b - K.a := by
            rw [splitSeg_snd_a, splitSeg_snd_b]
            ring
          rw [pow_succ, ← mul_assoc, mul_right_comm, hhalf, ← hK_eq]
          exact hdiamL
        · exfalso
          have hstep_len := hstable_len_step m
          change prev.length + 1 ≤ (stableList (m + 1)).length at hstep_len
          have hlt_last : prev.length - 1 < (stableList (m + 1)).length - 1 := by omega
          have hprev_eq_m1 : prev[prev.length - 1]'(by omega) =
              (stableList (m + 1))[prev.length - 1]'(by omega) := by
            have hL_eq : stableList (m + 1) = prev ++ next := by
              rw [hstep_def]; dsimp only [stepList]
              exact ite_eq_right_iff.mpr (fun h ↦ absurd h hemp)
            simp only [hL_eq]
            rw [List.getElem_append_left (by omega)]
          have hfreeze : prev[prev.length - 1]'(by omega) = seg (prev.length - 1) :=
            hprev_eq_m1.trans (hfreeze_eq (m + 1) (prev.length - 1) hlt_last)
          exact hno_seg (prev.length - 1) p₁ (hfreeze ▸ hp₁L) hp₁U
    let L₀ := (stableList (k + 1))[(stableList (k + 1)).length - 1]'(by
      have := (hstable_props (k + 1)).1; omega)
    have hrq_pos : (0 : ℝ) < (r : ℝ) - (q : ℝ) := sub_pos.mpr hqr
    obtain ⟨d, hd⟩ := exists_nat_gt ((L₀.b - L₀.a) / ((r : ℝ) - (q : ℝ)))
    have hd_pow : (L₀.b - L₀.a) / ((r : ℝ) - (q : ℝ)) < (2 : ℝ) ^ d := by
      have hd_le : (d : ℝ) ≤ (2 : ℝ) ^ d := by
        exact_mod_cast (Nat.lt_two_pow_self (n := d)).le
      exact hd.trans_le hd_le
    obtain ⟨hp₁L, hp₂L, hdiamL⟩ := hlast_prop d
    let Ld := (stableList (k + 1 + d))[(stableList (k + 1 + d)).length - 1]'(by
      have := (hstable_props (k + 1 + d)).1; omega)
    have hLd_a : Ld.a ≤ (q : ℝ) := by
      rcases DoubleArrow.le_iff.mp hp₁L.1 with h | ⟨heq, _⟩
      · exact (show Ld.a < (q : ℝ) from h).le
      · exact (congrArg Subtype.val heq).le
    have hLd_b : (r : ℝ) ≤ Ld.b := by
      rcases DoubleArrow.le_iff.mp hp₂L.2 with h | ⟨heq, _⟩
      · exact (show (r : ℝ) < Ld.b from h).le
      · exact (congrArg Subtype.val heq).le
    have hsub_ge : (r : ℝ) - (q : ℝ) ≤ Ld.b - Ld.a := by linarith
    have hmul_le : ((r : ℝ) - (q : ℝ)) * (2 : ℝ) ^ d ≤ L₀.b - L₀.a :=
      (mul_le_mul_of_nonneg_right hsub_ge (by positivity)).trans hdiamL
    have hdiv_lt : L₀.b - L₀.a < ((r : ℝ) - (q : ℝ)) * (2 : ℝ) ^ d := by
      rw [mul_comm]
      exact (div_lt_iff₀ hrq_pos).mp hd_pow
    exact not_lt_of_ge hmul_le hdiv_lt
  · intro n
    have hmem : seg n ∈ stableList (n + 1) := List.getElem_mem _
    exact (hstable_props (n + 1)).2.2.1 (seg n) hmem

end Lemma25

end Papers.arxiv_2208_00509
