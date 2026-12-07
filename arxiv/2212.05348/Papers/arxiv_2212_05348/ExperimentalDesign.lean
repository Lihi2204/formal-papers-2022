module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Veliz-Cuba, Vanessa Newsome-Slade,
   Elena S. Dimitrova, "A unified approach to reverse engineering and data selection for unique
   network identification", arXiv:2212.05348 (v2), https://arxiv.org/abs/2212.05348, DOI:
   https://doi.org/10.1137/22m1540570. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_05348.CombinatorialUniqueness

import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases

/-!
# Section 4 Counterexamples, Figure Benchmarks, and Experimental Design

Formalization of the diagonal benchmarks, signed vs. unsigned uniqueness counterexamples, cylinder
and cylindrical-connectedness figure point sets, and optimal single-experiment selection examples
from Sections 4.1–4.3 of `arXiv:2212.05348v2` (`main.tex`).

In the 3D grids of Figures 4(c)–(d), 5, 7, 8, and 9 (`setsH.pdf` axis inset), coordinate $s_1$
(`0`) runs horizontally left-to-right, $s_2$ (`1`) runs vertically bottom-to-top, and $s_3$ (`2`)
runs front-to-back into the page.

## Main declarations

- **Figure 4 diagonals and signed non-corner counterexample**: `example42Inputs`,
  `hasDiagonalOfLengthAt_example42Inputs`, `hasDiagonalAt_example42Inputs_iff`,
  `eq_of_hasDiagonalAt_example42Inputs`, `not_isCornerPoint_example42Center`,
  `exists_two_le_ncard_unsignedMinSets_example42Inputs`, `not_isHammingConnected_example42Inputs`,
  `not_isCylindricallyConnected_example42Inputs`, `subsingleton_signedMinSets_example42Inputs`,
  `ncard_signedMinSets_example42Inputs_le_one`, `fig4bInputs`, `hasDiagonalOfLengthAt_fig4bInputs`,
  `fig4cInputs`, `hasDiagonalOfLengthAt_fig4cInputs`, `fig4dInputs`,
  `hasDiagonalOfLengthAt_fig4dInputs`.
- **Diagonal length exceeded by min-set count**: `example45Inputs`, `example45Data`,
  `hasDiagonalOfLength_example45Inputs`, `unsignedMinSets_example45Data`,
  `ncard_unsignedMinSets_example45Data`, `signedMinSets_example45Data`,
  `ncard_signedMinSets_example45Data`.
- **Cylinder identities and 2D/3D connectedness benchmarks**: `fig5a_eq_pairCylinder`,
  `fig5b_eq_pairCylinder`, `fig6aInputs`, `isHammingConnected_fig6aInputs`, `fig6bInputs`,
  `not_isHammingConnected_fig6bInputs`, `fig7Inputs`, `isCylindricallyConnected_fig7Inputs`,
  `fig8Inputs`, `not_isHammingConnected_fig8Inputs_slice`,
  `not_isCylindricallyConnected_fig8Inputs`.
- **Cylindrically connected ternary counterexample for signed min-sets**: `example411Inputs`,
  `example411Target`, `isCylindricallyConnected_example411Inputs`,
  `exists_ssubset_isHammingConnected_example411Inputs`, `signedMinSets_example411`,
  `ncard_signedMinSets_example411`.
- **Design of experiments on Boolean and ternary grids**: `example413Fn`, `isUnate_example413Fn`,
  `example413Inputs`, `compl_example413Inputs`, `not_isCylindricallyConnected_example413Inputs`,
  `signedMinSets_example413`, `isCylindricallyConnected_insert_example413Inputs_iff`,
  `subsingleton_signedMinSets_insert_example413Inputs`, `signedMinSets_insert_opt_example413`,
  `two_le_ncard_signedMinSets_insert_other_example413`, `example414Fn`, `example414Inputs`,
  `compl_example414Inputs`, `not_isCylindricallyConnected_example414Inputs`,
  `unsignedMinSets_example414`, `isCylindricallyConnected_insert_example414Inputs_iff`,
  `ncard_unsignedMinSets_insert_opt_example414_eq_one`, `unsignedMinSets_insert_opt_example414`,
  `unsignedMinSets_insert_other_example414`, `ncard_unsignedMinSets_insert_other_example414`.

## Source correspondence

- Diagonal figure sets and non-corner signed counterexample (, `main.tex:588–594`,
  , `main.tex:609–611`, , `main.tex:751–753`):
  `example42Inputs`, `hasDiagonalOfLengthAt_example42Inputs`, `eq_of_hasDiagonalAt_example42Inputs`,
  `not_isCornerPoint_example42Center`, `exists_two_le_ncard_unsignedMinSets_example42Inputs`,
  `not_isHammingConnected_example42Inputs`, `not_isCylindricallyConnected_example42Inputs`,
  `subsingleton_signedMinSets_example42Inputs`, `fig4bInputs`, `hasDiagonalOfLengthAt_fig4bInputs`,
  `fig4cInputs`, `hasDiagonalOfLengthAt_fig4cInputs`, `fig4dInputs`,
  `hasDiagonalOfLengthAt_fig4dInputs`.
- Strict inequality above diagonal lower bound (`main.tex:639–642`): `example45Inputs`,
  `example45Data`, `hasDiagonalOfLength_example45Inputs`, `unsignedMinSets_example45Data`,
  `signedMinSets_example45Data`.
- Cylinder pair representations and 2D/3D connectedness examples (,
  `main.tex:654–660`, `main.tex:667–696`, `main.tex:739–746`): `fig5a_eq_pairCylinder`,
  `fig5b_eq_pairCylinder`, `fig6aInputs`, `isHammingConnected_fig6aInputs`, `fig6bInputs`,
  `not_isHammingConnected_fig6bInputs`, `fig7Inputs`, `isCylindricallyConnected_fig7Inputs`,
  `fig8Inputs`, `not_isHammingConnected_fig8Inputs_slice`,
  `not_isCylindricallyConnected_fig8Inputs`.
- Cylindrically connected ternary set with multiple signed min-sets (,
  `main.tex:755–757`): `example411Inputs`, `example411Target`,
  `isCylindricallyConnected_example411Inputs`, `signedMinSets_example411`.
- Design of experiments on `{0, 1}^3` and `{0, 1, 2}^2` (,
  `main.tex:818–831`, , `main.tex:833–842`): `example413Fn`,
  `example413Inputs`, `signedMinSets_example413`,
  `isCylindricallyConnected_insert_example413Inputs_iff`, `signedMinSets_insert_opt_example413`,
  `two_le_ncard_signedMinSets_insert_other_example413`, `example414Fn`, `example414Inputs`,
  `unsignedMinSets_example414`, `isCylindricallyConnected_insert_example414Inputs_iff`,
  `unsignedMinSets_insert_opt_example414`, `unsignedMinSets_insert_other_example414`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2212_05348

section PrivateHelpers

private lemma forall_fin3 {P : Fin 3 → Prop} : (∀ i : Fin 3, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩

private lemma exists_fin3 {P : Fin 3 → Prop} : (∃ i : Fin 3, P i) ↔ P 0 ∨ P 1 ∨ P 2 :=
  ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> [exact .inl hi; exact .inr (.inl hi); exact .inr (.inr hi)],
   fun h ↦ h.elim (⟨0, ·⟩) fun h' ↦ h'.elim (⟨1, ·⟩) (⟨2, ·⟩)⟩

private lemma set_insert_empty {γ : Type*} (a : γ) : (insert a ∅ : Set γ) = {a} := by
  ext x; simp

private lemma not_isHammingConnected_of_cut {ι α : Type*} [Fintype ι] [DecidableEq α]
    {S A : Set (ι → α)} {p q : ι → α} (hpS : p ∈ S) (hqS : q ∈ S) (hpA : p ∈ A) (hqA : q ∉ A)
    (hcut : ∀ u ∈ A, ∀ v ∈ S, v ∉ A → hammingDist u v ≠ 1) :
    ¬ IsHammingConnected S := by
  intro hconn
  have hwalk := isHammingConnected_iff.mp hconn p hpS q hqS
  have hmemA : ∀ z,
      Relation.ReflTransGen (fun u v ↦ u ∈ S ∧ v ∈ S ∧ hammingDist u v = 1) p z → z ∈ A := by
    intro z hz
    induction hz with
    | refl => exact hpA
    | @tail x y _ hxy ih =>
        exact Classical.byContradiction fun hyA ↦ hcut x ih y hxy.2.1 hyA hxy.2.2
  exact hqA (hmemA q hwalk)

private lemma hasDiagonalOfLengthAt_of_bounds {ι α : Type*} [Fintype ι] [DecidableEq α]
    {V : Set (ι → α)} {p q₀ : ι → α} {l : ℕ} (hp : p ∈ V) (hl : 2 ≤ l) (hq₀ : q₀ ∈ V)
    (hqp : q₀ ≠ p) (hd₀ : hammingDist p q₀ = l) (hall : ∀ q ∈ V, q ≠ p → l ≤ hammingDist p q) :
    HasDiagonalOfLengthAt V p l :=
  hasDiagonalOfLengthAt_iff.mpr ⟨hp, hl, hall, fun _ hk ↦ hd₀ ▸ hk q₀ hq₀ hqp⟩

private lemma minimal_unique_iff {γ : Type*} {P : Set γ → Prop} {W₀ : Set γ}
    (hfeas : P W₀) (hsub : ∀ Y, P Y → W₀ ⊆ Y) (Y : Set γ) :
    Minimal P Y ↔ Y = W₀ :=
  ⟨fun hY ↦ (hY.eq_of_subset hfeas (hsub Y hY.prop)).symm,
   fun hY ↦ hY ▸ ⟨hfeas, fun Z hZ _ ↦ hsub Z hZ⟩⟩

private lemma minimal_or_singletons_iff {γ : Type*} {P : Set γ → Prop} {a b : γ} (hab : a ≠ b)
    (hP : ∀ Y, P Y ↔ a ∈ Y ∨ b ∈ Y) (Y : Set γ) :
    Minimal P Y ↔ Y = {a} ∨ Y = {b} := by
  refine ⟨fun hmin ↦ ((hP Y).mp hmin.prop).elim
      (fun ha ↦ .inl (hmin.eq_of_superset ((hP _).mpr (.inl rfl))
        (Set.singleton_subset_iff.mpr ha)))
      (fun hb ↦ .inr (hmin.eq_of_superset ((hP _).mpr (.inr rfl))
        (Set.singleton_subset_iff.mpr hb))), ?_⟩
  rintro (rfl | rfl)
  · exact ⟨(hP _).mpr (.inl rfl), fun Z hZ hsub x hx ↦ ((hP Z).mp hZ).elim
      (fun ha ↦ Set.mem_singleton_iff.mp hx ▸ ha)
      (fun hb ↦ absurd (Set.mem_singleton_iff.mp (hsub hb)) hab.symm)⟩
  · exact ⟨(hP _).mpr (.inr rfl), fun Z hZ hsub x hx ↦ ((hP Z).mp hZ).elim
      (fun ha ↦ absurd (Set.mem_singleton_iff.mp (hsub ha)) hab)
      (fun hb ↦ Set.mem_singleton_iff.mp hx ▸ hb)⟩

private lemma minimal_two_or_iff {γ : Type*} {P : Set γ → Prop} {a b c : γ} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (hP : ∀ Y, P Y ↔ c ∈ Y ∧ (a ∈ Y ∨ b ∈ Y)) (Y : Set γ) :
    Minimal P Y ↔ Y = {a, c} ∨ Y = {b, c} := by
  have hp : ∀ {u v : γ}, u ∈ Y → v ∈ Y → {u, v} ⊆ Y :=
    fun hu hv x hx ↦ by rcases hx with rfl | rfl <;> assumption
  refine ⟨fun hmin ↦ ?_, ?_⟩
  · obtain ⟨hc, ha | hb⟩ := (hP Y).mp hmin.prop
    · exact .inl (hmin.eq_of_superset ((hP _).mpr ⟨by simp, by simp⟩) (hp ha hc))
    · exact .inr (hmin.eq_of_superset ((hP _).mpr ⟨by simp, by simp⟩) (hp hb hc))
  · rintro (rfl | rfl)
    · refine ⟨(hP _).mpr ⟨by simp, by simp⟩, fun Z hZ hsub x hx ↦ ?_⟩
      obtain ⟨hc, ha | hb⟩ := (hP Z).mp hZ
      · rcases hx with rfl | rfl <;> assumption
      · exact absurd (hsub hb) (by simp [hab.symm, hbc])
    · refine ⟨(hP _).mpr ⟨by simp, by simp⟩, fun Z hZ hsub x hx ↦ ?_⟩
      obtain ⟨hc, ha | hb⟩ := (hP Z).mp hZ
      · exact absurd (hsub ha) (by simp [hab, hac])
      · rcases hx with rfl | rfl <;> assumption

private lemma minimal_singleton_or_pair_iff {γ : Type*} {P : Set γ → Prop} {a b c : γ}
    (hab : a ≠ b) (hac : a ≠ c) (hP : ∀ Y, P Y ↔ a ∈ Y ∨ (b ∈ Y ∧ c ∈ Y)) (Y : Set γ) :
    Minimal P Y ↔ Y = {a} ∨ Y = {b, c} := by
  refine ⟨fun hmin ↦ ?_, ?_⟩
  · rcases (hP Y).mp hmin.prop with ha | ⟨hb, hc⟩
    · exact .inl (hmin.eq_of_superset ((hP _).mpr (.inl rfl)) (Set.singleton_subset_iff.mpr ha))
    · refine .inr (hmin.eq_of_superset ((hP _).mpr (.inr ⟨by simp, by simp⟩)) fun x hx ↦ ?_)
      rcases hx with rfl | rfl <;> assumption
  · rintro (rfl | rfl)
    · refine ⟨(hP _).mpr (.inl rfl), fun Z hZ hsub x hx ↦ ?_⟩
      rcases (hP Z).mp hZ with ha | ⟨hb, _⟩
      · exact Set.mem_singleton_iff.mp hx ▸ ha
      · exact absurd (Set.mem_singleton_iff.mp (hsub hb)) hab.symm
    · refine ⟨(hP _).mpr (.inr ⟨by simp, by simp⟩), fun Z hZ hsub x hx ↦ ?_⟩
      rcases (hP Z).mp hZ with ha | ⟨hb, hc⟩
      · exact absurd (hsub ha) (by simp [hab, hac])
      · rcases hx with rfl | rfl <;> assumption

private lemma minimal_two_of_three_iff {γ : Type*} {P : Set γ → Prop} {a b c : γ}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hP : ∀ Y, P Y ↔ (a ∈ Y ∨ b ∈ Y) ∧ (a ∈ Y ∨ c ∈ Y) ∧ (b ∈ Y ∨ c ∈ Y)) (Y : Set γ) :
    Minimal P Y ↔ Y = {a, b} ∨ Y = {b, c} ∨ Y = {a, c} := by
  have hpair : ∀ {u v w : γ}, u ≠ w → v ≠ w → P {u, v} →
      (∀ Z, P Z → (u ∈ Z ∨ w ∈ Z) ∧ (v ∈ Z ∨ w ∈ Z)) → Minimal P {u, v} :=
    fun {u v w} huw hvw huv hcl ↦ ⟨huv, fun Z hZ hsub x hx ↦ by
      obtain ⟨h1, h2⟩ := hcl Z hZ
      have hw : w ∉ Z := fun hwZ ↦ by simpa [huw.symm, hvw.symm] using hsub hwZ
      rcases hx with rfl | rfl <;> [exact h1.resolve_right hw; exact h2.resolve_right hw]⟩
  have hp : ∀ {u v : γ}, u ∈ Y → v ∈ Y → {u, v} ⊆ Y :=
    fun hu hv x hx ↦ by rcases hx with rfl | rfl <;> assumption
  have habP : P {a, b} := (hP _).mpr ⟨by simp, by simp, by simp⟩
  have hbcP : P {b, c} := (hP _).mpr ⟨by simp, by simp, by simp⟩
  have hacP : P {a, c} := (hP _).mpr ⟨by simp, by simp, by simp⟩
  refine ⟨fun hmin ↦ ?_, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := (hP Y).mp hmin.prop
    rcases h1 with ha | hb
    · exact h3.elim (fun hb ↦ .inl (hmin.eq_of_superset habP (hp ha hb)))
        (fun hc ↦ .inr (.inr (hmin.eq_of_superset hacP (hp ha hc))))
    · exact h2.elim (fun ha ↦ .inl (hmin.eq_of_superset habP (hp ha hb)))
        (fun hc ↦ .inr (.inl (hmin.eq_of_superset hbcP (hp hb hc))))
  · rintro (rfl | rfl | rfl)
    · exact hpair hac hbc habP fun Z hZ ↦ ⟨((hP Z).mp hZ).2.1, ((hP Z).mp hZ).2.2⟩
    · exact hpair hab.symm hac.symm hbcP fun Z hZ ↦
        ⟨((hP Z).mp hZ).1.symm, ((hP Z).mp hZ).2.1.symm⟩
    · exact hpair hab hbc.symm hacP fun Z hZ ↦ ⟨((hP Z).mp hZ).1, ((hP Z).mp hZ).2.2.symm⟩

private lemma ncard_triple_of_ne {γ : Type*} {a b c : γ} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : ({a, b, c} : Set γ).ncard = 3 := by
  rw [Set.ncard_insert_of_notMem (by simp [hab, hac]), Set.ncard_pair hbc]

private lemma isSignedFeasible_uniqueLow_iff {ι α : Type*} [Finite ι] [LinearOrder α] [Finite α]
    [Nonempty α] {V : Set (ι → α)} {T : (ι → α) → α} {p₀ : ι → α} {b₀ b₁ : α}
    (hp₀V : p₀ ∈ V) (hTp₀ : T p₀ = b₀) (hother : ∀ q ∈ V, q ≠ p₀ → T q = b₁) (hlt : b₀ < b₁)
    {W : Set (ι ⊕ ι)} (hcf : IsSignConflictFree W) :
    IsSignedFeasible (ioDataOf V T) W ↔
      ∀ q ∈ V, q ≠ p₀ →
        ∃ i : ι, (Sum.inl i ∈ W ∧ p₀ i < q i) ∨ (Sum.inr i ∈ W ∧ q i < p₀ i) := by
  rw [hcf.isSignedFeasible_iff_hitting]
  refine ⟨fun h q hqV hqp ↦ h (p₀, b₀) (mem_ioDataOf_iff.mpr ⟨hp₀V, hTp₀⟩)
      (q, b₁) (mem_ioDataOf_iff.mpr ⟨hqV, hother q hqV hqp⟩) hlt,
    fun h ⟨u, tu⟩ hu ⟨v, tv⟩ hv huv ↦ ?_⟩
  simp only [mem_ioDataOf_iff] at hu hv
  obtain ⟨huV, rfl⟩ := hu; obtain ⟨hvV, rfl⟩ := hv
  by_cases hup : u = p₀
  · exact hup ▸ h v hvV (fun heq ↦ ne_of_lt huv (heq ▸ hup ▸ rfl))
  · have htv_le : T v ≤ b₁ := by
      by_cases hvp : v = p₀
      · exact (hvp ▸ hTp₀).trans_le hlt.le
      · exact (hother v hvV hvp).le
    exact absurd ((hother u huV hup) ▸ huv) (not_lt_of_ge htv_le)

private lemma isHammingConnected_of_agree_except_one {ι α : Type*} [Fintype ι] [DecidableEq α]
    {S : Set (ι → α)} (k₀ : ι) (hag : ∀ p ∈ S, ∀ q ∈ S, ∀ j, j ≠ k₀ → p j = q j) :
    IsHammingConnected S := by
  classical
  rw [isHammingConnected_iff]
  intro p hp q hq
  by_cases hpq : p k₀ = q k₀
  · exact (funext fun j ↦ if hj : j = k₀ then hj ▸ hpq else hag p hp q hq j hj) ▸ .refl
  · have hfilt : Finset.univ.filter (fun j ↦ p j ≠ q j) = {k₀} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hne ↦ Classical.byContradiction fun hj ↦ hne (hag p hp q hq j hj),
        fun hj ↦ hj ▸ hpq⟩
    exact .single ⟨hp, hq, by rw [hammingDist, hfilt, Finset.card_singleton]⟩

private lemma isCylindricallyConnected_fin2_iff {α : Type*} [DecidableEq α]
    {V : Set (Fin 2 → α)} :
    IsCylindricallyConnected V ↔ IsHammingConnected V := by
  refine ⟨IsCylindricallyConnected.isHammingConnected, fun hV C hC ↦ ?_⟩
  obtain ⟨N, u, rfl⟩ := isCylinder_iff.mp hC
  by_cases h0 : (0 : Fin 2) ∈ N
  · refine isHammingConnected_of_agree_except_one 1 fun p hp q hq j hj ↦ ?_
    have hj0 : j = 0 := by fin_cases j <;> [rfl; exact False.elim (hj rfl)]
    exact hj0 ▸ (mem_cylinderOf_iff.mp hp.1 0 h0).trans (mem_cylinderOf_iff.mp hq.1 0 h0).symm
  · by_cases h1 : (1 : Fin 2) ∈ N
    · refine isHammingConnected_of_agree_except_one 0 fun p hp q hq j hj ↦ ?_
      have hj1 : j = 1 := by fin_cases j <;> [exact False.elim (hj rfl); rfl]
      exact hj1 ▸ (mem_cylinderOf_iff.mp hp.1 1 h1).trans (mem_cylinderOf_iff.mp hq.1 1 h1).symm
    · have hN : cylinderOf N u ∩ V = V := by
        ext s; simp only [Set.mem_inter_iff, mem_cylinderOf_iff, and_iff_right_iff_imp]
        intro _ i hi; fin_cases i <;> [exact False.elim (h0 hi); exact False.elim (h1 hi)]
      rw [hN]; exact hV

private lemma isCylindricallyConnected_fin3_of_slices {α : Type*} [DecidableEq α]
    {V : Set (Fin 3 → α)} (hV : IsHammingConnected V)
    (hslice : ∀ (i : Fin 3) (c : α), IsHammingConnected (cylinderOf {i} (fun _ ↦ c) ∩ V)) :
    IsCylindricallyConnected V := by
  rw [isCylindricallyConnected_iff]
  intro C hC
  obtain ⟨N, u, rfl⟩ := isCylinder_iff.mp hC
  have hag2 : ∀ (i j k : Fin 3), (∀ m : Fin 3, m ≠ k → m = i ∨ m = j) →
      i ∈ N → j ∈ N → IsHammingConnected (cylinderOf N u ∩ V) := fun i j k hcov hiN hjN ↦
    isHammingConnected_of_agree_except_one k fun p hp q hq m hmk ↦ (hcov m hmk).elim
      (fun hmi ↦ hmi ▸ (mem_cylinderOf_iff.mp hp.1 i hiN).trans
        (mem_cylinderOf_iff.mp hq.1 i hiN).symm)
      (fun hmj ↦ hmj ▸ (mem_cylinderOf_iff.mp hp.1 j hjN).trans
        (mem_cylinderOf_iff.mp hq.1 j hjN).symm)
  have h1slice : ∀ i : Fin 3, (∀ j : Fin 3, j ∈ N ↔ j = i) →
      cylinderOf N u ∩ V = cylinderOf {i} (fun _ ↦ u i) ∩ V := fun i hiff ↦ by
    ext s; simp only [Set.mem_inter_iff, mem_cylinderOf_iff, Set.mem_singleton_iff, hiff]
    exact ⟨fun ⟨h, hs⟩ ↦ ⟨fun j hj ↦ hj ▸ h i rfl, hs⟩,
      fun ⟨h, hs⟩ ↦ ⟨fun j hj ↦ hj ▸ h i rfl, hs⟩⟩
  by_cases h0 : (0 : Fin 3) ∈ N <;> by_cases h1 : (1 : Fin 3) ∈ N <;>
      by_cases h2 : (2 : Fin 3) ∈ N
  · exact hag2 0 1 2 (fun m hm ↦ by
      fin_cases m <;> [exact .inl rfl; exact .inr rfl; exact False.elim (hm rfl)]) h0 h1
  · exact hag2 0 1 2 (fun m hm ↦ by
      fin_cases m <;> [exact .inl rfl; exact .inr rfl; exact False.elim (hm rfl)]) h0 h1
  · exact hag2 0 2 1 (fun m hm ↦ by
      fin_cases m <;> [exact .inl rfl; exact False.elim (hm rfl); exact .inr rfl]) h0 h2
  · rw [h1slice 0 (by intro j; fin_cases j <;> simp [h0, h1, h2])]; exact hslice 0 (u 0)
  · exact hag2 1 2 0 (fun m hm ↦ by
      fin_cases m <;> [exact False.elim (hm rfl); exact .inl rfl; exact .inr rfl]) h1 h2
  · rw [h1slice 1 (by intro j; fin_cases j <;> simp [h0, h1, h2])]; exact hslice 1 (u 1)
  · rw [h1slice 2 (by intro j; fin_cases j <;> simp [h0, h1, h2])]; exact hslice 2 (u 2)
  · have hN : cylinderOf N u ∩ V = V := by
      ext s; simp only [Set.mem_inter_iff, mem_cylinderOf_iff, and_iff_right_iff_imp]
      intro _ i hi
      fin_cases i <;> [exact False.elim (h0 hi); exact False.elim (h1 hi); exact False.elim (h2 hi)]
    rw [hN]; exact hV

private lemma cyl_inter_singleton {ι α : Type*} (i : ι) (c : α) (p : ι → α) [Decidable (p i = c)] :
    cylinderOf {i} (fun _ ↦ c) ∩ {p} = if p i = c then {p} else ∅ := by
  ext x
  by_cases h : p i = c <;> simp only [h, ↓reduceIte, Set.mem_inter_iff, mem_cylinderOf_iff,
    Set.mem_singleton_iff, forall_eq, Set.mem_empty_iff_false, iff_false, not_and]
  · exact ⟨fun ⟨_, hxp⟩ ↦ hxp, fun hxp ↦ ⟨hxp ▸ h, hxp⟩⟩
  · exact fun hxc hxp ↦ h (hxp ▸ hxc)

private lemma cyl_inter_insert {ι α : Type*} (i : ι) (c : α) (p : ι → α) [Decidable (p i = c)]
    (S : Set (ι → α)) :
    cylinderOf {i} (fun _ ↦ c) ∩ insert p S =
      if p i = c then insert p (cylinderOf {i} (fun _ ↦ c) ∩ S)
      else cylinderOf {i} (fun _ ↦ c) ∩ S := by
  ext x
  by_cases h : p i = c <;> simp only [h, ↓reduceIte, Set.mem_inter_iff, mem_cylinderOf_iff,
    Set.mem_singleton_iff, forall_eq, Set.mem_insert_iff]
  · exact ⟨fun ⟨hxc, hxp⟩ ↦ hxp.imp_right fun hxS ↦ ⟨hxc, hxS⟩,
      fun hx ↦ hx.elim (fun hxp ↦ ⟨hxp ▸ h, .inl hxp⟩) (fun ⟨hxc, hxS⟩ ↦ ⟨hxc, .inr hxS⟩)⟩
  · exact ⟨fun ⟨hxc, hxp⟩ ↦ ⟨hxc, hxp.resolve_left fun hp ↦ h (hp ▸ hxc)⟩,
      fun ⟨hxc, hxS⟩ ↦ ⟨hxc, .inr hxS⟩⟩

private lemma hc_ins {ι α : Type*} [Fintype ι] [DecidableEq α] {r : ι → α} {S : Set (ι → α)}
    (s : ι → α) (hS : IsHammingConnected S) (hs : s ∈ S := by simp)
    (hd : hammingDist s r = 1 := by decide) : IsHammingConnected (insert r S) :=
  hS.insert_of_hammingDist_eq_one hs hd

end PrivateHelpers

section DiagonalsAndExample42

/-- The 5-point ternary planar input set
$V = \{(0, 0), (2, 0), (0, 2), (2, 2), (1, 1)\} \subseteq \{0, 1, 2\}^2$. -/
def example42Inputs : Set (Fin 2 → Fin 3) :=
  {![0, 0], ![2, 0], ![0, 2], ![2, 2], ![1, 1]}

lemma example42Inputs_def :
    example42Inputs = {![0, 0], ![2, 0], ![0, 2], ![2, 2], ![1, 1]} := rfl

@[simp, grind =]
lemma mem_example42Inputs_iff {x : Fin 2 → Fin 3} :
    x ∈ example42Inputs ↔
      x = ![0, 0] ∨ x = ![2, 0] ∨ x = ![0, 2] ∨ x = ![2, 2] ∨ x = ![1, 1] := by
  simp [example42Inputs_def]

/-- Point $(1, 1)$ forms a diagonal of `example42Inputs` of length $2$. -/
theorem hasDiagonalOfLengthAt_example42Inputs :
    HasDiagonalOfLengthAt example42Inputs ![1, 1] 2 := by
  refine hasDiagonalOfLengthAt_of_bounds (q₀ := ![0, 0]) (by simp) le_rfl (by simp) (by decide)
    (by decide) fun q hq hne ↦ ?_
  rcases mem_example42Inputs_iff.mp hq with rfl | rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl hne | decide

/-- Point $p$ forms a diagonal of `example42Inputs` if and only if $p = (1, 1)$. -/
theorem hasDiagonalAt_example42Inputs_iff {p : Fin 2 → Fin 3} :
    HasDiagonalAt example42Inputs p ↔ p = ![1, 1] := by
  refine ⟨fun hp ↦ ?_, fun hp ↦ hp ▸ hasDiagonalOfLengthAt_example42Inputs.hasDiagonalAt⟩
  obtain ⟨hpV, _, hall⟩ := hasDiagonalAt_iff.mp hp
  rcases mem_example42Inputs_iff.mp hpV with rfl | rfl | rfl | rfl | rfl
  · exact absurd (hall ![2, 0] (by simp) (by decide)) (by decide)
  · exact absurd (hall ![0, 0] (by simp) (by decide)) (by decide)
  · exact absurd (hall ![2, 2] (by simp) (by decide)) (by decide)
  · exact absurd (hall ![0, 2] (by simp) (by decide)) (by decide)
  · rfl

/-- Center point $(1, 1)$ is the unique point forming a diagonal of `example42Inputs`. -/
theorem eq_of_hasDiagonalAt_example42Inputs :
    ∀ p, HasDiagonalAt example42Inputs p → p = ![1, 1] :=
  fun _ hp ↦ hasDiagonalAt_example42Inputs_iff.mp hp

/-- Point $(1, 1) \in \{0, 1, 2\}^2$ is not a corner point. -/
theorem not_isCornerPoint_example42Center : ¬ IsCornerPoint (![1, 1] : Fin 2 → Fin 3) := by
  rw [isCornerPoint_iff]
  intro h; rcases h 0 with h0 | h0 <;> exact absurd h0 (by decide)

/-- There exists an output assignment on `example42Inputs` yielding at least two unsigned
min-sets. -/
theorem exists_two_le_ncard_unsignedMinSets_example42Inputs :
    ∃ T : (Fin 2 → Fin 3) → Fin 3, 2 ≤ (unsignedMinSets (ioDataOf example42Inputs T)).ncard :=
  exists_le_ncard_unsignedMinSets_of_hasDiagonalOfLength
    (hasDiagonalOfLength_iff.mpr ⟨![1, 1], hasDiagonalOfLengthAt_example42Inputs⟩)

/-- Input set `example42Inputs` is not Hamming-connected. -/
theorem not_isHammingConnected_example42Inputs : ¬ IsHammingConnected example42Inputs := by
  refine not_isHammingConnected_of_cut (A := {![1, 1]}) (p := ![1, 1]) (q := ![0, 0])
    (by simp) (by simp) rfl (by decide) fun u hu v hv hvA ↦ ?_
  rw [Set.mem_singleton_iff.mp hu]
  rcases mem_example42Inputs_iff.mp hv with rfl | rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl hvA | decide

/-- Input set `example42Inputs` is not cylindrically connected. -/
theorem not_isCylindricallyConnected_example42Inputs :
    ¬ IsCylindricallyConnected example42Inputs :=
  fun h ↦ not_isHammingConnected_example42Inputs h.isHammingConnected

private lemma image_flipCoords_rev_example42Inputs (S : Set (Fin 2)) [DecidablePred (· ∈ S)] :
    flipCoords Fin.rev S '' example42Inputs = example42Inputs := by
  have hclosed : ∀ y ∈ example42Inputs, flipCoords Fin.rev S y ∈ example42Inputs := by
    have hvec : ∀ a b : Fin 3, flipCoords Fin.rev S ![a, b] =
        ![if (0 : Fin 2) ∈ S then Fin.rev a else a,
          if (1 : Fin 2) ∈ S then Fin.rev b else b] := fun a b ↦ by ext i; fin_cases i <;> rfl
    intro y hy
    by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S <;>
      (rcases mem_example42Inputs_iff.mp hy with rfl | rfl | rfl | rfl | rfl <;>
        (rw [hvec]; simp only [h0, h1, ↓reduceIte, mem_example42Inputs_iff]; decide))
  ext x
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hclosed y hy,
    fun hx ↦ ⟨flipCoords Fin.rev S x, hclosed x hx, flipCoords_involutive Fin.rev_rev S x⟩⟩

private lemma subsingleton_signedMinSets_example42Inputs_of_monotone
    {T : (Fin 2 → Fin 3) → Fin 3}
    (hmono : ∀ p ∈ example42Inputs, ∀ q ∈ example42Inputs, p ≤ q → T p ≤ T q) :
    (signedMinSets (ioDataOf example42Inputs T)).Subsingleton := by
  have h00_11 := hmono ![0, 0] (by simp) ![1, 1] (by simp) (fun i ↦ by fin_cases i <;> decide)
  have h11_22 := hmono ![1, 1] (by simp) ![2, 2] (by simp) (fun i ↦ by fin_cases i <;> decide)
  have h00_20 := hmono ![0, 0] (by simp) ![2, 0] (by simp) (fun i ↦ by fin_cases i <;> decide)
  have h20_22 := hmono ![2, 0] (by simp) ![2, 2] (by simp) (fun i ↦ by fin_cases i <;> decide)
  have h00_02 := hmono ![0, 0] (by simp) ![0, 2] (by simp) (fun i ↦ by fin_cases i <;> decide)
  have h02_22 := hmono ![0, 2] (by simp) ![2, 2] (by simp) (fun i ↦ by fin_cases i <;> decide)
  let c0 : Prop := T ![0, 0] < T ![2, 0] ∨ T ![0, 2] < T ![2, 2]
  let c1 : Prop := T ![0, 0] < T ![0, 2] ∨ T ![2, 0] < T ![2, 2]
  let W₀ : Set (Fin 2 ⊕ Fin 2) := {l | (l = Sum.inl 0 ∧ c0) ∨ (l = Sum.inl 1 ∧ c1)}
  have hW₀cf : IsSignConflictFree W₀ := by rintro i ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩ <;> nomatch h
  have hsub : ∀ Y, IsSignedFeasible (ioDataOf example42Inputs T) Y → W₀ ⊆ Y := by
    intro Y hY l hl
    obtain ⟨W, hWY, _, hhit⟩ := isSignedFeasible_iff_exists_conflictFree_hitting.mp hY
    have hstep : ∀ (k : Fin 2) (p q : Fin 2 → Fin 3), p ∈ example42Inputs → q ∈ example42Inputs →
        T p < T q → (∀ i, p i < q i → i = k) → (∀ i, ¬ q i < p i) → Sum.inl k ∈ Y :=
      fun k p q hp hq hlt honly hno ↦ by
        obtain ⟨i, ⟨hiW, hic⟩ | ⟨_, hic⟩⟩ := hhit (p, T p) (mem_ioDataOf_iff.mpr ⟨hp, rfl⟩)
          (q, T q) (mem_ioDataOf_iff.mpr ⟨hq, rfl⟩) hlt
        · exact honly i hic ▸ hWY hiW
        · exact absurd hic (hno i)
    rcases hl with ⟨rfl, hlt | hlt⟩ | ⟨rfl, hlt | hlt⟩
    · exact hstep 0 ![0, 0] ![2, 0] (by simp) (by simp) hlt
        (fun i h ↦ by fin_cases i <;> [rfl; exact absurd h (by decide)])
        (fun i ↦ by fin_cases i <;> decide)
    · exact hstep 0 ![0, 2] ![2, 2] (by simp) (by simp) hlt
        (fun i h ↦ by fin_cases i <;> [rfl; exact absurd h (by decide)])
        (fun i ↦ by fin_cases i <;> decide)
    · exact hstep 1 ![0, 0] ![0, 2] (by simp) (by simp) hlt
        (fun i h ↦ by fin_cases i <;> [exact absurd h (by decide); rfl])
        (fun i ↦ by fin_cases i <;> decide)
    · exact hstep 1 ![2, 0] ![2, 2] (by simp) (by simp) hlt
        (fun i h ↦ by fin_cases i <;> [exact absurd h (by decide); rfl])
        (fun i ↦ by fin_cases i <;> decide)
  let val : Fin 3 → Fin 3 := ![T ![0, 0], T ![1, 1], T ![2, 2]]
  have hval_mono : ∀ a b : Fin 3, a ≤ b → val a ≤ val b := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;>
      first | exact le_rfl | exact h00_11 | exact h11_22 | exact h00_11.trans h11_22
            | exact absurd hab (by decide)
  have hW₀feas : IsSignedFeasible (ioDataOf example42Inputs T) W₀ := by
    rw [hW₀cf.isSignedFeasible_iff_hitting]
    rintro ⟨p, tp⟩ hp ⟨q, tq⟩ hq hlt
    simp only [mem_ioDataOf_iff] at hp hq
    obtain ⟨hpV, rfl⟩ := hp; obtain ⟨hqV, rfl⟩ := hq
    have hcoord_lt : p 0 < q 0 ∨ p 1 < q 1 := by
      by_contra! hge
      exact not_le_of_gt hlt
        (hmono q hqV p hpV fun i ↦ by fin_cases i <;> [exact hge.1; exact hge.2])
    by_cases hc0 : c0 <;> by_cases hc1 : c1
    · exact hcoord_lt.elim (fun h0 ↦ ⟨0, .inl ⟨.inl ⟨rfl, hc0⟩, h0⟩⟩)
        (fun h1 ↦ ⟨1, .inl ⟨.inr ⟨rfl, hc1⟩, h1⟩⟩)
    · have heq02 := le_antisymm h00_02 (not_lt.mp fun h ↦ hc1 (.inl h))
      have heq20 := le_antisymm h20_22 (not_lt.mp fun h ↦ hc1 (.inr h))
      have hT0 : ∀ s ∈ example42Inputs, T s = val (s 0) := fun s hs ↦ by
        rcases mem_example42Inputs_iff.mp hs with rfl | rfl | rfl | rfl | rfl <;>
          first | rfl | exact heq20 | exact heq02.symm
      exact ⟨0, .inl ⟨.inl ⟨rfl, hc0⟩, lt_of_not_ge fun hge ↦
        not_le_of_gt hlt ((hT0 q hqV).trans_le ((hval_mono _ _ hge).trans_eq (hT0 p hpV).symm))⟩⟩
    · have heq20 := le_antisymm h00_20 (not_lt.mp fun h ↦ hc0 (.inl h))
      have heq02 := le_antisymm h02_22 (not_lt.mp fun h ↦ hc0 (.inr h))
      have hT1 : ∀ s ∈ example42Inputs, T s = val (s 1) := fun s hs ↦ by
        rcases mem_example42Inputs_iff.mp hs with rfl | rfl | rfl | rfl | rfl <;>
          first | rfl | exact heq20.symm | exact heq02
      exact ⟨1, .inl ⟨.inr ⟨rfl, hc1⟩, lt_of_not_ge fun hge ↦
        not_le_of_gt hlt ((hT1 q hqV).trans_le ((hval_mono _ _ hge).trans_eq (hT1 p hpV).symm))⟩⟩
    · have heq20 := le_antisymm h00_20 (not_lt.mp fun h ↦ hc0 (.inl h))
      have heq22 := le_antisymm h20_22 (not_lt.mp fun h ↦ hc1 (.inr h))
      have hmax : T q ≤ T ![2, 2] := by
        rcases mem_example42Inputs_iff.mp hqV with rfl | rfl | rfl | rfl | rfl <;>
          first | exact le_rfl | exact h20_22 | exact h02_22 | exact h11_22
                | exact h00_20.trans h20_22
      have hmin : T ![0, 0] ≤ T p := by
        rcases mem_example42Inputs_iff.mp hpV with rfl | rfl | rfl | rfl | rfl <;>
          first | exact le_rfl | exact h00_20 | exact h00_02 | exact h00_11
                | exact h00_20.trans h20_22
      exact absurd (hmax.trans ((heq20.trans heq22).symm.le.trans hmin)) (not_le_of_gt hlt)
  intro W₁ hW₁ W₂ hW₂
  exact ((minimal_unique_iff hW₀feas hsub W₁).mp (isSignedMinSet_iff.mp hW₁)).trans
    ((minimal_unique_iff hW₀feas hsub W₂).mp (isSignedMinSet_iff.mp hW₂)).symm

/-- Every output assignment on `example42Inputs` yields at most one signed min-set, despite
`example42Inputs` having a diagonal and failing cylindrical connectedness. -/
theorem subsingleton_signedMinSets_example42Inputs (T : (Fin 2 → Fin 3) → Fin 3) :
    (signedMinSets (ioDataOf example42Inputs T)).Subsingleton := by
  classical
  rcases (signedMinSets (ioDataOf example42Inputs T)).eq_empty_or_nonempty with hemp | ⟨W, hW⟩
  · rw [hemp]; exact Set.subsingleton_empty
  · obtain ⟨f₀, hf₀, _⟩ := (mem_signedMinSets_iff.mp hW).exists_eq_signedVarSupport
    obtain ⟨hunate, hfit⟩ := mem_signedModelSpace_iff.mp hf₀
    let S : Set (Fin 2) := {i | ¬ IsCoordNondec f₀ i}
    let g : (Fin 2 → Fin 3) → (Fin 2 → Fin 3) := flipCoords Fin.rev S
    let f' : (Fin 2 → Fin 3) → Fin 3 := f₀ ∘ g
    have hf'_nd : ∀ i : Fin 2, IsCoordNondec f' i := fun i ↦ isCoordNondec_iff.mpr fun x y hxy hle ↦
      if hi : i ∈ S then
        isCoordNoninc_iff.mp ((isUnate_iff.mp hunate i).resolve_left hi)
          (fun j hj ↦ by simp [g, (hxy j hj).symm]) (by simpa [g, hi] using Fin.rev_le_rev.mpr hle)
      else
        isCoordNondec_iff.mp (not_not.mp hi)
          (fun j hj ↦ by simp [g, hxy j hj]) (by simpa [g, hi] using hle)
    have hf'_mono : ∀ x y : Fin 2 → Fin 3, x ≤ y → f' x ≤ f' y := fun x y hle ↦
      (isCoordNondec_iff.mp (hf'_nd 0) (y := ![y 0, x 1])
        (fun j hj ↦ by fin_cases j <;> [exact False.elim (hj rfl); rfl]) (hle 0)).trans
      (isCoordNondec_iff.mp (hf'_nd 1) (x := ![y 0, x 1])
        (fun j hj ↦ by fin_cases j <;> [rfl; exact False.elim (hj rfl)]) (hle 1))
    have himg : g '' example42Inputs = example42Inputs := image_flipCoords_rev_example42Inputs S
    have hT'_mono : ∀ p ∈ example42Inputs, ∀ q ∈ example42Inputs,
        p ≤ q → (T ∘ g) p ≤ (T ∘ g) q := fun p hp q hq hle ↦ by
      have hfp : f' p = (T ∘ g) p :=
        hfit (g p, T (g p)) (mem_ioDataOf_iff.mpr ⟨himg ▸ ⟨p, hp, rfl⟩, rfl⟩)
      have hfq : f' q = (T ∘ g) q :=
        hfit (g q, T (g q)) (mem_ioDataOf_iff.mpr ⟨himg ▸ ⟨q, hq, rfl⟩, rfl⟩)
      exact hfp.symm.trans_le ((hf'_mono p q hle).trans_eq hfq)
    have hsub' : (signedMinSets (ioDataOf (g '' example42Inputs) (T ∘ g))).Subsingleton := by
      rw [himg]; exact subsingleton_signedMinSets_example42Inputs_of_monotone hT'_mono
    have heq_card := ncard_signedMinSets_ioDataOf_flipCoords Fin.rev_rev
      (fun _ _ ↦ Fin.rev_le_rev) S example42Inputs T
    rw [← Set.ncard_le_one_iff_subsingleton] at hsub' ⊢
    exact heq_card ▸ hsub'

/-- For every output assignment $T$ on `example42Inputs`,
`(signedMinSets (ioDataOf example42Inputs T)).ncard ≤ 1`. -/
theorem ncard_signedMinSets_example42Inputs_le_one (T : (Fin 2 → Fin 3) → Fin 3) :
    (signedMinSets (ioDataOf example42Inputs T)).ncard ≤ 1 :=
  Set.ncard_le_one_iff_subsingleton.mpr (subsingleton_signedMinSets_example42Inputs T)

/-- The 4-point ternary planar set $\{(1, 0), (1, 2), (2, 2), (0, 1)\} \subseteq \{0, 1, 2\}^2$. -/
def fig4bInputs : Set (Fin 2 → Fin 3) :=
  {![1, 0], ![1, 2], ![2, 2], ![0, 1]}

/-- Point $(0, 1)$ forms a diagonal of `fig4bInputs` of length $2$. -/
theorem hasDiagonalOfLengthAt_fig4bInputs :
    HasDiagonalOfLengthAt fig4bInputs ![0, 1] 2 := by
  refine hasDiagonalOfLengthAt_of_bounds (q₀ := ![1, 0]) (by simp [fig4bInputs]) le_rfl
    (by simp [fig4bInputs]) (by decide) (by decide) fun q hq hne ↦ ?_
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | decide

/-- The 9-point ternary spatial set with diagonal point $(0, 0, 0)$ of length $2$. -/
def fig4cInputs : Set (Fin 3 → Fin 3) :=
  {![0, 0, 0], ![0, 1, 1], ![0, 1, 2], ![1, 0, 1], ![1, 1, 0],
   ![1, 1, 1], ![1, 2, 1], ![2, 1, 0], ![2, 1, 2]}

/-- Point $(0, 0, 0)$ forms a diagonal of `fig4cInputs` of length $2$. -/
theorem hasDiagonalOfLengthAt_fig4cInputs :
    HasDiagonalOfLengthAt fig4cInputs ![0, 0, 0] 2 := by
  refine hasDiagonalOfLengthAt_of_bounds (q₀ := ![0, 1, 1]) (by simp [fig4cInputs]) le_rfl
    (by simp [fig4cInputs]) (by decide) (by decide) fun q hq hne ↦ ?_
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl hne | decide

/-- The 7-point ternary spatial set with gray point $(1, 2, 0)$ and six points in
$\{0, 2\} \times \{0, 1\} \times \{1, 2\}$. -/
def fig4dInputs : Set (Fin 3 → Fin 3) :=
  {![1, 2, 0], ![0, 0, 1], ![0, 0, 2], ![0, 1, 2], ![2, 0, 1], ![2, 1, 1], ![2, 1, 2]}

/-- Point $(1, 2, 0)$ forms a diagonal of `fig4dInputs` of length $3$. -/
theorem hasDiagonalOfLengthAt_fig4dInputs :
    HasDiagonalOfLengthAt fig4dInputs ![1, 2, 0] 3 := by
  refine hasDiagonalOfLengthAt_of_bounds (q₀ := ![0, 0, 1]) (by simp [fig4dInputs]) (by decide)
    (by simp [fig4dInputs]) (by decide) (by decide) fun q hq hne ↦ ?_
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl hne | decide

end DiagonalsAndExample42

section Example45

/-- The 4-point Boolean parity input set
$V = \{(0, 0, 0), (1, 1, 0), (0, 1, 1), (1, 0, 1)\} \subseteq \{0, 1\}^3$. -/
def example45Inputs : Set (Fin 3 → Bool) :=
  {![false, false, false], ![true, true, false], ![false, true, true], ![true, false, true]}

@[simp, grind =]
lemma mem_example45Inputs_iff {x : Fin 3 → Bool} :
    x ∈ example45Inputs ↔
      x = ![false, false, false] ∨ x = ![true, true, false] ∨
      x = ![false, true, true] ∨ x = ![true, false, true] := by
  simp [example45Inputs]

/-- The 4-point Boolean dataset assigning output `true` to $(1, 0, 1)$ and `false` to
$(0, 0, 0)$, $(1, 1, 0)$, and $(0, 1, 1)$. -/
def example45Data : Set ((Fin 3 → Bool) × Bool) :=
  {(![false, false, false], false), (![true, true, false], false),
   (![false, true, true], false), (![true, false, true], true)}

@[simp, grind =]
lemma mem_example45Data_iff {p : (Fin 3 → Bool) × Bool} :
    p ∈ example45Data ↔
      p = (![false, false, false], false) ∨ p = (![true, true, false], false) ∨
      p = (![false, true, true], false) ∨ p = (![true, false, true], true) := by
  simp [example45Data]

/-- Input set `example45Inputs` has a diagonal of length $2$. -/
theorem hasDiagonalOfLength_example45Inputs : HasDiagonalOfLength example45Inputs 2 :=
  hasDiagonalOfLength_iff.mpr ⟨![false, false, false],
    hasDiagonalOfLengthAt_of_bounds (q₀ := ![true, true, false]) (by simp) le_rfl (by simp)
      (by decide) (by decide) fun q hq hne ↦ by
        rcases mem_example45Inputs_iff.mp hq with rfl | rfl | rfl | rfl <;>
          first | exact absurd rfl hne | decide⟩

private lemma isUnsignedFeasible_example45Data_iff {Y : Set (Fin 3)} :
    IsUnsignedFeasible example45Data Y ↔
      ((0 : Fin 3) ∈ Y ∨ (1 : Fin 3) ∈ Y) ∧ ((0 : Fin 3) ∈ Y ∨ (2 : Fin 3) ∈ Y) ∧
      ((1 : Fin 3) ∈ Y ∨ (2 : Fin 3) ∈ Y) := by
  rw [isUnsignedFeasible_iff_hitting]
  refine ⟨fun h ↦ ⟨?_, ?_, ?_⟩, fun ⟨h01, h02, h12⟩ p hp q hq hne ↦ ?_⟩
  · obtain ⟨i, hiY, hcoord⟩ := h (![false, true, true], false) (by simp)
      (![true, false, true], true) (by simp) (by decide)
    fin_cases i <;> simp_all
  · obtain ⟨i, hiY, hcoord⟩ := h (![false, false, false], false) (by simp)
      (![true, false, true], true) (by simp) (by decide)
    fin_cases i <;> simp_all
  · obtain ⟨i, hiY, hcoord⟩ := h (![true, true, false], false) (by simp)
      (![true, false, true], true) (by simp) (by decide)
    fin_cases i <;> simp_all
  · rcases mem_example45Data_iff.mp hp with rfl | rfl | rfl | rfl <;>
      rcases mem_example45Data_iff.mp hq with rfl | rfl | rfl | rfl <;>
      (first
        | exact absurd rfl hne
        | exact h02.elim (fun h ↦ ⟨0, h, by decide⟩) (fun h ↦ ⟨2, h, by decide⟩)
        | exact h12.elim (fun h ↦ ⟨1, h, by decide⟩) (fun h ↦ ⟨2, h, by decide⟩)
        | exact h01.elim (fun h ↦ ⟨0, h, by decide⟩) (fun h ↦ ⟨1, h, by decide⟩))

/-- The unsigned min-sets of `example45Data` are $\{\{0, 1\}, \{0, 2\}, \{1, 2\}\}$. -/
theorem unsignedMinSets_example45Data :
    unsignedMinSets example45Data = {{0, 1}, {0, 2}, {1, 2}} := by
  ext Y
  simp only [mem_unsignedMinSets_iff, isUnsignedMinSet_iff,
    minimal_two_of_three_iff (a := (0 : Fin 3)) (b := 1) (c := 2) (by decide) (by decide)
      (by decide) (fun _ ↦ isUnsignedFeasible_example45Data_iff) Y,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-- Dataset `example45Data` has $3$ unsigned min-sets, strictly exceeding the diagonal length
$2$ of `example45Inputs`. -/
theorem ncard_unsignedMinSets_example45Data :
    (unsignedMinSets example45Data).ncard = 3 := by
  rw [unsignedMinSets_example45Data]
  exact ncard_triple_of_ne (fun h ↦ by have := Set.ext_iff.mp h 1; simp at this)
    (fun h ↦ by have := Set.ext_iff.mp h 0; simp at this)
    (fun h ↦ by have := Set.ext_iff.mp h 0; simp at this)

private lemma isSignedFeasible_example45Data_iff {Y : Set (Fin 3 ⊕ Fin 3)} :
    IsSignedFeasible example45Data Y ↔
      (Sum.inl 0 ∈ Y ∨ Sum.inr 1 ∈ Y) ∧ (Sum.inl 0 ∈ Y ∨ Sum.inl 2 ∈ Y) ∧
      (Sum.inr 1 ∈ Y ∨ Sum.inl 2 ∈ Y) := by
  rw [isSignedFeasible_iff_exists_conflictFree_hitting]
  refine ⟨fun ⟨W, hWY, _, hhit⟩ ↦ ⟨?_, ?_, ?_⟩, fun ⟨h01, h02, h12⟩ ↦ ?_⟩
  · obtain ⟨i, ⟨hl, hlt⟩ | ⟨hr, hlt⟩⟩ := hhit (![false, true, true], false) (by simp)
        (![true, false, true], true) (by simp) (by decide)
    · fin_cases i <;> first | exact .inl (hWY hl) | exact absurd hlt (by decide)
    · fin_cases i <;> first | exact .inr (hWY hr) | exact absurd hlt (by decide)
  · obtain ⟨i, ⟨hl, hlt⟩ | ⟨_, hlt⟩⟩ := hhit (![false, false, false], false) (by simp)
        (![true, false, true], true) (by simp) (by decide)
    · fin_cases i <;> [exact .inl (hWY hl); exact absurd hlt (by decide); exact .inr (hWY hl)]
    · fin_cases i <;> exact absurd hlt (by decide)
  · obtain ⟨i, ⟨hl, hlt⟩ | ⟨hr, hlt⟩⟩ := hhit (![true, true, false], false) (by simp)
        (![true, false, true], true) (by simp) (by decide)
    · fin_cases i <;> first | exact .inr (hWY hl) | exact absurd hlt (by decide)
    · fin_cases i <;> first | exact .inl (hWY hr) | exact absurd hlt (by decide)
  · let W := Y ∩ {Sum.inl 0, Sum.inr 1, Sum.inl 2}
    have hcf : IsSignConflictFree W := fun i ⟨⟨_, hl⟩, ⟨_, hr⟩⟩ ↦ by fin_cases i <;> simp_all
    refine ⟨W, Set.inter_subset_left, hcf, fun p hp q hq hlt ↦ ?_⟩
    rcases mem_example45Data_iff.mp hp with rfl | rfl | rfl | rfl <;>
      rcases mem_example45Data_iff.mp hq with rfl | rfl | rfl | rfl <;>
      (first
        | exact absurd hlt (by decide)
        | exact h02.elim (fun h ↦ ⟨0, .inl ⟨⟨h, by simp⟩, by decide⟩⟩)
            (fun h ↦ ⟨2, .inl ⟨⟨h, by simp⟩, by decide⟩⟩)
        | exact h12.elim (fun h ↦ ⟨1, .inr ⟨⟨h, by simp⟩, by decide⟩⟩)
            (fun h ↦ ⟨2, .inl ⟨⟨h, by simp⟩, by decide⟩⟩)
        | exact h01.elim (fun h ↦ ⟨0, .inl ⟨⟨h, by simp⟩, by decide⟩⟩)
            (fun h ↦ ⟨1, .inr ⟨⟨h, by simp⟩, by decide⟩⟩))

/-- The signed min-sets of `example45Data` are
$\{\{\mathrm{inl}\ 0, \mathrm{inr}\ 1\}, \{\mathrm{inr}\ 1, \mathrm{inl}\ 2\},
\{\mathrm{inl}\ 0, \mathrm{inl}\ 2\}\}$. -/
theorem signedMinSets_example45Data :
    signedMinSets example45Data =
      {{Sum.inl 0, Sum.inr 1}, {Sum.inr 1, Sum.inl 2}, {Sum.inl 0, Sum.inl 2}} := by
  ext Y
  simp only [mem_signedMinSets_iff, isSignedMinSet_iff,
    minimal_two_of_three_iff (a := Sum.inl (0 : Fin 3)) (b := Sum.inr 1) (c := Sum.inl 2)
      (by decide) (by decide) (by decide) (fun _ ↦ isSignedFeasible_example45Data_iff) Y,
    Set.mem_insert_iff, Set.mem_singleton_iff]

/-- Dataset `example45Data` has $3$ signed min-sets, strictly exceeding the diagonal length $2$
of `example45Inputs`. -/
theorem ncard_signedMinSets_example45Data :
    (signedMinSets example45Data).ncard = 3 := by
  rw [signedMinSets_example45Data]
  exact ncard_triple_of_ne (fun h ↦ by have := Set.ext_iff.mp h (Sum.inl 0); simp at this)
    (fun h ↦ by have := Set.ext_iff.mp h (Sum.inr 1); simp at this)
    (fun h ↦ by have := Set.ext_iff.mp h (Sum.inr 1); simp at this)

end Example45

section CylindersAndExample48

/-- The line cylinder $\{s \in \{0, 1, 2\}^3 \mid s_2 = 2 \land s_3 = 1\}$ equals each of
`pairCylinder ![0, 2, 1] ![2, 2, 1]`, `pairCylinder ![1, 2, 1] ![2, 2, 1]`, and
`pairCylinder ![0, 2, 1] ![1, 2, 1]`. -/
theorem fig5a_eq_pairCylinder :
    {s : Fin 3 → Fin 3 | s 1 = 2 ∧ s 2 = 1} = pairCylinder ![0, 2, 1] ![2, 2, 1] ∧
    {s : Fin 3 → Fin 3 | s 1 = 2 ∧ s 2 = 1} = pairCylinder ![1, 2, 1] ![2, 2, 1] ∧
    {s : Fin 3 → Fin 3 | s 1 = 2 ∧ s 2 = 1} = pairCylinder ![0, 2, 1] ![1, 2, 1] := by
  have ⟨h02, h12, h01⟩ : (0 : Fin 3) ≠ 2 ∧ (1 : Fin 3) ≠ 2 ∧ (0 : Fin 3) ≠ 1 := by decide
  refine ⟨?_, ?_, ?_⟩ <;>
    (ext s; simp only [Set.mem_ofPred_eq, mem_pairCylinder_iff, forall_fin3, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, h02, h12, h01, false_implies, true_implies, true_and])

/-- The plane cylinder $\{s \in \{0, 1, 2\}^3 \mid s_1 = 1\}$ equals both
`pairCylinder ![1, 0, 0] ![1, 2, 2]` and `pairCylinder ![1, 2, 0] ![1, 1, 1]`. -/
theorem fig5b_eq_pairCylinder :
    {s : Fin 3 → Fin 3 | s 0 = 1} = pairCylinder ![1, 0, 0] ![1, 2, 2] ∧
    {s : Fin 3 → Fin 3 | s 0 = 1} = pairCylinder ![1, 2, 0] ![1, 1, 1] := by
  have ⟨h02, h21, h01⟩ : (0 : Fin 3) ≠ 2 ∧ (2 : Fin 3) ≠ 1 ∧ (0 : Fin 3) ≠ 1 := by decide
  refine ⟨?_, ?_⟩ <;>
    (ext s; simp only [Set.mem_ofPred_eq, mem_pairCylinder_iff, forall_fin3, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, h02, h21, h01, false_implies, true_implies, and_true])

/-- The connected 7-point planar set
$\{(0, 0), (1, 0), (0, 1), (3, 1), (1, 2), (2, 2), (1, 3)\} \subseteq \{0, 1, 2, 3\}^2$. -/
def fig6aInputs : Set (Fin 2 → Fin 4) :=
  {![0, 0], ![1, 0], ![0, 1], ![3, 1], ![1, 2], ![2, 2], ![1, 3]}

/-- Input set `fig6aInputs` is Hamming-connected. -/
theorem isHammingConnected_fig6aInputs : IsHammingConnected fig6aInputs := by
  have heq : fig6aInputs =
      {![1, 3], ![2, 2], ![1, 2], ![3, 1], ![0, 1], ![1, 0], ![0, 0]} := by
    ext x; simp only [fig6aInputs, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  rw [heq]
  exact hc_ins ![1, 2] (hc_ins ![1, 2] (hc_ins ![1, 0] (hc_ins ![0, 1]
    (hc_ins ![0, 0] (hc_ins ![0, 0] (isHammingConnected_singleton _))))))

/-- The disconnected 7-point planar set
$\{(1, 0), (2, 0), (0, 1), (3, 1), (1, 2), (2, 2), (1, 3)\} \subseteq \{0, 1, 2, 3\}^2$. -/
def fig6bInputs : Set (Fin 2 → Fin 4) :=
  {![1, 0], ![2, 0], ![0, 1], ![3, 1], ![1, 2], ![2, 2], ![1, 3]}

/-- Input set `fig6bInputs` is not Hamming-connected, since $\{(0, 1), (3, 1)\}$ has Hamming
distance at least $2$ from the remaining five points. -/
theorem not_isHammingConnected_fig6bInputs : ¬ IsHammingConnected fig6bInputs := by
  refine not_isHammingConnected_of_cut (A := {![0, 1], ![3, 1]}) (p := ![0, 1]) (q := ![1, 0])
    (by simp [fig6bInputs]) (by simp [fig6bInputs]) (by simp) (by decide)
    fun u hu v hv hvA ↦ ?_
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | decide | exact absurd (.inl rfl) hvA | exact absurd (.inr rfl) hvA

/-- The cylindrically connected 8-point ternary spatial set
$\{(0, 0, 0), (0, 1, 0), (0, 1, 2), (1, 1, 0), (1, 1, 1), (1, 2, 0), (1, 2, 1), (2, 1, 2)\}
\subseteq \{0, 1, 2\}^3$. -/
def fig7Inputs : Set (Fin 3 → Fin 3) :=
  {![0, 0, 0], ![0, 1, 0], ![0, 1, 2], ![1, 1, 0], ![1, 1, 1], ![1, 2, 0], ![1, 2, 1], ![2, 1, 2]}

@[simp, grind =]
lemma mem_fig7Inputs_iff {x : Fin 3 → Fin 3} :
    x ∈ fig7Inputs ↔
      x = ![0, 0, 0] ∨ x = ![0, 1, 0] ∨ x = ![0, 1, 2] ∨ x = ![1, 1, 0] ∨
      x = ![1, 1, 1] ∨ x = ![1, 2, 0] ∨ x = ![1, 2, 1] ∨ x = ![2, 1, 2] := by
  simp [fig7Inputs]

/-- Input set `fig7Inputs` is cylindrically connected. -/
theorem isCylindricallyConnected_fig7Inputs : IsCylindricallyConnected fig7Inputs := by
  have hfull : IsHammingConnected fig7Inputs := by
    have heq : fig7Inputs =
        {![1, 2, 1], ![1, 2, 0], ![1, 1, 1], ![1, 1, 0], ![2, 1, 2], ![0, 1, 2], ![0, 1, 0],
          ![0, 0, 0]} := by
      ext x; simp only [mem_fig7Inputs_iff, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [heq]
    exact hc_ins ![1, 2, 0] (hc_ins ![1, 1, 0] (hc_ins ![1, 1, 0] (hc_ins ![0, 1, 0]
      (hc_ins ![0, 1, 2] (hc_ins ![0, 1, 0]
        (hc_ins ![0, 0, 0] (isHammingConnected_singleton _)))))))
  have ⟨h01, h02, h10, h12, h20, h21⟩ :
      (0 : Fin 3) ≠ 1 ∧ (0 : Fin 3) ≠ 2 ∧ (1 : Fin 3) ≠ 0 ∧
      (1 : Fin 3) ≠ 2 ∧ (2 : Fin 3) ≠ 0 ∧ (2 : Fin 3) ≠ 1 := by decide
  refine isCylindricallyConnected_fin3_of_slices hfull ?_
  rw [forall_fin3]
  refine ⟨?_, ?_, ?_⟩ <;> rw [forall_fin3] <;> refine ⟨?_, ?_, ?_⟩ <;>
    simp only [fig7Inputs, cyl_inter_insert, cyl_inter_singleton, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, h01, h02, h10, h12, h20, h21, ↓reduceIte,
      set_insert_empty]
  · exact hc_ins ![0, 1, 0] (hc_ins ![0, 1, 2] (isHammingConnected_singleton _))
  · exact hc_ins ![1, 2, 0] (hc_ins ![1, 2, 1] (hc_ins ![1, 2, 1] (isHammingConnected_singleton _)))
  · exact isHammingConnected_singleton _
  · exact isHammingConnected_singleton _
  · have heq : ({![0, 1, 0], ![0, 1, 2], ![1, 1, 0], ![1, 1, 1], ![2, 1, 2]} :
        Set (Fin 3 → Fin 3)) =
        {![1, 1, 1], ![1, 1, 0], ![0, 1, 0], ![0, 1, 2], ![2, 1, 2]} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [heq]
    exact hc_ins ![1, 1, 0] (hc_ins ![0, 1, 0] (hc_ins ![0, 1, 2]
      (hc_ins ![2, 1, 2] (isHammingConnected_singleton _))))
  · exact hc_ins ![1, 2, 1] (isHammingConnected_singleton _)
  · exact hc_ins ![0, 1, 0] (hc_ins ![1, 1, 0] (hc_ins ![1, 2, 0] (isHammingConnected_singleton _)))
  · exact hc_ins ![1, 2, 1] (isHammingConnected_singleton _)
  · exact hc_ins ![2, 1, 2] (isHammingConnected_singleton _)

/-- The non-cylindrically-connected 8-point ternary spatial set
$\{(0, 0, 0), (0, 1, 0), (0, 1, 2), (0, 2, 0), (1, 1, 1), (1, 2, 0), (1, 2, 1), (2, 1, 2)\}
\subseteq \{0, 1, 2\}^3$. -/
def fig8Inputs : Set (Fin 3 → Fin 3) :=
  {![0, 0, 0], ![0, 1, 0], ![0, 1, 2], ![0, 2, 0], ![1, 1, 1], ![1, 2, 0], ![1, 2, 1], ![2, 1, 2]}

@[simp, grind =]
lemma mem_fig8Inputs_iff {x : Fin 3 → Fin 3} :
    x ∈ fig8Inputs ↔
      x = ![0, 0, 0] ∨ x = ![0, 1, 0] ∨ x = ![0, 1, 2] ∨ x = ![0, 2, 0] ∨
      x = ![1, 1, 1] ∨ x = ![1, 2, 0] ∨ x = ![1, 2, 1] ∨ x = ![2, 1, 2] := by
  simp [fig8Inputs]

/-- In `fig8Inputs`, the slice $C_2 \cap V$ with $C_2 = \{s \mid s_2 = 1\}$ is disconnected because
$(1, 1, 1)$ has Hamming distance $2$ from $(0, 1, 0)$, $(0, 1, 2)$, and $(2, 1, 2)$. -/
theorem not_isHammingConnected_fig8Inputs_slice :
    ¬ IsHammingConnected (cylinderOf {1} ![0, 1, 0] ∩ fig8Inputs) := by
  refine not_isHammingConnected_of_cut (A := {![1, 1, 1]}) (p := ![1, 1, 1]) (q := ![0, 1, 0])
    ⟨by simp, by simp⟩ ⟨by simp, by simp⟩ rfl (by decide)
    fun u hu v ⟨hvC, hvV⟩ hvA ↦ ?_
  rw [Set.mem_singleton_iff.mp hu]
  have hv1 : v 1 = 1 := mem_cylinderOf_iff.mp hvC 1 rfl
  rcases mem_fig8Inputs_iff.mp hvV with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact absurd hv1 (by decide) | exact absurd rfl hvA | decide

/-- Input set `fig8Inputs` is not cylindrically connected. -/
theorem not_isCylindricallyConnected_fig8Inputs : ¬ IsCylindricallyConnected fig8Inputs :=
  fun h ↦ not_isHammingConnected_fig8Inputs_slice
    (isCylindricallyConnected_iff.mp h _ (isCylinder_cylinderOf {1} ![0, 1, 0]))

end CylindersAndExample48

section Example411

/-- The cylindrically connected 5-point ternary chain
$V = \{(0, 0, 0), (0, 2, 0), (2, 2, 0), (2, 2, 1), (2, 1, 1)\} \subseteq \{0, 1, 2\}^3$. -/
def example411Inputs : Set (Fin 3 → Fin 3) :=
  {![0, 0, 0], ![0, 2, 0], ![2, 2, 0], ![2, 2, 1], ![2, 1, 1]}

@[simp, grind =]
lemma mem_example411Inputs_iff {x : Fin 3 → Fin 3} :
    x ∈ example411Inputs ↔
      x = ![0, 0, 0] ∨ x = ![0, 2, 0] ∨ x = ![2, 2, 0] ∨
      x = ![2, 2, 1] ∨ x = ![2, 1, 1] := by
  simp [example411Inputs]

/-- Output assignment mapping $(2, 1, 1) \mapsto 0$ and all other inputs to $1$. -/
def example411Target (s : Fin 3 → Fin 3) : Fin 3 :=
  if s = ![2, 1, 1] then 0 else 1

@[simp, grind =]
lemma example411Target_apply (s : Fin 3 → Fin 3) :
    example411Target s = if s = ![2, 1, 1] then 0 else 1 := rfl

/-- Input set `example411Inputs` is cylindrically connected. -/
theorem isCylindricallyConnected_example411Inputs :
    IsCylindricallyConnected example411Inputs := by
  have hfull : IsHammingConnected example411Inputs :=
    hc_ins ![0, 2, 0] (hc_ins ![2, 2, 0] (hc_ins ![2, 2, 1]
      (hc_ins ![2, 1, 1] (isHammingConnected_singleton _))))
  have ⟨h01, h02, h10, h12, h20, h21⟩ :
      (0 : Fin 3) ≠ 1 ∧ (0 : Fin 3) ≠ 2 ∧ (1 : Fin 3) ≠ 0 ∧
      (1 : Fin 3) ≠ 2 ∧ (2 : Fin 3) ≠ 0 ∧ (2 : Fin 3) ≠ 1 := by decide
  refine isCylindricallyConnected_fin3_of_slices hfull ?_
  rw [forall_fin3]
  refine ⟨?_, ?_, ?_⟩ <;> rw [forall_fin3] <;> refine ⟨?_, ?_, ?_⟩ <;>
    simp only [example411Inputs, cyl_inter_insert, cyl_inter_singleton, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, h01, h02, h10, h12, h20, h21, ↓reduceIte,
      set_insert_empty]
  · exact hc_ins ![0, 2, 0] (isHammingConnected_singleton _)
  · exact isHammingConnected_empty
  · exact hc_ins ![2, 2, 1] (hc_ins ![2, 1, 1] (isHammingConnected_singleton _))
  · exact isHammingConnected_singleton _
  · exact isHammingConnected_singleton _
  · exact hc_ins ![2, 2, 0] (hc_ins ![2, 2, 1] (isHammingConnected_singleton _))
  · exact hc_ins ![0, 2, 0] (hc_ins ![2, 2, 0] (isHammingConnected_singleton _))
  · exact hc_ins ![2, 1, 1] (isHammingConnected_singleton _)
  · exact isHammingConnected_empty

/-- Every proper Hamming-connected subset of $C \cap \mathrm{example411Inputs}$ extends strictly
to a larger Hamming-connected subset inside $C \cap \mathrm{example411Inputs}$. -/
theorem exists_ssubset_isHammingConnected_example411Inputs :
    ∀ C, IsCylinder C → ∀ S, S ⊂ C ∩ example411Inputs → IsHammingConnected S →
      ∃ S', S ⊂ S' ∧ S' ⊆ C ∩ example411Inputs ∧ IsHammingConnected S' :=
  ((unsignedMinSet_unique_tfae (β := Fin 3) example411Inputs).out 3 2).mp
    isCylindricallyConnected_example411Inputs

private lemma isSignedFeasible_example411_iff {Y : Set (Fin 3 ⊕ Fin 3)} :
    IsSignedFeasible (ioDataOf example411Inputs example411Target) Y ↔
      Sum.inl 1 ∈ Y ∧ (Sum.inr 0 ∈ Y ∨ Sum.inr 2 ∈ Y) := by
  refine ⟨fun hY ↦ ?_, fun ⟨h1, h02⟩ ↦ ?_⟩
  · obtain ⟨W, hWY, hcf, hhit⟩ := isSignedFeasible_iff_exists_conflictFree_hitting.mp hY
    have hne1 : (![2, 2, 1] : Fin 3 → Fin 3) ≠ ![2, 1, 1] := by decide
    have hne2 : (![0, 0, 0] : Fin 3 → Fin 3) ≠ ![2, 1, 1] := by decide
    have hW1 : Sum.inl 1 ∈ W := by
      obtain ⟨i, ⟨hl, hlt⟩ | ⟨_, hlt⟩⟩ := hhit (![2, 1, 1], 0) (by simp) (![2, 2, 1], 1)
          (by simp [hne1]) (by decide)
      · fin_cases i <;> [exact absurd hlt (by decide); exact hl; exact absurd hlt (by decide)]
      · fin_cases i <;> exact absurd hlt (by decide)
    refine ⟨hWY hW1, ?_⟩
    obtain ⟨i, ⟨_, hlt⟩ | ⟨hr, hlt⟩⟩ := hhit (![2, 1, 1], 0) (by simp) (![0, 0, 0], 1)
        (by simp [hne2]) (by decide)
    · fin_cases i <;> exact absurd hlt (by decide)
    · fin_cases i <;> [exact .inl (hWY hr); exact False.elim (hcf 1 ⟨hW1, hr⟩); exact .inr (hWY hr)]
  · have hhit_r : ∀ r : Fin 3, (r = 0 ∨ r = 2) → r ∈ Sum.inr ⁻¹' Y →
        IsSignedFeasible (ioDataOf example411Inputs example411Target) Y := by
      rintro r hr hrY
      have hcf : IsSignConflictFree ({Sum.inr r, Sum.inl 1} : Set (Fin 3 ⊕ Fin 3)) :=
        fun i ⟨hl, hr'⟩ ↦ by rcases hr with rfl | rfl <;> fin_cases i <;> simp_all
      refine IsSignedFeasible.mono (Y₁ := {Sum.inr r, Sum.inl 1}) ?_
        (fun x hx ↦ by rcases hx with rfl | rfl <;> assumption)
      rw [isSignedFeasible_uniqueLow_iff (p₀ := ![2, 1, 1]) (b₀ := 0) (b₁ := 1)
        (by simp) (by simp) (fun q _ hqp ↦ by simp [hqp]) (by decide) hcf]
      intro q hq hqp
      rcases mem_example411Inputs_iff.mp hq with rfl | rfl | rfl | rfl | rfl
      · rcases hr with rfl | rfl
        · exact ⟨0, .inr ⟨by simp, by decide⟩⟩
        · exact ⟨2, .inr ⟨by simp, by decide⟩⟩
      · exact ⟨1, .inl ⟨by simp, by decide⟩⟩
      · exact ⟨1, .inl ⟨by simp, by decide⟩⟩
      · exact ⟨1, .inl ⟨by simp, by decide⟩⟩
      · exact absurd rfl hqp
    exact h02.elim (hhit_r 0 (.inl rfl)) (hhit_r 2 (.inr rfl))

/-- Although `example411Inputs` is cylindrically connected, `example411Target` yields two distinct
signed min-sets $\{\mathrm{inr}\ 0, \mathrm{inl}\ 1\}$ and
$\{\mathrm{inl}\ 1, \mathrm{inr}\ 2\}$. -/
theorem signedMinSets_example411 :
    signedMinSets (ioDataOf example411Inputs example411Target) =
      {{Sum.inr 0, Sum.inl 1}, {Sum.inl 1, Sum.inr 2}} := by
  ext Y
  rw [mem_signedMinSets_iff, isSignedMinSet_iff,
    minimal_two_or_iff (a := Sum.inr (0 : Fin 3)) (b := Sum.inr 2) (c := Sum.inl 1)
      (by decide) (by decide) (by decide) (fun _ ↦ isSignedFeasible_example411_iff) Y]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.pair_comm (Sum.inr (2 : Fin 3))]

/-- Dataset `ioDataOf example411Inputs example411Target` has cardinality-$2$ `signedMinSets`. -/
theorem ncard_signedMinSets_example411 :
    (signedMinSets (ioDataOf example411Inputs example411Target)).ncard = 2 := by
  rw [signedMinSets_example411]
  exact Set.ncard_pair (fun h ↦ by have := Set.ext_iff.mp h (Sum.inr 0); simp at this)

end Example411

section DesignOfExperiments

/-- Ground-truth unate Boolean function $f(x_1, x_2, x_3) = x_1 \vee \neg x_3$. -/
def example413Fn (x : Fin 3 → Bool) : Bool := x 0 || !x 2

@[simp, grind =]
lemma example413Fn_apply (x : Fin 3 → Bool) : example413Fn x = (x 0 || !x 2) := rfl

/-- Boolean function `example413Fn` is unate. -/
theorem isUnate_example413Fn : IsUnate example413Fn := by
  rw [isUnate_iff]; intro i; fin_cases i
  · refine .inl (isCoordNondec_iff.mpr fun x y hxy hle ↦ ?_)
    change x 0 ≤ y 0 at hle; simp only [example413Fn_apply, hxy 2 (by decide)]
    revert hle; cases x 0 <;> cases y 0 <;> cases y 2 <;> decide
  · exact .inl (isCoordNondec_iff.mpr fun x y hxy _ ↦ by
      simp only [example413Fn_apply, hxy 0 (by decide), hxy 2 (by decide), le_rfl])
  · refine .inr (isCoordNoninc_iff.mpr fun x y hxy hle ↦ ?_)
    change x 2 ≤ y 2 at hle; simp only [example413Fn_apply, hxy 0 (by decide)]
    revert hle; cases y 0 <;> cases x 2 <;> cases y 2 <;> decide

/-- Initial 4-point Boolean input set
$V = \{(0, 0, 0), (1, 0, 0), (1, 0, 1), (0, 1, 1)\} \subseteq \{0, 1\}^3$. -/
def example413Inputs : Set (Fin 3 → Bool) :=
  {![false, false, false], ![true, false, false], ![true, false, true], ![false, true, true]}

@[simp, grind =]
lemma mem_example413Inputs_iff {x : Fin 3 → Bool} :
    x ∈ example413Inputs ↔
      x = ![false, false, false] ∨ x = ![true, false, false] ∨
      x = ![true, false, true] ∨ x = ![false, true, true] := by
  simp [example413Inputs]

/-- The four unobserved Boolean inputs outside `example413Inputs`. -/
theorem compl_example413Inputs :
    example413Inputsᶜ =
      {![false, true, false], ![true, true, false], ![true, true, true],
        ![false, false, true]} := by
  ext x
  have hx : x = ![x 0, x 1, x 2] := funext fun i ↦ by fin_cases i <;> rfl
  rw [hx]; cases x 0 <;> cases x 1 <;> cases x 2 <;>
    simp only [Set.mem_compl_iff, mem_example413Inputs_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff] <;> decide

/-- Slice $\{s \mid s_1 = 0\} \cap \mathrm{example413Inputs}$ is not Hamming-connected. -/
theorem not_isHammingConnected_example413Inputs_slice :
    ¬ IsHammingConnected ({s : Fin 3 → Bool | s 0 = false} ∩ example413Inputs) := by
  refine not_isHammingConnected_of_cut
    (S := {s : Fin 3 → Bool | s 0 = false} ∩ example413Inputs)
    (A := {![false, false, false]}) (p := ![false, false, false]) (q := ![false, true, true])
    ⟨rfl, by simp⟩ ⟨rfl, by simp⟩ rfl (by decide) fun u hu v ⟨hv0, hvV⟩ hvA ↦ ?_
  rw [Set.mem_singleton_iff.mp hu]
  rcases mem_example413Inputs_iff.mp hvV with rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl hvA | exact absurd hv0 (by decide) | decide

/-- Input set `example413Inputs` is not cylindrically connected. -/
theorem not_isCylindricallyConnected_example413Inputs :
    ¬ IsCylindricallyConnected example413Inputs := by
  intro h
  have hC := isCylindricallyConnected_iff.mp h (cylinderOf {0} ![false, false, false])
    (isCylinder_cylinderOf {0} ![false, false, false])
  have heq : cylinderOf {0} ![false, false, false] ∩ example413Inputs =
      {s : Fin 3 → Bool | s 0 = false} ∩ example413Inputs := by ext s; simp
  exact not_isHammingConnected_example413Inputs_slice (heq ▸ hC)

private lemma hit_p011_iff {Z : Set (Fin 3 ⊕ Fin 3)} {q : Fin 3 → Bool} :
    (∃ i : Fin 3,
      (Sum.inl i ∈ Z ∧ (![false, true, true] : Fin 3 → Bool) i < q i) ∨
      (Sum.inr i ∈ Z ∧ q i < (![false, true, true] : Fin 3 → Bool) i)) ↔
    (Sum.inl 0 ∈ Z ∧ q 0 = true) ∨ (Sum.inr 1 ∈ Z ∧ q 1 = false) ∨
      (Sum.inr 2 ∈ Z ∧ q 2 = false) := by
  rw [exists_fin3]
  have hbt : ∀ b : Bool, (false < b ↔ b = true) ∧ ¬ (b < false) ∧
      ¬ (true < b) ∧ (b < true ↔ b = false) := fun b ↦ by cases b <;> decide
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    (hbt (q 0)).1, (hbt (q 0)).2.1, (hbt (q 1)).2.2.1, (hbt (q 1)).2.2.2,
    (hbt (q 2)).2.2.1, (hbt (q 2)).2.2.2, and_false, or_false, false_or]

private lemma isSignedFeasible_p011_iff {V : Set (Fin 3 → Bool)}
    (hp₀V : ![false, true, true] ∈ V)
    (hother : ∀ q ∈ V, q ≠ ![false, true, true] → example413Fn q = true)
    {Y : Set (Fin 3 ⊕ Fin 3)} :
    IsSignedFeasible (ioDataOf V example413Fn) Y ↔
      ∀ q ∈ V, q ≠ ![false, true, true] →
        (Sum.inl 0 ∈ Y ∧ q 0 = true) ∨ (Sum.inr 1 ∈ Y ∧ q 1 = false) ∨
          (Sum.inr 2 ∈ Y ∧ q 2 = false) := by
  refine ⟨fun hY q hqV hqp ↦ ?_, fun hall ↦ ?_⟩
  · obtain ⟨W, hWY, _, hhit⟩ := isSignedFeasible_iff_exists_conflictFree_hitting.mp hY
    obtain ⟨i, hi⟩ := hhit (![false, true, true], false) (mem_ioDataOf_iff.mpr ⟨hp₀V, rfl⟩)
      (q, true) (mem_ioDataOf_iff.mpr ⟨hqV, hother q hqV hqp⟩) Bool.false_lt_true
    dsimp only at hi
    rcases hit_p011_iff.mp ⟨i, hi⟩ with ⟨h, c⟩ | ⟨h, c⟩ | ⟨h, c⟩
    · exact .inl ⟨hWY h, c⟩
    · exact .inr (.inl ⟨hWY h, c⟩)
    · exact .inr (.inr ⟨hWY h, c⟩)
  · let W := Y ∩ {Sum.inl 0, Sum.inr 1, Sum.inr 2}
    have hcf : IsSignConflictFree W := fun i ⟨⟨_, hl⟩, ⟨_, hr⟩⟩ ↦ by fin_cases i <;> simp_all
    refine IsSignedFeasible.mono (Y₁ := W) ?_ Set.inter_subset_left
    rw [isSignedFeasible_uniqueLow_iff hp₀V rfl hother Bool.false_lt_true hcf]
    intro q hqV hqp; rw [hit_p011_iff]
    rcases hall q hqV hqp with ⟨h, c⟩ | ⟨h, c⟩ | ⟨h, c⟩
    · exact .inl ⟨⟨h, by simp⟩, c⟩
    · exact .inr (.inl ⟨⟨h, by simp⟩, c⟩)
    · exact .inr (.inr ⟨⟨h, by simp⟩, c⟩)

/-- Initial dataset `ioDataOf example413Inputs example413Fn` has two signed min-sets:
$\{\mathrm{inr}\ 1\}$ and $\{\mathrm{inl}\ 0, \mathrm{inr}\ 2\}$. -/
theorem signedMinSets_example413 :
    signedMinSets (ioDataOf example413Inputs example413Fn) =
      {{Sum.inr 1}, {Sum.inl 0, Sum.inr 2}} := by
  have hother : ∀ q ∈ example413Inputs, q ≠ ![false, true, true] → example413Fn q = true := by
    intro q hq hqp; rcases mem_example413Inputs_iff.mp hq with rfl | rfl | rfl | rfl <;>
      first | rfl | exact absurd rfl hqp
  have hiff : ∀ Y, IsSignedFeasible (ioDataOf example413Inputs example413Fn) Y ↔
      Sum.inr 1 ∈ Y ∨ (Sum.inl 0 ∈ Y ∧ Sum.inr 2 ∈ Y) := fun Y ↦ by
    rw [isSignedFeasible_p011_iff (by simp) hother]
    refine ⟨fun h ↦ ?_, fun h q hq hqp ↦ ?_⟩
    · have h1 := h ![false, false, false] (by simp) (by decide)
      have h2 := h ![true, false, true] (by simp) (by decide)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Bool.false_eq_true, Bool.true_eq_false, and_false, and_true, false_or, or_false] at h1 h2
      tauto
    · rcases mem_example413Inputs_iff.mp hq with rfl | rfl | rfl | rfl
      · exact h.elim (fun h1 ↦ .inr (.inl ⟨h1, rfl⟩)) (fun ⟨_, h2⟩ ↦ .inr (.inr ⟨h2, rfl⟩))
      · exact h.elim (fun h1 ↦ .inr (.inl ⟨h1, rfl⟩)) (fun ⟨h0, _⟩ ↦ .inl ⟨h0, rfl⟩)
      · exact h.elim (fun h1 ↦ .inr (.inl ⟨h1, rfl⟩)) (fun ⟨h0, _⟩ ↦ .inl ⟨h0, rfl⟩)
      · exact absurd rfl hqp
  ext Y; exact minimal_singleton_or_pair_iff (by decide) (by decide) hiff Y

/-- Single-point extension `insert p example413Inputs` is cylindrically connected if and only if
$p = (0, 0, 1)$. -/
theorem isCylindricallyConnected_insert_example413Inputs_iff {p : Fin 3 → Bool} :
    IsCylindricallyConnected (insert p example413Inputs) ↔ p = ![false, false, true] := by
  refine ⟨fun hconn ↦ ?_, fun hp ↦ ?_⟩
  · by_cases hpV : p ∈ example413Inputs
    · rw [Set.insert_eq_of_mem hpV] at hconn
      exact False.elim (not_isCylindricallyConnected_example413Inputs hconn)
    · have hpC : p ∈ example413Inputsᶜ := hpV
      rw [compl_example413Inputs] at hpC
      have hp0_disconn : ∀ q : Fin 3 → Bool, q 0 = true →
          ¬ IsCylindricallyConnected (insert q example413Inputs) := fun q hq0 hq ↦ by
        have hC := isCylindricallyConnected_iff.mp hq (cylinderOf {0} (fun _ ↦ false))
          (isCylinder_cylinderOf {0} _)
        have heq : cylinderOf {0} (fun _ ↦ false) ∩ insert q example413Inputs =
            {s : Fin 3 → Bool | s 0 = false} ∩ example413Inputs := by
          simp only [cyl_inter_insert, hq0, Bool.true_eq_false, ↓reduceIte]; ext s; simp
        exact not_isHammingConnected_example413Inputs_slice (heq ▸ hC)
      rcases hpC with rfl | rfl | rfl | rfl
      · exfalso
        refine not_isHammingConnected_of_cut
          (S := cylinderOf {2} ![false, false, true] ∩
            insert ![false, true, false] example413Inputs)
          (A := {![true, false, true]}) (p := ![true, false, true]) (q := ![false, true, true])
          ⟨by simp, by simp⟩ ⟨by simp, by simp⟩ rfl (by decide)
          (fun u hu v ⟨hv2, hvV⟩ hvA ↦ ?_)
          (isCylindricallyConnected_iff.mp hconn _ (isCylinder_cylinderOf {2} _))
        rw [Set.mem_singleton_iff.mp hu]
        have hvz : v 2 = true := mem_cylinderOf_iff.mp hv2 2 rfl
        rcases hvV with rfl | hmem
        · exact absurd hvz (by decide)
        · rcases mem_example413Inputs_iff.mp hmem with rfl | rfl | rfl | rfl <;>
            first | exact absurd hvz (by decide) | exact absurd rfl hvA | decide
      · exact False.elim (hp0_disconn _ rfl hconn)
      · exact False.elim (hp0_disconn _ rfl hconn)
      · rfl
  · subst hp
    have hfull : IsHammingConnected (insert ![false, false, true] example413Inputs) := by
      have heq : insert ![false, false, true] example413Inputs =
          {![false, true, true], ![false, false, true], ![true, false, true],
            ![true, false, false], ![false, false, false]} := by
        ext x; simp only [Set.mem_insert_iff, mem_example413Inputs_iff, Set.mem_singleton_iff]
        tauto
      rw [heq]
      exact hc_ins ![false, false, true] (hc_ins ![false, false, false]
        (hc_ins ![true, false, false] (hc_ins ![false, false, false]
          (isHammingConnected_singleton _))))
    refine isCylindricallyConnected_fin3_of_slices hfull ?_
    rw [forall_fin3]
    refine ⟨?_, ?_, ?_⟩ <;> rw [Bool.forall_bool] <;> refine ⟨?_, ?_⟩ <;>
      simp only [example413Inputs, cyl_inter_insert, cyl_inter_singleton, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
        set_insert_empty]
    · rw [Set.insert_comm]
      exact hc_ins ![false, false, true]
        (hc_ins ![false, true, true] (isHammingConnected_singleton _))
    · exact hc_ins ![true, false, true] (isHammingConnected_singleton _)
    · exact hc_ins ![false, false, false] (hc_ins ![true, false, false]
        (hc_ins ![true, false, true] (isHammingConnected_singleton _)))
    · exact isHammingConnected_singleton _
    · exact hc_ins ![true, false, false] (isHammingConnected_singleton _)
    · rw [Set.insert_comm]
      exact hc_ins ![false, false, true]
        (hc_ins ![false, true, true] (isHammingConnected_singleton _))

/-- Adjoining $(0, 0, 1)$ to `example413Inputs` guarantees at most one signed min-set for every
Boolean output assignment $T$. -/
theorem subsingleton_signedMinSets_insert_example413Inputs (T : (Fin 3 → Bool) → Bool) :
    (signedMinSets (ioDataOf (insert ![false, false, true] example413Inputs) T)).Subsingleton :=
  forall_subsingleton_signedMinSets_bool_iff_isCylindricallyConnected.mpr
    (isCylindricallyConnected_insert_example413Inputs_iff.mpr rfl) T

/-- Adjoining $(0, 0, 1)$ to `example413Inputs` under `example413Fn` recovers the unique signed
min-set $\{\mathrm{inl}\ 0, \mathrm{inr}\ 2\}$. -/
theorem signedMinSets_insert_opt_example413 :
    signedMinSets (ioDataOf (insert ![false, false, true] example413Inputs) example413Fn) =
      {{Sum.inl 0, Sum.inr 2}} := by
  let D := ioDataOf (insert (![false, false, true] : Fin 3 → Bool) example413Inputs) example413Fn
  have hsub : ∀ Y, IsSignedFeasible D Y → {Sum.inl 0, Sum.inr 2} ⊆ Y := by
    intro Y hY l hl
    obtain ⟨W, hWY, _, hhit⟩ := isSignedFeasible_iff_exists_conflictFree_hitting.mp hY
    rcases hl with rfl | rfl
    · obtain ⟨i, ⟨hlW, hlt⟩ | ⟨_, hlt⟩⟩ := hhit (![false, false, true], false) (by simp [D])
        (![true, false, true], true) (by simp [D]) (by decide)
      · fin_cases i <;> [exact hWY hlW; exact absurd hlt (by decide); exact absurd hlt (by decide)]
      · fin_cases i <;> exact absurd hlt (by decide)
    · obtain ⟨i, ⟨_, hlt⟩ | ⟨hrW, hlt⟩⟩ := hhit (![false, false, true], false) (by simp [D])
        (![false, false, false], true) (by simp [D]) (by decide)
      · fin_cases i <;> exact absurd hlt (by decide)
      · fin_cases i <;> [exact absurd hlt (by decide); exact absurd hlt (by decide); exact hWY hrW]
  have hsupp : signedVarSupport example413Fn ⊆ {Sum.inl 0, Sum.inr 2} := by
    rintro (i | i) hi
    · have hact := mem_posVarSupport_iff.mp (inl_mem_signedVarSupport_iff.mp hi)
      fin_cases i <;> [simp; skip; skip]
      · obtain ⟨x, y, hxy, hne⟩ := dependsOnCoord_iff.mp hact.2
        exact absurd (by simp [example413Fn_apply, hxy 0 (by decide), hxy 2 (by decide)]) hne
      · exact absurd (isCoordNondec_iff.mp hact.1 (x := ![false, false, false])
          (y := ![false, false, true])
          (fun j hj ↦ by fin_cases j <;> [rfl; rfl; exact False.elim (hj rfl)]) (by decide))
          (by decide)
    · have hinh := mem_negVarSupport_iff.mp (inr_mem_signedVarSupport_iff.mp hi)
      fin_cases i <;> [skip; skip; simp]
      · exact absurd (isCoordNoninc_iff.mp hinh.1 (x := ![false, false, true])
          (y := ![true, false, true])
          (fun j hj ↦ by fin_cases j <;> [exact False.elim (hj rfl); rfl; rfl]) (by decide))
          (by decide)
      · obtain ⟨x, y, hxy, hne⟩ := dependsOnCoord_iff.mp hinh.2
        exact absurd (by simp [example413Fn_apply, hxy 0 (by decide), hxy 2 (by decide)]) hne
  ext Y
  exact minimal_unique_iff ⟨example413Fn, isUnate_example413Fn.mem_signedModelSpace_ioDataOf _,
    hsupp⟩ hsub Y

/-- Each of the three non-cylindrically-connected single-point extensions of `example413Inputs`
yields at least two signed min-sets under `example413Fn`. -/
theorem two_le_ncard_signedMinSets_insert_other_example413 {p : Fin 3 → Bool}
    (hp : p ∈ ({![false, true, false], ![true, true, false], ![true, true, true]} :
      Set (Fin 3 → Bool))) :
    2 ≤ (signedMinSets (ioDataOf (insert p example413Inputs) example413Fn)).ncard := by
  have hpair_le : ∀ (p₀ : Fin 3 → Bool) (W₁ W₂ : Set (Fin 3 ⊕ Fin 3)), W₁ ≠ W₂ →
      IsSignedMinSet (ioDataOf (insert p₀ example413Inputs) example413Fn) W₁ →
      IsSignedMinSet (ioDataOf (insert p₀ example413Inputs) example413Fn) W₂ →
      2 ≤ (signedMinSets (ioDataOf (insert p₀ example413Inputs) example413Fn)).ncard :=
    fun p₀ W₁ W₂ hne h₁ h₂ ↦ (Set.ncard_pair hne) ▸ Set.ncard_le_ncard
      (s := ({W₁, W₂} : Set (Set (Fin 3 ⊕ Fin 3))))
      (fun W hW ↦ by rcases hW with rfl | rfl <;> assumption)
  have hother : ∀ p₀ : Fin 3 → Bool, example413Fn p₀ = true →
      ∀ q ∈ insert p₀ example413Inputs, q ≠ ![false, true, true] → example413Fn q = true := by
    rintro p₀ hp₀ q (rfl | hq) hne
    · exact hp₀
    · rcases mem_example413Inputs_iff.mp hq with rfl | rfl | rfl | rfl <;>
        first | rfl | exact absurd rfl hne
  rcases hp with rfl | rfl | rfl
  · have hiff : ∀ Y, IsSignedFeasible
        (ioDataOf (insert ![false, true, false] example413Inputs) example413Fn) Y ↔
        Sum.inr 2 ∈ Y ∧ (Sum.inl 0 ∈ Y ∨ Sum.inr 1 ∈ Y) := fun Y ↦ by
      rw [isSignedFeasible_p011_iff (by simp) (hother _ rfl)]
      refine ⟨fun h ↦ ?_, fun ⟨h2, h01⟩ q hq hqp ↦ ?_⟩
      · have a1 := h ![false, true, false] (by simp) (by decide)
        have a2 := h ![true, false, true] (by simp) (by decide)
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Bool.false_eq_true, Bool.true_eq_false, and_false, and_true, false_or, or_false] at a1 a2
        exact ⟨a1, a2⟩
      · rcases hq with rfl | hq'
        · exact .inr (.inr ⟨h2, rfl⟩)
        · rcases mem_example413Inputs_iff.mp hq' with rfl | rfl | rfl | rfl <;>
            (first
              | exact .inr (.inr ⟨h2, rfl⟩)
              | exact absurd rfl hqp
              | exact h01.elim (fun h0 ↦ .inl ⟨h0, rfl⟩) (fun h1 ↦ .inr (.inl ⟨h1, rfl⟩)))
    exact hpair_le ![false, true, false] {Sum.inl 0, Sum.inr 2} {Sum.inr 1, Sum.inr 2}
      (fun h ↦ by have := Set.ext_iff.mp h (Sum.inl 0); simp at this)
      ((minimal_two_or_iff (by decide) (by decide) (by decide) hiff _).mpr (.inl rfl))
      ((minimal_two_or_iff (by decide) (by decide) (by decide) hiff _).mpr (.inr rfl))
  · have hiff : ∀ Y, IsSignedFeasible
        (ioDataOf (insert ![true, true, false] example413Inputs) example413Fn) Y ↔
        (Sum.inl 0 ∈ Y ∨ Sum.inr 1 ∈ Y) ∧ (Sum.inl 0 ∈ Y ∨ Sum.inr 2 ∈ Y) ∧
        (Sum.inr 1 ∈ Y ∨ Sum.inr 2 ∈ Y) := fun Y ↦ by
      rw [isSignedFeasible_p011_iff (by simp) (hother _ rfl)]
      refine ⟨fun h ↦ ?_, fun ⟨h01, h02, h12⟩ q hq hqp ↦ ?_⟩
      · have a1 := h ![true, false, true] (by simp) (by decide)
        have a2 := h ![true, true, false] (by simp) (by decide)
        have a3 := h ![false, false, false] (by simp) (by decide)
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Bool.false_eq_true,
          Bool.true_eq_false, and_false, and_true, false_or, or_false] at a1 a2 a3
        exact ⟨a1, a2, a3⟩
      · rcases hq with rfl | hq'
        · exact h02.elim (fun h0 ↦ .inl ⟨h0, rfl⟩) (fun h2 ↦ .inr (.inr ⟨h2, rfl⟩))
        · rcases mem_example413Inputs_iff.mp hq' with rfl | rfl | rfl | rfl <;>
            (first
              | exact absurd rfl hqp
              | exact h12.elim (fun h1 ↦ .inr (.inl ⟨h1, rfl⟩)) (fun h2 ↦ .inr (.inr ⟨h2, rfl⟩))
              | exact h01.elim (fun h0 ↦ .inl ⟨h0, rfl⟩) (fun h1 ↦ .inr (.inl ⟨h1, rfl⟩)))
    exact hpair_le ![true, true, false] {Sum.inl 0, Sum.inr 1} {Sum.inr 1, Sum.inr 2}
      (fun h ↦ by have := Set.ext_iff.mp h (Sum.inl 0); simp at this)
      ((minimal_two_of_three_iff (by decide) (by decide) (by decide) hiff _).mpr (.inl rfl))
      ((minimal_two_of_three_iff (by decide) (by decide) (by decide) hiff _).mpr (.inr (.inl rfl)))
  · have hiff : ∀ Y, IsSignedFeasible
        (ioDataOf (insert ![true, true, true] example413Inputs) example413Fn) Y ↔
        Sum.inl 0 ∈ Y ∧ (Sum.inr 1 ∈ Y ∨ Sum.inr 2 ∈ Y) := fun Y ↦ by
      rw [isSignedFeasible_p011_iff (by simp) (hother _ rfl)]
      refine ⟨fun h ↦ ?_, fun ⟨h0, h12⟩ q hq hqp ↦ ?_⟩
      · have a1 := h ![true, true, true] (by simp) (by decide)
        have a2 := h ![false, false, false] (by simp) (by decide)
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Bool.false_eq_true, Bool.true_eq_false, and_false, and_true, false_or, or_false] at a1 a2
        exact ⟨a1, a2⟩
      · rcases hq with rfl | hq'
        · exact .inl ⟨h0, rfl⟩
        · rcases mem_example413Inputs_iff.mp hq' with rfl | rfl | rfl | rfl <;>
            (first
              | exact .inl ⟨h0, rfl⟩
              | exact absurd rfl hqp
              | exact h12.elim (fun h1 ↦ .inr (.inl ⟨h1, rfl⟩)) (fun h2 ↦ .inr (.inr ⟨h2, rfl⟩)))
    exact hpair_le ![true, true, true] {Sum.inr 1, Sum.inl 0} {Sum.inr 2, Sum.inl 0}
      (fun h ↦ by have := Set.ext_iff.mp h (Sum.inr 1); simp at this)
      ((minimal_two_or_iff (by decide) (by decide) (by decide) hiff _).mpr (.inl rfl))
      ((minimal_two_or_iff (by decide) (by decide) (by decide) hiff _).mpr (.inr rfl))

/-- Ground-truth ternary planar function $f(x_1, x_2) = (x_1^2 + x_1) \bmod 3$. -/
def example414Fn (x : Fin 2 → Fin 3) : Fin 3 :=
  ⟨((x 0).1 ^ 2 + (x 0).1) % 3, Nat.mod_lt _ (by decide)⟩

@[simp, grind =]
lemma example414Fn_apply (x : Fin 2 → Fin 3) :
    example414Fn x = ⟨((x 0).1 ^ 2 + (x 0).1) % 3, Nat.mod_lt _ (by decide)⟩ := rfl

/-- Initial 3-point ternary planar input set
$V = \{(0, 0), (2, 0), (1, 2)\} \subseteq \{0, 1, 2\}^2$. -/
def example414Inputs : Set (Fin 2 → Fin 3) :=
  {![0, 0], ![2, 0], ![1, 2]}

@[simp, grind =]
lemma mem_example414Inputs_iff {x : Fin 2 → Fin 3} :
    x ∈ example414Inputs ↔ x = ![0, 0] ∨ x = ![2, 0] ∨ x = ![1, 2] := by
  simp [example414Inputs]

/-- The six unobserved ternary planar inputs outside `example414Inputs`. -/
theorem compl_example414Inputs :
    example414Inputsᶜ =
      {![0, 2], ![2, 2], ![1, 0], ![0, 1], ![1, 1], ![2, 1]} := by
  ext x
  obtain ⟨a, ha⟩ : ∃ a, x 0 = a := ⟨x 0, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, x 1 = b := ⟨x 1, rfl⟩
  have hx : x = ![a, b] := funext fun i ↦ by fin_cases i <;> [exact ha; exact hb]
  rw [hx]; fin_cases a <;> fin_cases b <;>
    simp only [Set.mem_compl_iff, mem_example414Inputs_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff] <;> decide

/-- Input set `example414Inputs` is not cylindrically connected. -/
theorem not_isCylindricallyConnected_example414Inputs :
    ¬ IsCylindricallyConnected example414Inputs := by
  rw [isCylindricallyConnected_fin2_iff]
  refine not_isHammingConnected_of_cut (A := {![1, 2]}) (p := ![1, 2]) (q := ![0, 0])
    (by simp) (by simp) rfl (by decide) fun u hu v hv hvA ↦ ?_
  rw [Set.mem_singleton_iff.mp hu]
  rcases mem_example414Inputs_iff.mp hv with rfl | rfl | rfl <;>
    first | exact absurd rfl hvA | decide

/-- Initial dataset `ioDataOf example414Inputs example414Fn` has two unsigned min-sets:
$\{0\}$ and $\{1\}$. -/
theorem unsignedMinSets_example414 :
    unsignedMinSets (ioDataOf example414Inputs example414Fn) = {{0}, {1}} := by
  have hiff : ∀ Y,
      IsUnsignedFeasible (ioDataOf example414Inputs example414Fn) Y ↔
      (0 : Fin 2) ∈ Y ∨ (1 : Fin 2) ∈ Y := fun Y ↦ by
    rw [isUnsignedFeasible_iff_hitting]
    refine ⟨fun h ↦ ?_, ?_⟩
    · obtain ⟨i, hiY, _⟩ := h (![0, 0], 0) (by simp) (![1, 2], 2) (by simp) (by decide)
      fin_cases i <;> [exact .inl hiY; exact .inr hiY]
    · rintro h ⟨p, tp⟩ hp ⟨q, tq⟩ hq hne
      simp only [mem_ioDataOf_iff] at hp hq
      obtain ⟨hpV, rfl⟩ := hp; obtain ⟨hqV, rfl⟩ := hq
      rcases mem_example414Inputs_iff.mp hpV with rfl | rfl | rfl <;>
        rcases mem_example414Inputs_iff.mp hqV with rfl | rfl | rfl <;>
        try exact absurd rfl hne
      all_goals exact h.elim (fun h0 ↦ ⟨0, h0, by decide⟩) (fun h1 ↦ ⟨1, h1, by decide⟩)
  ext Y; exact minimal_or_singletons_iff (by decide) hiff Y

/-- Single-point extension `insert p example414Inputs` is cylindrically connected if and only if
$p \in \{(0, 2), (2, 2), (1, 0)\}$. -/
theorem isCylindricallyConnected_insert_example414Inputs_iff {p : Fin 2 → Fin 3} :
    IsCylindricallyConnected (insert p example414Inputs) ↔
      p ∈ ({![0, 2], ![2, 2], ![1, 0]} : Set (Fin 2 → Fin 3)) := by
  rw [isCylindricallyConnected_fin2_iff]
  refine ⟨fun hconn ↦ ?_, fun hp ↦ ?_⟩
  · by_cases hpV : p ∈ example414Inputs
    · rw [Set.insert_eq_of_mem hpV] at hconn
      exact False.elim (not_isCylindricallyConnected_example414Inputs
        (isCylindricallyConnected_fin2_iff.mpr hconn))
    · have hpC : p ∈ example414Inputsᶜ := hpV
      rw [compl_example414Inputs] at hpC
      have hcut_mid : ∀ q : Fin 2 → Fin 3, hammingDist ![1, 2] q ≠ 1 →
          ¬ IsHammingConnected (insert q example414Inputs) := fun q hdq ↦
        not_isHammingConnected_of_cut (A := {![1, 2]}) (p := ![1, 2]) (q := ![0, 0])
          (by simp) (by simp) rfl (by decide) fun u hu v hv hvA ↦ by
            rw [Set.mem_singleton_iff.mp hu]
            rcases hv with rfl | hv'
            · exact hdq
            · rcases mem_example414Inputs_iff.mp hv' with rfl | rfl | rfl <;>
                first | exact absurd rfl hvA | decide
      rcases hpC with rfl | rfl | rfl | rfl | rfl | rfl
      · simp
      · simp
      · simp
      · exact False.elim (hcut_mid _ (by decide) hconn)
      · exfalso
        refine not_isHammingConnected_of_cut (A := {![1, 2], ![1, 1]}) (p := ![1, 2])
          (q := ![0, 0]) (by simp) (by simp) (by simp) (by decide)
          (fun u hu v hv hvA ↦ ?_) hconn
        rcases hu with rfl | rfl <;> rcases hv with rfl | hv'
        · exact absurd (.inr rfl) hvA
        · rcases mem_example414Inputs_iff.mp hv' with rfl | rfl | rfl <;>
            first | exact absurd (.inl rfl) hvA | decide
        · exact absurd (.inr rfl) hvA
        · rcases mem_example414Inputs_iff.mp hv' with rfl | rfl | rfl <;>
            first | exact absurd (.inl rfl) hvA | decide
      · exact False.elim (hcut_mid _ (by decide) hconn)
  · rcases hp with rfl | rfl | rfl
    · have heq : insert ![0, 2] example414Inputs = {![1, 2], ![0, 2], ![0, 0], ![2, 0]} := by
        ext x; simp only [Set.mem_insert_iff, mem_example414Inputs_iff, Set.mem_singleton_iff]
        tauto
      rw [heq]
      exact hc_ins ![0, 2] (hc_ins ![0, 0] (hc_ins ![2, 0] (isHammingConnected_singleton _)))
    · have heq : insert ![2, 2] example414Inputs = {![1, 2], ![2, 2], ![2, 0], ![0, 0]} := by
        ext x; simp only [Set.mem_insert_iff, mem_example414Inputs_iff, Set.mem_singleton_iff]
        tauto
      rw [heq]
      exact hc_ins ![2, 2] (hc_ins ![2, 0] (hc_ins ![0, 0] (isHammingConnected_singleton _)))
    · have heq : insert ![1, 0] example414Inputs = {![1, 2], ![2, 0], ![1, 0], ![0, 0]} := by
        ext x; simp only [Set.mem_insert_iff, mem_example414Inputs_iff, Set.mem_singleton_iff]
        tauto
      rw [heq]
      exact hc_ins ![1, 0] (hc_ins ![1, 0] (hc_ins ![0, 0] (isHammingConnected_singleton _)))

/-- For each of the three cylindrically connected extensions $p \in \{(0, 2), (2, 2), (1, 0)\}$,
every output assignment $T$ on `insert p example414Inputs` has a unique unsigned min-set. -/
theorem ncard_unsignedMinSets_insert_opt_example414_eq_one {p : Fin 2 → Fin 3}
    (hp : p ∈ ({![0, 2], ![2, 2], ![1, 0]} : Set (Fin 2 → Fin 3)))
    (T : (Fin 2 → Fin 3) → Fin 3) :
    (unsignedMinSets (ioDataOf (insert p example414Inputs) T)).ncard = 1 :=
  forall_ncard_unsignedMinSets_eq_one_iff_isCylindricallyConnected.mpr
    (isCylindricallyConnected_insert_example414Inputs_iff.mpr hp) T

/-- Each of the three cylindrically connected extensions $p \in \{(0, 2), (2, 2), (1, 0)\}$ yields
the unique unsigned min-set $\{0\}$ under `example414Fn`. -/
theorem unsignedMinSets_insert_opt_example414 {p : Fin 2 → Fin 3}
    (hp : p ∈ ({![0, 2], ![2, 2], ![1, 0]} : Set (Fin 2 → Fin 3))) :
    unsignedMinSets (ioDataOf (insert p example414Inputs) example414Fn) = {{0}} := by
  have hfeas : IsUnsignedFeasible (ioDataOf (insert p example414Inputs) example414Fn) {0} := by
    rw [isUnsignedFeasible_iff_hitting]
    rintro ⟨u, tu⟩ hu ⟨v, tv⟩ hv hne
    simp only [mem_ioDataOf_iff] at hu hv
    obtain ⟨_, rfl⟩ := hu; obtain ⟨_, rfl⟩ := hv
    refine ⟨0, rfl, fun h0 ↦ hne ?_⟩
    dsimp only at h0 ⊢; rw [example414Fn_apply, example414Fn_apply, h0]
  have hsub : ∀ Y,
      IsUnsignedFeasible (ioDataOf (insert p example414Inputs) example414Fn) Y →
      ({0} : Set (Fin 2)) ⊆ Y := by
    intro Y hY x hx
    rw [Set.mem_singleton_iff.mp hx, isUnsignedFeasible_iff_hitting] at *
    rcases hp with rfl | rfl | rfl
    · obtain ⟨i, hiY, hcoord⟩ := hY (![0, 2], 0) (by simp) (![1, 2], 2) (by simp) (by decide)
      fin_cases i <;> simp_all
    · obtain ⟨i, hiY, hcoord⟩ := hY (![2, 2], 0) (by simp) (![1, 2], 2) (by simp) (by decide)
      fin_cases i <;> simp_all
    · obtain ⟨i, hiY, hcoord⟩ := hY (![1, 0], 2) (by simp) (![0, 0], 0) (by simp) (by decide)
      fin_cases i <;> simp_all
  ext Y; exact minimal_unique_iff hfeas hsub Y

/-- Each of the remaining three single-point extensions $p \in \{(0, 1), (1, 1), (2, 1)\}$ yields
the two unsigned min-sets $\{0\}$ and $\{1\}$ under `example414Fn`. -/
theorem unsignedMinSets_insert_other_example414 {p : Fin 2 → Fin 3}
    (hp : p ∈ ({![0, 1], ![1, 1], ![2, 1]} : Set (Fin 2 → Fin 3))) :
    unsignedMinSets (ioDataOf (insert p example414Inputs) example414Fn) = {{0}, {1}} := by
  have hiff : ∀ Y,
      IsUnsignedFeasible (ioDataOf (insert p example414Inputs) example414Fn) Y ↔
      (0 : Fin 2) ∈ Y ∨ (1 : Fin 2) ∈ Y := fun Y ↦ by
    rw [isUnsignedFeasible_iff_hitting]
    refine ⟨fun h ↦ ?_, ?_⟩
    · obtain ⟨i, hiY, _⟩ := h (![0, 0], 0) (by simp) (![1, 2], 2) (by simp) (by decide)
      fin_cases i <;> [exact .inl hiY; exact .inr hiY]
    · rintro h ⟨u, tu⟩ hu ⟨v, tv⟩ hv hne
      simp only [mem_ioDataOf_iff] at hu hv
      obtain ⟨huV, rfl⟩ := hu; obtain ⟨hvV, rfl⟩ := hv
      rcases hp with rfl | rfl | rfl <;>
        rcases huV with rfl | hu' <;>
        (try rcases mem_example414Inputs_iff.mp hu' with rfl | rfl | rfl) <;>
        rcases hvV with rfl | hv' <;>
        (try rcases mem_example414Inputs_iff.mp hv' with rfl | rfl | rfl) <;>
        (try exact absurd rfl hne) <;>
        exact h.elim (fun h0 ↦ ⟨0, h0, by decide⟩) (fun h1 ↦ ⟨1, h1, by decide⟩)
  ext Y; exact minimal_or_singletons_iff (by decide) hiff Y

/-- Each of the three non-cylindrically-connected extensions $p \in \{(0, 1), (1, 1), (2, 1)\}$
has cardinality-$2$ `unsignedMinSets` under `example414Fn`. -/
theorem ncard_unsignedMinSets_insert_other_example414 {p : Fin 2 → Fin 3}
    (hp : p ∈ ({![0, 1], ![1, 1], ![2, 1]} : Set (Fin 2 → Fin 3))) :
    (unsignedMinSets (ioDataOf (insert p example414Inputs) example414Fn)).ncard = 2 := by
  rw [unsignedMinSets_insert_other_example414 hp]
  exact Set.ncard_pair (fun h ↦ by have := Set.ext_iff.mp h 0; simp at this)

end DesignOfExperiments

end Papers.arxiv_2212_05348
