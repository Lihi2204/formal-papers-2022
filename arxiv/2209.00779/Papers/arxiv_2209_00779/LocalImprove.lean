module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yusuke Kobayashi, "Optimal General Factor
   Problem and Jump System Intersection", arXiv:2209.00779, https://arxiv.org/abs/2209.00779.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_00779.MinimalCounterexample

import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Local Improvement Lemma (Lemma 3.1 / `prop:localimprove`)

Completes Section 4 (`sec:proofkey`, `main.tex:737-1024`) of Yusuke Kobayashi,
*Optimal General Factor Problem and Jump System Intersection* (`arXiv:2209.00779`):
the case analysis for `|U| = 4` (Cases 1–5), `|U| = 3` (Cases 1–3), and `|U| ≤ 2`,
together with the extraction of a minimal counterexample to prove Lemma 3.1.

## Main results

- `local_improve`: **Lemma 3.1 (`prop:localimprove`, `main.tex:399-407`)**.
-/

public section

namespace Papers.arxiv_2209_00779

private theorem charVec_add_eq_iff {V : Type*} [DecidableEq V] {a b c d : V} :
    charVec a + charVec b = charVec c + charVec d ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · intro h
    have ha := congrFun h a
    simp only [Pi.add_apply, charVec_apply, ↓reduceIte] at ha
    by_cases hac : a = c
    · subst hac
      have hb := congrFun h b
      simp only [Pi.add_apply, charVec_apply, ↓reduceIte] at hb
      by_cases hbd : b = d
      · exact Or.inl ⟨rfl, hbd⟩
      · have hba : b = a := by split_ifs at hb <;> omega
        subst hba
        simp [hbd] at ha
    · have had : a = d := by split_ifs at ha <;> omega
      subst had
      have hb := congrFun h b
      simp only [Pi.add_apply, charVec_apply, ↓reduceIte] at hb
      by_cases hbc : b = c
      · exact Or.inr ⟨rfl, hbc⟩
      · have hba : b = a := by split_ifs at hb <;> omega
        subst hba
        simp [hac] at ha
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact add_comm _ _

/-- Any graph on `4` vertices with no isolated vertex and no perfect matching contains a vertex
adjacent to all `3` other vertices (a `K_{1,3}` claw, `main.tex:923`). -/
private theorem exists_claw_center_four {α : Type*} {a b c d : α} (adj : α → α → Prop)
    (hsym : ∀ x y, adj x y → adj y x)
    (hno_pm1 : ¬ (adj a b ∧ adj c d)) (hno_pm2 : ¬ (adj a c ∧ adj b d))
    (hno_pm3 : ¬ (adj a d ∧ adj b c))
    (ha : adj a b ∨ adj a c ∨ adj a d) (hb : adj b a ∨ adj b c ∨ adj b d)
    (hc : adj c a ∨ adj c b ∨ adj c d) (hd : adj d a ∨ adj d b ∨ adj d c) :
    (adj a b ∧ adj a c ∧ adj a d) ∨ (adj b a ∧ adj b c ∧ adj b d) ∨
    (adj c a ∧ adj c b ∧ adj c d) ∨ (adj d a ∧ adj d b ∧ adj d c) := by
  have core : ∀ {u v w z : α}, adj u v → ¬ (adj u v ∧ adj w z) →
      ¬ (adj u w ∧ adj v z) → ¬ (adj u z ∧ adj v w) →
      (adj w u ∨ adj w v ∨ adj w z) → (adj z u ∨ adj z v ∨ adj z w) →
      (adj u v ∧ adj u w ∧ adj u z) ∨ (adj v u ∧ adj v w ∧ adj v z) := by
    intro u v w z huv h1 h2 h3 hw hz
    have hnwz : ¬ adj w z := fun h ↦ h1 ⟨huv, h⟩
    have hnzw : ¬ adj z w := fun h ↦ hnwz (hsym _ _ h)
    have hw' : adj w u ∨ adj w v := by
      rcases hw with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd h hnwz
    have hz' : adj z u ∨ adj z v := by
      rcases hz with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd h hnzw
    rcases hw' with hwu | hwv <;> rcases hz' with hzu | hzv
    · exact Or.inl ⟨huv, hsym _ _ hwu, hsym _ _ hzu⟩
    · exact absurd ⟨hsym _ _ hwu, hsym _ _ hzv⟩ h2
    · exact absurd ⟨hsym _ _ hzu, hsym _ _ hwv⟩ h3
    · exact Or.inr ⟨hsym _ _ huv, hsym _ _ hwv, hsym _ _ hzv⟩
  rcases ha with hab | hac | had
  · rcases core hab hno_pm1 hno_pm2 hno_pm3 hc hd with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · have hb' : adj b a ∨ adj b c ∨ adj b d := hb
    have hd' : adj d a ∨ adj d c ∨ adj d b := by
      rcases hd with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
    rcases core hac hno_pm2 hno_pm1 (fun h ↦ hno_pm3 ⟨h.1, hsym _ _ h.2⟩) hb' hd' with
        ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h2, h1, h3⟩
    · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3⟩))
  · have hb' : adj b a ∨ adj b d ∨ adj b c := by
      rcases hb with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
    have hc' : adj c a ∨ adj c d ∨ adj c b := by
      rcases hc with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
    rcases core had hno_pm3 (fun h ↦ hno_pm1 ⟨h.1, hsym _ _ h.2⟩)
        (fun h ↦ hno_pm2 ⟨h.1, hsym _ _ h.2⟩) hb' hc' with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨h2, h3, h1⟩
    · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h3⟩))

private theorem distCoord_add_one_of_notMem {S : Finset ℤ} {a z : ℤ}
    (haz : a ≤ z) (hnz : z ∉ S) : distCoord S a (z + 1) = distCoord S a z := by
  rw [← distCoord_add_of_le S haz (by omega), distCoord_succ_right,
    ite_eq_right (fun h ↦ hnz h.1)]
  omega

private theorem distCoord_sub_one_of_notMem {S : Finset ℤ} {a z : ℤ}
    (haz : a ≤ z - 1) (hnz : z ∉ S) : distCoord S a (z - 1) = distCoord S a z := by
  have h1 := distCoord_add_of_le S haz (show z - 1 ≤ z by omega)
  have h2 := distCoord_succ_right S (z - 1)
  have heq : z - 1 + 1 = z := by omega
  rw [heq, ite_eq_right (fun h ↦ hnz h.2)] at h2
  omega

private theorem distCoord_add_one_of_mem {S : Finset ℤ} {a z : ℤ}
    (haz : a ≤ z) (hz : z ∈ S) (hz1 : z + 1 ∈ S) :
    distCoord S a (z + 1) = distCoord S a z + 1 := by
  rw [← distCoord_add_of_le S haz (by omega), distCoord_succ_right, ite_eq_left ⟨hz, hz1⟩]

private theorem distCoord_sub_one_of_mem {S : Finset ℤ} {a z : ℤ}
    (haz : a ≤ z - 1) (hz : z ∈ S) (hzm1 : z - 1 ∈ S) :
    distCoord S a (z - 1) + 1 = distCoord S a z := by
  have h1 := distCoord_add_of_le S haz (show z - 1 ≤ z by omega)
  have h2 := distCoord_succ_right S (z - 1)
  have heq : z - 1 + 1 = z := by omega
  rw [heq, ite_eq_left ⟨hzm1, hz⟩] at h2
  omega

section CaseAnalysis

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace MinimalCounterexample

/-- Adding `i ∉ I⁺` with `p i = χ_a + χ_b` (`a ≠ b`), where both `a, b` are defects of `z⁺`,
preserves `dist_B(x, ·)` and decreases `q(·)` by `2`. -/
private theorem add_two_defects (mc : MinimalCounterexample V) {i : Fin mc.ℓ}
    (hni : i ∉ mc.posSet) {a b : V} (hab : a ≠ b) (hpi : mc.p i = charVec a + charVec b)
    (ha : mc.zPos a ∉ mc.B.sets a) (hb : mc.zPos b ∉ mc.B.sets b) :
    mc.B.dist mc.x (mc.x + ∑ j ∈ insert i mc.posSet, mc.p j) = mc.B.dist mc.x mc.zPos ∧
    mc.B.defectCount (mc.x + ∑ j ∈ insert i mc.posSet, mc.p j) + 2 =
      mc.B.defectCount mc.zPos := by
  obtain ⟨hxz, hzy, hza_le, hxz1, hzy1, hz1b_le, hz_next⟩ :=
    step_two_bounds mc.hxy mc.hp mc.posSet hni hpi
  rw [hz_next, ← mc.zPos_eq]
  rw [← mc.zPos_eq] at hxz hzy hza_le hxz1 hzy1 hz1b_le
  have h1 := phi_add_charVec mc.hx mc.hy hxz hza_le hzy
  have h2 := phi_add_charVec mc.hx mc.hy hxz1 hz1b_le hzy1
  have hzb : (mc.zPos + charVec a) b ∉ mc.B.sets b := by
    have : (mc.zPos + charVec a) b = mc.zPos b := by simp [Ne.symm hab]
    rwa [this]
  have hd1 : mc.B.dist mc.x (mc.zPos + charVec a) = mc.B.dist mc.x mc.zPos := by
    rw [h1.1, ite_eq_right (fun h ↦ ha h.1)]; omega
  have hd2 : mc.B.dist mc.x (mc.zPos + charVec a + charVec b) = mc.B.dist mc.x mc.zPos := by
    rw [h2.1, hd1, ite_eq_right (fun h ↦ hzb h.1)]; omega
  have hq1 : mc.B.defectCount (mc.zPos + charVec a) + 1 = mc.B.defectCount mc.zPos :=
    (h1.2.1 ha).2
  have hq2 : mc.B.defectCount (mc.zPos + charVec a + charVec b) + 1 =
      mc.B.defectCount (mc.zPos + charVec a) := (h2.2.1 hzb).2
  exact ⟨hd2, by omega⟩

/-- Removing `i ∈ I⁺` with `p i = χ_a + χ_b` (`a ≠ b`), where both `a, b` are defects of `z⁺`,
preserves `dist_B(x, ·)` and decreases `q(·)` by `2`. -/
private theorem sub_two_defects (mc : MinimalCounterexample V) {i : Fin mc.ℓ}
    (hi : i ∈ mc.posSet) {a b : V} (hab : a ≠ b) (hpi : mc.p i = charVec a + charVec b)
    (ha : mc.zPos a ∉ mc.B.sets a) (hb : mc.zPos b ∉ mc.B.sets b) :
    mc.B.dist mc.x (mc.x + ∑ j ∈ mc.posSet.erase i, mc.p j) = mc.B.dist mc.x mc.zPos ∧
    mc.B.defectCount (mc.x + ∑ j ∈ mc.posSet.erase i, mc.p j) + 2 =
      mc.B.defectCount mc.zPos := by
  have hz_prev : mc.x + ∑ j ∈ mc.posSet.erase i, mc.p j = mc.zPos - charVec a - charVec b := by
    have hsum := Finset.add_sum_erase mc.posSet mc.p hi
    have hz := congrFun mc.zPos_eq
    ext v
    have hv := congrFun hsum v; have hpv := congrFun hpi v; have hzv := hz v
    simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply] at hv hpv hzv ⊢
    omega
  rw [hz_prev]
  have hxz : ∀ v, mc.x v ≤ mc.zPos v := fun v ↦ (mc.zPos_between v).1
  have hzy : ∀ v, mc.zPos v ≤ mc.y v := fun v ↦ (mc.zPos_between v).2
  have hsub_ge : ∀ v, mc.x v ≤ (mc.zPos - charVec a - charVec b) v := fun v ↦ by
    rw [← hz_prev]
    have hb' := (mc.hp.partial_between (mc.posSet.erase i) v).1
    rwa [min_eq_left (mc.hxy v)] at hb'
  have hxa : mc.x a ≤ mc.zPos a - 1 := by
    have h1 := hsub_ge a; have h2 := charVec_nonneg b a
    simp only [Pi.sub_apply, charVec_self] at h1; omega
  have hxz1 : ∀ v, mc.x v ≤ (mc.zPos - charVec a) v := fun v ↦ by
    have h1 := hsub_ge v; have h2 := charVec_nonneg b v
    simp only [Pi.sub_apply] at h1 ⊢; omega
  have hzy1 : ∀ v, (mc.zPos - charVec a) v ≤ mc.y v := fun v ↦ by
    have h1 := hzy v; have h2 := charVec_nonneg a v; simp only [Pi.sub_apply]; omega
  have hxb1 : mc.x b ≤ (mc.zPos - charVec a) b - 1 := by
    have h1 := hsub_ge b; simp only [Pi.sub_apply, charVec_self] at h1 ⊢; omega
  have h1 := phi_sub_charVec mc.hx mc.hy hxz hxa hzy
  have h2 := phi_sub_charVec mc.hx mc.hy hxz1 hxb1 hzy1
  have hzb : (mc.zPos - charVec a) b ∉ mc.B.sets b := by
    have : (mc.zPos - charVec a) b = mc.zPos b := by simp [Ne.symm hab]
    rwa [this]
  have hd1 : mc.B.dist mc.x (mc.zPos - charVec a) = mc.B.dist mc.x mc.zPos := by
    have h1' := h1.1; rw [ite_eq_right (fun h ↦ ha h.2)] at h1'; omega
  have hd2 : mc.B.dist mc.x (mc.zPos - charVec a - charVec b) = mc.B.dist mc.x mc.zPos := by
    have h2' := h2.1; rw [ite_eq_right (fun h ↦ hzb h.2), hd1] at h2'; omega
  have hq1 : mc.B.defectCount (mc.zPos - charVec a) + 1 = mc.B.defectCount mc.zPos :=
    (h1.2.1 ha).2
  have hq2 : mc.B.defectCount (mc.zPos - charVec a - charVec b) + 1 =
      mc.B.defectCount (mc.zPos - charVec a) := (h2.2.1 hzb).2
  exact ⟨hd2, by omega⟩

/-- Shared distance helper for Case 4(ii): moving `v₁` by `-1` (defect), `v₂` by `+1` (defect),
`v₃` by `-1` (adjacent in `B`), and `v₄` by `+1` (adjacent in `B`) preserves `dist_B(x, ·)`. -/
private theorem dist_case4_swap (mc : MinimalCounterexample V)
    {a b v₃ v₄ : V} (hab : a ≠ b) (ha3 : a ≠ v₃) (ha4 : a ≠ v₄)
    (hb3 : b ≠ v₃) (hb4 : b ≠ v₄) (h34 : v₃ ≠ v₄)
    (hna : mc.zPos a ∉ mc.B.sets a) (hnb : mc.zPos b ∉ mc.B.sets b)
    (hm3 : mc.zPos v₃ ∈ mc.B.sets v₃) (h3m1 : mc.zPos v₃ - 1 ∈ mc.B.sets v₃)
    (hm4 : mc.zPos v₄ ∈ mc.B.sets v₄) (h4p1 : mc.zPos v₄ + 1 ∈ mc.B.sets v₄)
    (hxa : mc.x a ≤ mc.zPos a - 1) (hx3 : mc.x v₃ ≤ mc.zPos v₃ - 1) :
    mc.B.dist mc.x (mc.zPos - charVec a + charVec b - charVec v₃ + charVec v₄) =
      mc.B.dist mc.x mc.zPos := by
  rw [mc.B.dist_eq_sum, mc.B.dist_eq_sum]
  let f : V → ℕ := fun v ↦ distCoord (mc.B.sets v) (mc.x v)
    ((mc.zPos - charVec a + charVec b - charVec v₃ + charVec v₄) v)
  let g : V → ℕ := fun v ↦ distCoord (mc.B.sets v) (mc.x v) (mc.zPos v)
  have h34_in : v₄ ∈ Finset.univ.erase v₃ := Finset.mem_erase.mpr ⟨h34.symm, Finset.mem_univ _⟩
  have hrest : ∀ v ∈ (Finset.univ.erase v₃).erase v₄, f v = g v := fun v hv ↦ by
    have hv4 : v ≠ v₄ := (Finset.mem_erase.mp hv).1
    have hv3 : v ≠ v₃ := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
    dsimp only [f, g]
    by_cases hva : v = a
    · subst v; simp only [Pi.add_apply, Pi.sub_apply, charVec_self,
        charVec_of_ne hab, charVec_of_ne ha3, charVec_of_ne ha4, add_zero, sub_zero]
      exact distCoord_sub_one_of_notMem hxa hna
    · by_cases hvb : v = b
      · subst v; simp only [Pi.add_apply, Pi.sub_apply, charVec_self,
          charVec_of_ne (Ne.symm hab), charVec_of_ne hb3, charVec_of_ne hb4, add_zero, sub_zero]
        exact distCoord_add_one_of_notMem (mc.zPos_between b).1 hnb
      · simp [hva, hvb, hv3, hv4]
  have hf_split : ∑ v : V, f v = f v₃ + f v₄ + ∑ v ∈ (Finset.univ.erase v₃).erase v₄, f v := by
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ v₃),
      ← Finset.add_sum_erase (Finset.univ.erase v₃) f h34_in]; omega
  have hg_split : ∑ v : V, g v = g v₃ + g v₄ + ∑ v ∈ (Finset.univ.erase v₃).erase v₄, g v := by
    rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ v₃),
      ← Finset.add_sum_erase (Finset.univ.erase v₃) g h34_in]; omega
  have hf3 : f v₃ + 1 = g v₃ := by
    dsimp only [f, g]
    have hval : (mc.zPos - charVec a + charVec b - charVec v₃ + charVec v₄) v₃ =
        mc.zPos v₃ - 1 := by
      simp only [Pi.add_apply, Pi.sub_apply, charVec_self, charVec_of_ne (Ne.symm ha3),
        charVec_of_ne (Ne.symm hb3), charVec_of_ne h34]; omega
    rw [hval]; exact distCoord_sub_one_of_mem hx3 hm3 h3m1
  have hf4 : f v₄ = g v₄ + 1 := by
    dsimp only [f, g]
    have hval : (mc.zPos - charVec a + charVec b - charVec v₃ + charVec v₄) v₄ =
        mc.zPos v₄ + 1 := by
      simp only [Pi.add_apply, Pi.sub_apply, charVec_self, charVec_of_ne (Ne.symm ha4),
        charVec_of_ne (Ne.symm hb4), charVec_of_ne (Ne.symm h34)]; omega
    rw [hval]; exact distCoord_add_one_of_mem (mc.zPos_between v₄).1 hm4 h4p1
  have hsum_rest : ∑ v ∈ (Finset.univ.erase v₃).erase v₄, f v =
      ∑ v ∈ (Finset.univ.erase v₃).erase v₄, g v := Finset.sum_congr rfl hrest
  change ∑ v : V, f v = ∑ v : V, g v
  rw [hf_split, hg_split, hsum_rest]
  omega

/-- Section 4.2 Case 4 helper: given `U = {v₁, v₂, v₃, v₄}` with `ϕ(z⁺) = (2, 2)`,
`z⁺(v₁), z⁺(v₂) ∉ B`, `z⁺(v₃), z⁺(v₄) ∈ B`, and `i₁ ∈ I⁺` on `{v₁, v₃}`, `i₂ ∉ I⁺` on `{v₁, v₄}`. -/
private theorem case_U4_case4_aux (mc : MinimalCounterexample V)
    {v₁ v₂ v₃ v₄ : V} (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h14 : v₁ ≠ v₄)
    (h23 : v₂ ≠ v₃) (h24 : v₂ ≠ v₄) (h34 : v₃ ≠ v₄)
    (hU : mc.activeSet = {v₁, v₂, v₃, v₄})
    (hp_edge : ∀ i : Fin mc.ℓ, ∃ a ∈ mc.activeSet, ∃ b ∈ mc.activeSet,
      a ≠ b ∧ mc.p i = charVec a + charVec b)
    (hno12 : ∀ i : Fin mc.ℓ, mc.p i ≠ charVec v₁ + charVec v₂)
    (hd_z : mc.B.dist mc.x mc.zPos = 2)
    (hn1 : mc.zPos v₁ ∉ mc.B.sets v₁) (hn2 : mc.zPos v₂ ∉ mc.B.sets v₂)
    (hm3 : mc.zPos v₃ ∈ mc.B.sets v₃) (hm4 : mc.zPos v₄ ∈ mc.B.sets v₄)
    (hmem_other : ∀ v, v ≠ v₁ → v ≠ v₂ → mc.zPos v ∈ mc.B.sets v)
    {i₁ i₂ : Fin mc.ℓ} (hi₁ : i₁ ∈ mc.posSet) (hi₂ : i₂ ∉ mc.posSet)
    (hp1 : mc.p i₁ = charVec v₁ + charVec v₃) (hp2 : mc.p i₂ = charVec v₁ + charVec v₄) :
    False := by
  have hfl1 := mc.zPos_inBounds.flank_mem hn1
  have hfl2 := mc.zPos_inBounds.flank_mem hn2
  have hxz1 : mc.x v₁ ≤ mc.zPos v₁ - 1 := by
    have hlt := lt_of_le_of_ne (mc.zPos_between v₁).1 fun h ↦ hn1 (h ▸ mc.hx.coord v₁); omega
  have hxz2 : mc.x v₂ ≤ mc.zPos v₂ - 1 := by
    have hlt := lt_of_le_of_ne (mc.zPos_between v₂).1 fun h ↦ hn2 (h ▸ mc.hx.coord v₂); omega
  obtain ⟨i₃, w₁, hi₃, hpi3⟩ := exists_mem_incident mc.hxy mc.hp mc.posSet
    (by rw [← mc.zPos_eq]
        exact lt_of_le_of_ne (mc.zPos_between v₂).1 fun h ↦ hn2 (h ▸ mc.hx.coord v₂))
  obtain ⟨i₄, w₂, hni₄, hpi4⟩ := exists_compl_incident mc.hxy mc.hp mc.posSet
    (by rw [← mc.zPos_eq]
        exact lt_of_le_of_ne (mc.zPos_between v₂).2 fun h ↦ hn2 (h ▸ mc.hy.coord v₂))
  have hw_mem : ∀ {j : Fin mc.ℓ} {w : V}, mc.p j = charVec v₂ + charVec w →
      w = v₃ ∨ w = v₄ := by
    intro j w hjw
    obtain ⟨a, ha, b, hb, hab, hjab⟩ := hp_edge j
    have hwu : w ∈ mc.activeSet ∧ w ≠ v₂ := by
      rcases charVec_add_eq_iff.mp (hjw.symm.trans hjab) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hb, hab.symm⟩
      · exact ⟨ha, hab⟩
    have hw_ne1 : w ≠ v₁ := fun hw1 ↦ hno12 j (by rw [hjw, hw1, add_comm])
    have hw_in : w ∈ ({v₁, v₂, v₃, v₄} : Finset V) := hU ▸ hwu.1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
    rcases hw_in with rfl | rfl | rfl | rfl
    · exact absurd rfl hw_ne1
    · exact absurd rfl hwu.2
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hw12_ne : w₁ ≠ w₂ := fun h ↦
    mc.obs_pos_ne_nonpos hi₃ hni₄ (by rw [hpi3, hpi4, h])
  have hw1_cases := hw_mem hpi3
  have hw2_cases := hw_mem hpi4
  rcases hw1_cases with hw1_eq | hw1_eq
  · -- Subcase 4(ii): `p i₃ = χ_{v₂} + χ_{v₃}` and `p i₄ = χ_{v₂} + χ_{v₄}`.
    subst w₁
    have hw2_eq : w₂ = v₄ := hw2_cases.resolve_left hw12_ne.symm
    subst w₂
    have hi13 : i₁ ≠ i₃ := fun h ↦ by
      rcases charVec_add_eq_iff.mp (hp1.symm.trans (h ▸ hpi3)) with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact h12 h1
      · exact h13 h1
    have hi24 : i₂ ≠ i₄ := fun h ↦ by
      rcases charVec_add_eq_iff.mp (hp2.symm.trans (h ▸ hpi4)) with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact h12 h1
      · exact h14 h1
    have hxz3_ge2 : mc.x v₃ + 2 ≤ mc.zPos v₃ := by
      have hsub : ({i₁, i₃} : Finset (Fin mc.ℓ)) ⊆ mc.posSet := by
        intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl <;> assumption
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦
        mc.hp.coord_nonneg (mc.hxy v₃) j
      rw [Finset.sum_pair hi13] at hle
      have hp13 : mc.p i₁ v₃ = 1 := by simp [hp1, Ne.symm h13]
      have hp33 : mc.p i₃ v₃ = 1 := by simp [hpi3, Ne.symm h23]
      have hz := congrFun mc.zPos_eq v₃
      simp only [Pi.add_apply, Finset.sum_apply] at hle hz ⊢
      omega
    have hzy4_ge2 : mc.zPos v₄ + 2 ≤ mc.y v₄ := by
      have hsub : ({i₂, i₄} : Finset (Fin mc.ℓ)) ⊆ mc.posSetᶜ := by
        intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl <;> exact Finset.mem_compl.mpr ‹_›
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦
        mc.hp.coord_nonneg (mc.hxy v₄) j
      rw [Finset.sum_pair hi24] at hle
      have hp24 : mc.p i₂ v₄ = 1 := by simp [hp2, Ne.symm h14]
      have hp44 : mc.p i₄ v₄ = 1 := by simp [hpi4, Ne.symm h24]
      have hsplit := Finset.sum_add_sum_compl mc.posSet (fun j ↦ mc.p j v₄)
      have htot := congrFun mc.hp.sum_eq v₄
      have hz := congrFun mc.zPos_eq v₄
      simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply] at hle hsplit htot hz ⊢
      omega
    by_cases h3m1 : mc.zPos v₃ - 1 ∈ mc.B.sets v₃
    · by_cases h4p1 : mc.zPos v₄ + 1 ∈ mc.B.sets v₄
      · -- Both `z⁺(v₃) - 1 ∈ B(v₃)` and `z⁺(v₄) + 1 ∈ B(v₄)`: use `I₁, I₂` and `eq:01`.
        let I₁ : Finset (Fin mc.ℓ) := insert i₄ (mc.posSet.erase i₁)
        let I₂ : Finset (Fin mc.ℓ) := insert i₂ (mc.posSet.erase i₃)
        have hni4_er : i₄ ∉ mc.posSet.erase i₁ := fun h ↦ hni₄ (Finset.mem_of_mem_erase h)
        have hni2_er : i₂ ∉ mc.posSet.erase i₃ := fun h ↦ hi₂ (Finset.mem_of_mem_erase h)
        have hz1_eq : mc.x + ∑ i ∈ I₁, mc.p i =
            mc.zPos - charVec v₁ + charVec v₂ - charVec v₃ + charVec v₄ := by
          have hsum := Finset.add_sum_erase mc.posSet mc.p hi₁
          rw [Finset.sum_insert hni4_er]
          ext v
          have hv := congrFun hsum v; have h1 := congrFun hp1 v
          have h4 := congrFun hpi4 v; have hz := congrFun mc.zPos_eq v
          simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply] at hv h1 h4 hz ⊢
          omega
        have hz2_eq : mc.x + ∑ i ∈ I₂, mc.p i =
            mc.zPos - charVec v₂ + charVec v₁ - charVec v₃ + charVec v₄ := by
          have hsum := Finset.add_sum_erase mc.posSet mc.p hi₃
          rw [Finset.sum_insert hni2_er]
          ext v
          have hv := congrFun hsum v; have h2 := congrFun hp2 v
          have h3 := congrFun hpi3 v; have hz := congrFun mc.zPos_eq v
          simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply] at hv h2 h3 hz ⊢
          omega
        have hmem1 : mc.B.mem (mc.x + ∑ i ∈ I₁, mc.p i) := by
          rw [hz1_eq]; refine (mc.B.mem_iff _).mpr fun v ↦ ?_
          by_cases hv1 : v = v₁
          · subst v; simp [h12, h13, h14, hfl1.1]
          · by_cases hv2 : v = v₂
            · subst v; simp [Ne.symm h12, h23, h24, hfl2.2]
            · by_cases hv3 : v = v₃
              · subst v; simp [Ne.symm h13, Ne.symm h23, h34, h3m1]
              · by_cases hv4 : v = v₄
                · subst v; simp [Ne.symm h14, Ne.symm h24, Ne.symm h34, h4p1]
                · simp [hv1, hv2, hv3, hv4, hmem_other v hv1 hv2]
        have hmem2 : mc.B.mem (mc.x + ∑ i ∈ I₂, mc.p i) := by
          rw [hz2_eq]; refine (mc.B.mem_iff _).mpr fun v ↦ ?_
          by_cases hv1 : v = v₁
          · subst v; simp [h12, h13, h14, hfl1.2]
          · by_cases hv2 : v = v₂
            · subst v; simp [Ne.symm h12, h23, h24, hfl2.1]
            · by_cases hv3 : v = v₃
              · subst v; simp [Ne.symm h13, Ne.symm h23, h34, h3m1]
              · by_cases hv4 : v = v₄
                · subst v; simp [Ne.symm h14, Ne.symm h24, Ne.symm h34, h4p1]
                · simp [hv1, hv2, hv3, hv4, hmem_other v hv1 hv2]
        have hdist1 : mc.B.dist mc.x (mc.x + ∑ i ∈ I₁, mc.p i) = 2 := by
          rw [hz1_eq, mc.dist_case4_swap h12 h13 h14 h23 h24 h34 hn1 hn2 hm3 h3m1 hm4 h4p1
            hxz1 (by omega), hd_z]
        have hdist2 : mc.B.dist mc.x (mc.x + ∑ i ∈ I₂, mc.p i) = 2 := by
          rw [hz2_eq, mc.dist_case4_swap h12.symm h23 h24 h13 h14 h34 hn2 hn1 hm3 h3m1 hm4 h4p1
            hxz2 (by omega), hd_z]
        have hinter : I₁ ∩ I₂ ⊆ mc.posSet := fun j hj ↦ by
          simp only [I₁, I₂, Finset.mem_inter, Finset.mem_insert, Finset.mem_erase] at hj
          rcases hj.1 with rfl | ⟨_, h⟩
          · rcases hj.2 with h24' | ⟨_, h⟩
            · exact absurd h24'.symm hi24
            · exact h
          · exact h
        have hunion : mc.posSet ⊆ I₁ ∪ I₂ := fun j hj ↦ by
          simp only [I₁, I₂, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
          by_cases hj1 : j = i₁
          · right; right; exact ⟨hj1.symm ▸ hi13, hj⟩
          · left; right; exact ⟨hj1, hj⟩
        exact mc.contradiction_of_eq01 hinter hunion hmem1 hdist1 hmem2 hdist2
      · -- `z⁺(v₄) + 1 ∉ B(v₄)`: then `I := I⁺ ∪ {i₂, i₄}` is a solution.
        have h4p2 : mc.zPos v₄ + 2 ∈ mc.B.sets v₄ :=
          ((mc.B.no_gap v₄).mem_or_mem_of_le hm4 (mc.hy.coord v₄) hzy4_ge2).resolve_left h4p1
        let I : Finset (Fin mc.ℓ) := insert i₂ (insert i₄ mc.posSet)
        have hni2 : i₂ ∉ insert i₄ mc.posSet := by simp [hi24, hi₂]
        have hz_eq : mc.x + ∑ i ∈ I, mc.p i =
            mc.zPos + charVec v₁ + charVec v₂ + (charVec v₄ + charVec v₄) := by
          rw [Finset.sum_insert hni2, Finset.sum_insert hni₄]
          ext v
          have h2 := congrFun hp2 v; have h4 := congrFun hpi4 v; have hz := congrFun mc.zPos_eq v
          simp only [Pi.add_apply, Finset.sum_apply] at h2 h4 hz ⊢
          omega
        have hmem : mc.B.mem (mc.x + ∑ i ∈ I, mc.p i) := by
          rw [hz_eq]; refine (mc.B.mem_iff _).mpr fun v ↦ ?_
          by_cases hv1 : v = v₁
          · subst v; simp [h12, h14, hfl1.2]
          · by_cases hv2 : v = v₂
            · subst v; simp [Ne.symm h12, h24, hfl2.2]
            · by_cases hv4 : v = v₄
              · subst v
                have hval : (mc.zPos + charVec v₁ + charVec v₂ +
                    (charVec v₄ + charVec v₄)) v₄ = mc.zPos v₄ + 2 := by
                  simp only [Pi.add_apply, charVec_self, charVec_of_ne (Ne.symm h14),
                    charVec_of_ne (Ne.symm h24)]; omega
                rw [hval]; exact h4p2
              · simp [hv1, hv2, hv4, hmem_other v hv1 hv2]
        have hdist : mc.B.dist mc.x (mc.x + ∑ i ∈ I, mc.p i) = 2 := by
          rw [hz_eq, ← hd_z, mc.B.dist_eq_sum, mc.B.dist_eq_sum]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          by_cases hv1 : v = v₁
          · subst v; simp only [Pi.add_apply, charVec_self, charVec_of_ne h12,
              charVec_of_ne h14, add_zero]
            exact distCoord_add_one_of_notMem (mc.zPos_between v₁).1 hn1
          · by_cases hv2 : v = v₂
            · subst v; simp only [Pi.add_apply, charVec_self, charVec_of_ne (Ne.symm h12),
                charVec_of_ne h24, add_zero]
              exact distCoord_add_one_of_notMem (mc.zPos_between v₂).1 hn2
            · by_cases hv4 : v = v₄
              · subst v
                have hval : (mc.zPos + charVec v₁ + charVec v₂ +
                    (charVec v₄ + charVec v₄)) v₄ = mc.zPos v₄ + 2 := by
                  simp only [Pi.add_apply, charVec_self, charVec_of_ne (Ne.symm h14),
                    charVec_of_ne (Ne.symm h24)]; omega
                rw [hval]
                have hd1 := distCoord_add_one_of_notMem (show mc.x v₄ ≤ mc.zPos v₄ + 1 by
                  have := (mc.zPos_between v₄).1; omega) h4p1
                have hstep : distCoord (mc.B.sets v₄) (mc.zPos v₄) (mc.zPos v₄ + 1) = 0 := by
                  rw [distCoord_succ_right, ite_eq_right (fun h ↦ h4p1 h.2)]
                have hadd := distCoord_add_of_le (mc.B.sets v₄) (mc.zPos_between v₄).1
                  (show mc.zPos v₄ ≤ mc.zPos v₄ + 1 by omega)
                have heq : mc.zPos v₄ + 1 + 1 = mc.zPos v₄ + 2 := by omega
                rw [heq] at hd1; omega
              · simp [hv1, hv2, hv4]
        exact mc.contradiction_of_sup
          ((Finset.subset_insert i₄ mc.posSet).trans (Finset.subset_insert i₂ _)) hmem hdist
    · -- `z⁺(v₃) - 1 ∉ B(v₃)`: then `I := I⁺ \ {i₁, i₃}` is a solution.
      have h3m2 : mc.zPos v₃ - 2 ∈ mc.B.sets v₃ :=
        ((mc.B.no_gap v₃).sub_mem_or_mem_of_le (mc.hx.coord v₃) hm3 hxz3_ge2).resolve_left h3m1
      let I : Finset (Fin mc.ℓ) := (mc.posSet.erase i₁).erase i₃
      have hi3_er : i₃ ∈ mc.posSet.erase i₁ := Finset.mem_erase.mpr ⟨hi13.symm, hi₃⟩
      have hz_eq : mc.x + ∑ i ∈ I, mc.p i =
          mc.zPos - charVec v₁ - charVec v₂ - (charVec v₃ + charVec v₃) := by
        have h1 := Finset.add_sum_erase mc.posSet mc.p hi₁
        have h2 := Finset.add_sum_erase (mc.posSet.erase i₁) mc.p hi3_er
        ext v
        have hv1 := congrFun h1 v; have hv2 := congrFun h2 v
        have hp1v := congrFun hp1 v; have hp3v := congrFun hpi3 v; have hz := congrFun mc.zPos_eq v
        simp only [I, Pi.add_apply, Pi.sub_apply, Finset.sum_apply] at hv1 hv2 hp1v hp3v hz ⊢
        omega
      have hmem : mc.B.mem (mc.x + ∑ i ∈ I, mc.p i) := by
        rw [hz_eq]; refine (mc.B.mem_iff _).mpr fun v ↦ ?_
        by_cases hv1 : v = v₁
        · subst v; simp [h12, h13, hfl1.1]
        · by_cases hv2 : v = v₂
          · subst v; simp [Ne.symm h12, h23, hfl2.1]
          · by_cases hv3 : v = v₃
            · subst v
              have hval : (mc.zPos - charVec v₁ - charVec v₂ -
                  (charVec v₃ + charVec v₃)) v₃ = mc.zPos v₃ - 2 := by
                simp only [Pi.add_apply, Pi.sub_apply, charVec_self, charVec_of_ne (Ne.symm h13),
                  charVec_of_ne (Ne.symm h23)]; omega
              rw [hval]; exact h3m2
            · simp [hv1, hv2, hv3, hmem_other v hv1 hv2]
      have hdist : mc.B.dist mc.x (mc.x + ∑ i ∈ I, mc.p i) = 2 := by
        rw [hz_eq, ← hd_z, mc.B.dist_eq_sum, mc.B.dist_eq_sum]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        by_cases hv1 : v = v₁
        · subst v; simp only [Pi.add_apply, Pi.sub_apply, charVec_self, charVec_of_ne h12,
            charVec_of_ne h13, add_zero, sub_zero]
          exact distCoord_sub_one_of_notMem hxz1 hn1
        · by_cases hv2 : v = v₂
          · subst v; simp only [Pi.add_apply, Pi.sub_apply, charVec_self,
              charVec_of_ne (Ne.symm h12), charVec_of_ne h23, add_zero, sub_zero]
            exact distCoord_sub_one_of_notMem hxz2 hn2
          · by_cases hv3 : v = v₃
            · subst v
              have hval : (mc.zPos - charVec v₁ - charVec v₂ -
                  (charVec v₃ + charVec v₃)) v₃ = mc.zPos v₃ - 2 := by
                simp only [Pi.add_apply, Pi.sub_apply, charVec_self, charVec_of_ne (Ne.symm h13),
                  charVec_of_ne (Ne.symm h23)]; omega
              rw [hval]
              have hd1 := distCoord_sub_one_of_notMem (show mc.x v₃ ≤ mc.zPos v₃ - 1 - 1 by omega)
                h3m1
              have hstep : distCoord (mc.B.sets v₃) (mc.zPos v₃ - 1) (mc.zPos v₃) = 0 := by
                have hs := distCoord_succ_right (mc.B.sets v₃) (mc.zPos v₃ - 1)
                have heq : mc.zPos v₃ - 1 + 1 = mc.zPos v₃ := by omega
                rw [heq, ite_eq_right (fun h ↦ h3m1 h.1)] at hs; exact hs
              have hadd := distCoord_add_of_le (mc.B.sets v₃)
                (show mc.x v₃ ≤ mc.zPos v₃ - 1 by omega)
                (show mc.zPos v₃ - 1 ≤ mc.zPos v₃ by omega)
              have heq : mc.zPos v₃ - 1 - 1 = mc.zPos v₃ - 2 := by omega
              rw [heq] at hd1; omega
            · simp [hv1, hv2, hv3]
      exact mc.contradiction_of_sub
        ((Finset.erase_subset i₃ _).trans (Finset.erase_subset i₁ _)) hmem hdist
  · -- Subcase 4(i): `p i₃ = χ_{v₂} + χ_{v₄}` and `p i₄ = χ_{v₂} + χ_{v₃}`.
    subst w₁
    have hw2_eq : w₂ = v₃ := hw2_cases.resolve_right hw12_ne.symm
    subst w₂
    have hi13 : i₁ ≠ i₃ := fun h ↦ by
      rcases charVec_add_eq_iff.mp (hp1.symm.trans (h ▸ hpi3)) with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact h12 h1
      · exact h14 h1
    have hi24 : i₂ ≠ i₄ := fun h ↦ by
      rcases charVec_add_eq_iff.mp (hp2.symm.trans (h ▸ hpi4)) with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact h12 h1
      · exact h13 h1
    let I₁ : Finset (Fin mc.ℓ) := insert i₄ (mc.posSet.erase i₁)
    let I₂ : Finset (Fin mc.ℓ) := insert i₂ (mc.posSet.erase i₃)
    have hni4_er : i₄ ∉ mc.posSet.erase i₁ := fun h ↦ hni₄ (Finset.mem_of_mem_erase h)
    have hni2_er : i₂ ∉ mc.posSet.erase i₃ := fun h ↦ hi₂ (Finset.mem_of_mem_erase h)
    have hz1_eq : mc.x + ∑ i ∈ I₁, mc.p i = mc.zPos - charVec v₁ + charVec v₂ := by
      have hsum := Finset.add_sum_erase mc.posSet mc.p hi₁
      rw [Finset.sum_insert hni4_er]
      ext v
      have hv := congrFun hsum v; have h1 := congrFun hp1 v
      have h4 := congrFun hpi4 v; have hz := congrFun mc.zPos_eq v
      simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply] at hv h1 h4 hz ⊢
      omega
    have hz2_eq : mc.x + ∑ i ∈ I₂, mc.p i = mc.zPos + charVec v₁ - charVec v₂ := by
      have hsum := Finset.add_sum_erase mc.posSet mc.p hi₃
      rw [Finset.sum_insert hni2_er]
      ext v
      have hv := congrFun hsum v; have h2 := congrFun hp2 v
      have h3 := congrFun hpi3 v; have hz := congrFun mc.zPos_eq v
      simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply] at hv h2 h3 hz ⊢
      omega
    have hmem1 : mc.B.mem (mc.x + ∑ i ∈ I₁, mc.p i) := by
      rw [hz1_eq]; refine (mc.B.mem_iff _).mpr fun v ↦ ?_
      by_cases hv1 : v = v₁
      · subst v; simp [h12, hfl1.1]
      · by_cases hv2 : v = v₂
        · subst v; simp [Ne.symm h12, hfl2.2]
        · simp [hv1, hv2, hmem_other v hv1 hv2]
    have hmem2 : mc.B.mem (mc.x + ∑ i ∈ I₂, mc.p i) := by
      rw [hz2_eq]; refine (mc.B.mem_iff _).mpr fun v ↦ ?_
      by_cases hv1 : v = v₁
      · subst v; simp [h12, hfl1.2]
      · by_cases hv2 : v = v₂
        · subst v; simp [Ne.symm h12, hfl2.1]
        · simp [hv1, hv2, hmem_other v hv1 hv2]
    have hdist1 : mc.B.dist mc.x (mc.x + ∑ i ∈ I₁, mc.p i) = 2 := by
      rw [hz1_eq, ← hd_z, mc.B.dist_eq_sum, mc.B.dist_eq_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hv1 : v = v₁
      · subst v; simp only [Pi.add_apply, Pi.sub_apply, charVec_self, charVec_of_ne h12, add_zero]
        exact distCoord_sub_one_of_notMem hxz1 hn1
      · by_cases hv2 : v = v₂
        · subst v; simp only [Pi.add_apply, Pi.sub_apply, charVec_self,
            charVec_of_ne (Ne.symm h12), sub_zero]
          exact distCoord_add_one_of_notMem (mc.zPos_between v₂).1 hn2
        · simp [hv1, hv2]
    have hdist2 : mc.B.dist mc.x (mc.x + ∑ i ∈ I₂, mc.p i) = 2 := by
      rw [hz2_eq, ← hd_z, mc.B.dist_eq_sum, mc.B.dist_eq_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hv1 : v = v₁
      · subst v; simp only [Pi.add_apply, Pi.sub_apply, charVec_self, charVec_of_ne h12, sub_zero]
        exact distCoord_add_one_of_notMem (mc.zPos_between v₁).1 hn1
      · by_cases hv2 : v = v₂
        · subst v; simp only [Pi.add_apply, Pi.sub_apply, charVec_self,
            charVec_of_ne (Ne.symm h12), add_zero]
          exact distCoord_sub_one_of_notMem hxz2 hn2
        · simp [hv1, hv2]
    have hinter : I₁ ∩ I₂ ⊆ mc.posSet := fun j hj ↦ by
      simp only [I₁, I₂, Finset.mem_inter, Finset.mem_insert, Finset.mem_erase] at hj
      rcases hj.1 with rfl | ⟨_, h⟩
      · rcases hj.2 with h24' | ⟨_, h⟩
        · exact absurd h24'.symm hi24
        · exact h
      · exact h
    have hunion : mc.posSet ⊆ I₁ ∪ I₂ := fun j hj ↦ by
      simp only [I₁, I₂, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
      by_cases hj1 : j = i₁
      · right; right; exact ⟨hj1.symm ▸ hi13, hj⟩
      · left; right; exact ⟨hj1, hj⟩
    exact mc.contradiction_of_eq01 hinter hunion hmem1 hdist1 hmem2 hdist2

/-- In any minimal counterexample, `ϕ(z⁺)` is not good (Claim 4.5 would give a solution),
while `q(z⁺) ≤ |U|` and `2 ∣ dist_B(x, z⁺) + q(z⁺)`. -/
private theorem zPos_bad_phi (mc : MinimalCounterexample V) :
    ¬ IsGoodPhi (mc.B.dist mc.x mc.zPos) (mc.B.defectCount mc.zPos) ∧
    mc.B.defectCount mc.zPos ≤ mc.activeSet.card ∧
    Even (mc.B.dist mc.x mc.zPos + mc.B.defectCount mc.zPos) :=
  ⟨fun hgood ↦ mc.contradiction_of_good_sup Finset.Subset.rfl (mc.zPos_eq ▸ hgood),
   mc.defectCount_zPos_le_card_U, mc.even_dist_add_defect_zPos⟩

/-- **Section 4.2 (`sec:U=4`, `main.tex:765-939`)**: Contradiction when `|U| = 4` and
`dist_B(x, z⁺) ≤ 2`. -/
private theorem contradiction_card_U_four (mc : MinimalCounterexample V)
    (hcardU : mc.activeSet.card = 4) (hdz_le : mc.B.dist mc.x mc.zPos ≤ 2) : False := by
  have hd_one : ∀ v ∈ mc.activeSet, distCoord (mc.B.sets v) (mc.x v) (mc.y v) = 1 := by
    intro v hv
    have hge1 : 1 ≤ distCoord (mc.B.sets v) (mc.x v) (mc.y v) := mc.mem_activeSet_iff.mp hv
    have hsum := mc.sum_distCoord_activeSet
    rw [← Finset.add_sum_erase _ _ hv] at hsum
    have hrest : (mc.activeSet.erase v).card ≤
        ∑ u ∈ mc.activeSet.erase v, distCoord (mc.B.sets u) (mc.x u) (mc.y u) := by
      calc
        (mc.activeSet.erase v).card = ∑ _u ∈ mc.activeSet.erase v, 1 := by simp
        _ ≤ _ := Finset.sum_le_sum fun u hu ↦
          mc.mem_activeSet_iff.mp (Finset.mem_of_mem_erase hu)
    rw [Finset.card_erase_of_mem hv, hcardU] at hrest
    omega
  have hp_edge : ∀ i : Fin mc.ℓ, ∃ a ∈ mc.activeSet, ∃ b ∈ mc.activeSet,
      a ≠ b ∧ mc.p i = charVec a + charVec b := fun i ↦ by
    obtain ⟨a, ha, b, hb, hab⟩ := mc.claim_support_subset_U i
    refine ⟨a, ha, b, hb, fun heq ↦ ?_, hab⟩
    subst heq
    exact mc.claim_no_double_on_dist_one i (hd_one a ha) hab
  obtain ⟨hgood, hq_le, hev⟩ := mc.zPos_bad_phi
  set d := mc.B.dist mc.x mc.zPos
  set q := mc.B.defectCount mc.zPos
  have hcases : (d = 0 ∧ q = 4) ∨ (d = 1 ∧ q = 3) ∨ (d = 2 ∧ q = 2) ∨ (d = 2 ∧ q = 4) := by
    obtain ⟨r, hr⟩ := hev; rw [isGoodPhi_iff] at hgood; omega
  let D : Finset V := Finset.univ.filter fun v ↦ mc.zPos v ∉ mc.B.sets v
  have hD_mem : ∀ v, v ∈ D ↔ mc.zPos v ∉ mc.B.sets v := fun v ↦ by simp [D]
  have hD_sub : D ⊆ mc.activeSet := mc.defect_subset_activeSet
  have hD_card : D.card = q := by rw [← mc.B.defectCount_eq_card]
  rcases hcases with ⟨hd0, hq4⟩ | ⟨hd1, hq3⟩ | ⟨hd2, hq2⟩ | ⟨hd2, hq4⟩
  · -- Case 2: `ϕ(z⁺) = (0, 4)`.
    have hD_eq : D = mc.activeSet := Finset.eq_of_subset_of_card_le hD_sub (by omega)
    have hcompl_ne : mc.posSetᶜ.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hpos_univ : mc.posSet = Finset.univ := by
        ext i; simp only [Finset.mem_univ, iff_true]; by_contra hni
        exact Finset.notMem_empty i (hemp ▸ Finset.mem_compl.mpr hni)
      have hzy : mc.zPos = mc.y := by
        rw [mc.zPos_eq, hpos_univ, ← mc.hp.sum_eq]; ext v; simp
      have : mc.B.dist mc.x mc.y = 0 := by rw [← hzy]; exact hd0
      have := mc.hdist; omega
    obtain ⟨i, hi⟩ := hcompl_ne
    have hni : i ∉ mc.posSet := Finset.mem_compl.mp hi
    obtain ⟨a, ha, b, hb, hab, hpi⟩ := hp_edge i
    have hna : mc.zPos a ∉ mc.B.sets a := (hD_mem a).mp (hD_eq.symm ▸ ha)
    have hnb : mc.zPos b ∉ mc.B.sets b := (hD_mem b).mp (hD_eq.symm ▸ hb)
    obtain ⟨hd', hq'⟩ := mc.add_two_defects hni hab hpi hna hnb
    exact mc.contradiction_of_good_sup (Finset.subset_insert i mc.posSet)
      (isGoodPhi_iff.mpr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
  · -- Case 3: `ϕ(z⁺) = (1, 3)`.
    have hUD_card : (mc.activeSet \ D).card = 1 := by
      rw [Finset.card_sdiff_of_subset hD_sub]; omega
    obtain ⟨v₄, hv4_eq⟩ := Finset.card_eq_one.mp hUD_card
    have hv4_in_UD : v₄ ∈ mc.activeSet \ D := by rw [hv4_eq]; exact Finset.mem_singleton_self v₄
    have hv4_U : v₄ ∈ mc.activeSet := (Finset.mem_sdiff.mp hv4_in_UD).1
    have hv4_mem : mc.zPos v₄ ∈ mc.B.sets v₄ := by
      have h := (Finset.mem_sdiff.mp hv4_in_UD).2
      rw [hD_mem, not_not] at h; exact h
    by_cases hex_DD : ∃ i ∉ mc.posSet, ∃ a ∈ D, ∃ b ∈ D, a ≠ b ∧ mc.p i = charVec a + charVec b
    · obtain ⟨i, hni, a, ha, b, hb, hab, hpi⟩ := hex_DD
      obtain ⟨hd', hq'⟩ := mc.add_two_defects hni hab hpi ((hD_mem a).mp ha) ((hD_mem b).mp hb)
      exact mc.contradiction_of_good_sup (Finset.subset_insert i mc.posSet)
        (isGoodPhi_iff.mpr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
    · push Not at hex_DD
      obtain ⟨v₁, v₂, v₃, h12, h13, h23, hD_eq⟩ :=
        Finset.card_eq_three.mp (show D.card = 3 by omega)
      have hmem_D : ∀ u ∈ ({v₁, v₂, v₃} : Finset V), mc.zPos u ∉ mc.B.sets u := fun u hu ↦
        (hD_mem u).mp (hD_eq ▸ hu)
      have hne_v4 : ∀ u ∈ ({v₁, v₂, v₃} : Finset V), u ≠ v₄ := fun u hu heq ↦
        hmem_D u hu (heq ▸ hv4_mem)
      have h14 : v₁ ≠ v₄ := hne_v4 v₁ (by simp)
      have h24 : v₂ ≠ v₄ := hne_v4 v₂ (by simp)
      have h34 : v₃ ≠ v₄ := hne_v4 v₃ (by simp)
      have hinc : ∀ u ∈ D, ∃ i ∉ mc.posSet, mc.p i = charVec u + charVec v₄ := by
        intro u hu
        have hnu : mc.zPos u ∉ mc.B.sets u := (hD_mem u).mp hu
        obtain ⟨i, w, hni, hpuw⟩ := exists_compl_incident mc.hxy mc.hp mc.posSet
          (by rw [← mc.zPos_eq]
              exact lt_of_le_of_ne (mc.zPos_between u).2 fun h ↦ hnu (h ▸ mc.hy.coord u))
        obtain ⟨a, ha, b, hb, hab, hjab⟩ := hp_edge i
        have hw_in : w ∈ mc.activeSet ∧ u ≠ w := by
          rcases charVec_add_eq_iff.mp (hpuw.symm.trans hjab) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨hb, hab⟩
          · exact ⟨ha, hab.symm⟩
        have hw_not_D : w ∉ D := fun hwD ↦ hex_DD i hni u hu w hwD hw_in.2 hpuw
        have hw_in_sdiff : w ∈ mc.activeSet \ D := Finset.mem_sdiff.mpr ⟨hw_in.1, hw_not_D⟩
        rw [hv4_eq, Finset.mem_singleton] at hw_in_sdiff
        exact ⟨i, hni, hw_in_sdiff ▸ hpuw⟩
      obtain ⟨i₁, hni₁, hp1⟩ := hinc v₁ (by rw [hD_eq]; simp)
      obtain ⟨i₂, hni₂, hp2⟩ := hinc v₂ (by rw [hD_eq]; simp)
      obtain ⟨i₃, hni₃, hp3⟩ := hinc v₃ (by rw [hD_eq]; simp)
      have hi12 : i₁ ≠ i₂ := fun h ↦ by
        rcases charVec_add_eq_iff.mp (hp1.symm.trans (h ▸ hp2)) with ⟨h', _⟩ | ⟨h', _⟩
        · exact h12 h'
        · exact h14 h'
      have hi13 : i₁ ≠ i₃ := fun h ↦ by
        rcases charVec_add_eq_iff.mp (hp1.symm.trans (h ▸ hp3)) with ⟨h', _⟩ | ⟨h', _⟩
        · exact h13 h'
        · exact h14 h'
      have hi23 : i₂ ≠ i₃ := fun h ↦ by
        rcases charVec_add_eq_iff.mp (hp2.symm.trans (h ▸ hp3)) with ⟨h', _⟩ | ⟨h', _⟩
        · exact h23 h'
        · exact h24 h'
      have hzy4_ge3 : mc.zPos v₄ + 3 ≤ mc.y v₄ := by
        have hsub : ({i₁, i₂, i₃} : Finset (Fin mc.ℓ)) ⊆ mc.posSetᶜ := by
          intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl | rfl <;> exact Finset.mem_compl.mpr ‹_›
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦
          mc.hp.coord_nonneg (mc.hxy v₄) j
        rw [Finset.sum_insert (by simp [hi12, hi13]), Finset.sum_pair hi23] at hle
        have h1 : mc.p i₁ v₄ = 1 := by simp [hp1, Ne.symm h14]
        have h2 : mc.p i₂ v₄ = 1 := by simp [hp2, Ne.symm h24]
        have h3 : mc.p i₃ v₄ = 1 := by simp [hp3, Ne.symm h34]
        have hsplit := Finset.sum_add_sum_compl mc.posSet (fun j ↦ mc.p j v₄)
        have htot := congrFun mc.hp.sum_eq v₄
        have hz := congrFun mc.zPos_eq v₄
        simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply] at hle hsplit htot hz ⊢
        omega
      have hfl1 := mc.zPos_inBounds.flank_mem (hmem_D v₁ (by simp))
      have hfl2 := mc.zPos_inBounds.flank_mem (hmem_D v₂ (by simp))
      have hfl3 := mc.zPos_inBounds.flank_mem (hmem_D v₃ (by simp))
      by_cases h4p1 : mc.zPos v₄ + 1 ∈ mc.B.sets v₄
      · -- `z⁺(v₄) + 1 ∈ B(v₄)`: then `z⁺(v₄) + 3 ∈ B(v₄)` and `I⁺ ∪ {i₁, i₂, i₃}` is a solution.
        have hd_step : distCoord (mc.B.sets v₄) (mc.zPos v₄) (mc.zPos v₄ + 1) = 1 := by
          rw [distCoord_succ_right, ite_eq_left ⟨hv4_mem, h4p1⟩]
        have hd_x_z4 : distCoord (mc.B.sets v₄) (mc.x v₄) (mc.zPos v₄) = 0 := by
          have h1 := distCoord_add_of_le (mc.B.sets v₄) (mc.zPos_between v₄).1
            (show mc.zPos v₄ ≤ mc.zPos v₄ + 1 by omega)
          have h2 := distCoord_add_of_le (mc.B.sets v₄) (show mc.x v₄ ≤ mc.zPos v₄ + 1 by
            have := (mc.zPos_between v₄).1; omega) (by omega : mc.zPos v₄ + 1 ≤ mc.y v₄)
          have h4 := hd_one v₄ hv4_U; omega
        have hd_z1_y : distCoord (mc.B.sets v₄) (mc.zPos v₄ + 1) (mc.y v₄) = 0 := by
          have h1 := distCoord_add_of_le (mc.B.sets v₄) (mc.zPos_between v₄).1
            (show mc.zPos v₄ ≤ mc.zPos v₄ + 1 by omega)
          have h2 := distCoord_add_of_le (mc.B.sets v₄) (show mc.x v₄ ≤ mc.zPos v₄ + 1 by
            have := (mc.zPos_between v₄).1; omega) (by omega : mc.zPos v₄ + 1 ≤ mc.y v₄)
          have h4 := hd_one v₄ hv4_U; omega
        have h4p3 : mc.zPos v₄ + 3 ∈ mc.B.sets v₄ :=
          (mem_iff_even_of_distCoord_eq_zero (mc.B.no_gap v₄) h4p1 (mc.hy.coord v₄)
            (by omega) hd_z1_y (by omega) (by omega)).mpr ⟨1, by omega⟩
        have hd_z1_z3 : distCoord (mc.B.sets v₄) (mc.zPos v₄ + 1) (mc.zPos v₄ + 3) = 0 := by
          have h := distCoord_add_of_le (mc.B.sets v₄)
            (show mc.zPos v₄ + 1 ≤ mc.zPos v₄ + 3 by omega)
            (by omega : mc.zPos v₄ + 3 ≤ mc.y v₄)
          omega
        let I : Finset (Fin mc.ℓ) := insert i₁ (insert i₂ (insert i₃ mc.posSet))
        have hz_eq : mc.x + ∑ i ∈ I, mc.p i =
            mc.zPos + charVec v₁ + charVec v₂ + charVec v₃ +
              (charVec v₄ + charVec v₄ + charVec v₄) := by
          rw [Finset.sum_insert (by simp [hi12, hi13, hni₁]),
            Finset.sum_insert (by simp [hi23, hni₂]), Finset.sum_insert hni₃]
          ext v
          have h1 := congrFun hp1 v; have h2 := congrFun hp2 v
          have h3 := congrFun hp3 v; have hz := congrFun mc.zPos_eq v
          simp only [Pi.add_apply, Finset.sum_apply] at h1 h2 h3 hz ⊢
          omega
        have hmem : mc.B.mem (mc.x + ∑ i ∈ I, mc.p i) := by
          rw [hz_eq]; refine (mc.B.mem_iff _).mpr fun v ↦ ?_
          by_cases hv1 : v = v₁
          · subst v; simp [h12, h13, h14, hfl1.2]
          · by_cases hv2 : v = v₂
            · subst v; simp [Ne.symm h12, h23, h24, hfl2.2]
            · by_cases hv3 : v = v₃
              · subst v; simp [Ne.symm h13, Ne.symm h23, h34, hfl3.2]
              · by_cases hv4 : v = v₄
                · subst v
                  have hval : (mc.zPos + charVec v₁ + charVec v₂ + charVec v₃ +
                      (charVec v₄ + charVec v₄ + charVec v₄)) v₄ = mc.zPos v₄ + 3 := by
                    simp only [Pi.add_apply, charVec_self, charVec_of_ne (Ne.symm h14),
                      charVec_of_ne (Ne.symm h24), charVec_of_ne (Ne.symm h34)]; omega
                  rw [hval]; exact h4p3
                · have hnotD : v ∉ D := by rw [hD_eq]; simp [hv1, hv2, hv3]
                  rw [hD_mem, not_not] at hnotD
                  simp [hv1, hv2, hv3, hv4, hnotD]
        have hdist : mc.B.dist mc.x (mc.x + ∑ i ∈ I, mc.p i) = 2 := by
          rw [hz_eq, mc.B.dist_eq_sum]
          have hsum_z : ∑ v : V, distCoord (mc.B.sets v) (mc.x v) (mc.zPos v) = 1 := by
            rw [← mc.B.dist_eq_sum]; exact hd1
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v₄)]
          rw [← Finset.add_sum_erase Finset.univ
            (fun v ↦ distCoord (mc.B.sets v) (mc.x v) (mc.zPos v)) (Finset.mem_univ v₄)] at hsum_z
          have hrest : ∑ v ∈ Finset.univ.erase v₄, distCoord (mc.B.sets v) (mc.x v)
              ((mc.zPos + charVec v₁ + charVec v₂ + charVec v₃ +
                (charVec v₄ + charVec v₄ + charVec v₄)) v) =
              ∑ v ∈ Finset.univ.erase v₄, distCoord (mc.B.sets v) (mc.x v) (mc.zPos v) := by
            refine Finset.sum_congr rfl fun v hv ↦ ?_
            have hv4 : v ≠ v₄ := (Finset.mem_erase.mp hv).1
            by_cases hv1 : v = v₁
            · subst v; simp only [Pi.add_apply, charVec_self, charVec_of_ne h12,
                charVec_of_ne h13, charVec_of_ne h14, add_zero]
              exact distCoord_add_one_of_notMem (mc.zPos_between v₁).1 (hmem_D v₁ (by simp))
            · by_cases hv2 : v = v₂
              · subst v; simp only [Pi.add_apply, charVec_self, charVec_of_ne (Ne.symm h12),
                  charVec_of_ne h23, charVec_of_ne h24, add_zero]
                exact distCoord_add_one_of_notMem (mc.zPos_between v₂).1 (hmem_D v₂ (by simp))
              · by_cases hv3 : v = v₃
                · subst v; simp only [Pi.add_apply, charVec_self, charVec_of_ne (Ne.symm h13),
                    charVec_of_ne (Ne.symm h23), charVec_of_ne h34, add_zero]
                  exact distCoord_add_one_of_notMem (mc.zPos_between v₃).1 (hmem_D v₃ (by simp))
                · simp [hv1, hv2, hv3, hv4]
          have hv4_d : distCoord (mc.B.sets v₄) (mc.x v₄)
              ((mc.zPos + charVec v₁ + charVec v₂ + charVec v₃ +
                (charVec v₄ + charVec v₄ + charVec v₄)) v₄) = 1 := by
            have hval : (mc.zPos + charVec v₁ + charVec v₂ + charVec v₃ +
                (charVec v₄ + charVec v₄ + charVec v₄)) v₄ = mc.zPos v₄ + 3 := by
              simp only [Pi.add_apply, charVec_self, charVec_of_ne (Ne.symm h14),
                charVec_of_ne (Ne.symm h24), charVec_of_ne (Ne.symm h34)]; omega
            rw [hval]
            have h1 := distCoord_add_of_le (mc.B.sets v₄) (mc.zPos_between v₄).1
              (show mc.zPos v₄ ≤ mc.zPos v₄ + 1 by omega)
            have h2 := distCoord_add_of_le (mc.B.sets v₄) (show mc.x v₄ ≤ mc.zPos v₄ + 1 by
              have := (mc.zPos_between v₄).1; omega) (show mc.zPos v₄ + 1 ≤ mc.zPos v₄ + 3 by omega)
            omega
          rw [hrest, hv4_d]; omega
        exact mc.contradiction_of_sup
          ((Finset.subset_insert i₃ mc.posSet).trans
            ((Finset.subset_insert i₂ _).trans (Finset.subset_insert i₁ _))) hmem hdist
      · -- `z⁺(v₄) + 1 ∉ B(v₄)`: then `z⁺(v₄) + 2 ∈ B(v₄)` and `ϕ(z⁺ + p i₁ + p i₂) = (1, 1)`.
        have h4p2 : mc.zPos v₄ + 2 ∈ mc.B.sets v₄ :=
          ((mc.B.no_gap v₄).mem_or_mem_of_le hv4_mem (mc.hy.coord v₄) (by omega)).resolve_left h4p1
        let I₀ : Finset (Fin mc.ℓ) := insert i₁ (insert i₂ mc.posSet)
        have hz_eq : mc.x + ∑ i ∈ I₀, mc.p i =
            mc.zPos + charVec v₁ + charVec v₂ + (charVec v₄ + charVec v₄) := by
          rw [Finset.sum_insert (by simp [hi12, hni₁]), Finset.sum_insert hni₂]
          ext v
          have h1 := congrFun hp1 v; have h2 := congrFun hp2 v; have hz := congrFun mc.zPos_eq v
          simp only [Pi.add_apply, Finset.sum_apply] at h1 h2 hz ⊢
          omega
        have hdist : mc.B.dist mc.x (mc.x + ∑ i ∈ I₀, mc.p i) = 1 := by
          rw [hz_eq, ← hd1, show d = mc.B.dist mc.x mc.zPos from rfl,
            mc.B.dist_eq_sum, mc.B.dist_eq_sum]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          by_cases hv1 : v = v₁
          · subst v; simp only [Pi.add_apply, charVec_self, charVec_of_ne h12,
              charVec_of_ne h14, add_zero]
            exact distCoord_add_one_of_notMem (mc.zPos_between v₁).1 (hmem_D v₁ (by simp))
          · by_cases hv2 : v = v₂
            · subst v; simp only [Pi.add_apply, charVec_self, charVec_of_ne (Ne.symm h12),
                charVec_of_ne h24, add_zero]
              exact distCoord_add_one_of_notMem (mc.zPos_between v₂).1 (hmem_D v₂ (by simp))
            · by_cases hv4 : v = v₄
              · subst v
                have hval : (mc.zPos + charVec v₁ + charVec v₂ +
                    (charVec v₄ + charVec v₄)) v₄ = mc.zPos v₄ + 2 := by
                  simp only [Pi.add_apply, charVec_self, charVec_of_ne (Ne.symm h14),
                    charVec_of_ne (Ne.symm h24)]; omega
                rw [hval]
                have hd_12 := distCoord_add_one_of_notMem (show mc.x v₄ ≤ mc.zPos v₄ + 1 by
                  have := (mc.zPos_between v₄).1; omega) h4p1
                have hstep : distCoord (mc.B.sets v₄) (mc.zPos v₄) (mc.zPos v₄ + 1) = 0 := by
                  rw [distCoord_succ_right, ite_eq_right (fun h ↦ h4p1 h.2)]
                have hadd := distCoord_add_of_le (mc.B.sets v₄) (mc.zPos_between v₄).1
                  (show mc.zPos v₄ ≤ mc.zPos v₄ + 1 by omega)
                have heq : mc.zPos v₄ + 1 + 1 = mc.zPos v₄ + 2 := by omega
                rw [heq] at hd_12; omega
              · simp [hv1, hv2, hv4]
        have hdef : mc.B.defectCount (mc.x + ∑ i ∈ I₀, mc.p i) = 1 := by
          rw [hz_eq, mc.B.defectCount_eq_card]
          have hfilt : (Finset.univ.filter fun v ↦
              (mc.zPos + charVec v₁ + charVec v₂ + (charVec v₄ + charVec v₄)) v ∉ mc.B.sets v) =
              {v₃} := by
            ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            by_cases hv1 : v = v₁
            · subst v; simp [h12, h13, h14, hfl1.2]
            · by_cases hv2 : v = v₂
              · subst v; simp [Ne.symm h12, h23, h24, hfl2.2]
              · by_cases hv3 : v = v₃
                · subst v; simp [Ne.symm h13, Ne.symm h23, h34, hmem_D v₃ (by simp)]
                · by_cases hv4 : v = v₄
                  · subst v
                    have hval : (mc.zPos + charVec v₁ + charVec v₂ +
                        (charVec v₄ + charVec v₄)) v₄ = mc.zPos v₄ + 2 := by
                      simp only [Pi.add_apply, charVec_self, charVec_of_ne (Ne.symm h14),
                        charVec_of_ne (Ne.symm h24)]; omega
                    simp [hval, h4p2, Ne.symm h34]
                  · have hnotD : v ∉ D := by rw [hD_eq]; simp [hv1, hv2, hv3]
                    rw [hD_mem, not_not] at hnotD
                    simp [hv1, hv2, hv3, hv4, hnotD]
          rw [hfilt, Finset.card_singleton]
        exact mc.contradiction_of_good_sup
          ((Finset.subset_insert i₂ mc.posSet).trans (Finset.subset_insert i₁ _))
          (isGoodPhi_iff.mpr (Or.inr (Or.inr (Or.inl ⟨hdist, hdef⟩))))
  · -- Case 4: `ϕ(z⁺) = (2, 2)`.
    obtain ⟨v₁, v₂, h12, hD_eq⟩ := Finset.card_eq_two.mp (show D.card = 2 by omega)
    have hUD_card : (mc.activeSet \ D).card = 2 := by
      rw [Finset.card_sdiff_of_subset hD_sub]; omega
    obtain ⟨v₃, v₄, h34, hUD_eq⟩ := Finset.card_eq_two.mp hUD_card
    have hn1 : mc.zPos v₁ ∉ mc.B.sets v₁ := (hD_mem v₁).mp (by rw [hD_eq]; simp)
    have hn2 : mc.zPos v₂ ∉ mc.B.sets v₂ := (hD_mem v₂).mp (by rw [hD_eq]; simp)
    have hm3 : mc.zPos v₃ ∈ mc.B.sets v₃ := by
      have h : v₃ ∉ D := (Finset.mem_sdiff.mp (by rw [hUD_eq]; simp)).2
      rw [hD_mem, not_not] at h; exact h
    have hm4 : mc.zPos v₄ ∈ mc.B.sets v₄ := by
      have h : v₄ ∉ D := (Finset.mem_sdiff.mp (by rw [hUD_eq]; simp)).2
      rw [hD_mem, not_not] at h; exact h
    have h13 : v₁ ≠ v₃ := fun h ↦ hn1 (h ▸ hm3)
    have h14 : v₁ ≠ v₄ := fun h ↦ hn1 (h ▸ hm4)
    have h23 : v₂ ≠ v₃ := fun h ↦ hn2 (h ▸ hm3)
    have h24 : v₂ ≠ v₄ := fun h ↦ hn2 (h ▸ hm4)
    have hU_eq : mc.activeSet = {v₁, v₂, v₃, v₄} := by
      rw [← Finset.sdiff_union_of_subset hD_sub, hUD_eq, hD_eq]; ext v; simp; tauto
    have hmem_other : ∀ v, v ≠ v₁ → v ≠ v₂ → mc.zPos v ∈ mc.B.sets v := fun v h1 h2 ↦ by
      have h : v ∉ D := by rw [hD_eq]; simp [h1, h2]
      rw [hD_mem, not_not] at h; exact h
    by_cases hex12 : ∃ i : Fin mc.ℓ, mc.p i = charVec v₁ + charVec v₂
    · obtain ⟨i, hpi⟩ := hex12
      by_cases hi : i ∈ mc.posSet
      · obtain ⟨hd', hq'⟩ := mc.sub_two_defects hi h12 hpi hn1 hn2
        exact mc.contradiction_of_sub (Finset.erase_subset i mc.posSet)
          ((mc.B.defectCount_eq_zero_iff _).mp (by omega)) (by omega)
      · obtain ⟨hd', hq'⟩ := mc.add_two_defects hi h12 hpi hn1 hn2
        exact mc.contradiction_of_sup (Finset.subset_insert i mc.posSet)
          ((mc.B.defectCount_eq_zero_iff _).mp (by omega)) (by omega)
    · push Not at hex12
      obtain ⟨i₁, u₁, hi₁, hp1⟩ := exists_mem_incident mc.hxy mc.hp mc.posSet
        (by rw [← mc.zPos_eq]
            exact lt_of_le_of_ne (mc.zPos_between v₁).1 fun h ↦ hn1 (h ▸ mc.hx.coord v₁))
      obtain ⟨i₂, u₂, hni₂, hp2⟩ := exists_compl_incident mc.hxy mc.hp mc.posSet
        (by rw [← mc.zPos_eq]
            exact lt_of_le_of_ne (mc.zPos_between v₁).2 fun h ↦ hn1 (h ▸ mc.hy.coord v₁))
      have hu_mem : ∀ {j : Fin mc.ℓ} {u : V}, mc.p j = charVec v₁ + charVec u →
          u = v₃ ∨ u = v₄ := by
        intro j u hju
        obtain ⟨a, ha, b, hb, hab, hjab⟩ := hp_edge j
        have huu : u ∈ mc.activeSet ∧ u ≠ v₁ := by
          rcases charVec_add_eq_iff.mp (hju.symm.trans hjab) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨hb, hab.symm⟩
          · exact ⟨ha, hab⟩
        have hu_ne2 : u ≠ v₂ := fun h ↦ hex12 j (h ▸ hju)
        have hu_in : u ∈ ({v₁, v₂, v₃, v₄} : Finset V) := hU_eq ▸ huu.1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in
        rcases hu_in with rfl | rfl | rfl | rfl
        · exact absurd rfl huu.2
        · exact absurd rfl hu_ne2
        · exact Or.inl rfl
        · exact Or.inr rfl
      have hu12_ne : u₁ ≠ u₂ := fun h ↦
        mc.obs_pos_ne_nonpos hi₁ hni₂ (by rw [hp1, hp2, h])
      rcases hu_mem hp1 with hu1_eq | hu1_eq
      · subst u₁
        have hu2 : u₂ = v₄ := (hu_mem hp2).resolve_left hu12_ne.symm
        subst u₂
        exact mc.case_U4_case4_aux h12 h13 h14 h23 h24 h34 hU_eq hp_edge hex12 hd2
          hn1 hn2 hm3 hm4 hmem_other hi₁ hni₂ hp1 hp2
      · subst u₁
        have hu2 : u₂ = v₃ := (hu_mem hp2).resolve_right hu12_ne.symm
        subst u₂
        have hU_swap : mc.activeSet = {v₁, v₂, v₄, v₃} := by rw [hU_eq]; ext v; simp; tauto
        exact mc.case_U4_case4_aux h12 h14 h13 h24 h23 h34.symm hU_swap hp_edge hex12 hd2
          hn1 hn2 hm4 hm3 hmem_other hi₁ hni₂ hp1 hp2
  · -- Case 5: `ϕ(z⁺) = (2, 4)`.
    have hD_eq : D = mc.activeSet := Finset.eq_of_subset_of_card_le hD_sub (by omega)
    have hU_def : ∀ v ∈ mc.activeSet, mc.zPos v ∉ mc.B.sets v := fun v hv ↦
      (hD_mem v).mp (hD_eq.symm ▸ hv)
    have hex_four : ∃ v₁ v₂ v₃ v₄ : V, v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₁ ≠ v₄ ∧
        v₂ ≠ v₃ ∧ v₂ ≠ v₄ ∧ v₃ ≠ v₄ ∧ mc.activeSet = {v₁, v₂, v₃, v₄} := by
      obtain ⟨v₁, hv1⟩ := Finset.card_pos.mp (by omega : 0 < mc.activeSet.card)
      have hcard3 : (mc.activeSet.erase v₁).card = 3 := by
        rw [Finset.card_erase_of_mem hv1, hcardU]
      obtain ⟨v₂, v₃, v₄, h23, h24, h34, heq3⟩ := Finset.card_eq_three.mp hcard3
      have hv2_in : v₂ ∈ mc.activeSet.erase v₁ := by rw [heq3]; simp
      have hv3_in : v₃ ∈ mc.activeSet.erase v₁ := by rw [heq3]; simp
      have hv4_in : v₄ ∈ mc.activeSet.erase v₁ := by rw [heq3]; simp
      have h12 : v₁ ≠ v₂ := (Finset.mem_erase.mp hv2_in).1.symm
      have h13 : v₁ ≠ v₃ := (Finset.mem_erase.mp hv3_in).1.symm
      have h14 : v₁ ≠ v₄ := (Finset.mem_erase.mp hv4_in).1.symm
      refine ⟨v₁, v₂, v₃, v₄, h12, h13, h14, h23, h24, h34, ?_⟩
      rw [← Finset.insert_erase hv1, heq3]
    obtain ⟨v₁, v₂, v₃, v₄, h12, h13, h14, h23, h24, h34, hU_eq⟩ := hex_four
    let adj : V → V → Prop := fun a b ↦ ∃ i ∈ mc.posSet, mc.p i = charVec a + charVec b
    have hadj_sym : ∀ a b, adj a b → adj b a := fun a b ⟨i, hi, h⟩ ↦ ⟨i, hi, h.trans (add_comm _ _)⟩
    have hno_pm : ∀ {a b c d : V}, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        mc.activeSet = {a, b, c, d} → ¬ (adj a b ∧ adj c d) := by
      intro a b c d hab hac had hbc hbd hcd hU' ⟨⟨i₁, hi₁, hp1⟩, ⟨i₂, hi₂, hp2⟩⟩
      have hi12 : i₁ ≠ i₂ := fun h ↦ by
        rcases charVec_add_eq_iff.mp (hp1.symm.trans (h ▸ hp2)) with ⟨h', _⟩ | ⟨h', _⟩
        · exact hac h'
        · exact had h'
      have hna := hU_def a (by rw [hU']; simp)
      have hnb := hU_def b (by rw [hU']; simp)
      have hnc := hU_def c (by rw [hU']; simp)
      have hnd := hU_def d (by rw [hU']; simp)
      have hfa := mc.zPos_inBounds.flank_mem hna
      have hfb := mc.zPos_inBounds.flank_mem hnb
      have hfc := mc.zPos_inBounds.flank_mem hnc
      have hfd := mc.zPos_inBounds.flank_mem hnd
      let I : Finset (Fin mc.ℓ) := (mc.posSet.erase i₁).erase i₂
      have hi2_er : i₂ ∈ mc.posSet.erase i₁ := Finset.mem_erase.mpr ⟨hi12.symm, hi₂⟩
      have hz_eq : mc.x + ∑ i ∈ I, mc.p i =
          mc.zPos - charVec a - charVec b - charVec c - charVec d := by
        have h1 := Finset.add_sum_erase mc.posSet mc.p hi₁
        have h2 := Finset.add_sum_erase (mc.posSet.erase i₁) mc.p hi2_er
        ext v
        have hv1 := congrFun h1 v; have hv2 := congrFun h2 v
        have hp1v := congrFun hp1 v; have hp2v := congrFun hp2 v; have hz := congrFun mc.zPos_eq v
        simp only [I, Pi.add_apply, Pi.sub_apply, Finset.sum_apply] at hv1 hv2 hp1v hp2v hz ⊢
        omega
      have hmem : mc.B.mem (mc.x + ∑ i ∈ I, mc.p i) := by
        rw [hz_eq]; refine (mc.B.mem_iff _).mpr fun v ↦ ?_
        by_cases hva : v = a
        · subst v; simp [hab, hac, had, hfa.1]
        · by_cases hvb : v = b
          · subst v; simp [Ne.symm hab, hbc, hbd, hfb.1]
          · by_cases hvc : v = c
            · subst v; simp [Ne.symm hac, Ne.symm hbc, hcd, hfc.1]
            · by_cases hvd : v = d
              · subst v; simp [Ne.symm had, Ne.symm hbd, Ne.symm hcd, hfd.1]
              · have hnotU : v ∉ mc.activeSet := by rw [hU']; simp [hva, hvb, hvc, hvd]
                have hnotD : v ∉ D := fun h ↦ hnotU (hD_sub h)
                rw [hD_mem, not_not] at hnotD
                simp [hva, hvb, hvc, hvd, hnotD]
      have hdist : mc.B.dist mc.x (mc.x + ∑ i ∈ I, mc.p i) = 2 := by
        rw [hz_eq, ← show mc.B.dist mc.x mc.zPos = 2 from hd2,
          mc.B.dist_eq_sum, mc.B.dist_eq_sum]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        by_cases hva : v = a
        · subst v; simp only [Pi.sub_apply, charVec_self, charVec_of_ne hab, charVec_of_ne hac,
            charVec_of_ne had, sub_zero]
          have hlt := lt_of_le_of_ne (mc.zPos_between a).1 fun h ↦ hna (h ▸ mc.hx.coord a)
          exact distCoord_sub_one_of_notMem (by omega) hna
        · by_cases hvb : v = b
          · subst v; simp only [Pi.sub_apply, charVec_self, charVec_of_ne (Ne.symm hab),
              charVec_of_ne hbc, charVec_of_ne hbd, sub_zero]
            have hlt := lt_of_le_of_ne (mc.zPos_between b).1 fun h ↦ hnb (h ▸ mc.hx.coord b)
            exact distCoord_sub_one_of_notMem (by omega) hnb
          · by_cases hvc : v = c
            · subst v; simp only [Pi.sub_apply, charVec_self, charVec_of_ne (Ne.symm hac),
                charVec_of_ne (Ne.symm hbc), charVec_of_ne hcd, sub_zero]
              have hlt := lt_of_le_of_ne (mc.zPos_between c).1 fun h ↦ hnc (h ▸ mc.hx.coord c)
              exact distCoord_sub_one_of_notMem (by omega) hnc
            · by_cases hvd : v = d
              · subst v; simp only [Pi.sub_apply, charVec_self, charVec_of_ne (Ne.symm had),
                  charVec_of_ne (Ne.symm hbd), charVec_of_ne (Ne.symm hcd), sub_zero]
                have hlt := lt_of_le_of_ne (mc.zPos_between d).1 fun h ↦ hnd (h ▸ mc.hx.coord d)
                exact distCoord_sub_one_of_notMem (by omega) hnd
              · simp [hva, hvb, hvc, hvd]
      exact mc.contradiction_of_sub
        ((Finset.erase_subset i₂ _).trans (Finset.erase_subset i₁ _)) hmem hdist
    have hdeg : ∀ v ∈ mc.activeSet, ∃ u ∈ mc.activeSet, u ≠ v ∧ adj v u := by
      intro v hv
      have hnv := hU_def v hv
      obtain ⟨i, u, hi, hpvu⟩ := exists_mem_incident mc.hxy mc.hp mc.posSet
        (by rw [← mc.zPos_eq]
            exact lt_of_le_of_ne (mc.zPos_between v).1 fun h ↦ hnv (h ▸ mc.hx.coord v))
      obtain ⟨a, ha, b, hb, hab, hjab⟩ := hp_edge i
      rcases charVec_add_eq_iff.mp (hpvu.symm.trans hjab) with ⟨hva, hub⟩ | ⟨hvb, hua⟩
      · exact ⟨u, hub ▸ hb, fun h ↦ hab (hva.symm.trans (h.symm.trans hub)), ⟨i, hi, hpvu⟩⟩
      · exact ⟨u, hua ▸ ha, fun h ↦ hab (hua.symm.trans (h.trans hvb)), ⟨i, hi, hpvu⟩⟩
    have hdeg4 : ∀ {a b c d : V}, mc.activeSet = {a, b, c, d} →
        adj a b ∨ adj a c ∨ adj a d := by
      intro a b c d hU'
      obtain ⟨u, hu, hua, hadj⟩ := hdeg a (by rw [hU']; simp)
      rw [hU'] at hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl
      · exact absurd rfl hua
      · exact Or.inl hadj
      · exact Or.inr (Or.inl hadj)
      · exact Or.inr (Or.inr hadj)
    have hclaw := exists_claw_center_four adj hadj_sym
      (hno_pm h12 h13 h14 h23 h24 h34 hU_eq)
      (hno_pm h13 h12 h14 h23.symm h34 h24 (by rw [hU_eq]; ext v; simp; tauto))
      (hno_pm h14 h12 h13 h24.symm h34.symm h23 (by rw [hU_eq]; ext v; simp; tauto))
      (hdeg4 hU_eq)
      (hdeg4 (by rw [hU_eq]; ext v; simp; tauto))
      (hdeg4 (by rw [hU_eq]; ext v; simp; tauto))
      (hdeg4 (by rw [hU_eq]; ext v; simp; tauto))
    have hcenter_contra : ∀ {c : V}, c ∈ mc.activeSet →
        (∀ u ∈ mc.activeSet, u ≠ c → adj c u) → False := by
      intro c hc hall
      have hnc := hU_def c hc
      obtain ⟨j, u, hnj, hpcu⟩ := exists_compl_incident mc.hxy mc.hp mc.posSet
        (by rw [← mc.zPos_eq]
            exact lt_of_le_of_ne (mc.zPos_between c).2 fun h ↦ hnc (h ▸ mc.hy.coord c))
      obtain ⟨a, ha, b, hb, hab, hjab⟩ := hp_edge j
      have hu : u ∈ mc.activeSet ∧ u ≠ c := by
        rcases charVec_add_eq_iff.mp (hpcu.symm.trans hjab) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hb, hab.symm⟩
        · exact ⟨ha, hab⟩
      obtain ⟨i, hi, hpi⟩ := hall u hu.1 hu.2
      exact mc.obs_pos_ne_nonpos hi hnj (hpi.trans hpcu.symm)
    rcases hclaw with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact hcenter_contra (c := v₁) (by rw [hU_eq]; simp) fun u hu hne ↦ by
        rw [hU_eq] at hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl
        · exact absurd rfl hne
        · exact h1
        · exact h2
        · exact h3
    · exact hcenter_contra (c := v₂) (by rw [hU_eq]; simp) fun u hu hne ↦ by
        rw [hU_eq] at hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl
        · exact h1
        · exact absurd rfl hne
        · exact h2
        · exact h3
    · exact hcenter_contra (c := v₃) (by rw [hU_eq]; simp) fun u hu hne ↦ by
        rw [hU_eq] at hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl
        · exact h1
        · exact h2
        · exact absurd rfl hne
        · exact h3
    · exact hcenter_contra (c := v₄) (by rw [hU_eq]; simp) fun u hu hne ↦ by
        rw [hU_eq] at hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl
        · exact h1
        · exact h2
        · exact h3
        · exact absurd rfl hne

/-- **Section 4.3 (`sec:U=3`, `main.tex:942-996`)**: Contradiction when `|U| = 3` and
`dist_B(x, z⁺) ≤ 2`. -/
private theorem contradiction_card_U_three (mc : MinimalCounterexample V)
    (hcardU : mc.activeSet.card = 3) (hdz_le : mc.B.dist mc.x mc.zPos ≤ 2) : False := by
  obtain ⟨a, b, c, hab, hac, hbc, hU_raw⟩ := Finset.card_eq_three.mp hcardU
  have hsum := mc.sum_distCoord_activeSet
  rw [hU_raw, Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc] at hsum
  have ha1 : 1 ≤ distCoord (mc.B.sets a) (mc.x a) (mc.y a) :=
    mc.mem_activeSet_iff.mp (by rw [hU_raw]; simp)
  have hb1 : 1 ≤ distCoord (mc.B.sets b) (mc.x b) (mc.y b) :=
    mc.mem_activeSet_iff.mp (by rw [hU_raw]; simp)
  have hc1 : 1 ≤ distCoord (mc.B.sets c) (mc.x c) (mc.y c) :=
    mc.mem_activeSet_iff.mp (by rw [hU_raw]; simp)
  obtain ⟨v₁, v₂, v₃, h12, h13, h23, hU_eq, hd1, hd2, _⟩ :
      ∃ v₁ v₂ v₃ : V, v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃ ∧ mc.activeSet = {v₁, v₂, v₃} ∧
        distCoord (mc.B.sets v₁) (mc.x v₁) (mc.y v₁) = 1 ∧
        distCoord (mc.B.sets v₂) (mc.x v₂) (mc.y v₂) = 1 ∧
        distCoord (mc.B.sets v₃) (mc.x v₃) (mc.y v₃) = 2 := by
    by_cases hda : distCoord (mc.B.sets a) (mc.x a) (mc.y a) = 2
    · exact ⟨b, c, a, hbc, hab.symm, hac.symm, by rw [hU_raw]; ext v; simp; tauto,
        by omega, by omega, hda⟩
    · by_cases hdb : distCoord (mc.B.sets b) (mc.x b) (mc.y b) = 2
      · exact ⟨a, c, b, hac, hab, hbc.symm, by rw [hU_raw]; ext v; simp; tauto,
          by omega, by omega, hdb⟩
      · exact ⟨a, b, c, hab, hac, hbc, hU_raw, by omega, by omega, by omega⟩
  obtain ⟨hgood, hq_le, hev⟩ := mc.zPos_bad_phi
  set d := mc.B.dist mc.x mc.zPos
  set q := mc.B.defectCount mc.zPos
  have hcases : (d = 1 ∧ q = 3) ∨ (d = 2 ∧ q = 2) := by
    obtain ⟨r, hr⟩ := hev; rw [isGoodPhi_iff] at hgood; omega
  let D : Finset V := Finset.univ.filter fun v ↦ mc.zPos v ∉ mc.B.sets v
  have hD_mem : ∀ v, v ∈ D ↔ mc.zPos v ∉ mc.B.sets v := fun v ↦ by simp [D]
  have hD_sub : D ⊆ mc.activeSet := mc.defect_subset_activeSet
  have hD_card : D.card = q := by rw [← mc.B.defectCount_eq_card]
  rcases hcases with ⟨hd_1, hq_3⟩ | ⟨hd_2, hq_2⟩
  · -- Case 2: `ϕ(z⁺) = (1, 3)`.
    have hD_eq : D = mc.activeSet := Finset.eq_of_subset_of_card_le hD_sub (by omega)
    have hn1 : mc.zPos v₁ ∉ mc.B.sets v₁ := (hD_mem v₁).mp (hD_eq.symm ▸ by rw [hU_eq]; simp)
    obtain ⟨i, u, hni, hpi⟩ := exists_compl_incident mc.hxy mc.hp mc.posSet
      (by rw [← mc.zPos_eq]
          exact lt_of_le_of_ne (mc.zPos_between v₁).2 fun h ↦ hn1 (h ▸ mc.hy.coord v₁))
    have hu_ne : v₁ ≠ u := fun h ↦ mc.claim_no_double_on_dist_one i hd1 (h ▸ hpi)
    obtain ⟨x₁, hx1, x₂, hx2, hxx⟩ := mc.claim_support_subset_U i
    have hu_U : u ∈ mc.activeSet := by
      rcases charVec_add_eq_iff.mp (hpi.symm.trans hxx) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hx2
      · exact hx1
    have hnu : mc.zPos u ∉ mc.B.sets u := (hD_mem u).mp (hD_eq.symm ▸ hu_U)
    obtain ⟨hd', hq'⟩ := mc.add_two_defects hni hu_ne hpi hn1 hnu
    exact mc.contradiction_of_good_sup (Finset.subset_insert i mc.posSet)
      (isGoodPhi_iff.mpr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
  · -- Case 3: `ϕ(z⁺) = (2, 2)`.
    have hex_d1 : ∃ v₀ ∈ D, distCoord (mc.B.sets v₀) (mc.x v₀) (mc.y v₀) = 1 := by
      by_cases h1 : v₁ ∈ D
      · exact ⟨v₁, h1, hd1⟩
      · by_cases h2 : v₂ ∈ D
        · exact ⟨v₂, h2, hd2⟩
        · have hsub : D ⊆ {v₃} := fun v hv ↦ by
            have hvu : v ∈ mc.activeSet := hD_sub hv
            rw [hU_eq] at hvu; simp only [Finset.mem_insert, Finset.mem_singleton] at hvu
            rcases hvu with rfl | rfl | rfl
            · exact absurd hv h1
            · exact absurd hv h2
            · exact Finset.mem_singleton_self v
          have := Finset.card_le_card hsub; rw [Finset.card_singleton] at this; omega
    obtain ⟨v₀, hv0_D, hdv0⟩ := hex_d1
    have hD_er : (D.erase v₀).card = 1 := by rw [Finset.card_erase_of_mem hv0_D]; omega
    obtain ⟨vstar, hvstar_eq⟩ := Finset.card_eq_one.mp hD_er
    have hvstar_in : vstar ∈ D.erase v₀ := by rw [hvstar_eq]; exact Finset.mem_singleton_self vstar
    have hv0_ne_star : v₀ ≠ vstar := (Finset.mem_erase.mp hvstar_in).1.symm
    have hvstar_D : vstar ∈ D := Finset.mem_of_mem_erase hvstar_in
    have hnv0 : mc.zPos v₀ ∉ mc.B.sets v₀ := (hD_mem v₀).mp hv0_D
    have hnvstar : mc.zPos vstar ∉ mc.B.sets vstar := (hD_mem vstar).mp hvstar_D
    obtain ⟨i₁, u₁, hi₁, hp1⟩ := exists_mem_incident mc.hxy mc.hp mc.posSet
      (by rw [← mc.zPos_eq]
          exact lt_of_le_of_ne (mc.zPos_between v₀).1 fun h ↦ hnv0 (h ▸ mc.hx.coord v₀))
    obtain ⟨i₂, u₂, hni₂, hp2⟩ := exists_compl_incident mc.hxy mc.hp mc.posSet
      (by rw [← mc.zPos_eq]
          exact lt_of_le_of_ne (mc.zPos_between v₀).2 fun h ↦ hnv0 (h ▸ mc.hy.coord v₀))
    have hu_in_er : ∀ {j : Fin mc.ℓ} {u : V}, mc.p j = charVec v₀ + charVec u →
        u ∈ mc.activeSet.erase v₀ := by
      intro j u hju
      have hne : u ≠ v₀ := fun h ↦ mc.claim_no_double_on_dist_one j hdv0 (h ▸ hju)
      obtain ⟨x₁, hx1, x₂, hx2, hxx⟩ := mc.claim_support_subset_U j
      have huU : u ∈ mc.activeSet := by
        rcases charVec_add_eq_iff.mp (hju.symm.trans hxx) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hx2
        · exact hx1
      exact Finset.mem_erase.mpr ⟨hne, huU⟩
    have hu1_er := hu_in_er hp1
    have hu2_er := hu_in_er hp2
    have hu12_ne : u₁ ≠ u₂ := fun h ↦ mc.obs_pos_ne_nonpos hi₁ hni₂ (by rw [hp1, hp2, h])
    have hcard_er : (mc.activeSet.erase v₀).card = 2 := by
      rw [Finset.card_erase_of_mem (hD_sub hv0_D), hcardU]
    have hpair_eq : ({u₁, u₂} : Finset V) = mc.activeSet.erase v₀ := by
      refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_pair hu12_ne, hcard_er])
      intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> assumption
    have hvstar_in_pair : vstar ∈ ({u₁, u₂} : Finset V) := by
      rw [hpair_eq]; exact Finset.mem_erase.mpr ⟨hv0_ne_star.symm, hD_sub hvstar_D⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hvstar_in_pair
    rcases hvstar_in_pair with h | h
    · subst h
      obtain ⟨hd', hq'⟩ := mc.sub_two_defects hi₁ hv0_ne_star hp1 hnv0 hnvstar
      exact mc.contradiction_of_sub (Finset.erase_subset i₁ mc.posSet)
        ((mc.B.defectCount_eq_zero_iff _).mp (by omega)) (by omega)
    · subst h
      obtain ⟨hd', hq'⟩ := mc.add_two_defects hni₂ hv0_ne_star hp2 hnv0 hnvstar
      exact mc.contradiction_of_sup (Finset.subset_insert i₂ mc.posSet)
        ((mc.B.defectCount_eq_zero_iff _).mp (by omega)) (by omega)

/-- **Section 4.4 (`sec:U=2`, `main.tex:1001-1024`)**: Contradiction when `|U| ≤ 2` and
`dist_B(x, z⁺) ≤ 2`. -/
private theorem contradiction_card_U_le_two (mc : MinimalCounterexample V)
    (hcardU : mc.activeSet.card ≤ 2) (hdz_le : mc.B.dist mc.x mc.zPos ≤ 2) : False := by
  obtain ⟨hgood, hq_le, hev⟩ := mc.zPos_bad_phi
  set d := mc.B.dist mc.x mc.zPos
  set q := mc.B.defectCount mc.zPos
  have h22 : d = 2 ∧ q = 2 ∧ mc.activeSet.card = 2 := by
    obtain ⟨r, hr⟩ := hev; rw [isGoodPhi_iff] at hgood; omega
  let D : Finset V := Finset.univ.filter fun v ↦ mc.zPos v ∉ mc.B.sets v
  have hD_mem : ∀ v, v ∈ D ↔ mc.zPos v ∉ mc.B.sets v := fun v ↦ by simp [D]
  have hD_sub : D ⊆ mc.activeSet := mc.defect_subset_activeSet
  have hD_card : D.card = 2 := by rw [← mc.B.defectCount_eq_card]; exact h22.2.1
  have hD_eq : D = mc.activeSet := Finset.eq_of_subset_of_card_le hD_sub (by omega)
  obtain ⟨v₁, v₂, h12, hU_eq⟩ := Finset.card_eq_two.mp h22.2.2
  have hn1 : mc.zPos v₁ ∉ mc.B.sets v₁ := (hD_mem v₁).mp (hD_eq.symm ▸ by rw [hU_eq]; simp)
  have hn2 : mc.zPos v₂ ∉ mc.B.sets v₂ := (hD_mem v₂).mp (hD_eq.symm ▸ by rw [hU_eq]; simp)
  obtain ⟨i₁, u₁, hi₁, hp1⟩ := exists_mem_incident mc.hxy mc.hp mc.posSet
    (by rw [← mc.zPos_eq]
        exact lt_of_le_of_ne (mc.zPos_between v₁).1 fun h ↦ hn1 (h ▸ mc.hx.coord v₁))
  obtain ⟨i₂, u₂, hni₂, hp2⟩ := exists_compl_incident mc.hxy mc.hp mc.posSet
    (by rw [← mc.zPos_eq]
        exact lt_of_le_of_ne (mc.zPos_between v₁).2 fun h ↦ hn1 (h ▸ mc.hy.coord v₁))
  have hu_mem : ∀ {j : Fin mc.ℓ} {u : V}, mc.p j = charVec v₁ + charVec u → u = v₁ ∨ u = v₂ := by
    intro j u hju
    obtain ⟨x₁, hx1, x₂, hx2, hxx⟩ := mc.claim_support_subset_U j
    have huU : u ∈ mc.activeSet := by
      rcases charVec_add_eq_iff.mp (hju.symm.trans hxx) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hx2
      · exact hx1
    rw [hU_eq] at huU; simpa using huU
  have hu12_ne : u₁ ≠ u₂ := fun h ↦ mc.obs_pos_ne_nonpos hi₁ hni₂ (by rw [hp1, hp2, h])
  rcases hu_mem hp1 with rfl | rfl
  · have hu2 : u₂ = v₂ := (hu_mem hp2).resolve_left hu12_ne.symm
    subst hu2
    obtain ⟨hd', hq'⟩ := mc.add_two_defects hni₂ h12 hp2 hn1 hn2
    exact mc.contradiction_of_sup (Finset.subset_insert i₂ mc.posSet)
      ((mc.B.defectCount_eq_zero_iff _).mp (by omega)) (by omega)
  · obtain ⟨hd', hq'⟩ := mc.sub_two_defects hi₁ h12 hp1 hn1 hn2
    exact mc.contradiction_of_sub (Finset.erase_subset i₁ mc.posSet)
      ((mc.B.defectCount_eq_zero_iff _).mp (by omega)) (by omega)

/-- Contradiction assuming `dist_B(x, z⁺) ≤ 2`. -/
private theorem contradiction_of_dist_le_two (mc : MinimalCounterexample V)
    (hdz_le : mc.B.dist mc.x mc.zPos ≤ 2) : False := by
  have hle4 := mc.card_activeSet_le_four
  by_cases h4 : mc.activeSet.card = 4
  · exact mc.contradiction_card_U_four h4 hdz_le
  · by_cases h3 : mc.activeSet.card = 3
    · exact mc.contradiction_card_U_three h3 hdz_le
    · exact mc.contradiction_card_U_le_two (by omega) hdz_le

/-- No minimal counterexample exists (`main.tex:738-741` swap reduction + Sections 4.2–4.4). -/
theorem contradiction (mc : MinimalCounterexample V) : False := by
  by_cases hle : mc.B.dist mc.x mc.zPos ≤ 2
  · exact mc.contradiction_of_dist_le_two hle
  · exact mc.swap.contradiction_of_dist_le_two (mc.dist_swap_zPos_le_two hle)

end MinimalCounterexample

end CaseAnalysis

section MainLemma

/-- **Lemma 3.1 (`prop:localimprove`, `main.tex:399-407`)**: Let `x, y ∈ B` satisfy
`dist_B(x, y) = 4`, let `{p_1, …, p_ℓ}` be a `2`-step decomposition of `y - x`, and let
`w_i ∈ ℝ` for `i ∈ [ℓ]`. Then there exists `I ⊆ [ℓ]` such that `z := x + ∑_{i ∈ I} p_i` lies
in `B`, `dist_B(x, z) = 2`, and `∑_{i ∈ I} w_i ≥ min {0, ∑_{i ∈ [ℓ]} w_i}`. -/
theorem local_improve {V : Type*} [Fintype V] {B : JumpBox V} {x y : V → ℤ} {ℓ : ℕ}
    {p : Fin ℓ → (V → ℤ)} (hx : B.mem x) (hy : B.mem y) (hdist : B.dist x y = 4)
    (hp : IsTwoStepDecomp x y p) (w : Fin ℓ → ℝ) :
    ∃ I : Finset (Fin ℓ),
      B.mem (x + ∑ i ∈ I, p i) ∧
      B.dist x (x + ∑ i ∈ I, p i) = 2 ∧
      min 0 (∑ i : Fin ℓ, w i) ≤ ∑ i ∈ I, w i := by
  classical
  by_contra hno0
  push Not at hno0
  have hno_sol0 : ∀ I : Finset (Fin ℓ), ¬ IsLocalImproveSol B x p w I := fun I hI ↦ by
    rw [isLocalImproveSol_iff] at hI
    exact not_le_of_gt (hno0 I hI.1 hI.2.1) hI.2.2
  let P : ℕ → Prop := fun m ↦
    ∃ (B' : JumpBox V) (x' y' : V → ℤ) (p' : Fin m → (V → ℤ)) (w' : Fin m → ℝ),
      B'.mem x' ∧ B'.mem y' ∧ B'.dist x' y' = 4 ∧ IsTwoStepDecomp x' y' p' ∧
      ∀ I : Finset (Fin m), ¬ IsLocalImproveSol B' x' p' w' I
  have hexP : ∃ m, P m := ⟨ℓ, B, x, y, p, w, hx, hy, hdist, hp, hno_sol0⟩
  let ℓ_min : ℕ := Nat.find hexP
  have hℓ_spec : P ℓ_min := Nat.find_spec hexP
  have hℓ_min : ∀ m < ℓ_min, ¬ P m := fun m hm ↦ Nat.find_min hexP hm
  let Q : ℕ → Prop := fun k ↦
    ∃ (B' : JumpBox V) (x' y' : V → ℤ) (p' : Fin ℓ_min → (V → ℤ)) (w' : Fin ℓ_min → ℝ),
      distinctPairs p' w' = k ∧ B'.mem x' ∧ B'.mem y' ∧ B'.dist x' y' = 4 ∧
      IsTwoStepDecomp x' y' p' ∧ ∀ I : Finset (Fin ℓ_min), ¬ IsLocalImproveSol B' x' p' w' I
  have hexQ : ∃ k, Q k := by
    obtain ⟨B', x', y', p', w', h1, h2, h3, h4, h5⟩ := hℓ_spec
    exact ⟨distinctPairs p' w', B', x', y', p', w', rfl, h1, h2, h3, h4, h5⟩
  let k_min : ℕ := Nat.find hexQ
  obtain ⟨B₀, x₀, y₀, p₀, w₀, hk₀, hx₀, hy₀, hdist₀, hp₀, hno₀⟩ := Nat.find_spec hexQ
  have hk_min : ∀ k < k_min, ¬ Q k := fun k hk ↦ Nat.find_min hexQ hk
  let s : V → Bool := JumpBox.orientSign x₀ y₀
  have hdp_eq : distinctPairs (fun i ↦ JumpBox.flipVec s (p₀ i)) w₀ = distinctPairs p₀ w₀ :=
    distinctPairs_flipVec s p₀ w₀
  let mc : MinimalCounterexample V := {
    B := B₀.flip s
    x := JumpBox.flipVec s x₀
    y := JumpBox.flipVec s y₀
    ℓ := ℓ_min
    p := fun i ↦ JumpBox.flipVec s (p₀ i)
    w := w₀
    hx := (B₀.mem_flip_iff s x₀).mpr hx₀
    hy := (B₀.mem_flip_iff s y₀).mpr hy₀
    hxy := JumpBox.flipVec_orientSign_le x₀ y₀
    hdist := by rw [B₀.dist_flip]; exact hdist₀
    hp := JumpBox.isTwoStepDecomp_flipVec s hp₀
    hno := fun I hI ↦ hno₀ I ((localImproveSol_flip B₀ s x₀ p₀ w₀ I).mp hI)
    hmin_len := fun B' x' y' ℓ' p' w' hlt hx' hy' hd' hp' ↦ by
      by_contra hno'
      push Not at hno'
      exact hℓ_min ℓ' hlt ⟨B', x', y', p', w', hx', hy', hd', hp', hno'⟩
    hmin_pairs := fun B' x' y' p' w' hlt hx' hy' hd' hp' ↦ by
      by_contra hno'
      push Not at hno'
      rw [hdp_eq, hk₀] at hlt
      exact hk_min (distinctPairs p' w') hlt ⟨B', x', y', p', w', rfl, hx', hy', hd', hp', hno'⟩
  }
  exact mc.contradiction

end MainLemma

end Papers.arxiv_2209_00779
