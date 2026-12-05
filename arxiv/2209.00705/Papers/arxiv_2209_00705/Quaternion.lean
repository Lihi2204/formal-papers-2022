module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgiana Fasolă, Marius Tărnăuceanu,
   "Finite groups with large Chermak-Delgado lattices", arXiv:2209.00705,
   https://arxiv.org/abs/2209.00705v1, DOI: https://doi.org/10.1017/S0004972722000806. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Finite.ChermakDelgado.Basic
public import TauCeti.GroupTheory.SpecificGroups.Quaternion.Basic

import PaperLib.GroupTheory.Finite.PCriterion
import PaperLib.GroupTheory.SpecificGroups.Quaternion
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Subgroups

/-!
# Chermak–Delgado Lattices of Generalized Quaternion $2$-Groups

Formalization of the Chermak–Delgado measure, maximum Chermak–Delgado measure, Chermak–Delgado
lattice classification, and subgroup-count comparison for generalized quaternion $2$-groups
$Q_{2^n} \cong \mathrm{QuaternionGroup}\; (2^{n-2})$ ($n \ge 3$):

- **Order and rotation-subgroup measure**: $\lvert Q_{2^n} \rvert = 2^n$ for $n \ge 3$, and for
  every $m \ge 2$ the cyclic index-$2$ rotation subgroup $A_m = \langle a_1 \rangle$ satisfies
  $C_{Q_m}(A_m) = A_m$ and $m_{Q_m}(A_m) = 4 m^2$.
- **Non-rotation centralizer bound**: for $m \ge 1$, any subgroup $H \le Q_m$ containing $xa_j$
  has $C_{Q_m}(H) \le \langle xa_j \rangle$, hence $\lvert C_{Q_m}(H) \rvert \le 4$, and in
  particular $m_{Q_m}(\langle xa_j \rangle) = 16$.
- **Full classification for $Q_8$ (`QuaternionGroup 2`, $n = 3$)**: classification and distinctness
  of all $6$ subgroups of $Q_8$ ($\lvert \mathrm{Sub}(Q_8) \rvert = 6$), evaluation of
  $m^*(Q_8) = 16$, exact $5$-element characterization
  $\mathcal{CD}(Q_8) = \{Q_8, \langle a_1 \rangle, \langle xa_0 \rangle, \langle xa_1 \rangle,
  \langle a_2 \rangle\}$, and $\lvert \mathcal{CD}(Q_8) \rvert = 5$.
- **Full classification for $Q_{2^n}$ ($n \ge 4$)**: for $m \ge 4$, every subgroup
  $H \neq A_m$ satisfies $m_{Q_m}(H) < 4 m^2$; hence $m^*(Q_{2^n}) = 2^{2n - 2}$ for all
  $n \ge 3$, $\mathcal{CD}(Q_{2^n}) = \{\langle a_1 \rangle\}$ for $n \ge 4$,
  $\lvert \mathcal{CD}(Q_{2^n}) \rvert = 1$, and $\lvert \mathrm{Sub}(Q_{2^n}) \rvert \ge 5$.
- **Subgroup-lattice gap characterization**: $\lvert \mathcal{CD}(Q_{2^n}) \rvert =
  \lvert \mathrm{Sub}(Q_{2^n}) \rvert - 1 \iff n = 3$, and $\lvert \mathcal{CD}(Q_{2^n}) \rvert
  \neq \lvert \mathrm{Sub}(Q_{2^n}) \rvert - 2$ for all $n \ge 3$.

## Main declarations

- `Papers.arxiv_2209_00705.natCard_two_pow_sub_two`,
  `Papers.arxiv_2209_00705.centralizer_quaternionRotations`,
  `Papers.arxiv_2209_00705.chermakDelgadoMeasure_quaternionRotations`.
- `Papers.arxiv_2209_00705.centralizer_le_zpowers_xa`,
  `Papers.arxiv_2209_00705.natCard_centralizer_le_four_of_xa_mem`,
  `Papers.arxiv_2209_00705.natCard_centralizer_le_four_of_not_le_quaternionRotations`,
  `Papers.arxiv_2209_00705.centralizer_zpowers_xa`,
  `Papers.arxiv_2209_00705.chermakDelgadoMeasure_zpowers_xa`.
- `Papers.arxiv_2209_00705.subgroup_two_eq_cases`,
  `Papers.arxiv_2209_00705.natCard_subgroup_two`,
  `Papers.arxiv_2209_00705.maxChermakDelgadoMeasure_two`,
  `Papers.arxiv_2209_00705.isChermakDelgado_two_iff`,
  `Papers.arxiv_2209_00705.isChermakDelgado_two_mem_iff`,
  `Papers.arxiv_2209_00705.natCard_chermakDelgado_two`.
- `Papers.arxiv_2209_00705.chermakDelgadoMeasure_lt_of_ne_quaternionRotations`,
  `Papers.arxiv_2209_00705.maxChermakDelgadoMeasure_two_pow_sub_two`,
  `Papers.arxiv_2209_00705.isChermakDelgado_two_pow_sub_two_iff_of_four_le`,
  `Papers.arxiv_2209_00705.natCard_chermakDelgado_two_pow_sub_two_of_four_le`,
  `Papers.arxiv_2209_00705.five_le_natCard_subgroup_two_pow_sub_two`.
- `Papers.arxiv_2209_00705.natCard_chermakDelgado_eq_sub_one_iff`,
  `Papers.arxiv_2209_00705.natCard_chermakDelgado_ne_sub_two`.

## Source correspondence

- `main.tex`:
  - Presentation of $Q_{2^n}$ (lines 96–100):
    `Papers.arxiv_2209_00705.natCard_two_pow_sub_two`.
  - Proof of Lemma 2.1 (lines 130–140):
    `Papers.arxiv_2209_00705.maxChermakDelgadoMeasure_two_pow_sub_two`,
    `Papers.arxiv_2209_00705.maxChermakDelgadoMeasure_two`,
    `Papers.arxiv_2209_00705.isChermakDelgado_two_mem_iff`,
    `Papers.arxiv_2209_00705.isChermakDelgado_two_pow_sub_two_iff_of_four_le`.
  - Lemma 2.1(a) (line 125):
    `Papers.arxiv_2209_00705.natCard_chermakDelgado_eq_sub_one_iff`.
  - Lemma 2.1(b) (line 126):
    `Papers.arxiv_2209_00705.natCard_chermakDelgado_ne_sub_two`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2209_00705

open QuaternionGroup

/-! ### 1. Private Arithmetic, Subgroup, and Distinctness Helpers -/

private lemma a_eq_one_or_a_m_of_sq_eq_one {m : ℕ} (hm : m ≠ 0) {i : ZMod (2 * m)}
    (hsq : (a i : QuaternionGroup m) ^ 2 = 1) : a i = 1 ∨ a i = a m := by
  by_cases h1 : a i = 1
  · exact Or.inl h1
  · right
    have hord : orderOf (a i : QuaternionGroup m) = 2 := by
      rcases (Nat.dvd_prime Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hsq) with h | h
      · exact absurd (orderOf_eq_one_iff.mp h) h1
      · exact h
    exact (orderOf_eq_two_iff hm).mp hord

private lemma natCard_lt_of_lt {G : Type*} [Group G] [Finite G] {H K : Subgroup G}
    (hHK : H < K) : Nat.card H < Nat.card K := by
  have hsub_lt : H.subgroupOf K < ⊤ := by
    refine lt_of_le_of_ne le_top fun htop ↦ hHK.ne (le_antisymm hHK.le fun k hk ↦ ?_)
    have hmem : (⟨k, hk⟩ : K) ∈ H.subgroupOf K := htop ▸ Subgroup.mem_top _
    exact hmem
  have hidx0 : (H.subgroupOf K).index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hidx1 : (H.subgroupOf K).index ≠ 1 := fun h1 ↦ hsub_lt.ne (Subgroup.index_eq_one.mp h1)
  have hcard : Nat.card ↥(H.subgroupOf K) = Nat.card H :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hHK.le).toEquiv
  calc Nat.card H = Nat.card ↥(H.subgroupOf K) * 1 := by rw [hcard, mul_one]
    _ < Nat.card ↥(H.subgroupOf K) * (H.subgroupOf K).index :=
        Nat.mul_lt_mul_of_pos_left (by omega) Nat.card_pos
    _ = Nat.card K := (H.subgroupOf K).card_mul_index

private lemma zpowers_ne_zpowers_of_not_comm {G : Type*} [Group G] {x y : G}
    (hne : x * y ≠ y * x) : Subgroup.zpowers x ≠ Subgroup.zpowers y := by
  intro heq
  have hy : y ∈ Subgroup.zpowers x := heq ▸ Subgroup.mem_zpowers y
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hy
  exact hne (hk ▸ (Commute.zpow_right (Commute.refl x) k).eq)

private lemma ne_bot_of_one_lt_natCard {G : Type*} [Group G] {H : Subgroup G}
    (hcard : 1 < Nat.card H) : H ≠ ⊥ := fun hbot ↦ by
  rw [hbot, Subgroup.card_bot] at hcard
  omega

/-! ### 2. Order, Rotation-Subgroup Measure, and Non-Rotation Centralizer Bounds -/

/-- For every $n \ge 3$, `QuaternionGroup (2 ^ (n - 2))` has cardinality $2^n$. -/
theorem natCard_two_pow_sub_two {n : ℕ} (hn : 3 ≤ n) :
    Nat.card (QuaternionGroup (2 ^ (n - 2))) = 2 ^ n := by
  rw [nat_card]
  calc 4 * 2 ^ (n - 2) = 2 ^ 2 * 2 ^ (n - 2) := by norm_num
    _ = 2 ^ (2 + (n - 2)) := (pow_add 2 2 (n - 2)).symm
    _ = 2 ^ n := by congr 1; omega

/-- For every $m \ge 2$, the centralizer of `TauCeti.quaternionRotations m` in
`QuaternionGroup m` equals `TauCeti.quaternionRotations m`. -/
theorem centralizer_quaternionRotations {m : ℕ} (hm : 2 ≤ m) :
    Subgroup.centralizer (TauCeti.quaternionRotations m : Set (QuaternionGroup m)) =
      TauCeti.quaternionRotations m := by
  refine le_antisymm (fun g hg ↦ ?_) (fun g hg h hh ↦ ?_)
  · rcases g with i | j
    · exact TauCeti.a_mem_quaternionRotations i
    · exfalso
      have hcomm : a 1 * xa j = xa j * a 1 :=
        Subgroup.mem_centralizer_iff.mp hg (a 1) (TauCeti.a_mem_quaternionRotations 1)
      rw [a_mul_xa, xa_mul_a] at hcomm
      have h2 : (2 : ZMod (2 * m)) = 0 := by
        have hinj := congrArg (fun t : ZMod (2 * m) ↦ t - j + 1) (xa.inj hcomm).symm
        simpa [sub_eq_add_neg, add_assoc, one_add_one_eq_two] using hinj
      have hdvd : 2 * m ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (2 * m)).mp h2
      have hle : 2 * m ≤ 2 := Nat.le_of_dvd (by decide) hdvd
      omega
  · obtain ⟨i, rfl⟩ := TauCeti.mem_quaternionRotations_iff.mp hg
    obtain ⟨j, rfl⟩ := TauCeti.mem_quaternionRotations_iff.mp hh
    rw [a_mul_a, a_mul_a, add_comm]

/-- For every $m \ge 2$, the Chermak–Delgado measure of `TauCeti.quaternionRotations m` in
`QuaternionGroup m` equals $4 m^2$. -/
theorem chermakDelgadoMeasure_quaternionRotations {m : ℕ} (hm : 2 ≤ m) :
    (TauCeti.quaternionRotations m).chermakDelgadoMeasure = 4 * m ^ 2 := by
  rw [Subgroup.chermakDelgadoMeasure_def, centralizer_quaternionRotations hm,
    card_quaternionRotations m]
  ring

/-- For $m \ge 1$, any subgroup $H \le \mathrm{QuaternionGroup}\; m$ containing a non-rotation
element $xa_j$ has $C_{Q_m}(H) \le \langle xa_j \rangle$. -/
theorem centralizer_le_zpowers_xa {m : ℕ} (hm : 1 ≤ m) {H : Subgroup (QuaternionGroup m)}
    {j : ZMod (2 * m)} (hj : xa j ∈ H) :
    Subgroup.centralizer (H : Set (QuaternionGroup m)) ≤ Subgroup.zpowers (xa j) := by
  intro g hg
  have hcomm : g * xa j = xa j * g := (Subgroup.mem_centralizer_iff.mp hg (xa j) hj).symm
  rcases g with i | k
  · rw [a_mul_xa, xa_mul_a] at hcomm
    have hneg : -i = i := add_left_cancel (a := j) (by simpa [sub_eq_add_neg] using xa.inj hcomm)
    have hii : i + i = 0 := by
      calc i + i = -i + i := by rw [hneg]
        _ = 0 := neg_add_cancel i
    have hsq : (a i : QuaternionGroup m) ^ 2 = 1 := by rw [sq, a_mul_a, hii, a_zero]
    rcases a_eq_one_or_a_m_of_sq_eq_one (by omega) hsq with h1 | hm'
    · rw [h1]; exact Subgroup.one_mem _
    · rw [hm', ← xa_sq j]; exact pow_mem (Subgroup.mem_zpowers (xa j)) 2
  · rw [xa_mul_xa, xa_mul_xa] at hcomm
    have hinj : (m : ZMod (2 * m)) + j - k = (m : ZMod (2 * m)) + k - j := a.inj hcomm
    have hsum0 : (k - j) + (k - j) = 0 := by
      calc (k - j) + (k - j) = ((m : ZMod (2 * m)) + k - j) - ((m : ZMod (2 * m)) + j - k) := by
            ring
        _ = 0 := by rw [hinj, sub_self]
    have hsq : (a (k - j) : QuaternionGroup m) ^ 2 = 1 := by
      rw [sq, a_mul_a, hsum0, a_zero]
    rcases a_eq_one_or_a_m_of_sq_eq_one (by omega) hsq with h1 | hm'
    · rw [sub_eq_zero.mp (a.inj h1)]; exact Subgroup.mem_zpowers (xa j)
    · have hkm : k = m + j := sub_eq_iff_eq_add.mp (a.inj hm')
      have hinv : (xa j : QuaternionGroup m)⁻¹ = xa ((m : ZMod (2 * m)) + j) :=
        inv_eq_of_mul_eq_one_left
          (by rw [xa_mul_xa, show (m : ZMod (2 * m)) + j - (m + j) = 0 by ring, a_zero])
      rw [hkm, ← hinv]
      exact (Subgroup.zpowers (xa j)).inv_mem (Subgroup.mem_zpowers (xa j))

/-- For $m \ge 1$, if $xa_j \in H$, then $\lvert C_{Q_m}(H) \rvert \le 4$. -/
theorem natCard_centralizer_le_four_of_xa_mem {m : ℕ} (hm : 1 ≤ m)
    {H : Subgroup (QuaternionGroup m)} {j : ZMod (2 * m)} (hj : xa j ∈ H) :
    Nat.card ↥(Subgroup.centralizer (H : Set (QuaternionGroup m))) ≤ 4 := by
  have : NeZero m := ⟨by omega⟩
  have hle := centralizer_le_zpowers_xa hm hj
  calc Nat.card ↥(Subgroup.centralizer (H : Set (QuaternionGroup m)))
      ≤ Nat.card (Subgroup.zpowers (xa j : QuaternionGroup m)) :=
        Nat.card_le_card_of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)
    _ = 4 := by rw [Nat.card_zpowers, orderOf_xa]

/-- For $m \ge 1$, any subgroup $H \not\le \mathrm{TauCeti.quaternionRotations}\; m$ satisfies
$\lvert C_{Q_m}(H) \rvert \le 4$. -/
theorem natCard_centralizer_le_four_of_not_le_quaternionRotations {m : ℕ} (hm : 1 ≤ m)
    {H : Subgroup (QuaternionGroup m)} (hH : ¬ H ≤ TauCeti.quaternionRotations m) :
    Nat.card ↥(Subgroup.centralizer (H : Set (QuaternionGroup m))) ≤ 4 := by
  obtain ⟨g, hgH, hgR⟩ := IsConcreteLE.not_le_iff_exists.mp hH
  rcases g with i | j
  · exact absurd (TauCeti.a_mem_quaternionRotations i) hgR
  · exact natCard_centralizer_le_four_of_xa_mem hm hgH

/-- For $m \ge 1$ and $j \in \mathbb{Z}/(2m)\mathbb{Z}$, the cyclic subgroup
$\langle xa_j \rangle$ is self-centralizing in `QuaternionGroup m`. -/
theorem centralizer_zpowers_xa {m : ℕ} (hm : 1 ≤ m) (j : ZMod (2 * m)) :
    Subgroup.centralizer (Subgroup.zpowers (xa j : QuaternionGroup m) : Set (QuaternionGroup m)) =
      Subgroup.zpowers (xa j) :=
  le_antisymm (centralizer_le_zpowers_xa hm (Subgroup.mem_zpowers (xa j)))
    (Subgroup.le_centralizer _)

/-- For $m \ge 1$ and $j \in \mathbb{Z}/(2m)\mathbb{Z}$, the Chermak–Delgado measure of
$\langle xa_j \rangle$ in `QuaternionGroup m` equals $16$. -/
theorem chermakDelgadoMeasure_zpowers_xa {m : ℕ} (hm : 1 ≤ m) (j : ZMod (2 * m)) :
    (Subgroup.zpowers (xa j : QuaternionGroup m)).chermakDelgadoMeasure = 16 := by
  have : NeZero m := ⟨by omega⟩
  rw [Subgroup.chermakDelgadoMeasure_def, centralizer_zpowers_xa hm j, Nat.card_zpowers,
    orderOf_xa]

/-! ### 3. Full Classification of Subgroups and $\mathcal{CD}(Q_8)$ -/

private lemma natCard_zpowers_a_two_two :
    Nat.card (Subgroup.zpowers (a 2 : QuaternionGroup 2)) = 2 :=
  (natCard_subgroup_eq_two_iff (by decide)).mpr rfl

private lemma chermakDelgadoMeasure_zpowers_a_two_two :
    (Subgroup.zpowers (a 2 : QuaternionGroup 2)).chermakDelgadoMeasure = 16 := by
  have hcenter : Subgroup.zpowers (a 2 : QuaternionGroup 2) = Subgroup.center (QuaternionGroup 2) :=
    (center_eq_zpowers_a (by decide)).symm
  have hcent :
      Subgroup.centralizer
          ((Subgroup.center (QuaternionGroup 2) : Subgroup (QuaternionGroup 2)) :
            Set (QuaternionGroup 2)) = ⊤ :=
    Subgroup.centralizer_eq_top_iff_subset.mpr Set.Subset.rfl
  rw [hcenter, Subgroup.chermakDelgadoMeasure_def, hcent, Subgroup.card_top, natCard_center
    (by decide), nat_card]

private lemma chermakDelgadoMeasure_top_two :
    (⊤ : Subgroup (QuaternionGroup 2)).chermakDelgadoMeasure = 16 := by
  rw [Subgroup.chermakDelgadoMeasure_top, nat_card, natCard_center (by decide)]

/-- Every subgroup of `QuaternionGroup 2` ($Q_8$) is one of the six subgroups
$\bot$, $\langle a_2 \rangle$, $\langle a_1 \rangle$, $\langle xa_0 \rangle$,
$\langle xa_1 \rangle$, or $\top$. -/
theorem subgroup_two_eq_cases (H : Subgroup (QuaternionGroup 2)) :
    H = ⊥ ∨ H = Subgroup.zpowers (a 2) ∨ H = Subgroup.zpowers (a 1) ∨
      H = Subgroup.zpowers (xa 0) ∨ H = Subgroup.zpowers (xa 1) ∨ H = ⊤ := by
  let R := TauCeti.quaternionRotations 2
  by_cases hHR : H ≤ R
  · let H₀ : Subgroup R := H.subgroupOf R
    let Z₀ : Subgroup R := (Subgroup.zpowers (a 2 : QuaternionGroup 2)).subgroupOf R
    have hZa_le : Subgroup.zpowers (a 2 : QuaternionGroup 2) ≤ R :=
      Subgroup.zpowers_le.mpr (TauCeti.a_mem_quaternionRotations 2)
    have hZ₀_card : Nat.card Z₀ = 2 := by
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hZa_le).toEquiv]
      exact natCard_zpowers_a_two_two
    have hR_card : Nat.card R = 2 ^ 2 := by rw [card_quaternionRotations 2]; rfl
    rcases TauCeti.subgroup_eq_bot_or_eq_or_eq_top_of_card_eq_prime_sq Nat.prime_two hR_card
        Z₀ hZ₀_card H₀ with hbot | hZ | htop
    · left
      calc H = H₀.map R.subtype := (Subgroup.map_subgroupOf_eq_of_le hHR).symm
        _ = (⊥ : Subgroup R).map R.subtype := by rw [hbot]
        _ = ⊥ := Subgroup.map_bot R.subtype
    · right; left
      calc H = H₀.map R.subtype := (Subgroup.map_subgroupOf_eq_of_le hHR).symm
        _ = Z₀.map R.subtype := by rw [hZ]
        _ = Subgroup.zpowers (a 2) := Subgroup.map_subgroupOf_eq_of_le hZa_le
    · right; right; left
      calc H = H₀.map R.subtype := (Subgroup.map_subgroupOf_eq_of_le hHR).symm
        _ = (⊤ : Subgroup R).map R.subtype := by rw [htop]
        _ = R := (Subgroup.map_top R.subtype).trans R.range_subtype
        _ = Subgroup.zpowers (a 1) := quaternionRotations_eq_zpowers_a_one 2
  · obtain ⟨g, hgH, hgR⟩ := IsConcreteLE.not_le_iff_exists.mp hHR
    rcases g with i | j
    · exact absurd (TauCeti.a_mem_quaternionRotations i) hgR
    · have hle : Subgroup.zpowers (xa j) ≤ H := Subgroup.zpowers_le.mpr hgH
      have hcard_z : Nat.card (Subgroup.zpowers (xa j)) = 4 := by
        rw [Nat.card_zpowers, orderOf_xa]
      have h4dvd : 4 ∣ Nat.card H := hcard_z ▸ Subgroup.card_dvd_of_le hle
      have hdvd8 : Nat.card H ∣ 8 := by
        rw [← show Nat.card (QuaternionGroup 2) = 8 by rw [nat_card]]
        exact Subgroup.card_subgroup_dvd_card H
      have hcard_pos : 0 < Nat.card H := Nat.card_pos
      have hcard_le8 : Nat.card H ≤ 8 := Nat.le_of_dvd (by decide) hdvd8
      obtain ⟨k, hk⟩ := h4dvd
      have h4or8 : Nat.card H = 4 ∨ Nat.card H = 8 := by omega
      rcases h4or8 with h4 | h8
      · have hEq : H = Subgroup.zpowers (xa j) :=
          (Subgroup.eq_of_le_of_card_ge hle (by rw [h4, hcard_z])).symm
        rw [hEq]
        have hinv0 : (xa 0 : QuaternionGroup 2)⁻¹ = xa 2 :=
          inv_eq_of_mul_eq_one_right (by decide)
        have hinv1 : (xa 1 : QuaternionGroup 2)⁻¹ = xa 3 :=
          inv_eq_of_mul_eq_one_right (by decide)
        have hj_cases : ∀ x : ZMod (2 * 2), x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
        rcases hj_cases j with rfl | rfl | rfl | rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · rw [← hinv0, Subgroup.zpowers_inv]
          exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · rw [← hinv1, Subgroup.zpowers_inv]
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Subgroup.eq_top_of_card_eq H (by rw [h8, nat_card]))))))

/-- The classical quaternion group `QuaternionGroup 2` ($Q_8$) has exactly $6$ subgroups. -/
theorem natCard_subgroup_two : Nat.card (Subgroup (QuaternionGroup 2)) = 6 := by
  let f : Fin 6 → Subgroup (QuaternionGroup 2)
    | 0 => ⊥
    | 1 => Subgroup.zpowers (a 2)
    | 2 => Subgroup.zpowers (a 1)
    | 3 => Subgroup.zpowers (xa 0)
    | 4 => Subgroup.zpowers (xa 1)
    | 5 => ⊤
  have hc : ∀ i : Fin 6, Nat.card (f i) = match i with
      | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 4 | 4 => 4 | 5 => 8 := by
    intro i
    fin_cases i
    · exact Subgroup.card_bot
    · exact (natCard_subgroup_eq_two_iff (by decide)).mpr rfl
    · rw [Nat.card_zpowers, orderOf_a_one]
    · rw [Nat.card_zpowers, orderOf_xa]
    · rw [Nat.card_zpowers, orderOf_xa]
    · rw [Subgroup.card_top, nat_card]
  have h23 : f 2 ≠ f 3 := zpowers_ne_zpowers_of_not_comm (by decide)
  have h24 : f 2 ≠ f 4 := zpowers_ne_zpowers_of_not_comm (by decide)
  have h34 : f 3 ≠ f 4 := zpowers_ne_zpowers_of_not_comm (by decide)
  have hinj : Function.Injective f := by
    intro i j hij
    have hcard : Nat.card (f i) = Nat.card (f j) := congrArg (fun S : Subgroup _ ↦ Nat.card S) hij
    rw [hc i, hc j] at hcard
    fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | exact absurd hcard (by decide)
      | exact absurd hij h23
      | exact absurd hij h24
      | exact absurd hij.symm h23
      | exact absurd hij h34
      | exact absurd hij.symm h24
      | exact absurd hij.symm h34
  have hsurj : Function.Surjective f := by
    intro H
    rcases subgroup_two_eq_cases H with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨5, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩), Nat.card_fin]

/-- The maximum Chermak–Delgado measure of `QuaternionGroup 2` ($Q_8$) equals $16$. -/
theorem maxChermakDelgadoMeasure_two :
    Group.maxChermakDelgadoMeasure (QuaternionGroup 2) = 16 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨H, hH⟩ := Group.exists_chermakDelgadoMeasure_eq_max (QuaternionGroup 2)
    rw [← hH]
    rcases subgroup_two_eq_cases H with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [Subgroup.chermakDelgadoMeasure_bot, nat_card]; decide
    · rw [chermakDelgadoMeasure_zpowers_a_two_two]
    · rw [← quaternionRotations_eq_zpowers_a_one 2,
        chermakDelgadoMeasure_quaternionRotations (by decide)]; decide
    · rw [chermakDelgadoMeasure_zpowers_xa (by decide) 0]
    · rw [chermakDelgadoMeasure_zpowers_xa (by decide) 1]
    · rw [chermakDelgadoMeasure_top_two]
  · calc 16 = (⊤ : Subgroup (QuaternionGroup 2)).chermakDelgadoMeasure :=
          chermakDelgadoMeasure_top_two.symm
      _ ≤ Group.maxChermakDelgadoMeasure (QuaternionGroup 2) := Group.chermakDelgadoMeasure_le_max ⊤

/-- A subgroup of `QuaternionGroup 2` ($Q_8$) is Chermak–Delgado if and only if it is
nontrivial. -/
theorem isChermakDelgado_two_iff {H : Subgroup (QuaternionGroup 2)} :
    H.IsChermakDelgado ↔ H ≠ ⊥ := by
  rw [Subgroup.isChermakDelgado_iff, maxChermakDelgadoMeasure_two]
  rcases subgroup_two_eq_cases H with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [Subgroup.chermakDelgadoMeasure_bot, nat_card]
    simp
  · rw [chermakDelgadoMeasure_zpowers_a_two_two]
    exact iff_of_true rfl (ne_bot_of_one_lt_natCard (by rw [natCard_zpowers_a_two_two]; decide))
  · rw [← quaternionRotations_eq_zpowers_a_one 2,
      chermakDelgadoMeasure_quaternionRotations (by decide)]
    exact iff_of_true (by decide)
      (ne_bot_of_one_lt_natCard (by rw [card_quaternionRotations 2]; decide))
  · rw [chermakDelgadoMeasure_zpowers_xa (by decide) 0]
    exact iff_of_true rfl (ne_bot_of_one_lt_natCard (by rw [Nat.card_zpowers, orderOf_xa]; decide))
  · rw [chermakDelgadoMeasure_zpowers_xa (by decide) 1]
    exact iff_of_true rfl (ne_bot_of_one_lt_natCard (by rw [Nat.card_zpowers, orderOf_xa]; decide))
  · rw [chermakDelgadoMeasure_top_two]
    exact iff_of_true rfl top_ne_bot

/-- Explicit $5$-element characterization of $\mathcal{CD}(Q_8)$: a subgroup $H \le Q_8$ is
Chermak–Delgado iff $H \in \{\top, \langle a_1 \rangle, \langle xa_0 \rangle,
\langle xa_1 \rangle, \langle a_2 \rangle\}$. -/
theorem isChermakDelgado_two_mem_iff {H : Subgroup (QuaternionGroup 2)} :
    H.IsChermakDelgado ↔
      H = ⊤ ∨ H = Subgroup.zpowers (a 1) ∨ H = Subgroup.zpowers (xa 0) ∨
        H = Subgroup.zpowers (xa 1) ∨ H = Subgroup.zpowers (a 2) := by
  rw [isChermakDelgado_two_iff]
  rcases subgroup_two_eq_cases H with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨fun h ↦ absurd rfl h, ?_⟩
    rintro (h | h | h | h | h)
    · exact absurd h bot_ne_top
    · exact absurd h.symm
        (ne_bot_of_one_lt_natCard (by rw [Nat.card_zpowers, orderOf_a_one]; decide))
    · exact absurd h.symm (ne_bot_of_one_lt_natCard (by rw [Nat.card_zpowers, orderOf_xa]; decide))
    · exact absurd h.symm (ne_bot_of_one_lt_natCard (by rw [Nat.card_zpowers, orderOf_xa]; decide))
    · exact absurd h.symm (ne_bot_of_one_lt_natCard (by rw [natCard_zpowers_a_two_two]; decide))
  · exact iff_of_true (ne_bot_of_one_lt_natCard (by rw [natCard_zpowers_a_two_two]; decide))
      (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  · exact iff_of_true (ne_bot_of_one_lt_natCard (by rw [Nat.card_zpowers, orderOf_a_one]; decide))
      (Or.inr (Or.inl rfl))
  · exact iff_of_true (ne_bot_of_one_lt_natCard (by rw [Nat.card_zpowers, orderOf_xa]; decide))
      (Or.inr (Or.inr (Or.inl rfl)))
  · exact iff_of_true (ne_bot_of_one_lt_natCard (by rw [Nat.card_zpowers, orderOf_xa]; decide))
      (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact iff_of_true top_ne_bot (Or.inl rfl)

/-- The Chermak–Delgado lattice of `QuaternionGroup 2` ($Q_8$) has cardinality $5$. -/
theorem natCard_chermakDelgado_two :
    Nat.card (ChermakDelgado (QuaternionGroup 2)) = 5 := by
  classical
  let e : Option (ChermakDelgado (QuaternionGroup 2)) ≃ Subgroup (QuaternionGroup 2) :=
    { toFun
        | none => ⊥
        | some K => K.toSubgroup
      invFun := fun H ↦
        if h : H = ⊥ then none else some ⟨H, isChermakDelgado_two_iff.mpr h⟩
      left_inv := by
        rintro (_ | K)
        · simp
        · have hne : K.toSubgroup ≠ ⊥ := isChermakDelgado_two_iff.mp K.isChermakDelgado
          dsimp only
          rw [dite_eq_right hne]
      right_inv := fun H ↦ by
        by_cases h : H = ⊥
        · dsimp only; rw [dite_eq_left h, h]
        · dsimp only; rw [dite_eq_right h] }
  have hcard := Nat.card_congr e
  rw [Finite.card_option, natCard_subgroup_two] at hcard
  omega

/-! ### 4. Full $\mathcal{CD}$ Classification for $Q_{2^n}$ ($n \ge 4$) and Lemma 2.1 -/

/-- For $m \ge 4$, every subgroup $H \neq \mathrm{TauCeti.quaternionRotations}\; m$ of
`QuaternionGroup m` has Chermak–Delgado measure strictly less than $4 m^2$. -/
theorem chermakDelgadoMeasure_lt_of_ne_quaternionRotations {m : ℕ} (hm : 4 ≤ m)
    {H : Subgroup (QuaternionGroup m)} (hH : H ≠ TauCeti.quaternionRotations m) :
    H.chermakDelgadoMeasure < 4 * m ^ 2 := by
  have : NeZero m := ⟨by omega⟩
  let R := TauCeti.quaternionRotations m
  have h8m : 8 * m < 4 * m ^ 2 := by
    rw [show 8 * m = (4 * 2) * m by ring, show 4 * m ^ 2 = (4 * m) * m by ring]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  by_cases hHR : H ≤ R
  · by_cases hHC : H ≤ Subgroup.center (QuaternionGroup m)
    · have hcardH : Nat.card H ≤ 2 := by
        calc Nat.card H ≤ Nat.card (Subgroup.center (QuaternionGroup m)) :=
              Nat.card_le_card_of_injective (Subgroup.inclusion hHC)
                (Subgroup.inclusion_injective hHC)
          _ = 2 := natCard_center (by omega)
      have hcardC : Nat.card ↥(Subgroup.centralizer (H : Set (QuaternionGroup m))) ≤ 4 * m := by
        rw [← nat_card m]
        exact Nat.card_le_card_of_injective _ Subtype.val_injective
      have hm_le : H.chermakDelgadoMeasure ≤ 8 * m := by
        rw [Subgroup.chermakDelgadoMeasure_def]
        calc Nat.card H * Nat.card ↥(Subgroup.centralizer (H : Set (QuaternionGroup m)))
            ≤ 2 * (4 * m) := Nat.mul_le_mul hcardH hcardC
          _ = 8 * m := by ring
      exact lt_of_le_of_lt hm_le h8m
    · let C := Subgroup.centralizer (H : Set (QuaternionGroup m))
      have hRC : R ≤ C := by
        intro r hr h hh
        obtain ⟨i, rfl⟩ := TauCeti.mem_quaternionRotations_iff.mp hr
        obtain ⟨j, rfl⟩ := TauCeti.mem_quaternionRotations_iff.mp (hHR hh)
        rw [a_mul_a, a_mul_a, add_comm]
      have hCR : C ≤ R := by
        intro g hg
        rcases g with i | j
        · exact TauCeti.a_mem_quaternionRotations i
        · exfalso
          apply hHC
          intro h hh
          have hinv : xa j * h * (xa j)⁻¹ = h⁻¹ :=
            TauCeti.conj_eq_inv_of_notMem_quaternionRotations
              (TauCeti.xa_notMem_quaternionRotations j) (hHR hh)
          have hcomm : xa j * h = h * xa j :=
            (Subgroup.mem_centralizer_iff.mp hg h hh).symm
          have hheq : h = h⁻¹ := by
            calc h = (h * xa j) * (xa j)⁻¹ := (mul_inv_cancel_right h (xa j)).symm
              _ = xa j * h * (xa j)⁻¹ := by rw [hcomm]
              _ = h⁻¹ := hinv
          have hsq : h ^ 2 = 1 := by rw [sq, mul_eq_one_iff_eq_inv.mpr hheq]
          obtain ⟨i, rfl⟩ := TauCeti.mem_quaternionRotations_iff.mp (hHR hh)
          rw [center_eq_zpowers_a (by omega)]
          rcases a_eq_one_or_a_m_of_sq_eq_one (by omega) hsq with h1 | hm'
          · rw [h1]; exact Subgroup.one_mem _
          · rw [hm']; exact Subgroup.mem_zpowers (a m)
      have hC_eq : C = R := le_antisymm hCR hRC
      have hcardC : Nat.card C = 2 * m := by rw [hC_eq, card_quaternionRotations m]
      have hH_lt : H < R := lt_of_le_of_ne hHR hH
      have hcardH : Nat.card H < 2 * m := by
        rw [← card_quaternionRotations m]
        exact natCard_lt_of_lt hH_lt
      rw [Subgroup.chermakDelgadoMeasure_def]
      change Nat.card H * Nat.card C < 4 * m ^ 2
      rw [hcardC, show 4 * m ^ 2 = (2 * m) * (2 * m) by ring]
      exact Nat.mul_lt_mul_of_pos_right hcardH (by omega)
  · by_cases hHtop : H = ⊤
    · subst hHtop
      rw [Subgroup.chermakDelgadoMeasure_top, nat_card, natCard_center (by omega),
        show 4 * m * 2 = 8 * m by ring]
      exact h8m
    · have hHlt : H < ⊤ := lt_of_le_of_ne le_top hHtop
      have hidx0 : H.index ≠ 0 := Subgroup.index_ne_zero_of_finite
      have hidx1 : H.index ≠ 1 := fun h1 ↦ hHlt.ne (Subgroup.index_eq_one.mp h1)
      have h2idx : 2 ≤ H.index := by omega
      have hmul : Nat.card H * H.index = 4 * m := by rw [H.card_mul_index, nat_card]
      have hcardH : Nat.card H ≤ 2 * m := by
        have h2mul : 2 * Nat.card H ≤ 4 * m := by
          calc 2 * Nat.card H = Nat.card H * 2 := mul_comm _ _
            _ ≤ Nat.card H * H.index := Nat.mul_le_mul_left _ h2idx
            _ = 4 * m := hmul
        omega
      have hcardC : Nat.card ↥(Subgroup.centralizer (H : Set (QuaternionGroup m))) ≤ 4 :=
        natCard_centralizer_le_four_of_not_le_quaternionRotations (by omega) hHR
      have hm_le : H.chermakDelgadoMeasure ≤ 8 * m := by
        rw [Subgroup.chermakDelgadoMeasure_def]
        calc Nat.card H * Nat.card ↥(Subgroup.centralizer (H : Set (QuaternionGroup m)))
            ≤ (2 * m) * 4 := Nat.mul_le_mul hcardH hcardC
          _ = 8 * m := by ring
      exact lt_of_le_of_lt hm_le h8m

private lemma four_mul_sq_two_pow_sub_two {n : ℕ} (hn : 3 ≤ n) :
    4 * (2 ^ (n - 2)) ^ 2 = 2 ^ (2 * n - 2) := by
  calc 4 * (2 ^ (n - 2)) ^ 2 = 2 ^ 2 * 2 ^ (2 * (n - 2)) := by
        rw [← pow_mul, mul_comm (n - 2) 2]; norm_num
    _ = 2 ^ (2 + 2 * (n - 2)) := (pow_add 2 2 (2 * (n - 2))).symm
    _ = 2 ^ (2 * n - 2) := by congr 1; omega

/-- For every $n \ge 3$, the maximum Chermak–Delgado measure of
`QuaternionGroup (2 ^ (n - 2))` ($Q_{2^n}$) equals $2^{2n - 2}$. -/
theorem maxChermakDelgadoMeasure_two_pow_sub_two {n : ℕ} (hn : 3 ≤ n) :
    Group.maxChermakDelgadoMeasure (QuaternionGroup (2 ^ (n - 2))) = 2 ^ (2 * n - 2) := by
  rcases eq_or_lt_of_le hn with rfl | hn4
  · exact maxChermakDelgadoMeasure_two
  · let m := 2 ^ (n - 2)
    have hm4 : 4 ≤ m := by
      calc 4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ (n - 2) := Nat.pow_le_pow_right (by decide) (by omega)
    have hpow : 4 * m ^ 2 = 2 ^ (2 * n - 2) := four_mul_sq_two_pow_sub_two hn
    refine le_antisymm ?_ ?_
    · obtain ⟨H, hH⟩ := Group.exists_chermakDelgadoMeasure_eq_max (QuaternionGroup m)
      rw [← hH, ← hpow]
      by_cases hHR : H = TauCeti.quaternionRotations m
      · rw [hHR, chermakDelgadoMeasure_quaternionRotations (by omega)]
      · exact (chermakDelgadoMeasure_lt_of_ne_quaternionRotations hm4 hHR).le
    · rw [← hpow, ← chermakDelgadoMeasure_quaternionRotations (m := m) (by omega)]
      exact Group.chermakDelgadoMeasure_le_max (TauCeti.quaternionRotations m)

/-- For $n \ge 4$, the cyclic rotation subgroup $\langle a_1 \rangle$ is the unique
Chermak–Delgado subgroup of `QuaternionGroup (2 ^ (n - 2))` ($Q_{2^n}$). -/
theorem isChermakDelgado_two_pow_sub_two_iff_of_four_le {n : ℕ} (hn : 4 ≤ n)
    {H : Subgroup (QuaternionGroup (2 ^ (n - 2)))} :
    H.IsChermakDelgado ↔ H = Subgroup.zpowers (a 1) := by
  let m := 2 ^ (n - 2)
  have hm4 : 4 ≤ m := by
    calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ (n - 2) := Nat.pow_le_pow_right (by decide) (by omega)
  have hpow : 4 * m ^ 2 = 2 ^ (2 * n - 2) := four_mul_sq_two_pow_sub_two (by omega)
  rw [← quaternionRotations_eq_zpowers_a_one m, Subgroup.isChermakDelgado_iff,
    maxChermakDelgadoMeasure_two_pow_sub_two (by omega), ← hpow]
  refine ⟨fun hcd ↦ ?_, fun hR ↦ by rw [hR, chermakDelgadoMeasure_quaternionRotations (by omega)]⟩
  by_contra hne
  exact (chermakDelgadoMeasure_lt_of_ne_quaternionRotations hm4 hne).ne hcd

/-- For $n \ge 4$, the Chermak–Delgado lattice of `QuaternionGroup (2 ^ (n - 2))` ($Q_{2^n}$)
has cardinality $1$. -/
theorem natCard_chermakDelgado_two_pow_sub_two_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    Nat.card (ChermakDelgado (QuaternionGroup (2 ^ (n - 2)))) = 1 := by
  refine Nat.card_eq_one_iff_unique.mpr ⟨⟨fun H K ↦ ?_⟩, inferInstance⟩
  exact ChermakDelgado.ext
    (((isChermakDelgado_two_pow_sub_two_iff_of_four_le hn).mp H.isChermakDelgado).trans
      ((isChermakDelgado_two_pow_sub_two_iff_of_four_le hn).mp K.isChermakDelgado).symm)

/-- For $n \ge 4$, `QuaternionGroup (2 ^ (n - 2))` ($Q_{2^n}$) possesses at least $5$ distinct
subgroups. -/
theorem five_le_natCard_subgroup_two_pow_sub_two {n : ℕ} (hn : 4 ≤ n) :
    5 ≤ Nat.card (Subgroup (QuaternionGroup (2 ^ (n - 2)))) := by
  let m := 2 ^ (n - 2)
  have hm4 : 4 ≤ m := by
    calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ (n - 2) := Nat.pow_le_pow_right (by decide) (by omega)
  let f : Fin 5 → Subgroup (QuaternionGroup m)
    | 0 => ⊥
    | 1 => Subgroup.zpowers (a m)
    | 2 => Subgroup.zpowers (xa 0)
    | 3 => TauCeti.quaternionRotations m
    | 4 => ⊤
  let c : Fin 5 → ℕ
    | 0 => 1
    | 1 => 2
    | 2 => 4
    | 3 => 2 * m
    | 4 => 4 * m
  have hcf : ∀ i : Fin 5, Nat.card (f i) = c i := by
    intro i
    fin_cases i
    · exact Subgroup.card_bot
    · exact (natCard_subgroup_eq_two_iff (by omega)).mpr rfl
    · rw [Nat.card_zpowers, orderOf_xa]
    · exact card_quaternionRotations m
    · rw [Subgroup.card_top, nat_card]
  have hcinj : Function.Injective c := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [c] at hij <;> first | exact rfl | omega
  have hfinj : Function.Injective f := fun i j hij ↦
    hcinj (by rw [← hcf i, ← hcf j]; exact congrArg (fun S : Subgroup _ ↦ Nat.card S) hij)
  calc 5 = Nat.card (Fin 5) := (Nat.card_fin 5).symm
    _ ≤ Nat.card (Subgroup (QuaternionGroup m)) := Nat.card_le_card_of_injective f hfinj

/-- For $n \ge 3$, $\lvert \mathcal{CD}(Q_{2^n}) \rvert = \lvert \mathrm{Sub}(Q_{2^n}) \rvert
- 1$ if and only if $n = 3$. -/
theorem natCard_chermakDelgado_eq_sub_one_iff {n : ℕ} (hn : 3 ≤ n) :
    Nat.card (ChermakDelgado (QuaternionGroup (2 ^ (n - 2)))) =
      Nat.card (Subgroup (QuaternionGroup (2 ^ (n - 2)))) - 1 ↔ n = 3 := by
  rcases eq_or_lt_of_le hn with rfl | hn4
  · have hcd : Nat.card (ChermakDelgado (QuaternionGroup (2 ^ (3 - 2)))) = 5 :=
      natCard_chermakDelgado_two
    have hsub : Nat.card (Subgroup (QuaternionGroup (2 ^ (3 - 2)))) = 6 :=
      natCard_subgroup_two
    rw [hcd, hsub]
    decide
  · have hcd := natCard_chermakDelgado_two_pow_sub_two_of_four_le hn4
    have hsub := five_le_natCard_subgroup_two_pow_sub_two hn4
    omega

/-- For all $n \ge 3$, $\lvert \mathcal{CD}(Q_{2^n}) \rvert \neq
\lvert \mathrm{Sub}(Q_{2^n}) \rvert - 2$. -/
theorem natCard_chermakDelgado_ne_sub_two {n : ℕ} (hn : 3 ≤ n) :
    Nat.card (ChermakDelgado (QuaternionGroup (2 ^ (n - 2)))) ≠
      Nat.card (Subgroup (QuaternionGroup (2 ^ (n - 2)))) - 2 := by
  rcases eq_or_lt_of_le hn with rfl | hn4
  · have hcd : Nat.card (ChermakDelgado (QuaternionGroup (2 ^ (3 - 2)))) = 5 :=
      natCard_chermakDelgado_two
    have hsub : Nat.card (Subgroup (QuaternionGroup (2 ^ (3 - 2)))) = 6 :=
      natCard_subgroup_two
    rw [hcd, hsub]
    decide
  · have hcd := natCard_chermakDelgado_two_pow_sub_two_of_four_le hn4
    have hsub := five_le_natCard_subgroup_two_pow_sub_two hn4
    omega

end Papers.arxiv_2209_00705

end
