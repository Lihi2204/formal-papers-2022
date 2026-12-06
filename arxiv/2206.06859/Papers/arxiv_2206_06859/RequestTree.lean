module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuke Liao,
   "A recursive coloring function without $\Pi_3^0$ solution for Hindman's theorem",
   arXiv:2206.06859v1 (mypaper_test.tex), https://arxiv.org/abs/2206.06859.
   Original paper copyright (c) 2022 Yuke Liao, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by or affiliation
   with the original author or copyright holder is implied.
   See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2206_06859.Defs

import Mathlib.Combinatorics.SimpleGraph.Walk.Maps

/-!
# Dyadic Intervals and Request-Tree Graphs

This module formalizes the dyadic interval decomposition $T_{w, n} = [w, w + 2^{n+1})$ and the
undirected stage request graphs on $T_{w, n}$ and $B^s$ from Lemma 2.3 of Yuke Liao's paper
(`arXiv:2206.06859v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

- `treeInterval` models $T_{w, n} = \{w + x : 0 \le x < 2^{n+1}\}$, establishes its injective
  parametrization (`treeInterval_inj`) and dyadic halving decomposition
  $T_{w, n} = T_{w, n-1} \sqcup T_{w + 2^n, n-1}$ (`treeInterval_split`), and proves uniqueness
  of the crossing request edge between the two halves (`treeInterval_crossing_unique`).
- `requestSimpleGraph`, `requestIntervalGraph`, and `requestBlockGraph` model the undirected
  request graphs on `ℕ`, $T_{w, n}$, and $B^s$, and prove by induction that every induced graph on
  $T_{w, n}$ (for $n < \lambda(w)$) and on $B^s$ is a tree (`requestIntervalGraph_isTree`,
  `requestBlockGraph_isTree`).

## Main declarations

- `Papers.arxiv_2206_06859.eq_base_of_dvd_mem_Ico`: uniqueness of a `2 ^ m`-multiple inside a
  `2 ^ m`-aligned dyadic interval.
- `Papers.arxiv_2206_06859.treeInterval`,
  `Papers.arxiv_2206_06859.treeInterval_inj`,
  `Papers.arxiv_2206_06859.treeInterval_split`,
  `Papers.arxiv_2206_06859.treeInterval_crossing_unique`: dyadic intervals $T_{w, n}$, binary
  splitting, and uniqueness of the crossing request edge.
- `Papers.arxiv_2206_06859.requestSimpleGraph`,
  `Papers.arxiv_2206_06859.requestIntervalGraph`,
  `Papers.arxiv_2206_06859.requestBlockGraph`,
  `Papers.arxiv_2206_06859.requestIntervalGraph_isTree`,
  `Papers.arxiv_2206_06859.requestBlockGraph_isTree`: stage request graphs and tree proofs.

## Source correspondence

- Lemma 2.3 (`\label{lem:main0}`, `mypaper_test.tex:225–261`, `arXiv:2206.06859v1`):
  `treeInterval`, `treeInterval_inj`, `treeInterval_split`, `treeInterval_crossing_unique`,
  `requestSimpleGraph`, `requestIntervalGraph`, `requestBlockGraph`,
  `requestIntervalGraph_isTree`, `requestBlockGraph_isTree`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_06859

private theorem two_pow_succ_eq_add (n : ℕ) : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by
  ring

/-- Any multiple `u` of `2 ^ m` inside `[base, base + 2 ^ m)` where `2 ^ m ∣ base` must equal
`base`. -/
theorem eq_base_of_dvd_mem_Ico {m base u : ℕ} (hbase : 2 ^ m ∣ base) (hu_dvd : 2 ^ m ∣ u)
    (hu : u ∈ Finset.Ico base (base + 2 ^ m)) : u = base := by
  have hu_Ico := Finset.mem_Ico.1 hu
  obtain ⟨a, ha⟩ := hbase
  obtain ⟨b, hb⟩ := hu_dvd
  have h1 : a ≤ b := by
    by_contra! hgt
    have := (Nat.mul_lt_mul_left (by positivity : 0 < 2 ^ m)).2 hgt
    omega
  have h2 : b ≤ a := by
    by_contra! hgt
    have hmul : 2 ^ m * (a + 1) ≤ 2 ^ m * b := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hgt)
    have hexp : 2 ^ m * (a + 1) = base + 2 ^ m := by rw [ha]; ring
    omega
  have hab : a = b := le_antisymm h1 h2
  rw [hb, ← hab, ← ha]

/-! ### Dyadic tree intervals and crossing-edge uniqueness -/

/-- The dyadic interval $T_{w, n} = \{w + x : 0 \le x < 2^{n + 1}\} = [w, w + 2^{n + 1})$. -/
def treeInterval (w n : ℕ) : Finset ℕ :=
  Finset.Ico w (w + 2 ^ (n + 1))

/-- Unfolding identity for `treeInterval`. -/
theorem treeInterval_def (w n : ℕ) :
    treeInterval w n = Finset.Ico w (w + 2 ^ (n + 1)) := by
  rfl

/-- Membership characterization for `treeInterval w n`. -/
@[simp, grind =]
theorem mem_treeInterval_iff {w n x : ℕ} :
    x ∈ treeInterval w n ↔ w ≤ x ∧ x < w + 2 ^ (n + 1) := by
  exact Finset.mem_Ico

/-- The base point `w` belongs to `treeInterval w n`. -/
theorem self_mem_treeInterval (w n : ℕ) : w ∈ treeInterval w n := by
  rw [mem_treeInterval_iff]
  exact ⟨le_rfl, Nat.lt_add_of_pos_right (by positivity)⟩

/-- Cardinality of `treeInterval w n` is `2 ^ (n + 1)`. -/
@[simp]
theorem card_treeInterval (w n : ℕ) : (treeInterval w n).card = 2 ^ (n + 1) := by
  simp [treeInterval_def]

/-- For `1 ≤ s`, the dyadic block `bitBlock s` coincides with `treeInterval (2 ^ s) (s - 1)`. -/
theorem treeInterval_two_pow_pred_eq_bitBlock {s : ℕ} (hs : 1 ≤ s) :
    treeInterval (2 ^ s) (s - 1) = bitBlock s := by
  ext x
  rw [mem_treeInterval_iff, mem_bitBlock_iff_Ico, Nat.sub_add_cancel hs, two_pow_succ_eq_add]

/-- Two dyadic intervals `treeInterval w₁ n₁` and `treeInterval w₂ n₂` are equal iff their
parameters coincide. -/
theorem treeInterval_inj {w₁ n₁ w₂ n₂ : ℕ} :
    treeInterval w₁ n₁ = treeInterval w₂ n₂ ↔ w₁ = w₂ ∧ n₁ = n₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨hw, hn⟩ ↦ hw ▸ hn ▸ rfl⟩
  have hcard : 2 ^ (n₁ + 1) = 2 ^ (n₂ + 1) := by
    rw [← card_treeInterval w₁ n₁, h, card_treeInterval]
  have hn12 : n₁ + 1 = n₂ + 1 := Nat.pow_right_injective Nat.one_lt_two hcard
  have hw1 : w₁ ∈ treeInterval w₂ n₂ := h ▸ self_mem_treeInterval w₁ n₁
  have hw2 : w₂ ∈ treeInterval w₁ n₁ := h.symm ▸ self_mem_treeInterval w₂ n₂
  rw [mem_treeInterval_iff] at hw1 hw2
  omega

/-- For `1 ≤ n`, `treeInterval w n` splits into `treeInterval w (n - 1)` and
`treeInterval (w + 2 ^ n) (n - 1)`. -/
theorem treeInterval_split (w : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    treeInterval w n = treeInterval w (n - 1) ∪ treeInterval (w + 2 ^ n) (n - 1) := by
  ext x
  simp only [Finset.mem_union, mem_treeInterval_iff, Nat.sub_add_cancel hn,
    two_pow_succ_eq_add n]
  omega

/-- The two halves `treeInterval w (n - 1)` and `treeInterval (w + 2 ^ n) (n - 1)` are disjoint. -/
theorem disjoint_treeInterval_split (w : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    Disjoint (treeInterval w (n - 1)) (treeInterval (w + 2 ^ n) (n - 1)) := by
  rw [Finset.disjoint_left]
  intro x hx0 hx1
  rw [mem_treeInterval_iff, Nat.sub_add_cancel hn] at hx0 hx1
  omega

/-- If `u` belongs to a `2 ^ m`-aligned dyadic interval `[base, base + 2 ^ m)` and `k < m` with
`k < lam u` and `R k u ∈ bitBlock k`, then `u + R k u` stays inside `[base, base + 2 ^ m)`. -/
theorem add_mem_Ico_of_lt_lam {R : ℕ → ℕ → ℕ} (hR : ∀ k w, R k w ∈ bitBlock k)
    {m base u k : ℕ} (hdvd : 2 ^ m ∣ base) (hu : u ∈ Finset.Ico base (base + 2 ^ m))
    (hkm : k < m) (hku : k < lam u) :
    u + R k u ∈ Finset.Ico base (base + 2 ^ m) := by
  rw [Finset.mem_Ico] at hu ⊢
  have hR_Ico := mem_bitBlock_iff_Ico.1 (hR k u)
  have hdvd_pow : 2 ^ (k + 1) ∣ 2 ^ m := Nat.pow_dvd_pow 2 (Nat.succ_le_of_lt hkm)
  obtain ⟨a, ha⟩ := two_pow_succ_dvd_of_lt_lam hku
  obtain ⟨b, hb⟩ := Nat.dvd_add (dvd_trans hdvd_pow hdvd) hdvd_pow
  have hab : a < b := (Nat.mul_lt_mul_left (by positivity : 0 < 2 ^ (k + 1))).1 (by omega)
  have hstep : u + 2 ^ (k + 1) ≤ base + 2 ^ m := by
    calc
      u + 2 ^ (k + 1) = 2 ^ (k + 1) * (a + 1) := by rw [ha]; ring
      _ ≤ 2 ^ (k + 1) * b := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hab)
      _ = base + 2 ^ m := hb.symm
  omega

private theorem dyadic_crossing_unique {R : ℕ → ℕ → ℕ} (hR : ∀ k u, R k u ∈ bitBlock k)
    {w n w' n' : ℕ} (hdvd : 2 ^ (n + 1) ∣ w) (hw' : w' ∈ Finset.Ico w (w + 2 ^ n))
    (hn' : n' < lam w')
    (hcross : w' + R n' w' ∈ Finset.Ico (w + 2 ^ n) (w + 2 ^ (n + 1))) :
    n' = n ∧ w' = w := by
  have hw'_Ico := Finset.mem_Ico.1 hw'
  have hcross_Ico := Finset.mem_Ico.1 hcross
  have hR_Ico := mem_bitBlock_iff_Ico.1 (hR n' w')
  have hn'_le : n' ≤ n := by
    by_contra! hgt
    have hpow : 2 ^ (n + 1) ≤ 2 ^ n' := Nat.pow_le_pow_right Nat.zero_lt_two hgt
    omega
  have hn'_ge : n ≤ n' := by
    by_contra! hlt
    have hdvd_w : 2 ^ n ∣ w := dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_succ n)) hdvd
    have hstay := Finset.mem_Ico.1 (add_mem_Ico_of_lt_lam hR hdvd_w hw' hlt hn')
    omega
  have hnn : n' = n := le_antisymm hn'_le hn'_ge
  have hw'_dvd : 2 ^ (n + 1) ∣ w' := hnn ▸ two_pow_succ_dvd_of_lt_lam hn'
  have hw'_big : w' ∈ Finset.Ico w (w + 2 ^ (n + 1)) := by
    refine Finset.mem_Ico.2 ⟨hw'_Ico.1, ?_⟩
    have : 2 ^ n < 2 ^ (n + 1) := Nat.pow_lt_pow_right Nat.one_lt_two (Nat.lt_succ_self n)
    omega
  exact ⟨hnn, eq_base_of_dvd_mem_Ico hdvd hw'_dvd hw'_big⟩

/-- Uniqueness of the crossing edge between `treeInterval w (n - 1)` and
`treeInterval (w + 2 ^ n) (n - 1)`: if `1 ≤ n` and `2 ^ (n + 1) ∣ w`, then the only valid request
step from the lower half into the upper half starts at `w' = w` with bit index `n' = n`. -/
theorem treeInterval_crossing_unique {R : ℕ → ℕ → ℕ} (hR : ∀ k u, R k u ∈ bitBlock k)
    {w n w' n' : ℕ} (hn : 1 ≤ n) (hdvd : 2 ^ (n + 1) ∣ w)
    (hw' : w' ∈ treeInterval w (n - 1)) (hn' : n' < lam w')
    (hcross : w' + R n' w' ∈ treeInterval (w + 2 ^ n) (n - 1)) :
    n' = n ∧ w' = w := by
  rw [treeInterval_def, Nat.sub_add_cancel hn] at hw' hcross
  have hcross' : w' + R n' w' ∈ Finset.Ico (w + 2 ^ n) (w + 2 ^ (n + 1)) := by
    rw [Finset.mem_Ico] at hcross ⊢
    rw [two_pow_succ_eq_add]
    omega
  exact dyadic_crossing_unique hR hdvd hw' hn' hcross'

/-- Crossing-edge uniqueness under the bit-support hypothesis `n < lam w`. -/
theorem treeInterval_crossing_unique_of_lt_lam {R : ℕ → ℕ → ℕ} (hR : ∀ k u, R k u ∈ bitBlock k)
    {w n w' n' : ℕ} (hn : 1 ≤ n) (hlw : n < lam w)
    (hw' : w' ∈ treeInterval w (n - 1)) (hn' : n' < lam w')
    (hcross : w' + R n' w' ∈ treeInterval (w + 2 ^ n) (n - 1)) :
    n' = n ∧ w' = w :=
  treeInterval_crossing_unique hR hn (two_pow_succ_dvd_of_lt_lam hlw) hw' hn' hcross

/-! ### Stage request graphs and tree verification -/

/-- Global undirected request graph on `ℕ` connecting `u` and `v` whenever `u ≠ v` and one arises
from the other via a request step `w ↦ w + R n w` with `n < lam w`. -/
def requestSimpleGraph (R : ℕ → ℕ → ℕ) : SimpleGraph ℕ where
  Adj u v := u ≠ v ∧ ((∃ n < lam u, v = u + R n u) ∨ (∃ n < lam v, u = v + R n v))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Unfolding characterization of adjacency in `requestSimpleGraph R`. -/
@[simp, grind =]
theorem requestSimpleGraph_adj_iff {R : ℕ → ℕ → ℕ} {u v : ℕ} :
    (requestSimpleGraph R).Adj u v ↔
      u ≠ v ∧ ((∃ n < lam u, v = u + R n u) ∨ (∃ n < lam v, u = v + R n v)) := by
  rfl

/-- When `∀ n w, R n w ∈ bitBlock n`, every request step is positive so `u ≠ v` is automatic. -/
theorem requestSimpleGraph_adj_of_mem_bitBlock {R : ℕ → ℕ → ℕ}
    (hR : ∀ n w, R n w ∈ bitBlock n) {u v : ℕ} :
    (requestSimpleGraph R).Adj u v ↔
      (∃ n < lam u, v = u + R n u) ∨ (∃ n < lam v, u = v + R n v) := by
  rw [requestSimpleGraph_adj_iff, and_iff_right_iff_imp]
  rintro (⟨n, _, rfl⟩ | ⟨n, _, rfl⟩)
  · have := (mem_bitBlock_iff.1 (hR n u)).1
    omega
  · have := (mem_bitBlock_iff.1 (hR n v)).1
    omega

/-- Induced request graph on the dyadic interval `treeInterval w n`. -/
def requestIntervalGraph (R : ℕ → ℕ → ℕ) (w n : ℕ) : SimpleGraph (treeInterval w n) :=
  (requestSimpleGraph R).induce (treeInterval w n : Set ℕ)

/-- Unfolding identity for `requestIntervalGraph`. -/
theorem requestIntervalGraph_def (R : ℕ → ℕ → ℕ) (w n : ℕ) :
    requestIntervalGraph R w n = (requestSimpleGraph R).induce (treeInterval w n : Set ℕ) := by
  rfl

/-- Stage-`s` request graph on the dyadic block `bitBlock s`. -/
def requestBlockGraph (R : ℕ → ℕ → ℕ) (s : ℕ) : SimpleGraph (bitBlock s) :=
  (requestSimpleGraph R).induce (bitBlock s : Set ℕ)

/-- Unfolding identity for `requestBlockGraph`. -/
theorem requestBlockGraph_def (R : ℕ → ℕ → ℕ) (s : ℕ) :
    requestBlockGraph R s = (requestSimpleGraph R).induce (bitBlock s : Set ℕ) := by
  rfl

/-- Adjacency characterization in `requestBlockGraph R s` when `R n w ∈ bitBlock n`. -/
theorem requestBlockGraph_adj_of_mem_bitBlock {R : ℕ → ℕ → ℕ}
    (hR : ∀ n w, R n w ∈ bitBlock n) {s : ℕ} {u v : bitBlock s} :
    (requestBlockGraph R s).Adj u v ↔
      (∃ n < lam u.1, v.1 = u.1 + R n u.1) ∨ (∃ n < lam v.1, u.1 = v.1 + R n v.1) := by
  change (requestSimpleGraph R).Adj u.1 v.1 ↔ _
  exact requestSimpleGraph_adj_of_mem_bitBlock hR

private theorem walk_same_half {V : Type*} {G' : SimpleGraph V} (P : V → Prop)
    (hP : ∀ {x y : V}, G'.Adj x y → (P x ↔ P y)) {u v : V} (w : G'.Walk u v) :
    ∀ z ∈ w.support, P z ↔ P u := by
  induction w with
  | nil =>
    intro z hz
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    rw [hz]
  | cons hadj _ ih =>
    intro z hz
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz'
    · rfl
    · exact (ih z hz').trans (hP hadj).symm

private theorem induce_acyclic_path_eq {V : Type*} {G' : SimpleGraph V} {T : Set V}
    (hA : (G'.induce T).IsAcyclic) {x y : V} (p q : G'.Path x y)
    (hp : ∀ z ∈ p.1.support, z ∈ T) (hq : ∀ z ∈ q.1.support, z ∈ T) :
    p = q := by
  let ι : G'.induce T →g G' := (SimpleGraph.Embedding.induce T (G := G')).toHom
  let p' : (G'.induce T).Path ⟨x, hp _ p.1.start_mem_support⟩ ⟨y, hp _ p.1.end_mem_support⟩ :=
    ⟨p.1.induce T hp, SimpleGraph.Walk.IsPath.mk' <| List.Nodup.of_map ι <| by
      rw [← SimpleGraph.Walk.support_map, SimpleGraph.Walk.map_induce]
      exact p.2.support_nodup⟩
  let q' : (G'.induce T).Path ⟨x, hp _ p.1.start_mem_support⟩ ⟨y, hp _ p.1.end_mem_support⟩ :=
    ⟨q.1.induce T hq, SimpleGraph.Walk.IsPath.mk' <| List.Nodup.of_map ι <| by
      rw [← SimpleGraph.Walk.support_map, SimpleGraph.Walk.map_induce]
      exact q.2.support_nodup⟩
  have hpq : p'.1 = q'.1 :=
    congrArg Subtype.val ((SimpleGraph.isAcyclic_iff_subsingleton_path.1 hA _ _).allEq p' q')
  have hmap : p'.1.map ι = q'.1.map ι := congrArg (SimpleGraph.Walk.map ι) hpq
  ext1
  exact (SimpleGraph.Walk.map_induce p.1 hp).symm.trans
    (hmap.trans (SimpleGraph.Walk.map_induce q.1 hq))

private theorem isTree_induce_dyadic {R : ℕ → ℕ → ℕ} (hR : ∀ k u, R k u ∈ bitBlock k) :
    ∀ (m base : ℕ), 0 < base → 2 ^ m ∣ base →
      ((requestSimpleGraph R).induce (Finset.Ico base (base + 2 ^ m) : Set ℕ)).IsTree
  | 0, base, _, _ => by
    let S : Set ℕ := (Finset.Ico base (base + 2 ^ 0) : Set ℕ)
    have hne : Nonempty S := ⟨⟨base, Finset.mem_Ico.2 ⟨le_rfl, by omega⟩⟩⟩
    have hsub : Subsingleton S := ⟨fun x y ↦ by
      have hx := Finset.mem_Ico.1 x.2
      have hy := Finset.mem_Ico.1 y.2
      exact Subtype.ext (by omega)⟩
    exact @SimpleGraph.IsTree.of_subsingleton _ hne hsub _
  | n + 1, base, hbase, hdvd => by
    let H := requestSimpleGraph R
    let S : Set ℕ := (Finset.Ico base (base + 2 ^ (n + 1)) : Set ℕ)
    let S₀ : Set ℕ := (Finset.Ico base (base + 2 ^ n) : Set ℕ)
    let S₁ : Set ℕ := (Finset.Ico (base + 2 ^ n) (base + 2 ^ n + 2 ^ n) : Set ℕ)
    let G : SimpleGraph S := H.induce S
    have hpow2 := two_pow_succ_eq_add n
    have hpos_n : 0 < 2 ^ n := by positivity
    have hpos_succ : 0 < 2 ^ (n + 1) := by positivity
    have hdvd_n : 2 ^ n ∣ base := dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_succ n)) hdvd
    have hT₀ : (H.induce S₀).IsTree := isTree_induce_dyadic hR n base hbase hdvd_n
    have hT₁ : (H.induce S₁).IsTree :=
      isTree_induce_dyadic hR n (base + 2 ^ n) (by positivity) (Nat.dvd_add hdvd_n (dvd_refl _))
    have hsub₀ : S₀ ⊆ S := fun x hx ↦ by
      have hx' := Finset.mem_Ico.1 hx
      exact Finset.mem_Ico.2 ⟨hx'.1, by omega⟩
    have hsub₁ : S₁ ⊆ S := fun x hx ↦ by
      have hx' := Finset.mem_Ico.1 hx
      exact Finset.mem_Ico.2 ⟨by omega, by omega⟩
    have hR_base := mem_bitBlock_iff_Ico.1 (hR n base)
    let u₀ : S := ⟨base, Finset.mem_Ico.2 ⟨le_rfl, by omega⟩⟩
    let v₀ : S := ⟨base + R n base, Finset.mem_Ico.2 ⟨by omega, by omega⟩⟩
    have hadj₀ : G.Adj u₀ v₀ :=
      (requestSimpleGraph_adj_of_mem_bitBlock hR).2
        (Or.inl ⟨n, (lt_lam_iff_dvd hbase).2 hdvd, rfl⟩)
    have hreach_u₀ : ∀ x : S, G.Reachable u₀ x := fun x ↦ by
      have hxS := Finset.mem_Ico.1 x.2
      by_cases hx : x.1 < base + 2 ^ n
      · let b₀ : S₀ := ⟨base, Finset.mem_Ico.2 ⟨le_rfl, by omega⟩⟩
        let x₀ : S₀ := ⟨x.1, Finset.mem_Ico.2 ⟨hxS.1, hx⟩⟩
        exact (hT₀.connected b₀ x₀).map (H.induceHomOfLE hsub₀).toHom
      · let r₁ : S₁ := ⟨base + R n base, Finset.mem_Ico.2 ⟨by omega, by omega⟩⟩
        let x₁ : S₁ := ⟨x.1, Finset.mem_Ico.2 ⟨by omega, by omega⟩⟩
        exact hadj₀.reachable.trans ((hT₁.connected r₁ x₁).map (H.induceHomOfLE hsub₁).toHom)
    have hG_conn : G.Connected :=
      (SimpleGraph.connected_iff_exists_forall_reachable G).2 ⟨u₀, hreach_u₀⟩
    let G' : SimpleGraph S := {
      Adj x y := G.Adj x y ∧ (x.1 < base + 2 ^ n ↔ y.1 < base + 2 ^ n)
      symm := ⟨fun _ _ h ↦ ⟨G.adj_symm h.1, h.2.symm⟩⟩
      loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩
    }
    have hG_eq : G = G' ⊔ SimpleGraph.edge u₀ v₀ := by
      ext x y
      simp only [SimpleGraph.sup_adj, SimpleGraph.edge_adj]
      constructor
      · intro hxy
        by_cases hside : x.1 < base + 2 ^ n ↔ y.1 < base + 2 ^ n
        · exact Or.inl ⟨hxy, hside⟩
        · right
          have hside' :
              (x.1 < base + 2 ^ n ∧ ¬ y.1 < base + 2 ^ n) ∨
                (¬ x.1 < base + 2 ^ n ∧ y.1 < base + 2 ^ n) := by
            by_cases hx : x.1 < base + 2 ^ n <;> by_cases hy : y.1 < base + 2 ^ n
            · exact absurd (iff_of_true hx hy) hside
            · exact Or.inl ⟨hx, hy⟩
            · exact Or.inr ⟨hx, hy⟩
            · exact absurd (iff_of_false hx hy) hside
          have hxy' : (∃ k < lam x.1, y.1 = x.1 + R k x.1) ∨
              (∃ k < lam y.1, x.1 = y.1 + R k y.1) :=
            (requestSimpleGraph_adj_of_mem_bitBlock hR).1 hxy
          have hxS := Finset.mem_Ico.1 x.2
          have hyS := Finset.mem_Ico.1 y.2
          rcases hxy' with ⟨k, hk, hy_eq⟩ | ⟨k, hk, hx_eq⟩
          · have hk_pos := (mem_bitBlock_iff.1 (hR k x.1)).1
            have hx_lt : x.1 < base + 2 ^ n := by
              rcases hside' with ⟨hx, _⟩ | ⟨hx, _⟩
              · exact hx
              · omega
            have hy_ge : base + 2 ^ n ≤ y.1 := by
              rcases hside' with ⟨_, hy⟩ | ⟨_, hy⟩
              · omega
              · omega
            have huniq := dyadic_crossing_unique hR hdvd
              (Finset.mem_Ico.2 ⟨hxS.1, hx_lt⟩) hk
              (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
            have hx_u₀ : x = u₀ := Subtype.ext huniq.2
            have hy_v₀ : y = v₀ := Subtype.ext (by rw [hy_eq, huniq.1, huniq.2])
            refine ⟨Or.inl ⟨hx_u₀, hy_v₀⟩, ?_⟩
            rw [hx_u₀, hy_v₀]
            exact hadj₀.ne
          · have hk_pos := (mem_bitBlock_iff.1 (hR k y.1)).1
            have hy_lt : y.1 < base + 2 ^ n := by
              rcases hside' with ⟨_, hy⟩ | ⟨_, hy⟩
              · omega
              · exact hy
            have hx_ge : base + 2 ^ n ≤ x.1 := by
              rcases hside' with ⟨hx, _⟩ | ⟨hx, _⟩
              · omega
              · omega
            have huniq := dyadic_crossing_unique hR hdvd
              (Finset.mem_Ico.2 ⟨hyS.1, hy_lt⟩) hk
              (Finset.mem_Ico.2 ⟨by omega, by omega⟩)
            have hy_u₀ : y = u₀ := Subtype.ext huniq.2
            have hx_v₀ : x = v₀ := Subtype.ext (by rw [hx_eq, huniq.1, huniq.2])
            refine ⟨Or.inr ⟨hx_v₀, hy_u₀⟩, ?_⟩
            rw [hx_v₀, hy_u₀]
            exact hadj₀.ne.symm
      · rintro (h | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩)
        · exact h.1
        · exact hadj₀
        · exact hadj₀.symm
    have hnreach : ¬ G'.Reachable u₀ v₀ := by
      rintro ⟨w⟩
      have hsame := walk_same_half (fun z : S ↦ z.1 < base + 2 ^ n)
        (fun {a b : S} (h : G'.Adj a b) ↦ h.2) w v₀ w.end_mem_support
      have hu_lt : u₀.1 < base + 2 ^ n := by change base < base + 2 ^ n; omega
      have hv_ge : ¬ v₀.1 < base + 2 ^ n := by change ¬ base + R n base < base + 2 ^ n; omega
      exact hv_ge (hsame.2 hu_lt)
    let T₀ : Set S := {z | z.1 < base + 2 ^ n}
    let T₁ : Set S := {z | ¬ z.1 < base + 2 ^ n}
    let f₀ : G'.induce T₀ →g H.induce S₀ := {
      toFun z := ⟨z.1.1, Finset.mem_Ico.2 ⟨(Finset.mem_Ico.1 z.1.2).1, z.2⟩⟩
      map_rel' h := h.1
    }
    let f₁ : G'.induce T₁ →g H.induce S₁ := {
      toFun z := ⟨z.1.1, Finset.mem_Ico.2 ⟨by
        have hz2 : ¬ z.1.1 < base + 2 ^ n := z.2
        omega,
        by
          have hz1 := (Finset.mem_Ico.1 z.1.2).2
          omega⟩⟩
      map_rel' h := h.1
    }
    have hA₀ : (G'.induce T₀).IsAcyclic :=
      hT₀.isAcyclic.comap f₀ fun a b h ↦
        Subtype.ext (Subtype.ext (congrArg (fun x : ↑S₀ ↦ x.1) h))
    have hA₁ : (G'.induce T₁).IsAcyclic :=
      hT₁.isAcyclic.comap f₁ fun a b h ↦
        Subtype.ext (Subtype.ext (congrArg (fun x : ↑S₁ ↦ x.1) h))
    have hG'_acyc : G'.IsAcyclic := by
      rw [SimpleGraph.isAcyclic_iff_subsingleton_path]
      intro x y
      refine ⟨fun p q ↦ ?_⟩
      have hp := walk_same_half (fun z : S ↦ z.1 < base + 2 ^ n)
        (fun {a b : S} (h : G'.Adj a b) ↦ h.2) p.1
      have hq := walk_same_half (fun z : S ↦ z.1 < base + 2 ^ n)
        (fun {a b : S} (h : G'.Adj a b) ↦ h.2) q.1
      by_cases hx : x.1 < base + 2 ^ n
      · exact induce_acyclic_path_eq hA₀ p q
          (fun z hz ↦ (hp z hz).2 hx) (fun z hz ↦ (hq z hz).2 hx)
      · exact induce_acyclic_path_eq hA₁ p q
          (fun z hz hlt ↦ hx ((hp z hz).1 hlt)) (fun z hz hlt ↦ hx ((hq z hz).1 hlt))
    refine ⟨hG_conn, ?_⟩
    change G.IsAcyclic
    rw [hG_eq]
    exact hG'_acyc.sup_edge_of_not_reachable hnreach

/-- Whenever `∀ k u, R k u ∈ bitBlock k` and `n < lam w`, the induced request graph on
`treeInterval w n` is a tree. -/
theorem requestIntervalGraph_isTree {R : ℕ → ℕ → ℕ} (hR : ∀ k u, R k u ∈ bitBlock k)
    {w n : ℕ} (hn : n < lam w) : (requestIntervalGraph R w n).IsTree :=
  isTree_induce_dyadic hR (n + 1) w (pos_of_lt_lam hn) (two_pow_succ_dvd_of_lt_lam hn)

/-- Whenever `∀ k u, R k u ∈ bitBlock k`, the stage-`s` request graph on `bitBlock s` is a tree. -/
theorem requestBlockGraph_isTree {R : ℕ → ℕ → ℕ} (hR : ∀ k u, R k u ∈ bitBlock k) (s : ℕ) :
    (requestBlockGraph R s).IsTree := by
  let I : Set ℕ := (Finset.Ico (2 ^ s) (2 ^ s + 2 ^ s) : Set ℕ)
  have hAB : ∀ x : ℕ, x ∈ bitBlock s ↔ x ∈ I := by
    intro x
    simp only [I, Finset.mem_coe, mem_bitBlock_iff_Ico, Finset.mem_Ico, two_pow_succ_eq_add]
  let e : requestBlockGraph R s ≃g (requestSimpleGraph R).induce I := {
    toFun x := ⟨x.1, (hAB x.1).1 x.2⟩
    invFun y := ⟨y.1, (hAB y.1).2 y.2⟩
    left_inv _ := rfl
    right_inv _ := rfl
    map_rel_iff' := Iff.rfl
  }
  exact e.isTree_iff.2 (isTree_induce_dyadic hR s (2 ^ s) (by positivity) (dvd_refl _))

end Papers.arxiv_2206_06859
