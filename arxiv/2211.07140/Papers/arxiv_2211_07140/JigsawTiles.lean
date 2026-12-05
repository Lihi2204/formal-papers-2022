module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Meyerovitch, Shrey Sanadhya, Yaar
   Solomon, "A note on reduction of tiling problems", arXiv:2211.07140,
   https://arxiv.org/abs/2211.07140. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.FreeModule.PID
public import Papers.arxiv_2211_07140.BoxesAndFrames
public import Papers.arxiv_2211_07140.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Jigsaw-Puzzle Tile Construction in Dimension $d \ge 2$

Auxiliary jigsaw-puzzle tile construction for Lemma 2.1 (, equations
`\eqref{eq:T}` and `\eqref{eq:Tj}`) of Meyerovitch, Sanadhya, and Solomon, *A note on reduction
of tiling problems* (`arXiv:2211.07140`): centered hypercubes $B_m$ modified by disjoint
width-$1$ frame dents and shifted frame bumps in dimension $d \ge 2$, together with the
geometric rigidity lemmas showing that any tiling forces shifts by the corresponding basis
elements.

## Main declarations

- `Papers.arxiv_2211_07140.JigsawData`: basis and dimension parameters for the $d \ge 2$
  jigsaw-puzzle construction.
- `Papers.arxiv_2211_07140.JigsawData.activeSet_isFundamentalDomain`: every active bump/dent
  modification of $B_m$ is a fundamental domain for $N\mathbb{Z}^d$.
- `Papers.arxiv_2211_07140.JigsawData.eq_center_of_vadd_frame_disjoint`: forward rigidity
  for translates of a frame disjoint from an active tile.
- `Papers.arxiv_2211_07140.JigsawData.eq_bump_center_of_dent_cover`: backward rigidity
  when a translate covers the center of a dent.

## Source correspondence

- `reduction_paper.tex` (`arXiv:2211.07140`):
  - Equations `\eqref{eq:T}`–`\eqref{eq:Tj}` and proof of
    (lines 232–299).

## Formalization Notes

None.
-/

@[expose] public section

open Function Set
open scoped Pointwise

namespace Papers.arxiv_2211_07140

/-- Parameter bundle for the $d \ge 2$ jigsaw-puzzle tile construction (`\eqref{eq:T}` and
`\eqref{eq:Tj}`), equipping a subgroup $L \le \mathbb{Z}^d$ of rank $r \le d$ with a
$\mathbb{Z}$-basis $w_1, \dots, w_r$. -/
structure JigsawData (d s r : ℕ) where
  /-- Ambient dimension is at least $2$. -/
  hd : 2 ≤ d
  /-- Rank $r$ is at most $d$. -/
  hr : r ≤ d
  /-- Target subgroup $L \le \mathbb{Z}^d$. -/
  L : AddSubgroup (Fin d → ℤ)
  /-- Chosen $\mathbb{Z}$-basis of $L$. -/
  w : Fin r → (Fin d → ℤ)
  /-- Every basis vector belongs to $L$. -/
  hw_mem : ∀ l, w l ∈ L
  /-- The basis vectors are $\mathbb{Z}$-linearly independent. -/
  hw_indep : LinearIndependent ℤ w
  /-- Every element of $L$ is a $\mathbb{Z}$-linear combination of `w`. -/
  hw_span : ∀ x ∈ L, ∃ c : Fin r → ℤ, x = ∑ l, c l • w l

namespace JigsawData

/-- Total number of frame parameters $K = d + r s$. -/
def K {d s r : ℕ} (_ : JigsawData d s r) : ℕ := d + r * s

lemma K_def {d s r : ℕ} (P : JigsawData d s r) : P.K = d + r * s := rfl

lemma K_ge_two {d s r : ℕ} (P : JigsawData d s r) : 2 ≤ P.K := by
  have := P.hd; dsimp [K]; omega

/-- Frame radius $r_i = K + i + 1 \in \{K + 1, \dots, 2K\}$. -/
def rad {d s r : ℕ} (P : JigsawData d s r) (i : Fin P.K) : ℕ := P.K + i.1 + 1

lemma rad_bounds {d s r : ℕ} (P : JigsawData d s r) (i : Fin P.K) :
    P.K + 1 ≤ P.rad i ∧ P.rad i ≤ 2 * P.K := by
  have := i.2; dsimp [rad]; omega

lemma rad_inj {d s r : ℕ} (P : JigsawData d s r) : Function.Injective P.rad := by
  intro i₁ i₂ h; dsimp [rad] at h; exact Fin.ext (by omega)

/-- Half-side length $m$ of the ambient centered hypercube $B_m$. -/
def m {d s r : ℕ} (P : JigsawData d s r) : ℕ :=
  2 * (14 * P.K + 2) * P.K + 14 * P.K

/-- Lattice period $N = 2m + 1$. -/
def N {d s r : ℕ} (P : JigsawData d s r) : ℕ := 2 * P.m + 1

lemma N_pos {d s r : ℕ} (P : JigsawData d s r) : 0 < P.N := by dsimp [N]; omega

/-- First coordinate axis $0 \in \mathrm{Fin}\, d$. -/
def α₀ {d s r : ℕ} (P : JigsawData d s r) : Fin d := ⟨0, by have := P.hd; omega⟩

/-- Second coordinate axis $1 \in \mathrm{Fin}\, d$. -/
def α₁ {d s r : ℕ} (P : JigsawData d s r) : Fin d := ⟨1, by have := P.hd; omega⟩

lemma α₁_ne_α₀ {d s r : ℕ} (P : JigsawData d s r) : P.α₁ ≠ P.α₀ := by
  intro h; simp [α₀, α₁, Fin.ext_iff] at h

/-- Center $v_i \in B_m$ of the $i$-th pocket and dent along coordinate `α₀`. -/
def center {d s r : ℕ} (P : JigsawData d s r) (i : Fin P.K) : Fin d → ℤ :=
  Pi.single P.α₀ ((14 * (P.K : ℤ) + 2) * ((i.1 : ℤ) + 1))

/-- Isolating pocket $v_i + B_{4K}$ around the $i$-th dent. -/
def pocket {d s r : ℕ} (P : JigsawData d s r) (i : Fin P.K) : Finset (Fin d → ℤ) :=
  (boxFinset d (4 * P.K)).map (addLeftEmbedding (P.center i))

/-- Width-1 frame dent $D_i = v_i + S_{r_i}$. -/
def dent {d s r : ℕ} (P : JigsawData d s r) (i : Fin P.K) : Finset (Fin d → ℤ) :=
  (frameFinset d (P.rad i)).map (addLeftEmbedding (P.center i))

/-- Lattice translation $q_i \in N\mathbb{Z}^d$ associated with index
$i \in \mathrm{Fin}\, K$. -/
noncomputable def shift {d s r : ℕ} (P : JigsawData d s r) (i : Fin P.K) :
    Fin d → ℤ :=
  if h : i.1 < d then
    (P.N : ℤ) • Pi.single ⟨i.1, h⟩ 1
  else
    have hr0 : 0 < r := by
      by_contra hr0; push Not at hr0
      have hr_eq : r = 0 := Nat.eq_zero_of_le_zero hr0
      have := i.2; dsimp [K] at this; subst hr_eq; omega
    (P.N : ℤ) • P.w ⟨(i.1 - d) % r, Nat.mod_lt _ hr0⟩

lemma shift_lt {d s r : ℕ} (P : JigsawData d s r) {i : Fin P.K} (hi : i.1 < d) :
    P.shift i = (P.N : ℤ) • Pi.single ⟨i.1, hi⟩ 1 := by
  dsimp [shift]; simp only [hi, ↓reduceDIte]

lemma shift_not_lt {d s r : ℕ} (P : JigsawData d s r) {i : Fin P.K} (hge : ¬ i.1 < d)
    (hr0 : 0 < r) :
    P.shift i = (P.N : ℤ) • P.w ⟨(i.1 - d) % r, Nat.mod_lt _ hr0⟩ := by
  dsimp [shift]; simp only [hge, ↓reduceDIte]

/-- Shifted width-1 frame bump $q_i + D_i$. -/
noncomputable def bump {d s r : ℕ} (P : JigsawData d s r) (i : Fin P.K) :
    Finset (Fin d → ℤ) :=
  (P.dent i).map (addLeftEmbedding (P.shift i))

/-- Active bump/dent modification $(B_m \setminus \bigcup_{i \in S} D_i) \cup \bigcup_{i \in S}
(q_i + D_i)$. -/
noncomputable def activeSet {d s r : ℕ} (P : JigsawData d s r) (S : Finset (Fin P.K)) :
    Finset (Fin d → ℤ) :=
  (boxFinset d P.m \ S.biUnion P.dent) ∪ S.biUnion P.bump

/-- Active index set $\{0, \dots, d - 1\}$ defining the base tile $T$. -/
def baseActive {d s r : ℕ} (P : JigsawData d s r) : Finset (Fin P.K) :=
  (Finset.univ : Finset (Fin d)).map
    ⟨fun α ↦ ⟨α.1, by have := α.2; dsimp [K]; omega⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩

/-- Active index set defining the $j$-th tile $T_j$. -/
def tileActive {d s r : ℕ} (P : JigsawData d s r) (j : Fin s) : Finset (Fin P.K) :=
  P.baseActive ∪
    (Finset.univ : Finset (Fin r)).map
      ⟨fun l ↦ ⟨d + j.1 * r + l.1, by
        have hl := l.2; have hj := j.2; dsimp [K]; nlinarith⟩,
       fun _ _ h ↦ Fin.ext (by have := Fin.mk.inj h; omega)⟩

lemma mem_baseActive_iff {d s r : ℕ} (P : JigsawData d s r) (i : Fin P.K) :
    i ∈ P.baseActive ↔ i.1 < d := by
  simp only [baseActive, Finset.mem_map, Finset.mem_univ, true_and]
  exact ⟨fun ⟨α, hα⟩ ↦ by rw [← hα]; exact α.2, fun hi ↦ ⟨⟨i.1, hi⟩, Fin.ext rfl⟩⟩

lemma mem_tileActive_iff {d s r : ℕ} (P : JigsawData d s r) (j : Fin s) (i : Fin P.K) :
    i ∈ P.tileActive j ↔ i.1 < d ∨ ∃ l : Fin r, i.1 = d + j.1 * r + l.1 := by
  simp only [tileActive, Finset.mem_union, mem_baseActive_iff, Finset.mem_map,
    Finset.mem_univ, true_and]
  refine ⟨Or.imp_right fun ⟨l, hl⟩ ↦ ⟨l, congrArg Fin.val hl.symm⟩,
    Or.imp_right fun ⟨l, hl⟩ ↦ ⟨l, Fin.ext hl.symm⟩⟩

lemma mem_dent_iff {d s r : ℕ} (P : JigsawData d s r) (i : Fin P.K) (x : Fin d → ℤ) :
    x ∈ P.dent i ↔ ∃ y ∈ frameFinset d (P.rad i), P.center i + y = x := by
  simp [dent]

lemma mem_pocket_iff {d s r : ℕ} (P : JigsawData d s r) (i : Fin P.K) (x : Fin d → ℤ) :
    x ∈ P.pocket i ↔ ∃ y ∈ boxFinset d (4 * P.K), P.center i + y = x := by
  simp [pocket]

lemma mem_bump_iff {d s r : ℕ} (P : JigsawData d s r) (i : Fin P.K) (x : Fin d → ℤ) :
    x ∈ P.bump i ↔ ∃ y ∈ P.dent i, P.shift i + y = x := by
  simp [bump]

lemma dent_subset_pocket {d s r : ℕ} (P : JigsawData d s r) (i : Fin P.K) :
    P.dent i ⊆ P.pocket i := by
  intro x hx
  rw [mem_dent_iff] at hx
  rw [mem_pocket_iff]
  obtain ⟨y, hy, rfl⟩ := hx
  have hr := (P.rad_bounds i).2
  exact ⟨y, boxFinset_mono (by omega) (frameFinset_subset_boxFinset d (P.rad i) hy), rfl⟩

private lemma pocket_inner_bounds {d s r : ℕ} (P : JigsawData d s r) (i : Fin P.K)
    {x : Fin d → ℤ} (hx : x ∈ P.pocket i) (α : Fin d) :
    -((P.m : ℤ) - 4 * (P.K : ℤ)) ≤ x α ∧ x α ≤ (P.m : ℤ) - 4 * (P.K : ℤ) := by
  rw [mem_pocket_iff] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  rw [mem_boxFinset_iff] at hy
  have hyα := hy α
  have hi0 : (0 : ℤ) ≤ i.1 := Nat.cast_nonneg i.1
  have hiK : (i.1 : ℤ) + 1 ≤ P.K := by exact_mod_cast i.2
  have hK0 : (0 : ℤ) ≤ P.K := Nat.cast_nonneg P.K
  by_cases hα : α = P.α₀
  · subst hα
    simp only [Pi.add_apply, center, Pi.single_eq_same]
    have hmul_lo : 14 * (P.K : ℤ) + 2 ≤ (14 * (P.K : ℤ) + 2) * ((i.1 : ℤ) + 1) := by nlinarith
    have hmul_hi : (14 * (P.K : ℤ) + 2) * ((i.1 : ℤ) + 1) ≤
        (14 * (P.K : ℤ) + 2) * (P.K : ℤ) := by nlinarith
    have hm_eq : (P.m : ℤ) = 2 * ((14 * (P.K : ℤ) + 2) * (P.K : ℤ)) + 14 * (P.K : ℤ) := by
      dsimp [m]; ring
    omega
  · simp only [Pi.add_apply, center, Pi.single_eq_of_ne hα, zero_add]
    have hprod : (0 : ℤ) ≤ (14 * (P.K : ℤ) + 2) * (P.K : ℤ) := by nlinarith
    have hm_eq : (P.m : ℤ) = 2 * ((14 * (P.K : ℤ) + 2) * (P.K : ℤ)) + 14 * (P.K : ℤ) := by
      dsimp [m]; ring
    omega

lemma pocket_subset_box {d s r : ℕ} (P : JigsawData d s r) (i : Fin P.K) :
    P.pocket i ⊆ boxFinset d P.m := by
  intro x hx
  rw [mem_boxFinset_iff]
  intro α
  have h := P.pocket_inner_bounds i hx α
  have hK0 : (0 : ℤ) ≤ P.K := Nat.cast_nonneg P.K
  omega

private lemma pocket_sep {d s r : ℕ} (P : JigsawData d s r) {i₁ i₂ : Fin P.K} (hne : i₁ ≠ i₂)
    {x₁ x₂ : Fin d → ℤ} (hx₁ : x₁ ∈ P.pocket i₁) (hx₂ : x₂ ∈ P.pocket i₂) :
    2 ≤ x₁ P.α₀ - x₂ P.α₀ ∨ 2 ≤ x₂ P.α₀ - x₁ P.α₀ := by
  rw [mem_pocket_iff] at hx₁ hx₂
  obtain ⟨y₁, hy₁, rfl⟩ := hx₁
  obtain ⟨y₂, hy₂, rfl⟩ := hx₂
  rw [mem_boxFinset_iff] at hy₁ hy₂
  have hy₁₀ := hy₁ P.α₀
  have hy₂₀ := hy₂ P.α₀
  have hK0 : (0 : ℤ) ≤ P.K := Nat.cast_nonneg P.K
  have hval_ne : (i₁.1 : ℤ) ≠ (i₂.1 : ℤ) := Nat.cast_injective.ne (Fin.val_ne_of_ne hne)
  simp only [Pi.add_apply, center, Pi.single_eq_same]
  rcases lt_or_gt_of_ne hval_ne with hlt | hgt
  · right
    have hmul : (14 * (P.K : ℤ) + 2) * ((i₁.1 : ℤ) + 1) + (14 * (P.K : ℤ) + 2) ≤
        (14 * (P.K : ℤ) + 2) * ((i₂.1 : ℤ) + 1) := by nlinarith
    omega
  · left
    have hmul : (14 * (P.K : ℤ) + 2) * ((i₂.1 : ℤ) + 1) + (14 * (P.K : ℤ) + 2) ≤
        (14 * (P.K : ℤ) + 2) * ((i₁.1 : ℤ) + 1) := by nlinarith
    omega

lemma pocket_disjoint {d s r : ℕ} (P : JigsawData d s r) {i₁ i₂ : Fin P.K} (hne : i₁ ≠ i₂) :
    Disjoint (P.pocket i₁) (P.pocket i₂) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  have hsep := P.pocket_sep hne hx₁ hx₂
  omega

lemma zero_notMem_dent {d s r : ℕ} (P : JigsawData d s r) (i : Fin P.K) :
    (0 : Fin d → ℤ) ∉ P.dent i := by
  intro h0
  have hp := P.dent_subset_pocket i h0
  rw [mem_pocket_iff] at hp
  obtain ⟨y, hy, hy0⟩ := hp
  rw [mem_boxFinset_iff] at hy
  have hy₀ := hy P.α₀
  have hα := congrFun hy0 P.α₀
  have hi0 : (0 : ℤ) ≤ i.1 := Nat.cast_nonneg i.1
  have hK0 : (0 : ℤ) ≤ P.K := Nat.cast_nonneg P.K
  have hmul : 14 * (P.K : ℤ) + 2 ≤ (14 * (P.K : ℤ) + 2) * ((i.1 : ℤ) + 1) := by nlinarith
  simp only [Pi.add_apply, center, Pi.single_eq_same, Pi.zero_apply] at hα
  omega

lemma zero_mem_activeSet {d s r : ℕ} (P : JigsawData d s r) (S : Finset (Fin P.K)) :
    (0 : Fin d → ℤ) ∈ P.activeSet S := by
  simp only [activeSet, Finset.mem_union, Finset.mem_sdiff, Finset.mem_biUnion]
  left
  refine ⟨zero_mem_boxFinset d P.m, ?_⟩
  rintro ⟨i, _, hi⟩
  exact P.zero_notMem_dent i hi

lemma shift_ne_zero {d s r : ℕ} (P : JigsawData d s r) (i : Fin P.K) :
    P.shift i ≠ 0 := by
  dsimp [shift]
  split_ifs with h
  · intro heq
    have hα := congrFun heq ⟨i.1, h⟩
    have hN : (0 : ℤ) < P.N := by exact_mod_cast P.N_pos
    simp at hα; omega
  · have hr0 : 0 < r := by
      by_contra hr0; push Not at hr0
      have hr_eq : r = 0 := Nat.eq_zero_of_le_zero hr0
      have := i.2; dsimp [K] at this; subst hr_eq; omega
    let l : Fin r := ⟨(i.1 - d) % r, Nat.mod_lt _ hr0⟩
    have hwl : P.w l ≠ 0 := P.hw_indep.ne_zero l
    have hN : (P.N : ℤ) ≠ 0 := by have := P.N_pos; omega
    exact smul_ne_zero hN hwl

lemma shift_mem_scaleTop {d s r : ℕ} (P : JigsawData d s r) (i : Fin P.K) :
    P.shift i ∈ scaleSubgroup P.N (⊤ : AddSubgroup (Fin d → ℤ)) := by
  rw [mem_scaleSubgroup_iff]
  dsimp [shift]
  split_ifs with h
  · exact ⟨Pi.single ⟨i.1, h⟩ 1, trivial, natCast_zsmul _ _⟩
  · have hr0 : 0 < r := by
      by_contra hr0; push Not at hr0
      have hr_eq : r = 0 := Nat.eq_zero_of_le_zero hr0
      have := i.2; dsimp [K] at this; subst hr_eq; omega
    exact ⟨P.w ⟨(i.1 - d) % r, Nat.mod_lt _ hr0⟩, trivial, natCast_zsmul _ _⟩

lemma shift_mem_scaleL_of_mem {d s r : ℕ} (P : JigsawData d s r)
    {i : Fin P.K} (hge : ¬ i.1 < d) :
    P.shift i ∈ scaleSubgroup P.N P.L := by
  rw [mem_scaleSubgroup_iff]
  dsimp [shift]
  simp only [hge, ↓reduceDIte]
  have hr0 : 0 < r := by
    by_contra hr0; push Not at hr0
    have hr_eq : r = 0 := Nat.eq_zero_of_le_zero hr0
    have := i.2; dsimp [K] at this; subst hr_eq; omega
  exact ⟨P.w _, P.hw_mem _, natCast_zsmul _ _⟩

lemma coset_box_disjoint {d s r : ℕ} (P : JigsawData d s r) {q₁ q₂ : Fin d → ℤ}
    (hq₁ : q₁ ∈ scaleSubgroup P.N (⊤ : AddSubgroup (Fin d → ℤ)))
    (hq₂ : q₂ ∈ scaleSubgroup P.N (⊤ : AddSubgroup (Fin d → ℤ))) (hne : q₁ ≠ q₂) :
    Disjoint (q₁ +ᵥ (boxFinset d P.m : Set (Fin d → ℤ)))
      (q₂ +ᵥ (boxFinset d P.m : Set (Fin d → ℤ))) := by
  have hfd := isDirectSum_iff.mp (boxFinset_isFundamentalDomain d P.m)
  rw [Set.disjoint_left]
  rintro x ⟨b₁, hb₁, rfl⟩ ⟨b₂, hb₂, heq⟩
  have heq' : b₁ + q₁ = b₂ + q₂ := by rw [add_comm b₁ q₁, add_comm b₂ q₂]; exact heq.symm
  exact hne (hfd.2.1 b₁ hb₁ q₁ hq₁ b₂ hb₂ q₂ hq₂ heq').2

lemma bump_disjoint_box {d s r : ℕ} (P : JigsawData d s r) (i : Fin P.K) :
    Disjoint (P.bump i : Set (Fin d → ℤ)) (boxFinset d P.m : Set (Fin d → ℤ)) := by
  have hdisj := P.coset_box_disjoint (P.shift_mem_scaleTop i)
    (scaleSubgroup P.N (⊤ : AddSubgroup (Fin d → ℤ))).zero_mem (P.shift_ne_zero i)
  refine hdisj.mono ?_ (fun x hx ↦ ?_)
  · rintro x hx
    rw [Finset.mem_coe, mem_bump_iff] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨y, P.pocket_subset_box i (P.dent_subset_pocket i hy), rfl⟩
  · rw [Set.mem_vadd_set]; exact ⟨x, hx, zero_vadd (Fin d → ℤ) x⟩

lemma mem_activeSet_iff {d s r : ℕ} (P : JigsawData d s r) (S : Finset (Fin P.K))
    (x : Fin d → ℤ) :
    x ∈ P.activeSet S ↔
      (x ∈ boxFinset d P.m ∧ ∀ i ∈ S, x ∉ P.dent i) ∨ ∃ i ∈ S, x ∈ P.bump i := by
  simp [activeSet]

/-- Every active bump/dent modification of $B_m$ is a fundamental domain for $N\mathbb{Z}^d$. -/
theorem activeSet_isFundamentalDomain {d s r : ℕ} (P : JigsawData d s r)
    (S : Finset (Fin P.K)) :
    IsFundamentalDomain (P.activeSet S : Set (Fin d → ℤ))
      (scaleSubgroup P.N (⊤ : AddSubgroup (Fin d → ℤ))) := by
  rw [isFundamentalDomain_def, isDirectSum_iff]
  have hfd := isDirectSum_iff.mp (boxFinset_isFundamentalDomain d P.m)
  refine ⟨fun _ _ _ _ ↦ Set.mem_univ _, ?_, ?_⟩
  · rintro x₁ hx₁ q₁ hq₁ x₂ hx₂ q₂ hq₂ heq
    rw [Finset.mem_coe, mem_activeSet_iff] at hx₁ hx₂
    have hsplit : ∀ x, ((x ∈ boxFinset d P.m ∧ ∀ i ∈ S, x ∉ P.dent i) ∨ ∃ i ∈ S, x ∈ P.bump i) →
        ∃ (b : Fin d → ℤ) (o : Fin d → ℤ),
          b ∈ boxFinset d P.m ∧ o ∈ scaleSubgroup P.N (⊤ : AddSubgroup (Fin d → ℤ)) ∧
          x = b + o ∧
          ((o = 0 ∧ ∀ i ∈ S, b ∉ P.dent i) ∨ ∃ i ∈ S, o = P.shift i ∧ b ∈ P.dent i) := by
      intro x hx
      rcases hx with ⟨hxb, hxn⟩ | ⟨i, hiS, hxb⟩
      · exact ⟨x, 0, hxb, (scaleSubgroup P.N _).zero_mem, (add_zero x).symm, Or.inl ⟨rfl, hxn⟩⟩
      · rw [mem_bump_iff] at hxb
        obtain ⟨y, hy, rfl⟩ := hxb
        exact ⟨y, P.shift i, P.pocket_subset_box i (P.dent_subset_pocket i hy),
          P.shift_mem_scaleTop i, add_comm (P.shift i) y, Or.inr ⟨i, hiS, rfl, hy⟩⟩
    obtain ⟨b₁, o₁, hb₁, ho₁, h1, hcase₁⟩ := hsplit x₁ hx₁
    obtain ⟨b₂, o₂, hb₂, ho₂, h2, hcase₂⟩ := hsplit x₂ hx₂
    have heq' : b₁ + (o₁ + q₁) = b₂ + (o₂ + q₂) := by
      rw [← add_assoc, ← h1, ← add_assoc, ← h2]; exact heq
    obtain ⟨hbeq, _⟩ := hfd.2.1 b₁ hb₁ (o₁ + q₁) ((scaleSubgroup P.N _).add_mem ho₁ hq₁)
      b₂ hb₂ (o₂ + q₂) ((scaleSubgroup P.N _).add_mem ho₂ hq₂) heq'
    subst hbeq
    have hx12 : x₁ = x₂ := by
      rcases hcase₁ with ⟨ho1, hnd1⟩ | ⟨i₁, hi1, ho1, hd1⟩ <;>
        rcases hcase₂ with ⟨ho2, hnd2⟩ | ⟨i₂, hi2, ho2, hd2⟩
      · rw [h1, h2, ho1, ho2]
      · exact absurd hd2 (hnd1 i₂ hi2)
      · exact absurd hd1 (hnd2 i₁ hi1)
      · have hi12 : i₁ = i₂ := by
          by_contra hne
          exact Finset.disjoint_left.mp (P.pocket_disjoint hne)
            (P.dent_subset_pocket i₁ hd1) (P.dent_subset_pocket i₂ hd2)
        subst hi12
        rw [h1, h2, ho1, ho2]
    subst hx12
    exact ⟨rfl, add_left_cancel heq⟩
  · intro g _
    obtain ⟨b, hb, q, hq, rfl⟩ := hfd.2.2 g (Set.mem_univ g)
    by_cases hex : ∃ i ∈ S, b ∈ P.dent i
    · obtain ⟨i, hiS, hbd⟩ := hex
      refine ⟨P.shift i + b, ?_, q - P.shift i,
        (scaleSubgroup P.N _).sub_mem hq (P.shift_mem_scaleTop i), ?_⟩
      · rw [Finset.mem_coe, mem_activeSet_iff]
        right; refine ⟨i, hiS, ?_⟩
        rw [mem_bump_iff]; exact ⟨b, hbd, rfl⟩
      · ext α; simp; ring
    · push Not at hex
      refine ⟨b, ?_, q, hq, rfl⟩
      rw [Finset.mem_coe, mem_activeSet_iff]
      left; exact ⟨hb, hex⟩

/-- Adding $NL$ makes $T_j + NL$ equal to $T + NL$. -/
theorem activeSet_tileActive_add_scaleL_eq {d s r : ℕ} (P : JigsawData d s r) (j : Fin s) :
    (P.activeSet (P.tileActive j) : Set (Fin d → ℤ)) +
        (scaleSubgroup P.N P.L : Set (Fin d → ℤ)) =
      (P.activeSet P.baseActive : Set (Fin d → ℤ)) +
        (scaleSubgroup P.N P.L : Set (Fin d → ℤ)) := by
  ext x
  simp only [Set.mem_add, Finset.mem_coe, mem_activeSet_iff, mem_tileActive_iff, mem_baseActive_iff]
  constructor
  · rintro ⟨t, ⟨htb, hnd⟩ | ⟨i, hi | ⟨l, hl⟩, htbump⟩, u, hu, rfl⟩
    · by_cases hex : ∃ i : Fin P.K, i.1 < d ∧ t ∈ P.dent i
      · obtain ⟨i, hid, htd⟩ := hex
        exfalso
        exact hnd i (Or.inl hid) htd
      · push Not at hex
        exact ⟨t, Or.inl ⟨htb, hex⟩, u, hu, rfl⟩
    · exact ⟨t, Or.inr ⟨i, hi, htbump⟩, u, hu, rfl⟩
    · rw [mem_bump_iff] at htbump
      obtain ⟨y, hy, rfl⟩ := htbump
      have hge : ¬ i.1 < d := by omega
      have hshL : P.shift i ∈ scaleSubgroup P.N P.L := P.shift_mem_scaleL_of_mem hge
      refine ⟨y, Or.inl ⟨P.pocket_subset_box i (P.dent_subset_pocket i hy), ?_⟩,
        P.shift i + u, (scaleSubgroup P.N P.L).add_mem hshL hu, by ext α; simp; ring⟩
      intro i' hi' hyd'
      have hne : i' ≠ i := fun h ↦ by subst h; omega
      exact Finset.disjoint_left.mp (P.pocket_disjoint hne)
        (P.dent_subset_pocket i' hyd') (P.dent_subset_pocket i hy)
  · rintro ⟨t, ⟨htb, hnd⟩ | ⟨i, hi, htbump⟩, u, hu, rfl⟩
    · by_cases hex : ∃ l : Fin r, ∃ i : Fin P.K, i.1 = d + j.1 * r + l.1 ∧ t ∈ P.dent i
      · obtain ⟨l, i, hl, htd⟩ := hex
        have hge : ¬ i.1 < d := by omega
        have hshL : P.shift i ∈ scaleSubgroup P.N P.L := P.shift_mem_scaleL_of_mem hge
        refine ⟨P.shift i + t, Or.inr ⟨i, Or.inr ⟨l, hl⟩, ?_⟩,
          u - P.shift i, (scaleSubgroup P.N P.L).sub_mem hu hshL, by ext α; simp; ring⟩
        rw [mem_bump_iff]; exact ⟨t, htd, rfl⟩
      · push Not at hex
        refine ⟨t, Or.inl ⟨htb, ?_⟩, u, hu, rfl⟩
        rintro i (hid | ⟨l, hl⟩) htd
        · exact hnd i hid htd
        · exact hex l i hl htd
    · exact ⟨t, Or.inr ⟨i, Or.inl hi, htbump⟩, u, hu, rfl⟩

/-! ### Core Geometric Rigidity Lemmas in Dimension $d \ge 2$ -/

/-- Forward rigidity: if $v' \in \text{activeSet}(S)$ and $v' + S_{r_i}$ is disjoint from
$\text{activeSet}(S)$, then $v' = v_i$ and $i \in S$. -/
theorem eq_center_of_vadd_frame_disjoint {d s r : ℕ} (P : JigsawData d s r)
    (S : Finset (Fin P.K)) (i : Fin P.K) {v' : Fin d → ℤ} (hv' : v' ∈ P.activeSet S)
    (hdisj : Disjoint (v' +ᵥ (frameFinset d (P.rad i) : Set (Fin d → ℤ)))
      (P.activeSet S : Set (Fin d → ℤ))) :
    v' = P.center i ∧ i ∈ S := by
  have hK2 := P.K_ge_two
  have hrad_i := P.rad_bounds i
  have hrad_i1 : 1 ≤ P.rad i := by omega
  rw [mem_activeSet_iff] at hv'
  rcases hv' with ⟨hv'b, _⟩ | ⟨i'', hi''S, hv'bump⟩
  · let y₀ : Fin d → ℤ := fun α ↦ if 0 ≤ v' α then -((P.rad i : ℤ)) else (P.rad i : ℤ)
    have hy₀ : y₀ ∈ frameFinset d (P.rad i) := by
      rw [mem_frameFinset_iff hrad_i1]
      refine ⟨fun α ↦ ?_, P.α₀, ?_⟩
      · dsimp [y₀]; split_ifs <;> omega
      · dsimp [y₀]; split_ifs <;> simp
    have hvy₀_box : v' + y₀ ∈ boxFinset d P.m := by
      rw [mem_boxFinset_iff] at hv'b ⊢
      intro α
      have hα := hv'b α
      have hK0 : (0 : ℤ) ≤ P.K := Nat.cast_nonneg P.K
      have hm_pos : 2 * (P.K : ℤ) ≤ (P.m : ℤ) := by dsimp [m]; nlinarith
      dsimp [y₀]; split_ifs <;> omega
    have hvy₀_not : v' + y₀ ∉ P.activeSet S :=
      Set.disjoint_left.mp hdisj ⟨y₀, hy₀, rfl⟩
    rw [mem_activeSet_iff, not_or, not_and_or] at hvy₀_not
    have hvy₀_dent : ∃ i'' ∈ S, v' + y₀ ∈ P.dent i'' := by
      rcases hvy₀_not.1 with hnb | hex
      · exact absurd hvy₀_box hnb
      · push Not at hex; exact hex
    obtain ⟨i'', hi''S, hvy₀_d⟩ := hvy₀_dent
    have hvy₀_p : v' + y₀ ∈ P.pocket i'' := P.dent_subset_pocket i'' hvy₀_d
    rw [mem_pocket_iff] at hvy₀_p
    obtain ⟨p₀, hp₀, hp₀_eq⟩ := hvy₀_p
    rw [mem_boxFinset_iff] at hp₀
    have hsub : ((v' - P.center i'') +ᵥ (frameFinset d (P.rad i) : Set (Fin d → ℤ))) ⊆
        (frameFinset d (P.rad i'') : Set (Fin d → ℤ)) := by
      rintro _ ⟨y, hy_mem_f, rfl⟩
      have hy := hy_mem_f
      rw [Finset.mem_coe, mem_frameFinset_iff hrad_i1] at hy
      have hK0 : (0 : ℤ) ≤ P.K := Nat.cast_nonneg P.K
      have hi''0 : (0 : ℤ) ≤ i''.1 := Nat.cast_nonneg i''.1
      have hi''K : (i''.1 : ℤ) + 1 ≤ P.K := by exact_mod_cast i''.2
      have hm_pos : 2 * (P.K : ℤ) ≤ (P.m : ℤ) := by dsimp [m]; nlinarith
      have hvy_box : v' + y ∈ boxFinset d P.m := by
        rw [mem_boxFinset_iff]
        intro α
        have hpα := hp₀ α
        have hyα := hy.1 α
        have heqα := congrFun hp₀_eq α
        have hy₀α := ((mem_frameFinset_iff hrad_i1).mp hy₀).1 α
        have hmul_lo : 14 * (P.K : ℤ) + 2 ≤ (14 * (P.K : ℤ) + 2) * ((i''.1 : ℤ) + 1) := by nlinarith
        have hmul_hi : (14 * (P.K : ℤ) + 2) * ((i''.1 : ℤ) + 1) ≤
            (14 * (P.K : ℤ) + 2) * (P.K : ℤ) := by nlinarith
        have hm_eq : (P.m : ℤ) = 2 * ((14 * (P.K : ℤ) + 2) * (P.K : ℤ)) + 14 * (P.K : ℤ) := by
          dsimp [m]; ring
        by_cases hα : α = P.α₀
        · subst hα
          simp only [Pi.add_apply, center, Pi.single_eq_same] at heqα ⊢
          omega
        · simp only [Pi.add_apply, center, Pi.single_eq_of_ne hα, zero_add] at heqα ⊢
          omega
      have hvy_not : v' + y ∉ P.activeSet S :=
        Set.disjoint_left.mp hdisj ⟨y, hy_mem_f, rfl⟩
      rw [mem_activeSet_iff, not_or, not_and_or] at hvy_not
      have hvy_d3 : ∃ i₃ ∈ S, v' + y ∈ P.dent i₃ := by
        rcases hvy_not.1 with hnb | hex
        · exact absurd hvy_box hnb
        · push Not at hex; exact hex
      obtain ⟨i₃, _, hvy_d3⟩ := hvy_d3
      have hi₃_eq : i₃ = i'' := by
        by_contra hne
        have hp3 := P.dent_subset_pocket i₃ hvy_d3
        rw [mem_pocket_iff] at hp3
        obtain ⟨p₃, hp₃, hp₃_eq⟩ := hp3
        rw [mem_boxFinset_iff] at hp₃
        have hp₀0 := hp₀ P.α₀
        have hp₃0 := hp₃ P.α₀
        have hy0 := (hy.1 P.α₀)
        have hy₀0 := ((mem_frameFinset_iff hrad_i1).mp hy₀).1 P.α₀
        have heq0 := congrFun hp₀_eq P.α₀
        have heq3 := congrFun hp₃_eq P.α₀
        simp only [Pi.add_apply, center, Pi.single_eq_same] at heq0 heq3
        have hval_ne : (i₃.1 : ℤ) ≠ (i''.1 : ℤ) := Nat.cast_injective.ne (Fin.val_ne_of_ne hne)
        rcases lt_or_gt_of_ne hval_ne with hlt | hgt
        · have hmul : (14 * (P.K : ℤ) + 2) * ((i₃.1 : ℤ) + 1) + (14 * (P.K : ℤ) + 2) ≤
              (14 * (P.K : ℤ) + 2) * ((i''.1 : ℤ) + 1) := by nlinarith
          omega
        · have hmul : (14 * (P.K : ℤ) + 2) * ((i''.1 : ℤ) + 1) + (14 * (P.K : ℤ) + 2) ≤
              (14 * (P.K : ℤ) + 2) * ((i₃.1 : ℤ) + 1) := by nlinarith
          omega
      rw [hi₃_eq] at hvy_d3
      rw [mem_dent_iff] at hvy_d3
      obtain ⟨z, hz, hz_eq⟩ := hvy_d3
      have hzeq : (v' - P.center i'') +ᵥ y = z := by
        ext α
        have hα := congrFun hz_eq α
        simp only [vadd_eq_add, Pi.add_apply, Pi.sub_apply] at hα ⊢
        linarith
      change (v' - P.center i'') +ᵥ y ∈ frameFinset d (P.rad i'')
      rwa [hzeq]
    have hrad_i''1 : 1 ≤ P.rad i'' := by have := (P.rad_bounds i'').1; omega
    have : Nonempty (Fin d) := ⟨P.α₀⟩
    have hrad_eq : P.rad i = P.rad i'' := by
      by_contra hne
      exact not_vadd_frameFinset_subset hrad_i''1 hrad_i1 (Ne.symm hne) (v' - P.center i'') hsub
    have hi_eq : i = i'' := P.rad_inj hrad_eq
    subst hi_eq
    have hv'_eq : v' - P.center i = 0 :=
      eq_zero_of_vadd_frameFinset_subset hrad_i1 hsub
    exact ⟨sub_eq_zero.mp hv'_eq, hi''S⟩
  · exfalso
    rw [mem_bump_iff] at hv'bump
    obtain ⟨d'', hd'', rfl⟩ := hv'bump
    rw [mem_dent_iff] at hd''
    obtain ⟨s'', hs'', rfl⟩ := hd''
    have hrad_i'' := P.rad_bounds i''
    have hrad_i''1 : 1 ≤ P.rad i'' := by omega
    obtain ⟨y, hy, hsy⟩ :=
      exists_add_mem_frameFinset P.hd hrad_i1 (by omega : P.rad i ≤ 2 * P.rad i'') hs''
    have hmem_bump : (P.shift i'' + (P.center i'' + s'')) + y ∈ P.activeSet S := by
      rw [mem_activeSet_iff]
      right; refine ⟨i'', hi''S, ?_⟩
      rw [mem_bump_iff]
      refine ⟨P.center i'' + (s'' + y), ?_, by simp only [add_assoc]⟩
      rw [mem_dent_iff]; exact ⟨s'' + y, hsy, rfl⟩
    exact Set.disjoint_left.mp hdisj ⟨y, hy, rfl⟩ hmem_bump

private lemma eq_zero_of_frame_diff {d s r : ℕ} (P : JigsawData d s r) (i i'' : Fin P.K)
    {δ : Fin d → ℤ}
    (hin : δ + Pi.single P.α₀ (P.rad i : ℤ) ∈ frameFinset d (P.rad i''))
    (hout : ∀ y ∈ boxFinset d (4 * P.K) \ frameFinset d (P.rad i),
      δ + y ∉ frameFinset d (P.rad i'')) :
    δ = 0 ∧ i = i'' := by
  have hK2 := P.K_ge_two
  have hri := P.rad_bounds i
  have hri'' := P.rad_bounds i''
  have hri1 : 1 ≤ P.rad i := by omega
  have hri''1 : 1 ≤ P.rad i'' := by omega
  let y₀ : Fin d → ℤ := Pi.single P.α₀ (P.rad i : ℤ)
  rw [mem_frameFinset_iff hri''1] at hin
  have h0_mem : (0 : Fin d → ℤ) ∈ boxFinset d (4 * P.K) \ frameFinset d (P.rad i) := by
    rw [Finset.mem_sdiff]
    exact ⟨zero_mem_boxFinset d (4 * P.K), zero_notMem_frameFinset hri1⟩
  have hδ_not : δ ∉ frameFinset d (P.rad i'') := by
    have := hout 0 h0_mem; simpa using this
  have hpm_mem : ∀ c : ℤ, -(4 * (P.K : ℤ)) ≤ c → c ≤ 4 * (P.K : ℤ) → c ≠ (P.rad i : ℤ) →
      c ≠ -((P.rad i : ℤ)) →
      Pi.single P.α₀ c ∈ boxFinset d (4 * P.K) \ frameFinset d (P.rad i) := by
    intro c hc1 hc2 hne1 hne2
    rw [Finset.mem_sdiff, mem_boxFinset_iff, mem_frameFinset_iff hri1]
    refine ⟨fun α ↦ ?_, ?_⟩
    · by_cases hα : α = P.α₀
      · subst hα; simp [hc1, hc2]
      · simp [Pi.single_eq_of_ne hα]
    · rintro ⟨_, α, hα⟩
      by_cases hα₀ : α = P.α₀
      · subst hα₀; simp at hα; omega
      · simp [Pi.single_eq_of_ne hα₀] at hα; omega
  have hother_lt : ∀ α : Fin d, α ≠ P.α₀ →
      -((P.rad i'' : ℤ) - 1) ≤ δ α ∧ δ α ≤ (P.rad i'' : ℤ) - 1 := by
    intro α hα
    have hle := hin.1 α
    simp only [Pi.add_apply, Pi.single_eq_of_ne hα, add_zero] at hle
    by_contra hnot
    have habs : δ α = (P.rad i'' : ℤ) ∨ δ α = -((P.rad i'' : ℤ)) := by omega
    have h0_in := hin.1 P.α₀
    simp only [Pi.add_apply, Pi.single_eq_same] at h0_in
    by_cases h0_ok : -((P.rad i'' : ℤ)) ≤ δ P.α₀ ∧ δ P.α₀ ≤ (P.rad i'' : ℤ)
    · apply hδ_not
      rw [mem_frameFinset_iff hri''1]
      refine ⟨fun β ↦ ?_, α, habs⟩
      by_cases hβ : β = P.α₀
      · subst hβ; exact h0_ok
      · have := hin.1 β
        simp only [Pi.add_apply, Pi.single_eq_of_ne hβ, add_zero] at this; exact this
    · by_cases h_hi : δ P.α₀ + ((P.rad i : ℤ) - 1) ≤ (P.rad i'' : ℤ) ∧
          -((P.rad i'' : ℤ)) ≤ δ P.α₀ + ((P.rad i : ℤ) - 1)
      · apply hout (Pi.single P.α₀ ((P.rad i : ℤ) - 1))
          (hpm_mem _ (by omega) (by omega) (by omega) (by omega))
        rw [mem_frameFinset_iff hri''1]
        refine ⟨fun β ↦ ?_, α, ?_⟩
        · by_cases hβ : β = P.α₀
          · subst hβ; simp only [Pi.add_apply, Pi.single_eq_same]; omega
          · have := hin.1 β
            simp only [Pi.add_apply, Pi.single_eq_of_ne hβ, add_zero] at this ⊢; exact this
        · simp only [Pi.add_apply, Pi.single_eq_of_ne hα, add_zero]; exact habs
      · apply hout (Pi.single P.α₀ ((P.rad i : ℤ) + 1))
          (hpm_mem _ (by omega) (by omega) (by omega) (by omega))
        rw [mem_frameFinset_iff hri''1]
        refine ⟨fun β ↦ ?_, α, ?_⟩
        · by_cases hβ : β = P.α₀
          · subst hβ; simp only [Pi.add_apply, Pi.single_eq_same]; omega
          · have := hin.1 β
            simp only [Pi.add_apply, Pi.single_eq_of_ne hβ, add_zero] at this ⊢; exact this
        · simp only [Pi.add_apply, Pi.single_eq_of_ne hα, add_zero]; exact habs
  have h0_eq : δ P.α₀ + (P.rad i : ℤ) = (P.rad i'' : ℤ) ∨
      δ P.α₀ + (P.rad i : ℤ) = -((P.rad i'' : ℤ)) := by
    obtain ⟨α, hα⟩ := hin.2
    by_cases hα₀ : α = P.α₀
    · subst hα₀; simp only [Pi.add_apply, Pi.single_eq_same] at hα; exact hα
    · have := hother_lt α hα₀
      simp only [Pi.add_apply, Pi.single_eq_of_ne hα₀, add_zero] at hα
      omega
  have h0_not_out : -((P.rad i'' : ℤ)) ≤ δ P.α₀ ∧ δ P.α₀ ≤ (P.rad i'' : ℤ) := by
    rcases h0_eq with hpos | hneg
    · omega
    · exfalso
      have hα₁_lt := hother_lt P.α₁ P.α₁_ne_α₀
      let y_bad : Fin d → ℤ :=
        Pi.single P.α₀ ((P.rad i : ℤ) + 1) + Pi.single P.α₁ ((P.rad i'' : ℤ) - δ P.α₁)
      have hy_bad_mem : y_bad ∈ boxFinset d (4 * P.K) \ frameFinset d (P.rad i) := by
        rw [Finset.mem_sdiff, mem_boxFinset_iff, mem_frameFinset_iff hri1]
        refine ⟨fun β ↦ ?_, ?_⟩
        · by_cases hβ₀ : β = P.α₀
          · subst hβ₀
            simp only [y_bad, Pi.add_apply, Pi.single_eq_same,
              Pi.single_eq_of_ne P.α₁_ne_α₀.symm, add_zero]
            omega
          · by_cases hβ₁ : β = P.α₁
            · subst hβ₁
              simp only [y_bad, Pi.add_apply, Pi.single_eq_same,
                Pi.single_eq_of_ne P.α₁_ne_α₀, zero_add]
              omega
            · simp only [y_bad, Pi.add_apply, Pi.single_eq_of_ne hβ₀,
                Pi.single_eq_of_ne hβ₁, add_zero]
              omega
        · rintro ⟨hbound, _, _⟩
          have h0_b := hbound P.α₀
          simp only [y_bad, Pi.add_apply, Pi.single_eq_same,
            Pi.single_eq_of_ne P.α₁_ne_α₀.symm, add_zero] at h0_b
          omega
      apply hout y_bad hy_bad_mem
      rw [mem_frameFinset_iff hri''1]
      refine ⟨fun β ↦ ?_, P.α₁, ?_⟩
      · by_cases hβ₀ : β = P.α₀
        · subst hβ₀
          simp only [y_bad, Pi.add_apply, Pi.single_eq_same,
            Pi.single_eq_of_ne P.α₁_ne_α₀.symm, add_zero]
          omega
        · by_cases hβ₁ : β = P.α₁
          · subst hβ₁
            simp only [y_bad, Pi.add_apply, Pi.single_eq_same,
              Pi.single_eq_of_ne P.α₁_ne_α₀, zero_add]
            omega
          · have := hother_lt β hβ₀
            simp only [y_bad, Pi.add_apply, Pi.single_eq_of_ne hβ₀,
              Pi.single_eq_of_ne hβ₁, add_zero]
            omega
      · simp only [y_bad, Pi.add_apply, Pi.single_eq_same,
          Pi.single_eq_of_ne P.α₁_ne_α₀, zero_add]
        omega
  have hδ0 : δ P.α₀ = 0 := by
    by_contra hne0
    have hnot_eq : δ P.α₀ ≠ (P.rad i'' : ℤ) ∧ δ P.α₀ ≠ -((P.rad i'' : ℤ)) := by
      constructor <;> intro h <;> apply hδ_not <;> rw [mem_frameFinset_iff hri''1]
      · refine ⟨fun β ↦ ?_, P.α₀, Or.inl h⟩
        by_cases hβ : β = P.α₀
        · subst hβ; omega
        · have := hother_lt β hβ; omega
      · refine ⟨fun β ↦ ?_, P.α₀, Or.inr h⟩
        by_cases hβ : β = P.α₀
        · subst hβ; omega
        · have := hother_lt β hβ; omega
    have hα₁_lt := hother_lt P.α₁ P.α₁_ne_α₀
    let c₁ : ℤ := if (P.rad i'' : ℤ) - δ P.α₁ = (P.rad i : ℤ) ∨
        (P.rad i'' : ℤ) - δ P.α₁ = -((P.rad i : ℤ)) then
      -((P.rad i'' : ℤ)) - δ P.α₁
    else
      (P.rad i'' : ℤ) - δ P.α₁
    have hc₁_bounds : -(4 * (P.K : ℤ)) ≤ c₁ ∧ c₁ ≤ 4 * (P.K : ℤ) := by
      dsimp [c₁]; split_ifs <;> omega
    have hc₁_ne : c₁ ≠ (P.rad i : ℤ) ∧ c₁ ≠ -((P.rad i : ℤ)) := by
      dsimp [c₁]; split_ifs with h <;> constructor <;> omega
    have hy₁_mem : Pi.single P.α₁ c₁ ∈ boxFinset d (4 * P.K) \ frameFinset d (P.rad i) := by
      rw [Finset.mem_sdiff, mem_boxFinset_iff, mem_frameFinset_iff hri1]
      refine ⟨fun β ↦ ?_, ?_⟩
      · by_cases hβ : β = P.α₁
        · subst hβ; simp [hc₁_bounds.1, hc₁_bounds.2]
        · simp [Pi.single_eq_of_ne hβ]
      · rintro ⟨_, β, hβ⟩
        by_cases hβ₁ : β = P.α₁
        · subst hβ₁; simp at hβ; omega
        · simp [Pi.single_eq_of_ne hβ₁] at hβ; omega
    apply hout (Pi.single P.α₁ c₁) hy₁_mem
    rw [mem_frameFinset_iff hri''1]
    refine ⟨fun β ↦ ?_, P.α₁, ?_⟩
    · by_cases hβ₁ : β = P.α₁
      · subst hβ₁; simp only [Pi.add_apply, Pi.single_eq_same, c₁]; split_ifs <;> omega
      · by_cases hβ₀ : β = P.α₀
        · subst hβ₀; simp only [Pi.add_apply, Pi.single_eq_of_ne hβ₁, add_zero]; omega
        · have := hother_lt β hβ₀
          simp only [Pi.add_apply, Pi.single_eq_of_ne hβ₁, add_zero]; omega
    · simp only [Pi.add_apply, Pi.single_eq_same, c₁]; split_ifs <;> omega
  have hδ_all : δ = 0 := by
    ext α
    by_cases hα : α = P.α₀
    · subst hα; exact hδ0
    · have := hother_lt α hα
      by_contra hne
      simp only [Pi.zero_apply] at hne
      have hri_pos : (1 : ℤ) ≤ P.rad i := by exact_mod_cast hri1
      have hri''_pos : (1 : ℤ) ≤ P.rad i'' := by exact_mod_cast hri''1
      have hα₁_bounds : -(4 * (P.K : ℤ)) ≤ (P.rad i'' : ℤ) - δ α ∧
          (P.rad i'' : ℤ) - δ α ≤ 4 * (P.K : ℤ) := by omega
      have hrad_eq_int : (P.rad i : ℤ) = (P.rad i'' : ℤ) := by omega
      have hne_ri : (P.rad i'' : ℤ) - δ α ≠ (P.rad i : ℤ) ∧
          (P.rad i'' : ℤ) - δ α ≠ -((P.rad i : ℤ)) := by omega
      have hy_mem : Pi.single α ((P.rad i'' : ℤ) - δ α) ∈
          boxFinset d (4 * P.K) \ frameFinset d (P.rad i) := by
        rw [Finset.mem_sdiff, mem_boxFinset_iff, mem_frameFinset_iff hri1]
        refine ⟨fun β ↦ ?_, ?_⟩
        · by_cases hβ : β = α
          · subst hβ; simp [hα₁_bounds.1, hα₁_bounds.2]
          · simp [Pi.single_eq_of_ne hβ]
        · rintro ⟨_, β, hβ⟩
          by_cases hβα : β = α
          · subst hβα; simp at hβ; omega
          · simp [Pi.single_eq_of_ne hβα] at hβ; omega
      apply hout (Pi.single α ((P.rad i'' : ℤ) - δ α)) hy_mem
      rw [mem_frameFinset_iff hri''1]
      refine ⟨fun β ↦ ?_, α, Or.inl (by simp)⟩
      by_cases hβα : β = α
      · subst hβα; simp
      · simp only [Pi.add_apply, Pi.single_eq_of_ne hβα, add_zero]
        by_cases hβ₀ : β = P.α₀
        · subst hβ₀; omega
        · have := hother_lt β hβ₀; omega
  have hrad_eq : P.rad i = P.rad i'' := by omega
  exact ⟨hδ_all, P.rad_inj hrad_eq⟩

/-- Backward rigidity: if $u' + \text{activeSet}(S_2)$ is disjoint from $\text{activeSet}(S_1)$
and covers $v_i + r_i e_{\alpha_0}$, then $u' = -q_i$ and $i \in S_2$. -/
theorem eq_bump_center_of_dent_cover {d s r : ℕ} (P : JigsawData d s r)
    (S₁ S₂ : Finset (Fin P.K)) {i : Fin P.K} {u' : Fin d → ℤ}
    (hdisj : Disjoint (P.activeSet S₁ : Set (Fin d → ℤ))
      (u' +ᵥ (P.activeSet S₂ : Set (Fin d → ℤ))))
    (hcov : P.center i + Pi.single P.α₀ (P.rad i : ℤ) ∈
      u' +ᵥ (P.activeSet S₂ : Set (Fin d → ℤ))) :
    u' = -P.shift i ∧ i ∈ S₂ := by
  have hK2 := P.K_ge_two
  have hri := P.rad_bounds i
  have hri1 : 1 ≤ P.rad i := by omega
  let v'' : Fin d → ℤ := P.center i - u'
  let y₀ : Fin d → ℤ := Pi.single P.α₀ (P.rad i : ℤ)
  have hcenter_mem : ∀ (S : Finset (Fin P.K)) (y : Fin d → ℤ),
      y ∈ boxFinset d (4 * P.K) → y ∉ frameFinset d (P.rad i) →
      P.center i + y ∈ P.activeSet S := by
    intro S y hyb hyd
    rw [mem_activeSet_iff]
    left
    refine ⟨P.pocket_subset_box i ?_, ?_⟩
    · rw [mem_pocket_iff]; exact ⟨y, hyb, rfl⟩
    · intro i₃ _ hd3
      by_cases hi₃ : i₃ = i
      · subst hi₃; rw [mem_dent_iff] at hd3
        obtain ⟨y', hy', heq⟩ := hd3
        have hy_eq : y' = y := add_left_cancel heq
        exact hyd (hy_eq ▸ hy')
      · exact Finset.disjoint_left.mp (P.pocket_disjoint hi₃)
          (P.dent_subset_pocket i₃ hd3) (by rw [mem_pocket_iff]; exact ⟨y, hyb, rfl⟩)
  have hv''_not : v'' ∉ P.activeSet S₂ := by
    intro hv''
    have hc_in : P.center i ∈ P.activeSet S₁ := by
      have := hcenter_mem S₁ 0 (zero_mem_boxFinset d (4 * P.K)) (zero_notMem_frameFinset hri1)
      simpa using this
    have hc_u : P.center i ∈ u' +ᵥ (P.activeSet S₂ : Set (Fin d → ℤ)) :=
      ⟨v'', hv'', add_sub_cancel u' (P.center i)⟩
    exact Set.disjoint_left.mp hdisj hc_in hc_u
  have hv''_y₀ : v'' + y₀ ∈ P.activeSet S₂ := by
    obtain ⟨z, hz, hzeq⟩ := hcov
    have : z = v'' + y₀ := by
      dsimp [v'', y₀]; ext α; have := congrFun hzeq α; simp at this ⊢; linarith
    rwa [← this]
  have hv''_out : ∀ y ∈ boxFinset d (4 * P.K) \ frameFinset d (P.rad i),
      v'' + y ∉ P.activeSet S₂ := by
    intro y hy hmem
    rw [Finset.mem_sdiff] at hy
    have hc1 := hcenter_mem S₁ y hy.1 hy.2
    have hc2 : P.center i + y ∈ u' +ᵥ (P.activeSet S₂ : Set (Fin d → ℤ)) :=
      ⟨v'' + y, hmem, by dsimp [v'']; ext α; simp; ring⟩
    exact Set.disjoint_left.mp hdisj hc1 hc2
  rw [mem_activeSet_iff] at hv''_y₀
  rcases hv''_y₀ with ⟨hvy₀_b, _⟩ | ⟨i'', hi''S, hvy₀_bump⟩
  · exfalso
    have hpm : ∀ c : ℤ, -(4 * (P.K : ℤ)) ≤ c → c ≤ 4 * (P.K : ℤ) → c ≠ (P.rad i : ℤ) →
        c ≠ -((P.rad i : ℤ)) →
        Pi.single P.α₀ c ∈ boxFinset d (4 * P.K) \ frameFinset d (P.rad i) := by
      intro c hc1 hc2 hne1 hne2
      rw [Finset.mem_sdiff, mem_boxFinset_iff, mem_frameFinset_iff hri1]
      refine ⟨fun α ↦ ?_, ?_⟩
      · by_cases hα : α = P.α₀
        · subst hα; simp [hc1, hc2]
        · simp [Pi.single_eq_of_ne hα]
      · rintro ⟨_, α, hα⟩
        by_cases hα₀ : α = P.α₀
        · subst hα₀; simp at hα; omega
        · simp [Pi.single_eq_of_ne hα₀] at hα; omega
    let c_step : ℤ :=
      if v'' P.α₀ + (P.rad i : ℤ) = (P.m : ℤ) then (P.rad i : ℤ) - 1 else (P.rad i : ℤ) + 1
    have hc_mem :
        Pi.single P.α₀ c_step ∈ boxFinset d (4 * P.K) \ frameFinset d (P.rad i) := by
      dsimp [c_step]; split_ifs <;> exact hpm _ (by omega) (by omega) (by omega) (by omega)
    have hm1 : (1 : ℤ) ≤ (P.m : ℤ) := by dsimp [m]; nlinarith
    have hstep_box : v'' + Pi.single P.α₀ c_step ∈ boxFinset d P.m := by
      rw [mem_boxFinset_iff] at hvy₀_b ⊢
      intro α
      have hα := hvy₀_b α
      by_cases hα₀ : α = P.α₀
      · subst hα₀
        dsimp [y₀] at hα
        simp only [Pi.add_apply, Pi.single_eq_same] at hα ⊢
        dsimp [c_step]; split_ifs <;> omega
      · dsimp [y₀] at hα
        simp only [Pi.add_apply, Pi.single_eq_of_ne hα₀, add_zero] at hα ⊢
        exact hα
    have hstep_not' : v'' + Pi.single P.α₀ c_step ∉ P.activeSet S₂ := hv''_out _ hc_mem
    rw [mem_activeSet_iff, not_or, not_and_or] at hstep_not'
    have hstep_dent : ∃ i'' ∈ S₂, v'' + Pi.single P.α₀ c_step ∈ P.dent i'' := by
      rcases hstep_not'.1 with hnb | hex
      · exact absurd hstep_box hnb
      · push Not at hex; exact hex
    obtain ⟨i'', hi''S, hstep_d⟩ := hstep_dent
    have hstep_p := P.dent_subset_pocket i'' hstep_d
    rw [mem_pocket_iff] at hstep_p
    obtain ⟨p₁, hp₁, hp₁_eq⟩ := hstep_p
    rw [mem_boxFinset_iff] at hp₁
    have hK0 : (0 : ℤ) ≤ P.K := Nat.cast_nonneg P.K
    have hi''0 : (0 : ℤ) ≤ i''.1 := Nat.cast_nonneg i''.1
    have hi''K : (i''.1 : ℤ) + 1 ≤ P.K := by exact_mod_cast i''.2
    have hm_pos : (14 * (P.K : ℤ) + 2) * (P.K : ℤ) + 8 * (P.K : ℤ) ≤ (P.m : ℤ) := by
      dsimp [m]; nlinarith
    have hf0 : (0 : ℤ) ≤ (14 * (P.K : ℤ) + 2) * (P.K : ℤ) := by nlinarith
    have hmul_lo''0 : (0 : ℤ) ≤ (14 * (P.K : ℤ) + 2) * ((i''.1 : ℤ) + 1) := by nlinarith
    have hmul_hi''0 : (14 * (P.K : ℤ) + 2) * ((i''.1 : ℤ) + 1) ≤
        (14 * (P.K : ℤ) + 2) * (P.K : ℤ) := by nlinarith
    have hv''_box : v'' ∈ boxFinset d P.m := by
      rw [mem_boxFinset_iff]
      intro α
      have hpα := hp₁ α
      have heqα := congrFun hp₁_eq α
      have hc_b : -((P.rad i : ℤ) + 1) ≤ c_step ∧ c_step ≤ (P.rad i : ℤ) + 1 := by
        dsimp [c_step]; split_ifs <;> omega
      by_cases hα₀ : α = P.α₀
      · subst hα₀
        simp only [Pi.add_apply, center, Pi.single_eq_same] at heqα
        omega
      · simp only [Pi.add_apply, center, Pi.single_eq_of_ne hα₀, zero_add] at heqα
        omega
    have hv''_not' := hv''_not
    rw [mem_activeSet_iff, not_or, not_and_or] at hv''_not'
    have hv''_dent : ∃ i₃ ∈ S₂, v'' ∈ P.dent i₃ := by
      rcases hv''_not'.1 with hnb | hex
      · exact absurd hv''_box hnb
      · push Not at hex; exact hex
    obtain ⟨i₃, _, hv''_d3⟩ := hv''_dent
    have hi₃_eq : i₃ = i'' := by
      by_contra hne
      have hp3 := P.dent_subset_pocket i₃ hv''_d3
      rw [mem_pocket_iff] at hp3
      obtain ⟨p₃, hp₃, hp₃_eq⟩ := hp3
      rw [mem_boxFinset_iff] at hp₃
      have hp₁0 := hp₁ P.α₀
      have hp₃0 := hp₃ P.α₀
      have heq1 := congrFun hp₁_eq P.α₀
      have heq3 := congrFun hp₃_eq P.α₀
      have hc_b : -((P.rad i : ℤ) + 1) ≤ c_step ∧ c_step ≤ (P.rad i : ℤ) + 1 := by
        dsimp [c_step]; split_ifs <;> omega
      simp only [Pi.add_apply, center, Pi.single_eq_same] at heq1 heq3
      have hval_ne : (i₃.1 : ℤ) ≠ (i''.1 : ℤ) := Nat.cast_injective.ne (Fin.val_ne_of_ne hne)
      rcases lt_or_gt_of_ne hval_ne with hlt | hgt
      · have hmul : (14 * (P.K : ℤ) + 2) * ((i₃.1 : ℤ) + 1) + (14 * (P.K : ℤ) + 2) ≤
            (14 * (P.K : ℤ) + 2) * ((i''.1 : ℤ) + 1) := by nlinarith
        omega
      · have hmul : (14 * (P.K : ℤ) + 2) * ((i''.1 : ℤ) + 1) + (14 * (P.K : ℤ) + 2) ≤
            (14 * (P.K : ℤ) + 2) * ((i₃.1 : ℤ) + 1) := by nlinarith
        omega
    rw [hi₃_eq] at hv''_d3
    have hv''_p := P.dent_subset_pocket i'' hv''_d3
    rw [mem_pocket_iff] at hv''_p
    obtain ⟨p₀, hp₀, hp₀_eq⟩ := hv''_p
    rw [mem_boxFinset_iff] at hp₀
    have hi0 : (0 : ℤ) ≤ i.1 := Nat.cast_nonneg i.1
    have hiK : (i.1 : ℤ) + 1 ≤ P.K := by exact_mod_cast i.2
    have hu'_box : u' ∈ boxFinset d P.m := by
      rw [mem_boxFinset_iff]
      intro α
      have hpα := hp₀ α
      have heqα := congrFun hp₀_eq α
      by_cases hα₀ : α = P.α₀
      · subst hα₀
        simp only [v'', Pi.sub_apply, Pi.add_apply, center, Pi.single_eq_same] at heqα
        have hmul_lo : 14 * (P.K : ℤ) + 2 ≤
            (14 * (P.K : ℤ) + 2) * ((i.1 : ℤ) + 1) := by nlinarith
        have hmul_hi : (14 * (P.K : ℤ) + 2) * ((i.1 : ℤ) + 1) ≤
            (14 * (P.K : ℤ) + 2) * (P.K : ℤ) := by nlinarith
        have hmul_lo'' : 14 * (P.K : ℤ) + 2 ≤
            (14 * (P.K : ℤ) + 2) * ((i''.1 : ℤ) + 1) := by nlinarith
        have hmul_hi'' : (14 * (P.K : ℤ) + 2) * ((i''.1 : ℤ) + 1) ≤
            (14 * (P.K : ℤ) + 2) * (P.K : ℤ) := by nlinarith
        omega
      · simp only [v'', Pi.sub_apply, Pi.add_apply, center, Pi.single_eq_of_ne hα₀,
          zero_add] at heqα
        omega
    have hnot_pocket_of_nonpos :
        ∀ {z : Fin d → ℤ}, z P.α₀ ≤ 0 → ∀ i₃ : Fin P.K, z ∉ P.pocket i₃ := by
      intro z hz i₃ hzp
      rw [mem_pocket_iff] at hzp
      obtain ⟨pz, hpz, hpz_eq⟩ := hzp
      rw [mem_boxFinset_iff] at hpz
      have hpz0 := hpz P.α₀
      have heq0 := congrFun hpz_eq P.α₀
      have hi₃0 : (0 : ℤ) ≤ i₃.1 := Nat.cast_nonneg i₃.1
      have hmul : 14 * (P.K : ℤ) + 2 ≤ (14 * (P.K : ℤ) + 2) * ((i₃.1 : ℤ) + 1) := by nlinarith
      simp only [Pi.add_apply, center, Pi.single_eq_same] at heq0
      omega
    by_cases hu'_sign : u' P.α₀ ≤ 0
    · have hu'_act : u' ∈ P.activeSet S₁ := by
        rw [mem_activeSet_iff]
        left
        exact ⟨hu'_box, fun i₃ _ hd3 ↦
          hnot_pocket_of_nonpos hu'_sign i₃ (P.dent_subset_pocket i₃ hd3)⟩
      have hu'_u : u' ∈ u' +ᵥ (P.activeSet S₂ : Set (Fin d → ℤ)) :=
        ⟨0, P.zero_mem_activeSet S₂, add_zero u'⟩
      exact Set.disjoint_left.mp hdisj hu'_act hu'_u
    · have hnegu'_box : -u' ∈ boxFinset d P.m := by
        rw [mem_boxFinset_iff] at hu'_box ⊢
        intro α; have := hu'_box α; simp only [Pi.neg_apply]; omega
      have hnegu'_act : -u' ∈ P.activeSet S₂ := by
        rw [mem_activeSet_iff]
        left
        refine ⟨hnegu'_box, fun i₃ _ hd3 ↦ ?_⟩
        refine hnot_pocket_of_nonpos ?_ i₃ (P.dent_subset_pocket i₃ hd3)
        simp only [Pi.neg_apply]; omega
      have h0_u : (0 : Fin d → ℤ) ∈ u' +ᵥ (P.activeSet S₂ : Set (Fin d → ℤ)) :=
        ⟨-u', hnegu'_act, add_neg_cancel u'⟩
      exact Set.disjoint_left.mp hdisj (P.zero_mem_activeSet S₁) h0_u
  · rw [mem_bump_iff] at hvy₀_bump
    obtain ⟨d'', hd'', hd''_eq⟩ := hvy₀_bump
    rw [mem_dent_iff] at hd''
    obtain ⟨s'', hs'', hs''_eq⟩ := hd''
    let δ : Fin d → ℤ := v'' - P.shift i'' - P.center i''
    have hin : δ + y₀ ∈ frameFinset d (P.rad i'') := by
      have : δ + y₀ = s'' := by
        ext α
        have h1 := congrFun hd''_eq α
        have h2 := congrFun hs''_eq α
        simp only [δ, Pi.add_apply, Pi.sub_apply] at h1 h2 ⊢
        linarith
      rwa [this]
    have hout : ∀ y ∈ boxFinset d (4 * P.K) \ frameFinset d (P.rad i),
        δ + y ∉ frameFinset d (P.rad i'') := by
      intro y hy hmem_f
      apply hv''_out y hy
      rw [mem_activeSet_iff]
      right; refine ⟨i'', hi''S, ?_⟩
      rw [mem_bump_iff]
      refine ⟨P.center i'' + (δ + y), ?_, ?_⟩
      · rw [mem_dent_iff]; exact ⟨δ + y, hmem_f, rfl⟩
      · dsimp [δ]; ext α; simp; ring
    obtain ⟨hδ0, hi_eq⟩ := P.eq_zero_of_frame_diff i i'' hin hout
    subst hi_eq
    have hv''_eq : v'' = P.shift i + P.center i := by
      ext α
      have hα := congrFun hδ0 α
      simp only [δ, Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hα ⊢
      linarith
    have hu'_eq : u' = -P.shift i := by
      ext α; have hα := congrFun hv''_eq α
      simp only [v'', Pi.sub_apply, Pi.add_apply, Pi.neg_apply] at hα ⊢; linarith
    exact ⟨hu'_eq, hi''S⟩

end JigsawData

end Papers.arxiv_2211_07140
