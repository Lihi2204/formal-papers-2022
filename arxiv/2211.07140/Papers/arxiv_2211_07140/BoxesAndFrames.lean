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

public import Papers.arxiv_2211_07140.Defs

import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

/-!
# Centered Boxes and Width-1 Frames in $\mathbb{Z}^d$

Geometric primitives for the jigsaw-puzzle tiles in Lemma 2.1 of Meyerovitch, Sanadhya, and
Solomon, *A note on reduction of tiling problems* (`arXiv:2211.07140`): centered hypercubes
$B_n = \{-n, \dots, n\}^d$, width-1 boundary frames $S_n = B_n \setminus B_{n-1}$, non-containment
of translates between distinct frames, frame overlap bounds, fundamental domain property of $B_m$,
and $\ell^\infty$-step connectedness of frames in dimension $d \ge 2$.

## Main declarations

- `Papers.arxiv_2211_07140.boxFinset`, `Papers.arxiv_2211_07140.frameFinset`: centered
  hypercubes $B_n$ and width-1 boundary frames $S_n = B_n \setminus B_{n-1}$.
- `Papers.arxiv_2211_07140.not_vadd_frameFinset_subset`: for $i \ne j$ ($i, j \ge 1$), $S_i$
  contains no translate of $S_j$.
- `Papers.arxiv_2211_07140.eq_zero_of_vadd_frameFinset_subset`: for $i \ge 1$, $u +ᵥ S_i
  \subseteq S_i$ implies $u = 0$.
- `Papers.arxiv_2211_07140.exists_add_mem_frameFinset`: for $d \ge 2$, $1 \le i \le 2k$, and
  $s \in S_k$, $(s + S_i) \cap S_k \ne \emptyset$.
- `Papers.arxiv_2211_07140.boxFinset_isFundamentalDomain`: $B_m$ is a fundamental domain for
  $(2m + 1)\mathbb{Z}^d$.
- `Papers.arxiv_2211_07140.vadd_frameFinset_subset_or_disjoint`: in dimension $d \ge 2$, a
  translate $w +ᵥ S_i$ cannot straddle components separated by $\ell^\infty$-distance $\ge 2$.

## Source correspondence

- `reduction_paper.tex` (`arXiv:2211.07140`):
  - Lines 237–245: `boxFinset`, `frameFinset`, `not_vadd_frameFinset_subset`.

## Formalization Notes

None.
-/

@[expose] public section

open Function Set
open scoped Pointwise

namespace Papers.arxiv_2211_07140

/-! ### Centered Boxes and Frames in $\mathbb{Z}^d$ -/

section BoxesAndFrames

/-- Centered hypercube $B_n = \{-n, \dots, n\}^d \subset \mathbb{Z}^d$. -/
def boxFinset (d n : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d ↦ (Finset.range (2 * n + 1)).image fun k : ℕ ↦ (k : ℤ) - (n : ℤ)

@[simp, grind =]
theorem mem_boxFinset_iff {d n : ℕ} {x : Fin d → ℤ} :
    x ∈ boxFinset d n ↔ ∀ α : Fin d, -(n : ℤ) ≤ x α ∧ x α ≤ (n : ℤ) := by
  simp only [boxFinset, Fintype.mem_piFinset, Finset.mem_image, Finset.mem_range]
  refine ⟨fun h α ↦ ?_, fun h α ↦ ?_⟩
  · obtain ⟨k, hk, hkx⟩ := h α
    omega
  · obtain ⟨h1, h2⟩ := h α
    refine ⟨(x α + (n : ℤ)).toNat, ?_, ?_⟩
    · have : 0 ≤ x α + (n : ℤ) := by omega
      omega
    · have : 0 ≤ x α + (n : ℤ) := by omega
      omega

theorem zero_mem_boxFinset (d n : ℕ) : (0 : Fin d → ℤ) ∈ boxFinset d n := by
  rw [mem_boxFinset_iff]; intro _; simp

theorem boxFinset_mono {d m n : ℕ} (hmn : m ≤ n) : boxFinset d m ⊆ boxFinset d n := by
  intro x hx
  rw [mem_boxFinset_iff] at hx ⊢
  intro α
  have hα := hx α
  omega

/-- Width-1 frame $S_n = B_n \setminus B_{n-1}$ for $n \ge 1$. -/
def frameFinset (d n : ℕ) : Finset (Fin d → ℤ) :=
  boxFinset d n \ boxFinset d (n - 1)

theorem frameFinset_subset_boxFinset (d n : ℕ) : frameFinset d n ⊆ boxFinset d n :=
  Finset.sdiff_subset

theorem mem_frameFinset_iff {d n : ℕ} (hn : 1 ≤ n) {x : Fin d → ℤ} :
    x ∈ frameFinset d n ↔
      (∀ α : Fin d, -(n : ℤ) ≤ x α ∧ x α ≤ (n : ℤ)) ∧
      ∃ α : Fin d, x α = (n : ℤ) ∨ x α = -(n : ℤ) := by
  simp only [frameFinset, Finset.mem_sdiff, mem_boxFinset_iff, not_forall, not_and_or, not_le]
  refine ⟨fun ⟨h1, α, h2⟩ ↦ ⟨h1, α, ?_⟩, fun ⟨h1, α, h2⟩ ↦ ⟨h1, α, ?_⟩⟩
  · have hle := h1 α
    rcases h2 with h2 | h2 <;> omega
  · rcases h2 with h2 | h2 <;> omega

theorem zero_notMem_frameFinset {d n : ℕ} (hn : 1 ≤ n) : (0 : Fin d → ℤ) ∉ frameFinset d n := by
  rw [mem_frameFinset_iff hn]
  rintro ⟨_, α, hα⟩
  simp at hα
  omega

theorem neg_mem_frameFinset {d n : ℕ} {x : Fin d → ℤ} (hx : x ∈ frameFinset d n) :
    -x ∈ frameFinset d n := by
  simp only [frameFinset, Finset.mem_sdiff, mem_boxFinset_iff, Pi.neg_apply] at hx ⊢
  refine ⟨fun α ↦ ?_, fun h ↦ hx.2 fun α ↦ ?_⟩
  · have := hx.1 α; omega
  · have := h α; omega

theorem single_mem_frameFinset {d n : ℕ} (hn : 1 ≤ n) (α : Fin d) (c : ℤ)
    (hc : c = (n : ℤ) ∨ c = -(n : ℤ)) :
    Pi.single α c ∈ frameFinset d n := by
  rw [mem_frameFinset_iff hn]
  refine ⟨fun β ↦ ?_, α, by simp [hc]⟩
  by_cases hβα : β = α
  · subst hβα; simp only [Pi.single_eq_same]; rcases hc with rfl | rfl <;> omega
  · simp [Pi.single_eq_of_ne hβα]

/-- For $i \ne j$ with $i, j \ge 1$ and $d \ge 1$, the frame $S_i$ contains no translated copy of
$S_j$. -/
theorem not_vadd_frameFinset_subset {d i j : ℕ} [hne : Nonempty (Fin d)] (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hij : i ≠ j) (u : Fin d → ℤ) :
    ¬ ((u +ᵥ (frameFinset d j : Set (Fin d → ℤ))) ⊆ (frameFinset d i : Set (Fin d → ℤ))) := by
  intro hsub
  let α₀ : Fin d := Classical.choice hne
  have hcoord : ∀ α : Fin d, -(i : ℤ) + (j : ℤ) ≤ u α ∧ u α ≤ (i : ℤ) - (j : ℤ) := by
    intro α
    have hp : u +ᵥ Pi.single α (j : ℤ) ∈ (frameFinset d i : Set (Fin d → ℤ)) :=
      hsub ⟨Pi.single α (j : ℤ), single_mem_frameFinset hj α j (Or.inl rfl), rfl⟩
    have hm : u +ᵥ Pi.single α (-(j : ℤ)) ∈ (frameFinset d i : Set (Fin d → ℤ)) :=
      hsub ⟨Pi.single α (-(j : ℤ)), single_mem_frameFinset hj α (-(j : ℤ)) (Or.inr rfl), rfl⟩
    rw [Finset.mem_coe, mem_frameFinset_iff hi] at hp hm
    have hpα := hp.1 α
    have hmα := hm.1 α
    simp only [vadd_eq_add, Pi.add_apply, Pi.single_eq_same] at hpα hmα
    omega
  have hjlt : j < i := by
    have hle := hcoord α₀
    omega
  let σ : ℤ := if 0 ≤ u α₀ then -(j : ℤ) else (j : ℤ)
  have hσ : σ = (j : ℤ) ∨ σ = -(j : ℤ) := by dsimp [σ]; split_ifs <;> simp
  let y : Fin d → ℤ := Pi.single α₀ σ
  have hy : y ∈ frameFinset d j := single_mem_frameFinset hj α₀ σ hσ
  have huy : u +ᵥ y ∈ (frameFinset d i : Set (Fin d → ℤ)) := hsub ⟨y, hy, rfl⟩
  rw [Finset.mem_coe, mem_frameFinset_iff hi] at huy
  obtain ⟨_, β, hβ⟩ := huy
  by_cases hβα : β = α₀
  · subst hβα
    have hc0 := hcoord α₀
    simp only [vadd_eq_add, Pi.add_apply, y, Pi.single_eq_same, σ] at hβ
    split_ifs at hβ <;> omega
  · have hcβ := hcoord β
    simp only [vadd_eq_add, Pi.add_apply, y, Pi.single_eq_of_ne hβα] at hβ
    omega

/-- Equal frames admit only the zero translation: if $u +ᵥ S_i \subseteq S_i$ ($i \ge 1$),
then $u = 0$. -/
theorem eq_zero_of_vadd_frameFinset_subset {d i : ℕ} (hi : 1 ≤ i) {u : Fin d → ℤ}
    (hsub : (u +ᵥ (frameFinset d i : Set (Fin d → ℤ))) ⊆ (frameFinset d i : Set (Fin d → ℤ))) :
    u = 0 := by
  ext α
  have hp : u +ᵥ Pi.single α (i : ℤ) ∈ (frameFinset d i : Set (Fin d → ℤ)) :=
    hsub ⟨Pi.single α (i : ℤ), single_mem_frameFinset hi α i (Or.inl rfl), rfl⟩
  have hm : u +ᵥ Pi.single α (-(i : ℤ)) ∈ (frameFinset d i : Set (Fin d → ℤ)) :=
    hsub ⟨Pi.single α (-(i : ℤ)), single_mem_frameFinset hi α (-(i : ℤ)) (Or.inr rfl), rfl⟩
  rw [Finset.mem_coe, mem_frameFinset_iff hi] at hp hm
  have hpα := hp.1 α
  have hmα := hm.1 α
  simp only [vadd_eq_add, Pi.add_apply, Pi.single_eq_same] at hpα hmα
  simp only [Pi.zero_apply]
  omega

/-- In dimension $d \ge 2$, for any $1 \le i \le 2k$ and $s \in S_k$, there exists $y \in S_i$
with $s + y \in S_k$. -/
theorem exists_add_mem_frameFinset {d i k : ℕ} (hd : 2 ≤ d) (hi1 : 1 ≤ i) (hi2 : i ≤ 2 * k)
    {s : Fin d → ℤ} (hs : s ∈ frameFinset d k) :
    ∃ y ∈ frameFinset d i, s + y ∈ frameFinset d k := by
  have hk1 : 1 ≤ k := by omega
  rw [mem_frameFinset_iff hk1] at hs
  obtain ⟨hs_le, α₀, hα₀⟩ := hs
  let β₀ : Fin d := ⟨0, by omega⟩
  let β₁ : Fin d := ⟨1, by omega⟩
  let α₁ : Fin d := if α₀ = β₀ then β₁ else β₀
  have hα₁_ne : α₁ ≠ α₀ := by
    dsimp [α₁]; split_ifs with h
    · intro heq; rw [h] at heq; simp [β₀, β₁, Fin.ext_iff] at heq
    · exact Ne.symm h
  by_cases hik : i ≤ k
  · let σ : ℤ := if 0 ≤ s α₁ then -(i : ℤ) else (i : ℤ)
    have hσ : σ = (i : ℤ) ∨ σ = -(i : ℤ) := by dsimp [σ]; split_ifs <;> simp
    refine ⟨Pi.single α₁ σ, single_mem_frameFinset hi1 α₁ σ hσ, ?_⟩
    rw [mem_frameFinset_iff hk1]
    refine ⟨fun β ↦ ?_, α₀, ?_⟩
    · by_cases hβ : β = α₁
      · subst hβ
        have hsβ := hs_le α₁
        simp only [Pi.add_apply, Pi.single_eq_same, σ]
        split_ifs <;> omega
      · simp only [Pi.add_apply, Pi.single_eq_of_ne hβ, add_zero]
        exact hs_le β
    · simp only [Pi.add_apply, Pi.single_eq_of_ne hα₁_ne.symm, add_zero]
      exact hα₀
  · let c₀ : ℤ := if 0 ≤ s α₀ then -(i : ℤ) else (i : ℤ)
    have hc₀ : c₀ = (i : ℤ) ∨ c₀ = -(i : ℤ) := by dsimp [c₀]; split_ifs <;> simp
    by_cases hother : ∃ β : Fin d, β ≠ α₀ ∧ (s β = (k : ℤ) ∨ s β = -(k : ℤ))
    · obtain ⟨γ₀, hγ₀_ne, hγ₀⟩ := hother
      refine ⟨Pi.single α₀ c₀, single_mem_frameFinset hi1 α₀ c₀ hc₀, ?_⟩
      rw [mem_frameFinset_iff hk1]
      refine ⟨fun β ↦ ?_, γ₀, ?_⟩
      · by_cases hβ : β = α₀
        · subst hβ
          simp only [Pi.add_apply, Pi.single_eq_same, c₀]
          rcases hα₀ with hα₀ | hα₀ <;> split_ifs <;> omega
        · simp only [Pi.add_apply, Pi.single_eq_of_ne hβ, add_zero]
          exact hs_le β
      · simp only [Pi.add_apply, Pi.single_eq_of_ne hγ₀_ne, add_zero]
        exact hγ₀
    · push Not at hother
      have hsα₁_lt : -(k : ℤ) < s α₁ ∧ s α₁ < (k : ℤ) := by
        have h1 := hs_le α₁
        have h2 := hother α₁ hα₁_ne
        omega
      let c₁ : ℤ := if 0 ≤ s α₁ then (k : ℤ) - s α₁ else -(k : ℤ) - s α₁
      let y : Fin d → ℤ := Pi.single α₀ c₀ + Pi.single α₁ c₁
      have hy : y ∈ frameFinset d i := by
        rw [mem_frameFinset_iff hi1]
        refine ⟨fun β ↦ ?_, α₀, ?_⟩
        · by_cases hβ0 : β = α₀
          · subst hβ0
            simp only [y, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hα₁_ne.symm,
              add_zero, c₀]
            split_ifs <;> omega
          · by_cases hβ1 : β = α₁
            · subst hβ1
              simp only [y, Pi.add_apply, Pi.single_eq_of_ne hβ0, zero_add,
                Pi.single_eq_same, c₁]
              split_ifs <;> omega
            · simp [y, Pi.single_eq_of_ne hβ0, Pi.single_eq_of_ne hβ1]
        · simp only [y, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hα₁_ne.symm,
            add_zero, c₀]
          exact hc₀
      refine ⟨y, hy, ?_⟩
      rw [mem_frameFinset_iff hk1]
      refine ⟨fun β ↦ ?_, α₁, ?_⟩
      · by_cases hβ0 : β = α₀
        · subst hβ0
          simp only [y, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hα₁_ne.symm,
            add_zero, c₀]
          rcases hα₀ with hα₀ | hα₀ <;> split_ifs <;> omega
        · by_cases hβ1 : β = α₁
          · subst hβ1
            simp only [y, Pi.add_apply, Pi.single_eq_of_ne hβ0, zero_add,
              Pi.single_eq_same, c₁]
            split_ifs <;> omega
          · simp only [y, Pi.add_apply, Pi.single_eq_of_ne hβ0, Pi.single_eq_of_ne hβ1, add_zero]
            exact hs_le β
      · simp only [y, Pi.add_apply, Pi.single_eq_of_ne hα₁_ne, zero_add,
          Pi.single_eq_same, c₁]
        split_ifs <;> omega

/-- Centered box $B_m = \{-m, \dots, m\}^d$ is a fundamental domain for $(2m + 1)\mathbb{Z}^d$. -/
theorem boxFinset_isFundamentalDomain (d m : ℕ) :
    IsFundamentalDomain (boxFinset d m : Set (Fin d → ℤ)) (scaleSubgroup (2 * m + 1) ⊤) := by
  rw [isFundamentalDomain_def, isDirectSum_iff]
  let N : ℕ := 2 * m + 1
  have hN : (0 : ℤ) < N := by dsimp [N]; omega
  refine ⟨fun _ _ _ _ ↦ Set.mem_univ _, ?_, ?_⟩
  · rintro b₁ hb₁ _ ⟨x₁, _, rfl⟩ b₂ hb₂ _ ⟨x₂, _, rfl⟩ heq
    rw [Finset.mem_coe, mem_boxFinset_iff] at hb₁ hb₂
    have hbeq : b₁ = b₂ := by
      ext α
      have hα := congrFun heq α
      simp only [Pi.add_apply, nsmulAddMonoidHom_apply, Pi.smul_apply, nsmul_eq_mul,
        Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hα
      have hb1α := hb₁ α
      have hb2α := hb₂ α
      have hdiff : b₁ α - b₂ α = (N : ℤ) * (x₂ α - x₁ α) := by
        dsimp [N]; linarith
      have hlt : |b₁ α - b₂ α| < (N : ℤ) := by
        rw [abs_lt]
        dsimp [N]; omega
      rw [hdiff, abs_mul, abs_of_pos hN] at hlt
      have hx0 : |x₂ α - x₁ α| = 0 := by nlinarith [abs_nonneg (x₂ α - x₁ α)]
      have hsub0 : x₂ α - x₁ α = 0 := abs_eq_zero.mp hx0
      rw [hsub0, mul_zero] at hdiff
      linarith
    subst hbeq
    exact ⟨rfl, add_left_cancel heq⟩
  · intro g _
    let q : Fin d → ℤ := fun α ↦ (g α + m) / (N : ℤ)
    let r : Fin d → ℤ := fun α ↦ (g α + m) % (N : ℤ) - m
    refine ⟨r, ?_, N • q, ⟨q, trivial, rfl⟩, ?_⟩
    · rw [Finset.mem_coe, mem_boxFinset_iff]
      intro α
      have hmod_nonneg : 0 ≤ (g α + m) % (N : ℤ) := Int.emod_nonneg _ hN.ne'
      have hmod_lt : (g α + m) % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos _ hN
      dsimp [r, N] at hmod_nonneg hmod_lt ⊢
      omega
    · ext α
      simp only [r, q, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
      have hdiv := Int.emod_add_mul_ediv (g α + m) (N : ℤ)
      linarith

end BoxesAndFrames

/-! ### $\ell^\infty$-Step Connectedness of Frames in Dimension $d \ge 2$ -/

section FrameConnectedness

/-- Inductive $\ell^\infty$-step connectedness within a subset $S \subseteq \mathbb{Z}^d$. -/
private inductive FrameStepConn {d : ℕ} (S : Set (Fin d → ℤ)) (x : Fin d → ℤ) :
    (Fin d → ℤ) → Prop
  | refl (hx : x ∈ S) : FrameStepConn S x x
  | step {y z : Fin d → ℤ} (hxy : FrameStepConn S x y) (hz : z ∈ S)
      (hstep : ∀ α : Fin d, -1 ≤ z α - y α ∧ z α - y α ≤ 1) : FrameStepConn S x z

private theorem FrameStepConn.symm {d : ℕ} {S : Set (Fin d → ℤ)} {x y : Fin d → ℤ}
    (h : FrameStepConn S x y) : FrameStepConn S y x := by
  induction h with
  | refl hx => exact .refl hx
  | @step y z hxy hz hstep ih =>
    have hy : y ∈ S := by
      cases hxy with
      | refl hx => exact hx
      | step _ hy' _ => exact hy'
    have htrans : ∀ {a b c : Fin d → ℤ}, FrameStepConn S a b → FrameStepConn S b c →
        FrameStepConn S a c := by
      intro a b c hab hbc
      induction hbc with
      | refl _ => exact hab
      | step _ hz' hst' ih' => exact .step ih' hz' hst'
    exact htrans (.step (.refl hz) hy fun α ↦ by have := hstep α; omega) ih

private theorem FrameStepConn.trans {d : ℕ} {S : Set (Fin d → ℤ)} {x y z : Fin d → ℤ}
    (hxy : FrameStepConn S x y) (hyz : FrameStepConn S y z) : FrameStepConn S x z := by
  induction hyz with
  | refl _ => exact hxy
  | step _ hw hst ih => exact .step ih hw hst

private theorem FrameStepConn.mem_iff_of_separated {d : ℕ} {S A : Set (Fin d → ℤ)}
    (hsep : ∀ a ∈ A, ∀ b ∈ S \ A, ∃ α : Fin d, 2 ≤ a α - b α ∨ 2 ≤ b α - a α)
    {x y : Fin d → ℤ} (hxy : FrameStepConn S x y) :
    x ∈ A ↔ y ∈ A := by
  induction hxy with
  | refl _ => rfl
  | @step u v hxu hv hstep ih =>
    have hu : u ∈ S := by
      cases hxu with
      | refl hx => exact hx
      | step _ hu' _ => exact hu'
    rw [ih]
    constructor
    · intro huA
      by_contra hvA
      obtain ⟨α, hα⟩ := hsep u huA v ⟨hv, hvA⟩
      have hst := hstep α
      omega
    · intro hvA
      by_contra huA
      obtain ⟨α, hα⟩ := hsep v hvA u ⟨hu, huA⟩
      have hst := hstep α
      omega

private theorem frameStepConn_line_coord {d i : ℕ} (hi : 1 ≤ i) (α₀ β : Fin d) (hβα : β ≠ α₀)
    (c₀ : ℤ) (hc₀ : c₀ = (i : ℤ) ∨ c₀ = -(i : ℤ)) (y : Fin d → ℤ)
    (hy : ∀ γ : Fin d, -(i : ℤ) ≤ y γ ∧ y γ ≤ (i : ℤ)) (hyα₀ : y α₀ = c₀) :
    ∀ k : ℕ, -(k : ℤ) ≤ y β ∧ y β ≤ (k : ℤ) →
      FrameStepConn (frameFinset d i : Set (Fin d → ℤ)) y (Function.update y β 0) := by
  intro k
  induction k generalizing y with
  | zero =>
    intro hk
    have hyβ : y β = 0 := by omega
    have hupd : Function.update y β 0 = y := by
      ext γ; by_cases h : γ = β <;> simp [h, hyβ]
    rw [hupd]
    refine .refl ?_
    rw [Finset.mem_coe, mem_frameFinset_iff hi]
    exact ⟨hy, α₀, by rw [hyα₀]; exact hc₀⟩
  | succ k ih =>
    intro hk
    by_cases hyβ0 : y β = 0
    · have hupd : Function.update y β 0 = y := by
        ext γ; by_cases h : γ = β <;> simp [h, hyβ0]
      rw [hupd]
      refine .refl ?_
      rw [Finset.mem_coe, mem_frameFinset_iff hi]
      exact ⟨hy, α₀, by rw [hyα₀]; exact hc₀⟩
    · let stepVal : ℤ := if 0 < y β then y β - 1 else y β + 1
      let y' : Fin d → ℤ := Function.update y β stepVal
      have hy'_mem : y' ∈ (frameFinset d i : Set (Fin d → ℤ)) := by
        rw [Finset.mem_coe, mem_frameFinset_iff hi]
        refine ⟨fun γ ↦ ?_, α₀, ?_⟩
        · by_cases hγ : γ = β
          · subst hγ
            have hyβ := hy γ
            simp only [y', Function.update_self, stepVal]
            split_ifs <;> omega
          · simp only [y', Function.update_of_ne hγ]
            exact hy γ
        · simp only [y', Function.update_of_ne hβα.symm, hyα₀, hc₀]
      have hstep : ∀ γ : Fin d, -1 ≤ y' γ - y γ ∧ y' γ - y γ ≤ 1 := by
        intro γ
        by_cases hγ : γ = β
        · subst hγ
          simp only [y', Function.update_self, stepVal]
          split_ifs <;> omega
        · simp [y', Function.update_of_ne hγ]
      have hy'_α₀ : y' α₀ = c₀ := by simp [y', Function.update_of_ne hβα.symm, hyα₀]
      have hy'_le : ∀ γ : Fin d, -(i : ℤ) ≤ y' γ ∧ y' γ ≤ (i : ℤ) := by
        rw [Finset.mem_coe, mem_frameFinset_iff hi] at hy'_mem
        exact hy'_mem.1
      have hy'_β_le : -(k : ℤ) ≤ y' β ∧ y' β ≤ (k : ℤ) := by
        simp only [y', Function.update_self, stepVal]
        split_ifs <;> omega
      have hupd_eq : Function.update y' β 0 = Function.update y β 0 := by
        ext γ; by_cases hγ : γ = β <;> simp [y', hγ]
      have hy_mem : y ∈ (frameFinset d i : Set (Fin d → ℤ)) := by
        rw [Finset.mem_coe, mem_frameFinset_iff hi]
        exact ⟨hy, α₀, by rw [hyα₀]; exact hc₀⟩
      exact .trans (.step (.refl hy_mem) hy'_mem hstep)
        (hupd_eq ▸ ih y' hy'_le hy'_α₀ hy'_β_le)

private theorem frameStepConn_to_single {d i : ℕ} (hi : 1 ≤ i) {x : Fin d → ℤ}
    (hx : x ∈ (frameFinset d i : Set (Fin d → ℤ))) :
    ∃ (α₀ : Fin d) (c₀ : ℤ), (c₀ = (i : ℤ) ∨ c₀ = -(i : ℤ)) ∧
      FrameStepConn (frameFinset d i : Set (Fin d → ℤ)) x (Pi.single α₀ c₀) := by
  rw [Finset.mem_coe, mem_frameFinset_iff hi] at hx
  obtain ⟨hx_le, α₀, hα₀⟩ := hx
  refine ⟨α₀, x α₀, hα₀, ?_⟩
  suffices hzero : ∀ (s : Finset (Fin d)), α₀ ∉ s →
      ∀ (y : Fin d → ℤ), (∀ γ, -(i : ℤ) ≤ y γ ∧ y γ ≤ (i : ℤ)) → y α₀ = x α₀ →
        (∀ γ ∉ s, γ ≠ α₀ → y γ = 0) →
        FrameStepConn (frameFinset d i : Set (Fin d → ℤ)) y (Pi.single α₀ (x α₀)) from
    hzero (Finset.univ.erase α₀) (Finset.notMem_erase α₀ _) x hx_le rfl
      (fun γ hγ hne ↦ absurd (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ γ⟩) hγ)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _ y _ hyα₀ hy0
    have heq : y = Pi.single α₀ (x α₀) := by
      ext γ
      by_cases hγ : γ = α₀
      · subst hγ; simp [hyα₀]
      · simp [Pi.single_eq_of_ne hγ, hy0 γ (Finset.notMem_empty γ) hγ]
    rw [heq]
    exact .refl (single_mem_frameFinset hi α₀ (x α₀) hα₀)
  | @insert β s' hβs ih =>
    intro hαs y hy_le hyα₀ hy0
    have hβα₀ : β ≠ α₀ := fun h ↦ hαs (h ▸ Finset.mem_insert_self β s')
    have hαs' : α₀ ∉ s' := fun h ↦ hαs (Finset.mem_insert_of_mem h)
    have hstep1 := frameStepConn_line_coord hi α₀ β hβα₀ (x α₀) hα₀ y hy_le hyα₀ i (hy_le β)
    let y' := Function.update y β 0
    have hy'_le : ∀ γ, -(i : ℤ) ≤ y' γ ∧ y' γ ≤ (i : ℤ) := by
      intro γ; by_cases hγ : γ = β
      · subst hγ; simp [y']
      · simp [y', Function.update_of_ne hγ, hy_le γ]
    have hy'_α₀ : y' α₀ = x α₀ := by simp [y', Function.update_of_ne hβα₀.symm, hyα₀]
    have hy'_0 : ∀ γ ∉ s', γ ≠ α₀ → y' γ = 0 := by
      intro γ hγ hne
      by_cases hγβ : γ = β
      · simp [y', hγβ]
      · simp [y', Function.update_of_ne hγβ,
          hy0 γ (fun h ↦ hγ ((Finset.mem_insert.mp h).resolve_left hγβ)) hne]
    exact .trans hstep1 (ih hαs' y' hy'_le hy'_α₀ hy'_0)

private theorem frameStepConn_single_corner {d i : ℕ} (hi : 1 ≤ i) (α₀ α₁ : Fin d) (hα : α₁ ≠ α₀)
    (c₀ c₁ : ℤ) (hc₀ : c₀ = (i : ℤ) ∨ c₀ = -(i : ℤ)) (hc₁ : c₁ = (i : ℤ) ∨ c₁ = -(i : ℤ)) :
    FrameStepConn (frameFinset d i : Set (Fin d → ℤ))
      (Pi.single α₀ c₀) (Pi.single α₀ c₀ + Pi.single α₁ c₁) := by
  let corner : Fin d → ℤ := Pi.single α₀ c₀ + Pi.single α₁ c₁
  have hcorner_le : ∀ γ, -(i : ℤ) ≤ corner γ ∧ corner γ ≤ (i : ℤ) := by
    intro γ
    by_cases h0 : γ = α₀
    · subst h0; simp only [corner, Pi.add_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne hα.symm, add_zero]; rcases hc₀ with rfl | rfl <;> omega
    · by_cases h1 : γ = α₁
      · subst h1; simp only [corner, Pi.add_apply, Pi.single_eq_of_ne hα, zero_add,
          Pi.single_eq_same]; rcases hc₁ with rfl | rfl <;> omega
      · simp [corner, Pi.single_eq_of_ne h0, Pi.single_eq_of_ne h1]
  have hcorner_α₀ : corner α₀ = c₀ := by
    simp [corner, Pi.single_eq_of_ne hα.symm]
  have hupd : Function.update corner α₁ 0 = Pi.single α₀ c₀ := by
    ext γ
    by_cases h1 : γ = α₁
    · subst h1; simp [corner, Pi.single_eq_of_ne hα]
    · simp [corner, Function.update_of_ne h1, Pi.single_eq_of_ne h1]
  have h := frameStepConn_line_coord hi α₀ α₁ hα c₀ hc₀ corner hcorner_le hcorner_α₀ i
    (hcorner_le α₁)
  rw [hupd] at h
  exact h.symm

/-- In dimension $d \ge 2$, any two points of $S_i$ ($i \ge 1$) are connected by $\ell^\infty$-steps
of size $\le 1$ inside $S_i$. -/
private theorem frameStepConn_all {d i : ℕ} (hd : 2 ≤ d) (hi : 1 ≤ i) {x y : Fin d → ℤ}
    (hx : x ∈ (frameFinset d i : Set (Fin d → ℤ)))
    (hy : y ∈ (frameFinset d i : Set (Fin d → ℤ))) :
    FrameStepConn (frameFinset d i : Set (Fin d → ℤ)) x y := by
  obtain ⟨αx, cx, hcx, hconnx⟩ := frameStepConn_to_single hi hx
  obtain ⟨αy, cy, hcy, hconny⟩ := frameStepConn_to_single hi hy
  let β₀ : Fin d := ⟨0, by omega⟩
  let β₁ : Fin d := ⟨1, by omega⟩
  have hβ : β₁ ≠ β₀ := fun h ↦ by simp [β₀, β₁, Fin.ext_iff] at h
  have single_to_base : ∀ (α : Fin d) (c : ℤ), (c = (i : ℤ) ∨ c = -(i : ℤ)) →
      FrameStepConn (frameFinset d i : Set (Fin d → ℤ)) (Pi.single α c) (Pi.single β₀ i) := by
    intro α c hc
    by_cases hα0 : α = β₀
    · subst hα0
      have h1 := frameStepConn_single_corner hi β₀ β₁ hβ c i hc (Or.inl rfl)
      have h2 := frameStepConn_single_corner hi β₁ β₀ hβ.symm i c (Or.inl rfl) hc
      rw [add_comm] at h2
      have h3 := frameStepConn_single_corner hi β₁ β₀ hβ.symm i i (Or.inl rfl) (Or.inl rfl)
      have h4 := frameStepConn_single_corner hi β₀ β₁ hβ i i (Or.inl rfl) (Or.inl rfl)
      rw [add_comm] at h4
      exact .trans h1 (.trans h2.symm (.trans h3 h4.symm))
    · have hne : β₀ ≠ α := fun h ↦ hα0 h.symm
      have h1 := frameStepConn_single_corner hi α β₀ hne c i hc (Or.inl rfl)
      have h2 := frameStepConn_single_corner hi β₀ α hα0 i c (Or.inl rfl) hc
      rw [add_comm] at h2
      exact .trans h1 h2.symm
  exact .trans hconnx (.trans (single_to_base αx cx hcx)
    (.trans (single_to_base αy cy hcy).symm hconny.symm))

/-- Translate version of `frameStepConn_all`: if $w +ᵥ S_i \subseteq U$ ($d \ge 2, i \ge 1$) and
$A \subseteq U$ is separated from $U \setminus A$ by $\ell^\infty$-distance $\ge 2$, then
$w +ᵥ S_i$ cannot straddle $A$ and $U \setminus A$. -/
theorem vadd_frameFinset_subset_or_disjoint {d i : ℕ} (hd : 2 ≤ d) (hi : 1 ≤ i)
    {U A : Set (Fin d → ℤ)}
    (hsep : ∀ a ∈ A, ∀ b ∈ U \ A, ∃ α : Fin d, 2 ≤ a α - b α ∨ 2 ≤ b α - a α)
    {w : Fin d → ℤ} (hsub : (w +ᵥ (frameFinset d i : Set (Fin d → ℤ))) ⊆ U) :
    (w +ᵥ (frameFinset d i : Set (Fin d → ℤ))) ⊆ A ∨
      Disjoint (w +ᵥ (frameFinset d i : Set (Fin d → ℤ))) A := by
  let S' : Set (Fin d → ℤ) := w +ᵥ (frameFinset d i : Set (Fin d → ℤ))
  have hsep' : ∀ a ∈ A ∩ S', ∀ b ∈ S' \ (A ∩ S'),
      ∃ α : Fin d, 2 ≤ a α - b α ∨ 2 ≤ b α - a α := by
    rintro a ⟨haA, _⟩ b ⟨hbS, hbAS⟩
    have hbnotA : b ∉ A := fun hbA ↦ hbAS ⟨hbA, hbS⟩
    exact hsep a haA b ⟨hsub hbS, hbnotA⟩
  have hconn' : ∀ {x y : Fin d → ℤ}, x ∈ S' → y ∈ S' → FrameStepConn S' x y := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    have hxy := frameStepConn_all hd hi hx hy
    induction hxy with
    | refl hx₀ => exact .refl ⟨_, hx₀, rfl⟩
    | @step u v hxu hv₀ hst ih =>
      have hu₀ : u ∈ (frameFinset d i : Set (Fin d → ℤ)) := by
        cases hxu with
        | refl hx₀ => exact hx₀
        | step _ hu' _ => exact hu'
      refine .step (ih hu₀) ⟨v, hv₀, rfl⟩ fun α ↦ ?_
      simp only [vadd_eq_add, Pi.add_apply, add_sub_add_left_eq_sub]
      exact hst α
  by_cases hex : ∃ x ∈ S', x ∈ A
  · obtain ⟨x₀, hx₀S, hx₀A⟩ := hex
    left
    intro y hyS
    exact ((FrameStepConn.mem_iff_of_separated hsep' (hconn' hx₀S hyS)).mp ⟨hx₀A, hx₀S⟩).1
  · push Not at hex
    right
    rw [Set.disjoint_left]
    intro x hxS hxA
    exact hex x hxS hxA

end FrameConnectedness

end Papers.arxiv_2211_07140
