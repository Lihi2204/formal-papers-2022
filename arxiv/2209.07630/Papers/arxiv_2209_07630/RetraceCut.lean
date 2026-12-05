module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Freedman, Michael Starbird,
   "Shrinking Without Doing Much At All", arXiv:2209.07630 (v2),
   https://arxiv.org/abs/2209.07630, DOI: https://doi.org/10.2140/agt.2025.25.2099. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_07630.Defs

import Papers.arxiv_2209_07630.TangentCircles
import Papers.arxiv_2209_07630.RetraceWiggle
import Mathlib.MeasureTheory.Measure.Real

/-!
# `[A, ε-W]` Retrace-Shrinking Finite Cuts via Northwest-Quadrant Bullseye Grafting

This module constructs the finite prefix cut `[A, ε-W]` retrace-shrinking step from the proof of
Theorem 1 in Michael Freedman and Michael Starbird, *Shrinking Without Doing Much At All*
(`Shrinking_Without_Doing_Much.tex`, `arXiv:2209.07630v2`):

Given any node `τ` in a `BingTree` `T₀` with domain width `< 1 + εL` and a split point
`t ∈ [c τ, d τ]` separating a positive-length retrace interval from a remainder whose image has
Lebesgue length `< εw`, grafting a northwest-quadrant bullseye subtree below `τ` produces a modified
`BingTree` `T` agreeing with `T₀` off descendants of `τ` and a finite prefix cut `S` of proper
descendants of `τ` on which:
1. every domain width stays `< 1 + εL`;
2. every intermediate clasp displacement at string length `μ.length` stays `< ε μ.length`;
3. every leaf `τ' ∈ S` admits a new split `t' ∈ [c τ', d τ']` shrinking the retrace domain width
   strictly below `2 / 3` of its previous value while keeping the remainder's image length `< εw`.

## Main declarations

- `BingTree.exists_retrace_shrinking_cut_left`: finite-cut `[A, ε-W]` retrace-shrinking step for
  left retrace intervals `[c τ, t]`.
- `BingTree.exists_retrace_shrinking_cut_right`: finite-cut `[A, ε-W]` retrace-shrinking step for
  right retrace intervals `[t, d τ]`.
- `BingTree.exists_retrace_shrinking_cut`: unified `[A, ε-W]` retrace-shrinking cut theorem
  combining both left and right retrace configurations.

## Source correspondence

`Shrinking_Without_Doing_Much.tex`:

- `[A, ε-W]` retrace-shrinking step in the proof of Theorem 1 (lines 262--311):
  `BingTree.exists_retrace_shrinking_cut_left`, `BingTree.exists_retrace_shrinking_cut_right`,
  `BingTree.exists_retrace_shrinking_cut`.
-/

public section

namespace Papers.arxiv_2209_07630

namespace BingTree

/-! ### Prefix-Preserving Grafting Helpers -/

private lemma eq_at_node_of_strict_prefix_clasps_eq {T₁ T₂ : BingTree} {τ : List Bool}
    (h : ∀ μ : List Bool, μ <+: τ → μ ≠ τ → T₁.a μ = T₂.a μ ∧ T₁.b μ = T₂.b μ) :
    T₁.c τ = T₂.c τ ∧ T₁.d τ = T₂.d τ ∧ T₁.imageSet τ = T₂.imageSet τ := by
  have hfull : T₁.c τ = T₂.c τ ∧ T₁.d τ = T₂.d τ ∧
      ∀ (x₁ : Set.Icc (T₁.c τ) (T₁.d τ)) (x₂ : Set.Icc (T₂.c τ) (T₂.d τ)),
        (x₁ : ℝ) = (x₂ : ℝ) → (T₁.f τ x₁ : ℝ) = (T₂.f τ x₂ : ℝ) := by
    induction τ using List.reverseRecOn with
    | nil =>
        refine ⟨T₁.c_nil.trans T₂.c_nil.symm, T₁.d_nil.trans T₂.d_nil.symm, fun x₁ x₂ hxx ↦ ?_⟩
        rw [T₁.f_nil, T₂.f_nil, hxx]
    | append_singleton σ bit ih =>
        have hne : σ ≠ σ ++ [bit] := by
          intro heq
          have hl := congrArg List.length heq
          rw [List.length_append, List.length_singleton] at hl
          omega
        obtain ⟨haσ, hbσ⟩ := h σ ⟨[bit], rfl⟩ hne
        obtain ⟨hcσ, hdσ, hfσ⟩ := ih fun μ hμ _ ↦ h μ (hμ.trans ⟨[bit], rfl⟩) (by
          intro heq
          have hl := hμ.length_le
          rw [heq, List.length_append, List.length_singleton] at hl
          omega)
        cases bit with
        | false =>
            have hc' : T₁.c (σ ++ [false]) = T₂.c (σ ++ [false]) := by
              rw [T₁.c_snoc_false, T₂.c_snoc_false, hcσ, haσ]
            have hd' : T₁.d (σ ++ [false]) = T₂.d (σ ++ [false]) := by
              rw [T₁.d_snoc_false, T₂.d_snoc_false, hbσ]
            refine ⟨hc', hd', fun x₁ x₂ hxx ↦ ?_⟩
            have hx₁_lo : 2 * T₁.c σ - T₁.a σ ≤ (x₁ : ℝ) := T₁.c_snoc_false σ ▸ x₁.2.1
            have hx₁_hi : (x₁ : ℝ) ≤ T₁.b σ := T₁.d_snoc_false σ ▸ x₁.2.2
            rcases le_total (x₁ : ℝ) (T₁.c σ) with hle | hge
            · let y₁ : Set.Icc (T₁.c σ) (T₁.d σ) :=
                ⟨-(x₁ : ℝ) + 2 * T₁.c σ, by linarith, by linarith [T₁.a_le_d σ]⟩
              let y₂ : Set.Icc (T₂.c σ) (T₂.d σ) :=
                ⟨-(x₂ : ℝ) + 2 * T₂.c σ,
                  by rw [← hxx, ← hcσ]; exact y₁.2.1,
                  by rw [← hxx, ← hcσ, ← hdσ]; exact y₁.2.2⟩
              have hle₂ : (x₂ : ℝ) ≤ T₂.c σ := by rwa [← hxx, ← hcσ]
              exact (T₁.f_snoc_false_left σ x₁ y₁ hle rfl).trans
                ((hfσ y₁ y₂ (by dsimp [y₁, y₂]; rw [hxx, hcσ])).trans
                  (T₂.f_snoc_false_left σ x₂ y₂ hle₂ rfl).symm)
            · let y₁ : Set.Icc (T₁.c σ) (T₁.d σ) :=
                ⟨(x₁ : ℝ), hge, hx₁_hi.trans (T₁.b_le_d σ)⟩
              let y₂ : Set.Icc (T₂.c σ) (T₂.d σ) :=
                ⟨(x₂ : ℝ), by rw [← hxx, ← hcσ]; exact y₁.2.1,
                  by rw [← hxx, ← hdσ]; exact y₁.2.2⟩
              have hge₂ : T₂.c σ ≤ (x₂ : ℝ) := by rwa [← hcσ, ← hxx]
              exact (T₁.f_snoc_false_right σ x₁ y₁ hge rfl).trans
                ((hfσ y₁ y₂ hxx).trans (T₂.f_snoc_false_right σ x₂ y₂ hge₂ rfl).symm)
        | true =>
            have hc' : T₁.c (σ ++ [true]) = T₂.c (σ ++ [true]) := by
              rw [T₁.c_snoc_true, T₂.c_snoc_true, haσ]
            have hd' : T₁.d (σ ++ [true]) = T₂.d (σ ++ [true]) := by
              rw [T₁.d_snoc_true, T₂.d_snoc_true, hdσ, hbσ]
            refine ⟨hc', hd', fun x₁ x₂ hxx ↦ ?_⟩
            have hx₁_lo : T₁.a σ ≤ (x₁ : ℝ) := T₁.c_snoc_true σ ▸ x₁.2.1
            have hx₁_hi : (x₁ : ℝ) ≤ 2 * T₁.d σ - T₁.b σ := T₁.d_snoc_true σ ▸ x₁.2.2
            rcases le_total (x₁ : ℝ) (T₁.d σ) with hle | hge
            · let y₁ : Set.Icc (T₁.c σ) (T₁.d σ) :=
                ⟨(x₁ : ℝ), (T₁.c_le_a σ).trans hx₁_lo, hle⟩
              let y₂ : Set.Icc (T₂.c σ) (T₂.d σ) :=
                ⟨(x₂ : ℝ), by rw [← hxx, ← hcσ]; exact y₁.2.1,
                  by rw [← hxx, ← hdσ]; exact y₁.2.2⟩
              have hle₂ : (x₂ : ℝ) ≤ T₂.d σ := by rwa [← hxx, ← hdσ]
              exact (T₁.f_snoc_true_left σ x₁ y₁ hle rfl).trans
                ((hfσ y₁ y₂ hxx).trans (T₂.f_snoc_true_left σ x₂ y₂ hle₂ rfl).symm)
            · let y₁ : Set.Icc (T₁.c σ) (T₁.d σ) :=
                ⟨-(x₁ : ℝ) + 2 * T₁.d σ, by linarith [T₁.c_le_b σ], by linarith⟩
              let y₂ : Set.Icc (T₂.c σ) (T₂.d σ) :=
                ⟨-(x₂ : ℝ) + 2 * T₂.d σ,
                  by rw [← hxx, ← hcσ, ← hdσ]; exact y₁.2.1,
                  by rw [← hxx, ← hdσ]; exact y₁.2.2⟩
              have hge₂ : T₂.d σ ≤ (x₂ : ℝ) := by rwa [← hdσ, ← hxx]
              exact (T₁.f_snoc_true_right σ x₁ y₁ hge rfl).trans
                ((hfσ y₁ y₂ (by dsimp [y₁, y₂]; rw [hxx, hdσ])).trans
                  (T₂.f_snoc_true_right σ x₂ y₂ hge₂ rfl).symm)
  refine ⟨hfull.1, hfull.2.1, ?_⟩
  ext S y
  simp only [mem_imageSet_iff]
  constructor
  · rintro ⟨x₁, hxS, rfl⟩
    let x₂ : Set.Icc (T₂.c τ) (T₂.d τ) :=
      ⟨(x₁ : ℝ), hfull.1 ▸ x₁.2.1, hfull.2.1 ▸ x₁.2.2⟩
    exact ⟨x₂, hxS, (hfull.2.2 x₁ x₂ rfl).symm⟩
  · rintro ⟨x₂, hxS, rfl⟩
    let x₁ : Set.Icc (T₁.c τ) (T₁.d τ) :=
      ⟨(x₂ : ℝ), hfull.1.symm ▸ x₂.2.1, hfull.2.1.symm ▸ x₂.2.2⟩
    exact ⟨x₁, hxS, hfull.2.2 x₁ x₂ rfl⟩

/-! ### Local Northwest-Quadrant Bullseye Grafting Machine -/

private structure LocalNode where
  c : ℝ
  d : ℝ
  active : Bool

private noncomputable def localStep (c₀ d₀ u v B δMax : ℝ) (ε : ℕ → ℝ) (n₀ k : ℕ)
    (st : LocalNode) (bit : Bool) : LocalNode :=
  if st.active then
    let R := bullseyeOffset c₀ d₀ u v B δMax
    let cap := bullseyeCap c₀ d₀ u v B δMax
    let step := min cap (ε (n₀ + k) / 2)
    let δ := bullseyeStep (u - R) (v + R) st.c st.d step
    let c' := if bit = false then st.c - δ.1 else st.c + δ.1
    let d' := if bit = false then st.d - δ.2 else st.d + δ.2
    { c := c', d := d', active := decide (c' ≤ u ∧ v ≤ d') }
  else
    let a := st.c + (st.d - st.c) / 3
    let b := st.c + 2 * (st.d - st.c) / 3
    if bit = false then
      { c := 2 * st.c - a, d := b, active := false }
    else
      { c := a, d := 2 * st.d - b, active := false }

private noncomputable def localClasp (c₀ d₀ u v B δMax : ℝ) (ε : ℕ → ℝ) (n₀ k : ℕ)
    (st : LocalNode) : ℝ × ℝ :=
  if st.active then
    let R := bullseyeOffset c₀ d₀ u v B δMax
    let cap := bullseyeCap c₀ d₀ u v B δMax
    let step := min cap (ε (n₀ + k) / 2)
    let δ := bullseyeStep (u - R) (v + R) st.c st.d step
    (st.c + δ.1, st.d - δ.2)
  else
    (st.c + (st.d - st.c) / 3, st.c + 2 * (st.d - st.c) / 3)

private noncomputable def localNodeRev (c₀ d₀ u v B δMax : ℝ) (ε : ℕ → ℝ) (n₀ : ℕ) :
    List Bool → LocalNode
  | [] => { c := c₀, d := d₀, active := true }
  | bit :: rev => localStep c₀ d₀ u v B δMax ε n₀ rev.length
      (localNodeRev c₀ d₀ u v B δMax ε n₀ rev) bit

private noncomputable def localNode (c₀ d₀ u v B δMax : ℝ) (ε : ℕ → ℝ) (n₀ : ℕ)
    (δ : List Bool) : LocalNode :=
  localNodeRev c₀ d₀ u v B δMax ε n₀ δ.reverse

private lemma localNode_nil (c₀ d₀ u v B δMax : ℝ) (ε : ℕ → ℝ) (n₀ : ℕ) :
    localNode c₀ d₀ u v B δMax ε n₀ [] = { c := c₀, d := d₀, active := true } :=
  rfl

private lemma localNode_snoc (c₀ d₀ u v B δMax : ℝ) (ε : ℕ → ℝ) (n₀ : ℕ)
    (δ : List Bool) (bit : Bool) :
    localNode c₀ d₀ u v B δMax ε n₀ (δ ++ [bit]) =
      localStep c₀ d₀ u v B δMax ε n₀ δ.length (localNode c₀ d₀ u v B δMax ε n₀ δ) bit := by
  simp [localNode, localNodeRev]

private lemma localNode_invariants {c₀ d₀ u v B δMax : ℝ}
    (hc : c₀ < u) (huv : u < v) (hvd : v < d₀) (hB : d₀ - c₀ < B) (hδ : 0 < δMax)
    {ε : ℕ → ℝ} (hε_pos : ∀ i, 0 < ε i) (n₀ : ℕ) (δ : List Bool) :
    let st := localNode c₀ d₀ u v B δMax ε n₀ δ
    let cl := localClasp c₀ d₀ u v B δMax ε n₀ δ.length st
    let R := bullseyeOffset c₀ d₀ u v B δMax
    let x₀ := u - R
    let y₀ := v + R
    let cap := bullseyeCap c₀ d₀ u v B δMax
    let r₀ := Real.sqrt ((c₀ - x₀) ^ 2 + (d₀ - y₀) ^ 2)
    let seq := fun k ↦ min cap (ε (n₀ + k) / 2)
    st.c < st.d ∧
      st.c ≤ cl.1 ∧ cl.1 < cl.2 ∧ cl.2 ≤ st.d ∧
      (localNode c₀ d₀ u v B δMax ε n₀ (δ ++ [false])).c = 2 * st.c - cl.1 ∧
      (localNode c₀ d₀ u v B δMax ε n₀ (δ ++ [false])).d = cl.2 ∧
      (localNode c₀ d₀ u v B δMax ε n₀ (δ ++ [true])).c = cl.1 ∧
      (localNode c₀ d₀ u v B δMax ε n₀ (δ ++ [true])).d = 2 * st.d - cl.2 ∧
      (st.active = true →
        InBullseyeArc c₀ d₀ u v B δMax st.c st.d ∧
          (st.c - x₀) ^ 2 + (st.d - y₀) ^ 2 = (pythagoreanRadius r₀ seq δ.length) ^ 2 ∧
          (localNode c₀ d₀ u v B δMax ε n₀ (δ ++ [false])).d -
            (localNode c₀ d₀ u v B δMax ε n₀ (δ ++ [false])).c < B ∧
          (localNode c₀ d₀ u v B δMax ε n₀ (δ ++ [true])).d -
            (localNode c₀ d₀ u v B δMax ε n₀ (δ ++ [true])).c < B ∧
          cl.1 - st.c ≤ min cap (ε (n₀ + δ.length) / 2) ∧
          st.d - cl.2 ≤ min cap (ε (n₀ + δ.length) / 2)) := by
  have hcap_pos : 0 < bullseyeCap c₀ d₀ u v B δMax := bullseyeCap_pos huv hB hδ
  have hcore : ∀ γ : List Bool,
      let st := localNode c₀ d₀ u v B δMax ε n₀ γ
      let R := bullseyeOffset c₀ d₀ u v B δMax
      let x₀ := u - R
      let y₀ := v + R
      let cap := bullseyeCap c₀ d₀ u v B δMax
      let r₀ := Real.sqrt ((c₀ - x₀) ^ 2 + (d₀ - y₀) ^ 2)
      let seq := fun k ↦ min cap (ε (n₀ + k) / 2)
      st.c < st.d ∧
        (st.active = true →
          InBullseyeArc c₀ d₀ u v B δMax st.c st.d ∧
            (st.c - x₀) ^ 2 + (st.d - y₀) ^ 2 = (pythagoreanRadius r₀ seq γ.length) ^ 2) := by
    intro γ
    induction γ using List.reverseRecOn with
    | nil =>
        rw [localNode_nil]
        refine ⟨hc.trans (huv.trans hvd), fun _ ↦ ⟨inBullseyeArc_init hc huv hvd hB hδ, ?_⟩⟩
        simp only [List.length_nil, pythagoreanRadius_zero]
        exact (Real.sq_sqrt (by positivity)).symm
    | append_singleton μ bit ih =>
        rw [localNode_snoc]
        obtain ⟨_, hact_μ⟩ := ih
        cases hact : (localNode c₀ d₀ u v B δMax ε n₀ μ).active with
        | false =>
            dsimp only [localStep]
            rw [hact]
            simp only [Bool.false_eq_true, ↓reduceIte]
            refine ⟨?_, fun hfalse ↦ ?_⟩
            · cases bit <;> simp only [↓reduceIte, Bool.true_eq_false] <;> linarith
            · exfalso; cases bit <;> simp at hfalse
        | true =>
            obtain ⟨harc_μ, hrad_μ⟩ := hact_μ hact
            let cap := bullseyeCap c₀ d₀ u v B δMax
            let step := min cap (ε (n₀ + μ.length) / 2)
            have hstep_pos : 0 < step := lt_min hcap_pos (half_pos (hε_pos (n₀ + μ.length)))
            have hprops := bullseyeStep_properties hc huv hvd hB hδ harc_μ hstep_pos
              (min_le_left _ _)
            dsimp only [localStep]
            rw [hact]
            simp only [↓reduceIte]
            cases bit with
            | false =>
                simp only [↓reduceIte]
                refine ⟨by linarith [hprops.2.1.1], fun hdec ↦ ?_⟩
                have hbox : (localNode c₀ d₀ u v B δMax ε n₀ μ).c -
                    (bullseyeStep _ _ _ _ step).1 ≤ u ∧
                    v ≤ (localNode c₀ d₀ u v B δMax ε n₀ μ).d -
                    (bullseyeStep _ _ _ _ step).2 := of_decide_eq_true hdec
                refine ⟨hprops.2.2.2.2.2.1 hbox, ?_⟩
                rw [List.length_append, List.length_singleton, pythagoreanRadius_sq_succ]
                exact hprops.2.2.2.1.trans (by rw [hrad_μ])
            | true =>
                simp only [Bool.true_eq_false, ↓reduceIte]
                refine ⟨by linarith [hprops.2.2.1.1], fun hdec ↦ ?_⟩
                have hbox : (localNode c₀ d₀ u v B δMax ε n₀ μ).c +
                    (bullseyeStep _ _ _ _ step).1 ≤ u ∧
                    v ≤ (localNode c₀ d₀ u v B δMax ε n₀ μ).d +
                    (bullseyeStep _ _ _ _ step).2 := of_decide_eq_true hdec
                refine ⟨hprops.2.2.2.2.2.2 hbox, ?_⟩
                rw [List.length_append, List.length_singleton, pythagoreanRadius_sq_succ]
                exact hprops.2.2.2.2.1.trans (by rw [hrad_μ])
  obtain ⟨hcd, hact_inv⟩ := hcore δ
  intro st cl R x₀ y₀ cap r₀ seq
  rw [localNode_snoc, localNode_snoc]
  cases hact : st.active with
  | false =>
      dsimp only [cl, localClasp, localStep]
      rw [hact]
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.true_eq_false]
      refine ⟨hcd, by linarith, by linarith, by linarith, by ring, rfl, rfl, by ring,
        fun hfalse ↦ False.elim hfalse⟩
  | true =>
      obtain ⟨harc, hrad⟩ := hact_inv hact
      let step := min cap (ε (n₀ + δ.length) / 2)
      have hstep_pos : 0 < step := lt_min hcap_pos (half_pos (hε_pos (n₀ + δ.length)))
      have hprops := bullseyeStep_properties hc huv hvd hB hδ harc hstep_pos (min_le_left _ _)
      dsimp only [cl, localClasp, localStep]
      rw [hact]
      simp only [↓reduceIte, Bool.true_eq_false]
      obtain ⟨⟨hδL_pos, hδL_le, hδR_pos, hδR_le, hsum_lt⟩, ⟨_, hwF⟩, ⟨_, hwT⟩, _⟩ := hprops
      exact ⟨hcd, by linarith, by linarith, by linarith, by ring, rfl, rfl, by ring,
        fun _ ↦ ⟨harc, hrad, hwF, hwT, by simpa [step] using hδL_le, by simpa [step] using hδR_le⟩⟩

private lemma localNode_active_mono (c₀ d₀ u v B δMax : ℝ) (ε : ℕ → ℝ) (n₀ : ℕ)
    {ν δ : List Bool} (hpre : ν <+: δ)
    (hact : (localNode c₀ d₀ u v B δMax ε n₀ δ).active = true) :
    (localNode c₀ d₀ u v B δMax ε n₀ ν).active = true := by
  rcases hpre with ⟨γ, rfl⟩
  induction γ using List.reverseRecOn with
  | nil => rwa [List.append_nil] at hact
  | append_singleton γ₀ bit ih =>
      rw [← List.append_assoc, localNode_snoc] at hact
      apply ih
      cases hprev : (localNode c₀ d₀ u v B δMax ε n₀ (ν ++ γ₀)).active with
      | true => rfl
      | false =>
          dsimp only [localStep] at hact
          rw [hprev] at hact
          cases bit <;> simp at hact

private noncomputable def graftC (T₀ : BingTree) (τ : List Bool)
    (c₀ d₀ u v B δMax : ℝ) (ε : ℕ → ℝ) (σ : List Bool) : ℝ :=
  if τ <+: σ then
    (localNode c₀ d₀ u v B δMax ε τ.length (σ.drop τ.length)).c
  else
    T₀.c σ

private noncomputable def graftD (T₀ : BingTree) (τ : List Bool)
    (c₀ d₀ u v B δMax : ℝ) (ε : ℕ → ℝ) (σ : List Bool) : ℝ :=
  if τ <+: σ then
    (localNode c₀ d₀ u v B δMax ε τ.length (σ.drop τ.length)).d
  else
    T₀.d σ

private noncomputable def graftA (T₀ : BingTree) (τ : List Bool)
    (c₀ d₀ u v B δMax : ℝ) (ε : ℕ → ℝ) (σ : List Bool) : ℝ :=
  if τ <+: σ then
    let δ := σ.drop τ.length
    (localClasp c₀ d₀ u v B δMax ε τ.length δ.length
      (localNode c₀ d₀ u v B δMax ε τ.length δ)).1
  else
    T₀.a σ

private noncomputable def graftB (T₀ : BingTree) (τ : List Bool)
    (c₀ d₀ u v B δMax : ℝ) (ε : ℕ → ℝ) (σ : List Bool) : ℝ :=
  if τ <+: σ then
    let δ := σ.drop τ.length
    (localClasp c₀ d₀ u v B δMax ε τ.length δ.length
      (localNode c₀ d₀ u v B δMax ε τ.length δ)).2
  else
    T₀.b σ

private lemma drop_append_snoc {τ σ : List Bool} (h : τ <+: σ) (bit : Bool) :
    (σ ++ [bit]).drop τ.length = σ.drop τ.length ++ [bit] := by
  rcases h with ⟨δ, rfl⟩
  rw [List.append_assoc]
  simp

private lemma drop_snoc_of_not_prefix {τ σ : List Bool} (hnot : ¬ (τ <+: σ)) (bit : Bool)
    (hpre : τ <+: σ ++ [bit]) : τ = σ ++ [bit] := by
  rcases hpre with ⟨δ, hδ⟩
  induction δ using List.reverseRecOn with
  | nil => rw [List.append_nil] at hδ; exact hδ
  | append_singleton δ' b' _ =>
      rw [← List.append_assoc] at hδ
      exact absurd ⟨δ', List.append_inj_left' hδ rfl⟩ hnot

private lemma prefix_append_left {τ l₁ l₂ : List Bool} (h : l₁ <+: l₂) :
    τ ++ l₁ <+: τ ++ l₂ := by
  rcases h with ⟨s, rfl⟩
  exact ⟨s, List.append_assoc τ l₁ s⟩

private noncomputable def graftTree (T₀ : BingTree) (τ : List Bool)
    {u v B δMax : ℝ} (hc₀u : T₀.c τ < u) (huv : u < v) (hvd₀ : v < T₀.d τ)
    (hB : T₀.d τ - T₀.c τ < B) (hδMax : 0 < δMax)
    {ε : ℕ → ℝ} (hε_pos : ∀ i, 0 < ε i) : BingTree :=
  let c₀ := T₀.c τ
  let d₀ := T₀.d τ
  have hc_nil : graftC T₀ τ c₀ d₀ u v B δMax ε [] = 0 := by
    dsimp only [graftC]
    by_cases hnil : τ <+: []
    · rw [ite_eq_left hnil]
      rcases List.prefix_nil.mp hnil with rfl
      simp [localNode_nil, c₀, T₀.c_nil]
    · rw [ite_eq_right hnil]
      exact T₀.c_nil
  have hd_nil : graftD T₀ τ c₀ d₀ u v B δMax ε [] = 1 := by
    dsimp only [graftD]
    by_cases hnil : τ <+: []
    · rw [ite_eq_left hnil]
      rcases List.prefix_nil.mp hnil with rfl
      simp [localNode_nil, d₀, T₀.d_nil]
    · rw [ite_eq_right hnil]
      exact T₀.d_nil
  have hinv := fun δ ↦ localNode_invariants hc₀u huv hvd₀ hB hδMax hε_pos τ.length δ
  have hca : ∀ σ, graftC T₀ τ c₀ d₀ u v B δMax ε σ ≤ graftA T₀ τ c₀ d₀ u v B δMax ε σ := by
    intro σ
    dsimp only [graftC, graftA]
    by_cases hpre : τ <+: σ
    · rw [ite_eq_left hpre, ite_eq_left hpre]; exact (hinv (σ.drop τ.length)).2.1
    · rw [ite_eq_right hpre, ite_eq_right hpre]; exact T₀.c_le_a σ
  have hab : ∀ σ, graftA T₀ τ c₀ d₀ u v B δMax ε σ < graftB T₀ τ c₀ d₀ u v B δMax ε σ := by
    intro σ
    dsimp only [graftA, graftB]
    by_cases hpre : τ <+: σ
    · rw [ite_eq_left hpre, ite_eq_left hpre]; exact (hinv (σ.drop τ.length)).2.2.1
    · rw [ite_eq_right hpre, ite_eq_right hpre]; exact T₀.a_lt_b σ
  have hbd : ∀ σ, graftB T₀ τ c₀ d₀ u v B δMax ε σ ≤ graftD T₀ τ c₀ d₀ u v B δMax ε σ := by
    intro σ
    dsimp only [graftB, graftD]
    by_cases hpre : τ <+: σ
    · rw [ite_eq_left hpre, ite_eq_left hpre]; exact (hinv (σ.drop τ.length)).2.2.2.1
    · rw [ite_eq_right hpre, ite_eq_right hpre]; exact T₀.b_le_d σ
  have hcf : ∀ σ, graftC T₀ τ c₀ d₀ u v B δMax ε (σ ++ [false]) =
      2 * graftC T₀ τ c₀ d₀ u v B δMax ε σ - graftA T₀ τ c₀ d₀ u v B δMax ε σ := by
    intro σ
    dsimp only [graftC, graftA]
    by_cases h1 : τ <+: σ ++ [false] <;> by_cases h2 : τ <+: σ
    · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h2, drop_append_snoc h2 false]
      rcases h2 with ⟨δ, rfl⟩
      simpa using (hinv δ).2.2.2.2.1
    · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right h2]
      obtain rfl := drop_snoc_of_not_prefix h2 false h1
      simp [localNode_nil, c₀, T₀.c_snoc_false]
    · exact absurd (h2.trans ⟨[false], rfl⟩) h1
    · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h2]
      exact T₀.c_snoc_false σ
  have hdf : ∀ σ, graftD T₀ τ c₀ d₀ u v B δMax ε (σ ++ [false]) =
      graftB T₀ τ c₀ d₀ u v B δMax ε σ := by
    intro σ
    dsimp only [graftD, graftB]
    by_cases h1 : τ <+: σ ++ [false] <;> by_cases h2 : τ <+: σ
    · rw [ite_eq_left h1, ite_eq_left h2, drop_append_snoc h2 false]
      rcases h2 with ⟨δ, rfl⟩
      simpa using (hinv δ).2.2.2.2.2.1
    · rw [ite_eq_left h1, ite_eq_right h2]
      obtain rfl := drop_snoc_of_not_prefix h2 false h1
      simp [localNode_nil, d₀, T₀.d_snoc_false]
    · exact absurd (h2.trans ⟨[false], rfl⟩) h1
    · rw [ite_eq_right h1, ite_eq_right h2]
      exact T₀.d_snoc_false σ
  have hct : ∀ σ, graftC T₀ τ c₀ d₀ u v B δMax ε (σ ++ [true]) =
      graftA T₀ τ c₀ d₀ u v B δMax ε σ := by
    intro σ
    dsimp only [graftC, graftA]
    by_cases h1 : τ <+: σ ++ [true] <;> by_cases h2 : τ <+: σ
    · rw [ite_eq_left h1, ite_eq_left h2, drop_append_snoc h2 true]
      rcases h2 with ⟨δ, rfl⟩
      simpa using (hinv δ).2.2.2.2.2.2.1
    · rw [ite_eq_left h1, ite_eq_right h2]
      obtain rfl := drop_snoc_of_not_prefix h2 true h1
      simp [localNode_nil, c₀, T₀.c_snoc_true]
    · exact absurd (h2.trans ⟨[true], rfl⟩) h1
    · rw [ite_eq_right h1, ite_eq_right h2]
      exact T₀.c_snoc_true σ
  have hdt : ∀ σ, graftD T₀ τ c₀ d₀ u v B δMax ε (σ ++ [true]) =
      2 * graftD T₀ τ c₀ d₀ u v B δMax ε σ - graftB T₀ τ c₀ d₀ u v B δMax ε σ := by
    intro σ
    dsimp only [graftD, graftB]
    by_cases h1 : τ <+: σ ++ [true] <;> by_cases h2 : τ <+: σ
    · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h2, drop_append_snoc h2 true]
      rcases h2 with ⟨δ, rfl⟩
      simpa using (hinv δ).2.2.2.2.2.2.2.1
    · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right h2]
      obtain rfl := drop_snoc_of_not_prefix h2 true h1
      simp [localNode_nil, d₀, T₀.d_snoc_true]
    · exact absurd (h2.trans ⟨[true], rfl⟩) h1
    · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h2]
      exact T₀.d_snoc_true σ
  ofEndpoints (graftC T₀ τ c₀ d₀ u v B δMax ε)
    (graftD T₀ τ c₀ d₀ u v B δMax ε) (graftA T₀ τ c₀ d₀ u v B δMax ε)
    (graftB T₀ τ c₀ d₀ u v B δMax ε) hc_nil hd_nil hca hab hbd hcf hdf hct hdt

private lemma graftTree_off (T₀ : BingTree) (τ : List Bool)
    {u v B δMax : ℝ} (hc₀u : T₀.c τ < u) (huv : u < v) (hvd₀ : v < T₀.d τ)
    (hB : T₀.d τ - T₀.c τ < B) (hδMax : 0 < δMax)
    {ε : ℕ → ℝ} (hε_pos : ∀ i, 0 < ε i)
    {σ : List Bool} (hnot : ¬ (τ <+: σ)) :
    (graftTree T₀ τ hc₀u huv hvd₀ hB hδMax hε_pos).a σ = T₀.a σ ∧
      (graftTree T₀ τ hc₀u huv hvd₀ hB hδMax hε_pos).b σ = T₀.b σ := by
  dsimp only [graftTree]
  rw [ofEndpoints_a, ofEndpoints_b]
  dsimp only [graftA, graftB]
  rw [ite_eq_right hnot, ite_eq_right hnot]
  exact ⟨rfl, rfl⟩

private lemma graftTree_tau (T₀ : BingTree) (τ : List Bool)
    {u v B δMax : ℝ} (hc₀u : T₀.c τ < u) (huv : u < v) (hvd₀ : v < T₀.d τ)
    (hB : T₀.d τ - T₀.c τ < B) (hδMax : 0 < δMax)
    {ε : ℕ → ℝ} (hε_pos : ∀ i, 0 < ε i) :
    (graftTree T₀ τ hc₀u huv hvd₀ hB hδMax hε_pos).c τ = T₀.c τ ∧
      (graftTree T₀ τ hc₀u huv hvd₀ hB hδMax hε_pos).d τ = T₀.d τ ∧
      (graftTree T₀ τ hc₀u huv hvd₀ hB hδMax hε_pos).imageSet τ = T₀.imageSet τ := by
  refine eq_at_node_of_strict_prefix_clasps_eq fun μ hμτ hne ↦
    graftTree_off T₀ τ hc₀u huv hvd₀ hB hδMax hε_pos fun hτμ ↦ hne ?_
  rcases hμτ with ⟨s, hs⟩
  have hlen_le := hτμ.length_le
  rw [← hs, List.length_append] at hlen_le
  have hs0 : s = [] := List.eq_nil_of_length_eq_zero (by omega)
  rwa [hs0, List.append_nil] at hs

private lemma graftTree_desc (T₀ : BingTree) (τ : List Bool)
    {u v B δMax : ℝ} (hc₀u : T₀.c τ < u) (huv : u < v) (hvd₀ : v < T₀.d τ)
    (hB : T₀.d τ - T₀.c τ < B) (hδMax : 0 < δMax)
    {ε : ℕ → ℝ} (hε_pos : ∀ i, 0 < ε i) (δ : List Bool) :
    let T := graftTree T₀ τ hc₀u huv hvd₀ hB hδMax hε_pos
    let st := localNode (T₀.c τ) (T₀.d τ) u v B δMax ε τ.length δ
    let cl := localClasp (T₀.c τ) (T₀.d τ) u v B δMax ε τ.length δ.length st
    T.c (τ ++ δ) = st.c ∧ T.d (τ ++ δ) = st.d ∧
      T.a (τ ++ δ) = cl.1 ∧ T.b (τ ++ δ) = cl.2 := by
  dsimp only [graftTree]
  rw [ofEndpoints_c, ofEndpoints_d, ofEndpoints_a, ofEndpoints_b]
  dsimp only [graftC, graftD, graftA, graftB]
  rw [ite_eq_left ⟨δ, rfl⟩, ite_eq_left ⟨δ, rfl⟩, ite_eq_left ⟨δ, rfl⟩, ite_eq_left ⟨δ, rfl⟩]
  simp

private lemma localNode_exit_of_active_false
    {c₀ d₀ u v B δMax : ℝ} {ε : ℕ → ℝ} {n₀ : ℕ} {γ : List Bool} {bit : Bool}
    (hγ_act : (localNode c₀ d₀ u v B δMax ε n₀ γ).active = true)
    (hγb_false : (localNode c₀ d₀ u v B δMax ε n₀ (γ ++ [bit])).active = false) :
    ¬ ((localNode c₀ d₀ u v B δMax ε n₀ (γ ++ [bit])).c ≤ u ∧
        v ≤ (localNode c₀ d₀ u v B δMax ε n₀ (γ ++ [bit])).d) := by
  intro ⟨hcu, hvd⟩
  have hact_eq : (localNode c₀ d₀ u v B δMax ε n₀ (γ ++ [bit])).active = true := by
    rw [localNode_snoc]
    dsimp only [localStep]
    rw [ite_eq_left hγ_act]
    have hstep_c : (localNode c₀ d₀ u v B δMax ε n₀ (γ ++ [bit])).c =
        if bit = false then
          (localNode c₀ d₀ u v B δMax ε n₀ γ).c -
            (bullseyeStep (u - bullseyeOffset c₀ d₀ u v B δMax)
              (v + bullseyeOffset c₀ d₀ u v B δMax)
              (localNode c₀ d₀ u v B δMax ε n₀ γ).c
              (localNode c₀ d₀ u v B δMax ε n₀ γ).d
              (min (bullseyeCap c₀ d₀ u v B δMax) (ε (n₀ + γ.length) / 2))).1
        else
          (localNode c₀ d₀ u v B δMax ε n₀ γ).c +
            (bullseyeStep (u - bullseyeOffset c₀ d₀ u v B δMax)
              (v + bullseyeOffset c₀ d₀ u v B δMax)
              (localNode c₀ d₀ u v B δMax ε n₀ γ).c
              (localNode c₀ d₀ u v B δMax ε n₀ γ).d
              (min (bullseyeCap c₀ d₀ u v B δMax) (ε (n₀ + γ.length) / 2))).1 := by
      rw [localNode_snoc]; dsimp only [localStep]; rw [ite_eq_left hγ_act]
    have hstep_d : (localNode c₀ d₀ u v B δMax ε n₀ (γ ++ [bit])).d =
        if bit = false then
          (localNode c₀ d₀ u v B δMax ε n₀ γ).d -
            (bullseyeStep (u - bullseyeOffset c₀ d₀ u v B δMax)
              (v + bullseyeOffset c₀ d₀ u v B δMax)
              (localNode c₀ d₀ u v B δMax ε n₀ γ).c
              (localNode c₀ d₀ u v B δMax ε n₀ γ).d
              (min (bullseyeCap c₀ d₀ u v B δMax) (ε (n₀ + γ.length) / 2))).2
        else
          (localNode c₀ d₀ u v B δMax ε n₀ γ).d +
            (bullseyeStep (u - bullseyeOffset c₀ d₀ u v B δMax)
              (v + bullseyeOffset c₀ d₀ u v B δMax)
              (localNode c₀ d₀ u v B δMax ε n₀ γ).c
              (localNode c₀ d₀ u v B δMax ε n₀ γ).d
              (min (bullseyeCap c₀ d₀ u v B δMax) (ε (n₀ + γ.length) / 2))).2 := by
      rw [localNode_snoc]; dsimp only [localStep]; rw [ite_eq_left hγ_act]
    rw [← hstep_c, ← hstep_d]
    exact decide_eq_true_iff.mpr ⟨hcu, hvd⟩
  exact Bool.noConfusion (hact_eq.symm.trans hγb_false)

private lemma ancestorsIco_append_snoc_mem {τ γ : List Bool} {bit : Bool} {μ : List Bool}
    (hμ : μ ∈ ancestorsIco τ (τ ++ (γ ++ [bit]))) :
    ∃ ν : List Bool, μ = τ ++ ν ∧ ν <+: γ := by
  rw [← List.append_assoc, ancestorsIco_snoc, mem_ancestorsIcc_iff] at hμ
  rcases hμ.1 with ⟨ν, rfl⟩
  rcases hμ.2 with ⟨s, hs⟩
  rw [List.append_assoc] at hs
  exact ⟨ν, rfl, ⟨s, List.append_cancel_left hs⟩⟩

private lemma exists_localNode_exit_cut
    {c₀ d₀ u v B δMax : ℝ} (hc₀u : c₀ < u) (huv : u < v) (hvd₀ : v < d₀)
    (hB : d₀ - c₀ < B) (hδMax : 0 < δMax)
    {ε : ℕ → ℝ} (hε_pos : ∀ i, 0 < ε i) (hε_div : ¬ Summable (fun i ↦ (ε i) ^ 2))
    (τ : List Bool) :
    ∃ (S : Set (List Bool)),
      S.Finite ∧
      (∃ K : ℕ, ∀ δ : List Bool, K ≤ δ.length → ∃ τ' ∈ S, τ' <+: τ ++ δ) ∧
      ∀ τ' ∈ S, ∃ γ : List Bool, ∃ bit : Bool,
        τ' = τ ++ (γ ++ [bit]) ∧
        (localNode c₀ d₀ u v B δMax ε τ.length γ).active = true ∧
        (localNode c₀ d₀ u v B δMax ε τ.length (γ ++ [bit])).active = false := by
  have hinv := fun δ ↦ localNode_invariants hc₀u huv hvd₀ hB hδMax hε_pos τ.length δ
  obtain ⟨_, K, hK⟩ := exists_bullseye_exit_depth hc₀u huv hvd₀ hB hδMax hε_pos hε_div τ.length
  let S : Set (List Bool) := {τ' | ∃ γ : List Bool, ∃ bit : Bool,
    γ.length < K ∧ τ' = τ ++ (γ ++ [bit]) ∧
      (localNode c₀ d₀ u v B δMax ε τ.length γ).active = true ∧
      (localNode c₀ d₀ u v B δMax ε τ.length (γ ++ [bit])).active = false}
  have hS_fin : S.Finite := by
    refine ((finite_length_le K).image fun γ ↦ τ ++ γ).subset ?_
    rintro τ' ⟨γ, bit, hlt, rfl, -, -⟩
    refine ⟨γ ++ [bit], ?_, rfl⟩
    change (γ ++ [bit]).length ≤ K
    rw [List.length_append, List.length_singleton]
    omega
  have hcut : ∀ δ : List Bool, K ≤ δ.length → ∃ τ' ∈ S, τ' <+: τ ++ δ := by
    intro δ hlenδ
    let δ₀ := δ.take K
    have hδ₀_len : δ₀.length = K := List.length_take_of_le hlenδ
    have hδ₀_pre : δ₀ <+: δ := List.take_prefix K δ
    have hact_false : (localNode c₀ d₀ u v B δMax ε τ.length δ₀).active = false := by
      by_contra htrue
      have htrue' : (localNode c₀ d₀ u v B δMax ε τ.length δ₀).active = true :=
        Bool.eq_true_of_not_eq_false htrue
      obtain ⟨harc, hrad, -, -, -, -⟩ := (hinv δ₀).2.2.2.2.2.2.2.2 htrue'
      rw [hδ₀_len] at hrad
      exact hK _ _ hrad harc
    have h0 : (localNode c₀ d₀ u v B δMax ε τ.length []).active = true := rfl
    obtain ⟨γ, bit, hγ_pre, hγ_false, hγ_all⟩ :=
      exists_first_false_prefix (P := fun ν ↦ (localNode c₀ d₀ u v B δMax ε τ.length ν).active)
        h0 δ₀ hact_false
    have hγ_len : γ.length < K := by
      have hle := hγ_pre.length_le
      rw [List.length_append, List.length_singleton, hδ₀_len] at hle
      omega
    exact ⟨τ ++ (γ ++ [bit]), ⟨γ, bit, hγ_len, rfl, hγ_all γ List.prefix_rfl, hγ_false⟩,
      prefix_append_left (hγ_pre.trans hδ₀_pre)⟩
  exact ⟨S, hS_fin, ⟨K, hcut⟩, fun _ ⟨γ, bit, _, hEq, hact, hfalse⟩ ↦ ⟨γ, bit, hEq, hact, hfalse⟩⟩

private lemma exists_retrace_shrinking_cut_mode
    (T₀ : BingTree) (τ : List Bool)
    {εL εw : ℝ}
    {ε : ℕ → ℝ} (hε_pos : ∀ i, 0 < ε i)
    (hε_div : ¬ Summable (fun i ↦ (ε i) ^ 2))
    (hlen : |T₀.d τ - T₀.c τ| < 1 + εL)
    {t : ℝ} {mode : Bool}
    (hmode : ModeBounds (T₀.c τ) (T₀.d τ) t mode)
    (hη_lt : (if mode = false then
        MeasureTheory.volume.real (T₀.imageSet τ (Set.Icc t (T₀.d τ)))
      else
        MeasureTheory.volume.real (T₀.imageSet τ (Set.Icc (T₀.c τ) t))) < εw) :
    ∃ (T : BingTree) (S : Set (List Bool)),
      S.Finite ∧
      (∃ K : ℕ, ∀ δ : List Bool, K ≤ δ.length → ∃ τ' ∈ S, τ' <+: τ ++ δ) ∧
      (∀ σ : List Bool, ¬ (τ <+: σ) → T.a σ = T₀.a σ ∧ T.b σ = T₀.b σ) ∧
      T.c τ = T₀.c τ ∧ T.d τ = T₀.d τ ∧ T.imageSet τ = T₀.imageSet τ ∧
      ∀ τ' ∈ S,
        τ <+: τ' ∧ τ ≠ τ' ∧
        |T.d τ' - T.c τ'| < 1 + εL ∧
        (∀ μ ∈ ancestorsIco τ τ',
          |T.a μ - T.c μ| < ε μ.length ∧ |T.d μ - T.b μ| < ε μ.length) ∧
        ∃ t' ∈ Set.Icc (T.c τ') (T.d τ'),
          (|t' - T.c τ'| < (2 / 3) * retraceWidth (T₀.c τ) (T₀.d τ) t mode ∧
            MeasureTheory.volume.real (T.imageSet τ' (Set.Icc t' (T.d τ'))) < εw) ∨
          (|t' - T.d τ'| < (2 / 3) * retraceWidth (T₀.c τ) (T₀.d τ) t mode ∧
            MeasureTheory.volume.real (T.imageSet τ' (Set.Icc (T.c τ') t')) < εw) := by
  let c₀ := T₀.c τ
  let d₀ := T₀.d τ
  let B := 1 + εL
  let u := middleThirdLeft c₀ d₀ t mode
  let v := middleThirdRight c₀ d₀ t mode
  let η₀ := if mode = false then
      MeasureTheory.volume.real (T₀.imageSet τ (Set.Icc t d₀))
    else
      MeasureTheory.volume.real (T₀.imageSet τ (Set.Icc c₀ t))
  have hη₀_nonneg : 0 ≤ η₀ := by
    dsimp only [η₀]; split_ifs <;> exact ENNReal.toReal_nonneg
  let δMax := (εw - η₀) / 2
  have hδMax : 0 < δMax := half_pos (sub_pos.mpr hη_lt)
  obtain ⟨hc₀u, huv, hvd₀, _, _, _⟩ := middleThird_bounds hmode
  have hB : d₀ - c₀ < B := by
    rwa [abs_of_pos (sub_pos.mpr (T₀.c_lt_d τ))] at hlen
  let T := graftTree T₀ τ hc₀u huv hvd₀ hB hδMax hε_pos
  have hT_off : ∀ σ, ¬ (τ <+: σ) → T.a σ = T₀.a σ ∧ T.b σ = T₀.b σ :=
    fun σ hnot ↦ graftTree_off T₀ τ hc₀u huv hvd₀ hB hδMax hε_pos hnot
  have hT_tau := graftTree_tau T₀ τ hc₀u huv hvd₀ hB hδMax hε_pos
  have hT_desc := fun δ ↦ graftTree_desc T₀ τ hc₀u huv hvd₀ hB hδMax hε_pos δ
  have hinv := fun δ ↦ localNode_invariants hc₀u huv hvd₀ hB hδMax hε_pos τ.length δ
  obtain ⟨S, hS_fin, hcut, hS_mem⟩ :=
    exists_localNode_exit_cut hc₀u huv hvd₀ hB hδMax hε_pos hε_div τ
  refine ⟨T, S, hS_fin, hcut, hT_off, hT_tau.1, hT_tau.2.1, hT_tau.2.2, fun τ' hτ' ↦ ?_⟩
  obtain ⟨γ, bit, rfl, hγ_act, hγb_false⟩ := hS_mem τ' hτ'
  have hpre_tau : τ <+: τ ++ (γ ++ [bit]) := ⟨γ ++ [bit], rfl⟩
  have hne_tau : τ ≠ τ ++ (γ ++ [bit]) := by
    intro heq
    have hl := congrArg List.length heq
    rw [List.length_append, List.length_append, List.length_singleton] at hl
    omega
  have hanc_act : ∀ ν : List Bool, ν <+: γ →
      (localNode c₀ d₀ u v B δMax ε τ.length ν).active = true :=
    fun ν hν ↦ localNode_active_mono c₀ d₀ u v B δMax ε τ.length hν hγ_act
  have hlen_lt : |T.d (τ ++ (γ ++ [bit])) - T.c (τ ++ (γ ++ [bit]))| < 1 + εL := by
    rw [(hT_desc (γ ++ [bit])).2.1, (hT_desc (γ ++ [bit])).1,
      abs_of_pos (sub_pos.mpr (hinv (γ ++ [bit])).1)]
    have hγinv := (hinv γ).2.2.2.2.2.2.2.2 hγ_act
    cases bit with
    | false => exact hγinv.2.2.1
    | true => exact hγinv.2.2.2.1
  have hanc_prop : ∀ μ ∈ ancestorsIco τ (τ ++ (γ ++ [bit])),
      let u' := middleThirdLeft (T.c τ) (T.d τ) t mode
      let v' := middleThirdRight (T.c τ) (T.d τ) t mode
      T.c μ ≤ u' ∧ v' ≤ T.d μ ∧
        T.a μ - T.c μ ≤ δMax ∧ T.a μ - T.c μ ≤ (v' - u') / 4 ∧
        T.d μ - T.b μ ≤ δMax ∧ T.d μ - T.b μ ≤ (v' - u') / 4 := by
    intro μ hμ
    rw [hT_tau.1, hT_tau.2.1]
    obtain ⟨ν, rfl, hνγ⟩ := ancestorsIco_append_snoc_mem hμ
    obtain ⟨harc_ν, -, -, -, ha_le, hb_le⟩ := (hinv ν).2.2.2.2.2.2.2.2 (hanc_act ν hνγ)
    rw [inBullseyeArc_iff] at harc_ν
    have hcap_δ : bullseyeCap c₀ d₀ u v B δMax ≤ δMax := bullseyeCap_le_max _ _ _ _ _ _
    have hcap_vu : bullseyeCap c₀ d₀ u v B δMax ≤ (v - u) / 4 :=
      le_trans (min_le_right _ _) (min_le_left _ _)
    rw [(hT_desc ν).1, (hT_desc ν).2.1, (hT_desc ν).2.2.1, (hT_desc ν).2.2.2]
    exact ⟨harc_ν.2.1, harc_ν.2.2.1,
      ha_le.trans ((min_le_left _ _).trans hcap_δ),
      ha_le.trans ((min_le_left _ _).trans hcap_vu),
      hb_le.trans ((min_le_left _ _).trans hcap_δ),
      hb_le.trans ((min_le_left _ _).trans hcap_vu)⟩
  have hclasp_eps : ∀ μ ∈ ancestorsIco τ (τ ++ (γ ++ [bit])),
      |T.a μ - T.c μ| < ε μ.length ∧ |T.d μ - T.b μ| < ε μ.length := by
    intro μ hμ
    obtain ⟨ν, rfl, hνγ⟩ := ancestorsIco_append_snoc_mem hμ
    obtain ⟨-, -, -, -, ha_le, hb_le⟩ := (hinv ν).2.2.2.2.2.2.2.2 (hanc_act ν hνγ)
    rw [abs_of_nonneg (sub_nonneg.mpr (T.c_le_a _)),
      abs_of_nonneg (sub_nonneg.mpr (T.b_le_d _)), (hT_desc ν).2.2.1, (hT_desc ν).1,
      (hT_desc ν).2.1, (hT_desc ν).2.2.2, List.length_append]
    exact ⟨ha_le.trans_lt ((min_le_right _ _).trans_lt (half_lt_self (hε_pos _))),
      hb_le.trans_lt ((min_le_right _ _).trans_lt (half_lt_self (hε_pos _)))⟩
  have hexit' : ¬ (T.c (τ ++ (γ ++ [bit])) ≤ middleThirdLeft (T.c τ) (T.d τ) t mode ∧
      middleThirdRight (T.c τ) (T.d τ) t mode ≤ T.d (τ ++ (γ ++ [bit]))) := by
    rw [hT_tau.1, hT_tau.2.1, (hT_desc (γ ++ [bit])).1, (hT_desc (γ ++ [bit])).2.1]
    exact localNode_exit_of_active_false hγ_act hγb_false
  have hmode_T : ModeBounds (T.c τ) (T.d τ) t mode := by
    rw [hT_tau.1, hT_tau.2.1]; exact hmode
  have hwig_T : WiggleBound T τ t η₀ mode := by
    cases mode with
    | false => rw [wiggleBound_false_iff, hT_tau.2.1, hT_tau.2.2]; exact le_rfl
    | true => rw [wiggleBound_true_iff, hT_tau.1, hT_tau.2.2]; exact le_rfl
  obtain ⟨hmode', hwig', hret', -, hη'_hi⟩ :=
    bullseye_exit_wiggle_le T hpre_tau hne_tau hmode_T hwig_T hη₀_nonneg hδMax hanc_prop hexit'
  have hη'_lt : rawPostExitWiggle mode (middleThirdLeft (T.c τ) (T.d τ) t mode)
      (middleThirdRight (T.c τ) (T.d τ) t mode)
      (T.c (τ ++ (γ ++ [bit]))) (T.d (τ ++ (γ ++ [bit]))) η₀ δMax < εw := by
    have hsum : η₀ + δMax < εw := by dsimp only [δMax]; linarith
    linarith
  refine ⟨hpre_tau, hne_tau, hlen_lt, hclasp_eps, ?_⟩
  let mode' := rawPostExitMode mode (middleThirdLeft (T.c τ) (T.d τ) t mode)
    (middleThirdRight (T.c τ) (T.d τ) t mode)
    (T.c (τ ++ (γ ++ [bit]))) (T.d (τ ++ (γ ++ [bit])))
  let t' := rawPostExitSplit mode (middleThirdLeft (T.c τ) (T.d τ) t mode)
    (middleThirdRight (T.c τ) (T.d τ) t mode)
    (T.c (τ ++ (γ ++ [bit]))) (T.d (τ ++ (γ ++ [bit])))
    (T.maxLeftClaspStrict τ (τ ++ (γ ++ [bit])))
    (T.minRightClaspStrict τ (τ ++ (γ ++ [bit]))) t
  change ModeBounds (T.c (τ ++ (γ ++ [bit]))) (T.d (τ ++ (γ ++ [bit]))) t' mode' at hmode'
  change WiggleBound T (τ ++ (γ ++ [bit])) t' _ mode' at hwig'
  change retraceWidth (T.c (τ ++ (γ ++ [bit]))) (T.d (τ ++ (γ ++ [bit]))) t' mode' <
    (2 / 3) * retraceWidth (T.c τ) (T.d τ) t mode at hret'
  rw [hT_tau.1, hT_tau.2.1] at hret'
  cases hmd : mode' with
  | false =>
      rw [hmd, modeBounds_false_iff] at hmode'
      rw [hmd, wiggleBound_false_iff] at hwig'
      rw [hmd, retraceWidth_false] at hret'
      refine ⟨t', ⟨hmode'.1.le, hmode'.2⟩, Or.inl ⟨?_, hwig'.trans_lt hη'_lt⟩⟩
      rwa [abs_of_pos (sub_pos.mpr hmode'.1)]
  | true =>
      rw [hmd, modeBounds_true_iff] at hmode'
      rw [hmd, wiggleBound_true_iff] at hwig'
      rw [hmd, retraceWidth_true] at hret'
      refine ⟨t', ⟨hmode'.1, hmode'.2.le⟩, Or.inr ⟨?_, hwig'.trans_lt hη'_lt⟩⟩
      rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hmode'.2)]
      exact hret'

/-! ### Public Retrace-Shrinking `[A, ε-W]` Cut Theorems -/

/-- Retrace-shrinking `[A, ε-W]` step (left retrace case): given a node `τ` in `T₀` with domain
width `< 1 + εL` and a split point `t ∈ (T₀.c τ, T₀.d τ]` whose right tail `f τ '' [t, d τ]` has
Lebesgue length `< εw`, grafting a northwest-quadrant bullseye subtree below `τ` produces a
modified `BingTree` `T` and a finite prefix cut `S` of proper descendants of `τ` where the retrace
width shrinks strictly below `2 / 3` of `|t - T₀.c τ|` while keeping the wiggle length `< εw`. -/
theorem exists_retrace_shrinking_cut_left
    (T₀ : BingTree) (τ : List Bool)
    {εL εw : ℝ}
    {ε : ℕ → ℝ} (hε_pos : ∀ i, 0 < ε i)
    (hε_div : ¬ Summable (fun i ↦ (ε i) ^ 2))
    (hlen : |T₀.d τ - T₀.c τ| < 1 + εL)
    {t : ℝ} (ht : t ∈ Set.Icc (T₀.c τ) (T₀.d τ))
    (hct : T₀.c τ < t)
    (hwig : MeasureTheory.volume.real (T₀.imageSet τ (Set.Icc t (T₀.d τ))) < εw) :
    ∃ (T : BingTree) (S : Set (List Bool)),
      S.Finite ∧
      (∃ K : ℕ, ∀ δ : List Bool, K ≤ δ.length → ∃ τ' ∈ S, τ' <+: τ ++ δ) ∧
      (∀ σ : List Bool, ¬ (τ <+: σ) → T.a σ = T₀.a σ ∧ T.b σ = T₀.b σ) ∧
      T.c τ = T₀.c τ ∧ T.d τ = T₀.d τ ∧ T.imageSet τ = T₀.imageSet τ ∧
      ∀ τ' ∈ S,
        τ <+: τ' ∧ τ ≠ τ' ∧
        |T.d τ' - T.c τ'| < 1 + εL ∧
        (∀ μ ∈ ancestorsIco τ τ',
          |T.a μ - T.c μ| < ε μ.length ∧ |T.d μ - T.b μ| < ε μ.length) ∧
        ∃ t' ∈ Set.Icc (T.c τ') (T.d τ'),
          (|t' - T.c τ'| < (2 / 3) * |t - T₀.c τ| ∧
            MeasureTheory.volume.real (T.imageSet τ' (Set.Icc t' (T.d τ'))) < εw) ∨
          (|t' - T.d τ'| < (2 / 3) * |t - T₀.c τ| ∧
            MeasureTheory.volume.real (T.imageSet τ' (Set.Icc (T.c τ') t')) < εw) := by
  have hmode : ModeBounds (T₀.c τ) (T₀.d τ) t false :=
    (modeBounds_false_iff _ _ _).mpr ⟨hct, ht.2⟩
  have hret_eq : retraceWidth (T₀.c τ) (T₀.d τ) t false = |t - T₀.c τ| := by
    rw [retraceWidth_false, abs_of_pos (sub_pos.mpr hct)]
  simpa only [↓reduceIte, hret_eq] using
    exists_retrace_shrinking_cut_mode T₀ τ hε_pos hε_div hlen hmode (by simpa using hwig)

/-- Retrace-shrinking `[A, ε-W]` step (right retrace case): given a node `τ` in `T₀` with domain
width `< 1 + εL` and a split point `t ∈ [T₀.c τ, T₀.d τ)` whose left tail `f τ '' [c τ, t]` has
Lebesgue length `< εw`, grafting a northwest-quadrant bullseye subtree below `τ` produces a
modified `BingTree` `T` and a finite prefix cut `S` of proper descendants of `τ` where the retrace
width shrinks strictly below `2 / 3` of `|T₀.d τ - t|` while keeping the wiggle length `< εw`. -/
theorem exists_retrace_shrinking_cut_right
    (T₀ : BingTree) (τ : List Bool)
    {εL εw : ℝ}
    {ε : ℕ → ℝ} (hε_pos : ∀ i, 0 < ε i)
    (hε_div : ¬ Summable (fun i ↦ (ε i) ^ 2))
    (hlen : |T₀.d τ - T₀.c τ| < 1 + εL)
    {t : ℝ} (ht : t ∈ Set.Icc (T₀.c τ) (T₀.d τ))
    (htd : t < T₀.d τ)
    (hwig : MeasureTheory.volume.real (T₀.imageSet τ (Set.Icc (T₀.c τ) t)) < εw) :
    ∃ (T : BingTree) (S : Set (List Bool)),
      S.Finite ∧
      (∃ K : ℕ, ∀ δ : List Bool, K ≤ δ.length → ∃ τ' ∈ S, τ' <+: τ ++ δ) ∧
      (∀ σ : List Bool, ¬ (τ <+: σ) → T.a σ = T₀.a σ ∧ T.b σ = T₀.b σ) ∧
      T.c τ = T₀.c τ ∧ T.d τ = T₀.d τ ∧ T.imageSet τ = T₀.imageSet τ ∧
      ∀ τ' ∈ S,
        τ <+: τ' ∧ τ ≠ τ' ∧
        |T.d τ' - T.c τ'| < 1 + εL ∧
        (∀ μ ∈ ancestorsIco τ τ',
          |T.a μ - T.c μ| < ε μ.length ∧ |T.d μ - T.b μ| < ε μ.length) ∧
        ∃ t' ∈ Set.Icc (T.c τ') (T.d τ'),
          (|t' - T.c τ'| < (2 / 3) * |T₀.d τ - t| ∧
            MeasureTheory.volume.real (T.imageSet τ' (Set.Icc t' (T.d τ'))) < εw) ∨
          (|t' - T.d τ'| < (2 / 3) * |T₀.d τ - t| ∧
            MeasureTheory.volume.real (T.imageSet τ' (Set.Icc (T.c τ') t')) < εw) := by
  have hmode : ModeBounds (T₀.c τ) (T₀.d τ) t true :=
    (modeBounds_true_iff _ _ _).mpr ⟨ht.1, htd⟩
  have hret_eq : retraceWidth (T₀.c τ) (T₀.d τ) t true = |T₀.d τ - t| := by
    rw [retraceWidth_true, abs_of_pos (sub_pos.mpr htd)]
  simpa only [Bool.true_eq_false, ↓reduceIte, hret_eq] using
    exists_retrace_shrinking_cut_mode T₀ τ hε_pos hε_div hlen hmode (by simpa using hwig)

/-- Unified `[A, ε-W]` retrace-shrinking step combining both left-retrace (`mode = false`) and
right-retrace (`mode = true`) configurations at node `τ` of `T₀`, contracting the retrace interval
width strictly below `2 / 3` of its previous length `if mode = false then |t - T₀.c τ| else
|T₀.d τ - t|` while keeping the remainder's image Lebesgue length `< εw`. -/
theorem exists_retrace_shrinking_cut
    (T₀ : BingTree) (τ : List Bool)
    {εL εw : ℝ}
    {ε : ℕ → ℝ} (hε_pos : ∀ i, 0 < ε i)
    (hε_div : ¬ Summable (fun i ↦ (ε i) ^ 2))
    (hlen : |T₀.d τ - T₀.c τ| < 1 + εL)
    {t : ℝ} (ht : t ∈ Set.Icc (T₀.c τ) (T₀.d τ))
    {mode : Bool}
    (hsplit :
      if mode = false then
        T₀.c τ < t ∧ MeasureTheory.volume.real (T₀.imageSet τ (Set.Icc t (T₀.d τ))) < εw
      else
        t < T₀.d τ ∧ MeasureTheory.volume.real (T₀.imageSet τ (Set.Icc (T₀.c τ) t)) < εw) :
    ∃ (T : BingTree) (S : Set (List Bool)),
      S.Finite ∧
      (∃ K : ℕ, ∀ δ : List Bool, K ≤ δ.length → ∃ τ' ∈ S, τ' <+: τ ++ δ) ∧
      (∀ σ : List Bool, ¬ (τ <+: σ) → T.a σ = T₀.a σ ∧ T.b σ = T₀.b σ) ∧
      T.c τ = T₀.c τ ∧ T.d τ = T₀.d τ ∧ T.imageSet τ = T₀.imageSet τ ∧
      ∀ τ' ∈ S,
        τ <+: τ' ∧ τ ≠ τ' ∧
        |T.d τ' - T.c τ'| < 1 + εL ∧
        (∀ μ ∈ ancestorsIco τ τ',
          |T.a μ - T.c μ| < ε μ.length ∧ |T.d μ - T.b μ| < ε μ.length) ∧
        ∃ t' ∈ Set.Icc (T.c τ') (T.d τ'),
          (|t' - T.c τ'| <
              (2 / 3) * (if mode = false then |t - T₀.c τ| else |T₀.d τ - t|) ∧
            MeasureTheory.volume.real (T.imageSet τ' (Set.Icc t' (T.d τ'))) < εw) ∨
          (|t' - T.d τ'| <
              (2 / 3) * (if mode = false then |t - T₀.c τ| else |T₀.d τ - t|) ∧
            MeasureTheory.volume.real (T.imageSet τ' (Set.Icc (T.c τ') t')) < εw) := by
  cases mode with
  | false =>
      simp only [↓reduceIte] at hsplit ⊢
      exact T₀.exists_retrace_shrinking_cut_left τ hε_pos hε_div hlen ht hsplit.1 hsplit.2
  | true =>
      simp only [Bool.true_eq_false, ↓reduceIte] at hsplit ⊢
      exact T₀.exists_retrace_shrinking_cut_right τ hε_pos hε_div hlen ht hsplit.1 hsplit.2

end BingTree

end Papers.arxiv_2209_07630

end
