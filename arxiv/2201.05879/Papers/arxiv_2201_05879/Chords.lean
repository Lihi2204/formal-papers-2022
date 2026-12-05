module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter M. Higgins, Alexei Vernitski,
   "Orientation-preserving and orientation-reversing mappings: a new description",
   arXiv:2201.05879v1, https://arxiv.org/abs/2201.05879v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_05879.Defs

/-!
# Chord Intersections and Oriented Quadruples on a Finite Cycle

This module formalizes Section 3 of Peter M. Higgins and Alexei Vernitski,
*Orientation-preserving and orientation-reversing mappings: a new description*
(`arXiv:2201.05879v1`), characterizing the semigroup $\mathcal{P}_n = \mathcal{OP}_n \cup
\mathcal{OR}_n$ of orientation-preserving or orientation-reversing transformations on
$\mathrm{Fin}\,n$ via preservation of oriented quadruples and via preservation of Euclidean circle
chord intersections.

## Main declarations

- `circleVertex_injective`, `circleVertex_mem_circleChord_iff`:
  injectivity of the clockwise unit-circle placement and endpoint characterization of vertices on a
  chord.
- `circleChord_inter_nonempty_iff_isOrientedSeq`: Euclidean chords $ac$ and $bd$ meet
  if and only if the quadruple $[a, b, c, d]$ is oriented.
- `hasChordProperty_iff_forall_quadruple_isOrientedSeq`: $\alpha$ has the chord
  property if and only if $\alpha$ preserves orientation of all quadruples.
- `mem_orientationSet_iff_forall_quadruple_isOrientedSeq`: $\alpha \in \mathcal{P}_n$
  if and only if $\alpha$ preserves orientation of all quadruples.
- `Papers.arxiv_2201_05879.hasChordProperty_iff_mem_orientationSet`,
  `Papers.arxiv_2201_05879.chordPropertySubmonoid`,
  `chordPropertySubmonoid_eq_orientationSubmonoid`: equivalence of the chord property
  with membership in $\mathcal{P}_n$, and equality of the corresponding submonoids of
  $\mathrm{End}(\mathrm{Fin}\,n)$.
- `fig1_chords_intersect`, `fig1MapB`, `fig1MapC`:
  concrete four-point examples from Figure 3.1 witnessing chord preservation for a rank-$3$
  orientation-reversing map and chord failure outside $\mathcal{P}_4$.

## Source correspondence

- `Orientation-preserving-version-January-2022.tex`, Section 3,
  Lemma 5 (`\label{lem:chords}`, lines 205–233):
  `Papers.arxiv_2201_05879.circleChord_inter_nonempty_iff_isOrientedSeq`.
- `Orientation-preserving-version-January-2022.tex`, Section 3,
  Proposition 6 (`\label{prop:chords}`, lines 234–253):
  `Papers.arxiv_2201_05879.hasChordProperty_iff_forall_quadruple_isOrientedSeq`.
- `Orientation-preserving-version-January-2022.tex`, Section 3,
  Theorem 7(a)–(b) and Abstract (lines 37–43, 254–318):
  `Papers.arxiv_2201_05879.mem_orientationSet_iff_forall_quadruple_isOrientedSeq`,
  `Papers.arxiv_2201_05879.hasChordProperty_iff_mem_orientationSet`,
  `Papers.arxiv_2201_05879.chordPropertySubmonoid`,
  `Papers.arxiv_2201_05879.chordPropertySubmonoid_eq_orientationSubmonoid`.
- `Orientation-preserving-version-January-2022.tex`, Section 3,
  Figure 3.1 (`\label{fig:chords}`, lines 188–198):
  `Papers.arxiv_2201_05879.fig1_chords_intersect`, `Papers.arxiv_2201_05879.fig1MapB`,
  `Papers.arxiv_2201_05879.fig1MapB_mem_orientationReversingSet`,
  `Papers.arxiv_2201_05879.fig1MapB_mem_orientationSet`,
  `hasChordProperty_fig1MapB`, `card_image_fig1MapB`,
  `Papers.arxiv_2201_05879.fig1MapB_chords_intersect`, `Papers.arxiv_2201_05879.fig1MapC`,
  `Papers.arxiv_2201_05879.fig1MapC_chords_disjoint`,
  `Papers.arxiv_2201_05879.not_hasChordProperty_fig1MapC`,
  `Papers.arxiv_2201_05879.fig1MapC_notMem_orientationSet`.
-/

@[expose] public section

namespace Papers.arxiv_2201_05879

/-! ### Euclidean circle and chord geometry -/

section ChordGeometry

private noncomputable abbrev vertexAngle {n : ℕ} (x : Fin n) : ℝ :=
  2 * Real.pi * (x : ℝ) / n

private lemma vertexAngle_nonneg {n : ℕ} (x : Fin n) : 0 ≤ vertexAngle x := by
  dsimp [vertexAngle]
  positivity

private lemma vertexAngle_lt_two_pi {n : ℕ} (x : Fin n) : vertexAngle x < 2 * Real.pi := by
  dsimp [vertexAngle]
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr x.pos
  have hx : (x : ℝ) < n := Nat.cast_lt.mpr x.isLt
  rw [div_lt_iff₀ hn]
  exact mul_lt_mul_of_pos_left hx Real.two_pi_pos

private lemma vertexAngle_strictMono {n : ℕ} {x y : Fin n} (hxy : x < y) :
    vertexAngle x < vertexAngle y := by
  dsimp [vertexAngle]
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr x.pos
  have hlt : (x : ℝ) < y := Nat.cast_lt.mpr hxy
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hlt Real.two_pi_pos) hn

private lemma cos_lt_cos_of_lt_of_lt_two_pi_sub {δ φ : ℝ} (hδ : 0 ≤ δ) (h₁ : δ < φ)
    (h₂ : φ < 2 * Real.pi - δ) : Real.cos φ < Real.cos δ := by
  rcases le_or_gt φ Real.pi with hle | hgt
  · exact Real.strictAntiOn_cos ⟨hδ, by linarith⟩ ⟨by linarith, hle⟩ h₁
  · rw [← Real.cos_two_pi_sub φ]
    exact Real.strictAntiOn_cos ⟨hδ, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)

/-- The clockwise unit-circle placement `circleVertex n` on $\mathrm{Fin}\,n$ is injective. -/
theorem circleVertex_injective (n : ℕ) : Function.Injective (circleVertex n) := by
  intro x y hxy
  suffices haux : ∀ a b : Fin n, a < b → circleVertex n a ≠ circleVertex n b by
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · exact absurd hxy (haux x y hlt)
    · rfl
    · exact absurd hxy.symm (haux y x hgt)
  intro a b hab heq
  have hcos : Real.cos (vertexAngle a) = Real.cos (vertexAngle b) := by
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) heq
    rwa [circleVertex_apply_zero, circleVertex_apply_zero] at h0
  have hsin : Real.sin (vertexAngle a) = Real.sin (vertexAngle b) := by
    have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) heq
    rw [circleVertex_apply_one, circleVertex_apply_one, neg_inj] at h1
    exact h1
  have hcos_sub : Real.cos (vertexAngle b - vertexAngle a) = 1 := by
    rw [Real.cos_sub, ← hcos, ← hsin]
    linarith [Real.cos_sq_add_sin_sq (vertexAngle a)]
  have hpos : 0 < vertexAngle b - vertexAngle a := sub_pos.mpr (vertexAngle_strictMono hab)
  have hlt2pi : vertexAngle b - vertexAngle a < 2 * Real.pi := by
    linarith [vertexAngle_nonneg a, vertexAngle_lt_two_pi b]
  have hlt1 : Real.cos (vertexAngle b - vertexAngle a) < Real.cos 0 :=
    cos_lt_cos_of_lt_of_lt_two_pi_sub le_rfl hpos (by linarith)
  rw [Real.cos_zero] at hlt1
  linarith

private noncomputable def chordMid {n : ℕ} (a c : Fin n) : ℝ :=
  (vertexAngle a + vertexAngle c) / 2

private noncomputable def chordHalf {n : ℕ} (a c : Fin n) : ℝ :=
  (vertexAngle c - vertexAngle a) / 2

private noncomputable def chordFunc {n : ℕ} (a c : Fin n) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  p 0 * Real.cos (chordMid a c) - p 1 * Real.sin (chordMid a c) - Real.cos (chordHalf a c)

private lemma chordFunc_eq {n : ℕ} (a c : Fin n) (p : EuclideanSpace ℝ (Fin 2)) :
    chordFunc a c p =
      p 0 * Real.cos (chordMid a c) - p 1 * Real.sin (chordMid a c) -
        Real.cos (chordHalf a c) := rfl

private lemma chordFunc_affine {n : ℕ} (a c : Fin n) (p q : EuclideanSpace ℝ (Fin 2))
    {u v : ℝ} (huv : u + v = 1) :
    chordFunc a c (u • p + v • q) = u * chordFunc a c p + v * chordFunc a c q := by
  dsimp [chordFunc]
  rw [show v = 1 - u by linarith]
  ring

private lemma chordFunc_circleVertex {n : ℕ} (a c x : Fin n) :
    chordFunc a c (circleVertex n x) =
      Real.cos (vertexAngle x - chordMid a c) - Real.cos (chordHalf a c) := by
  rw [chordFunc_eq, circleVertex_apply_zero, circleVertex_apply_one]
  dsimp [vertexAngle]
  rw [Real.cos_sub]
  ring

private lemma chordFunc_left {n : ℕ} (a c : Fin n) :
    chordFunc a c (circleVertex n a) = 0 := by
  rw [chordFunc_circleVertex]
  have heq : vertexAngle a - chordMid a c = -chordHalf a c := by
    dsimp [chordMid, chordHalf]; ring
  rw [heq, Real.cos_neg, sub_self]

private lemma chordFunc_right {n : ℕ} (a c : Fin n) :
    chordFunc a c (circleVertex n c) = 0 := by
  rw [chordFunc_circleVertex]
  have heq : vertexAngle c - chordMid a c = chordHalf a c := by
    dsimp [chordMid, chordHalf]; ring
  rw [heq, sub_self]

private lemma chordFunc_eq_zero_of_mem {n : ℕ} {a c : Fin n} {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ circleChord n a c) : chordFunc a c p = 0 := by
  rw [circleChord_def, segment_eq_image] at hp
  rcases hp with ⟨t, -, rfl⟩
  rw [chordFunc_affine a c _ _ (sub_add_cancel 1 t), chordFunc_left, chordFunc_right]
  ring

private lemma chordFunc_pos_of_between {n : ℕ} {a x c : Fin n} (hax : a < x) (hxc : x < c) :
    0 < chordFunc a c (circleVertex n x) := by
  rw [chordFunc_circleVertex, sub_pos]
  have ha := vertexAngle_strictMono hax
  have hc := vertexAngle_strictMono hxc
  have hc_lt := vertexAngle_lt_two_pi c
  have ha_nn := vertexAngle_nonneg a
  have habs : |vertexAngle x - chordMid a c| < chordHalf a c := by
    rw [abs_lt]; dsimp [chordMid, chordHalf]; constructor <;> linarith
  have hhalf_nn : 0 ≤ chordHalf a c := by dsimp [chordHalf]; linarith
  have hhalf_le : chordHalf a c ≤ Real.pi := by dsimp [chordHalf]; linarith
  rw [← Real.cos_abs (vertexAngle x - chordMid a c)]
  exact Real.strictAntiOn_cos ⟨abs_nonneg _, by linarith⟩ ⟨hhalf_nn, hhalf_le⟩ habs

private lemma chordFunc_neg_of_outside {n : ℕ} {a c x : Fin n} (hac : a < c)
    (hx : x < a ∨ c < x) : chordFunc a c (circleVertex n x) < 0 := by
  rw [chordFunc_circleVertex, sub_neg]
  have hhalf_nn : 0 ≤ chordHalf a c := by
    dsimp [chordHalf]
    linarith [vertexAngle_strictMono hac]
  rcases hx with hxa | hcx
  · have hlt := vertexAngle_strictMono hxa
    have hx_nn := vertexAngle_nonneg x
    have hc_lt := vertexAngle_lt_two_pi c
    rw [← Real.cos_neg]
    have h1 : chordHalf a c < -(vertexAngle x - chordMid a c) := by
      dsimp [chordHalf, chordMid]; linarith
    have h2 : -(vertexAngle x - chordMid a c) < 2 * Real.pi - chordHalf a c := by
      dsimp [chordHalf, chordMid]; linarith
    exact cos_lt_cos_of_lt_of_lt_two_pi_sub hhalf_nn h1 h2
  · have hlt := vertexAngle_strictMono hcx
    have ha_nn := vertexAngle_nonneg a
    have hx_lt := vertexAngle_lt_two_pi x
    have h1 : chordHalf a c < vertexAngle x - chordMid a c := by
      dsimp [chordHalf, chordMid]; linarith
    have h2 : vertexAngle x - chordMid a c < 2 * Real.pi - chordHalf a c := by
      dsimp [chordHalf, chordMid]; linarith
    exact cos_lt_cos_of_lt_of_lt_two_pi_sub hhalf_nn h1 h2

/-- A unit-circle vertex `circleVertex n a` belongs to the Euclidean chord `circleChord n b d` if
and only if $a = b$ or $a = d$. -/
theorem circleVertex_mem_circleChord_iff {n : ℕ} {a b d : Fin n} :
    circleVertex n a ∈ circleChord n b d ↔ a = b ∨ a = d := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · suffices hlt : ∀ u v : Fin n, u < v → circleVertex n a ∈ circleChord n u v → a = u ∨ a = v by
      rcases lt_trichotomy b d with hbd | rfl | hdb
      · exact hlt b d hbd h
      · rw [circleChord_self, Set.mem_singleton_iff] at h
        exact Or.inl (circleVertex_injective n h)
      · rw [circleChord_comm] at h
        exact (hlt d b hdb h).symm
    intro u v huv hmem
    have hzero := chordFunc_eq_zero_of_mem hmem
    by_contra hne
    push Not at hne
    rcases lt_trichotomy a u with hau | rfl | hua
    · exact absurd hzero (ne_of_lt (chordFunc_neg_of_outside huv (Or.inl hau)))
    · exact hne.1 rfl
    · rcases lt_trichotomy a v with hav | rfl | hva
      · exact absurd hzero (ne_of_gt (chordFunc_pos_of_between hua hav))
      · exact hne.2 rfl
      · exact absurd hzero (ne_of_lt (chordFunc_neg_of_outside huv (Or.inr hva)))
  · rcases h with rfl | rfl
    · exact left_mem_circleChord n a d
    · exact right_mem_circleChord n b a

private lemma not_nonempty_inter_of_pos {n : ℕ} {a c b d : Fin n}
    (hb : 0 < chordFunc a c (circleVertex n b)) (hd : 0 < chordFunc a c (circleVertex n d)) :
    ¬ (circleChord n a c ∩ circleChord n b d).Nonempty := by
  rintro ⟨p, hpac, hpbd⟩
  have h0 := chordFunc_eq_zero_of_mem hpac
  rw [circleChord_def, segment_eq_image] at hpbd
  rcases hpbd with ⟨t, ⟨ht0, ht1⟩, hp_eq⟩
  rw [← hp_eq, chordFunc_affine a c _ _ (sub_add_cancel 1 t)] at h0
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · linarith
  · linarith [mul_nonneg (sub_nonneg.mpr ht1) (le_of_lt hb), mul_pos ht_pos hd]

private lemma not_nonempty_inter_of_neg {n : ℕ} {a c b d : Fin n}
    (hb : chordFunc a c (circleVertex n b) < 0) (hd : chordFunc a c (circleVertex n d) < 0) :
    ¬ (circleChord n a c ∩ circleChord n b d).Nonempty := by
  rintro ⟨p, hpac, hpbd⟩
  have h0 := chordFunc_eq_zero_of_mem hpac
  rw [circleChord_def, segment_eq_image] at hpbd
  rcases hpbd with ⟨t, ⟨ht0, ht1⟩, hp_eq⟩
  rw [← hp_eq, chordFunc_affine a c _ _ (sub_add_cancel 1 t)] at h0
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · linarith
  · linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht1) (le_of_lt hb),
      mul_neg_of_pos_of_neg ht_pos hd]

private lemma circleChord_inter_nonempty_of_lt {n : ℕ} {a b c d : Fin n}
    (hab : a < b) (hbc : b < c) (hcd : c < d) :
    (circleChord n a c ∩ circleChord n b d).Nonempty := by
  have hac : a < c := lt_trans hab hbc
  have hbd : b < d := lt_trans hbc hcd
  have hLb : 0 < chordFunc a c (circleVertex n b) := chordFunc_pos_of_between hab hbc
  have hLd : chordFunc a c (circleVertex n d) < 0 := chordFunc_neg_of_outside hac (Or.inr hcd)
  have hLa : chordFunc b d (circleVertex n a) < 0 := chordFunc_neg_of_outside hbd (Or.inl hab)
  have hLc : 0 < chordFunc b d (circleVertex n c) := chordFunc_pos_of_between hbc hcd
  let u : ℝ := chordFunc a c (circleVertex n b) /
    (chordFunc a c (circleVertex n b) - chordFunc a c (circleVertex n d))
  let t : ℝ := -chordFunc b d (circleVertex n a) /
    (chordFunc b d (circleVertex n c) - chordFunc b d (circleVertex n a))
  let p : EuclideanSpace ℝ (Fin 2) := (1 - u) • circleVertex n b + u • circleVertex n d
  let q : EuclideanSpace ℝ (Fin 2) := (1 - t) • circleVertex n a + t • circleVertex n c
  have hp_mem : p ∈ circleChord n b d := by
    rw [circleChord_def, segment_eq_image]
    refine ⟨u, ⟨div_nonneg (le_of_lt hLb) (by linarith), ?_⟩, rfl⟩
    exact (div_le_one (by linarith)).mpr (by linarith)
  have hq_mem : q ∈ circleChord n a c := by
    rw [circleChord_def, segment_eq_image]
    refine ⟨t, ⟨div_nonneg (by linarith) (by linarith), ?_⟩, rfl⟩
    exact (div_le_one (by linarith)).mpr (by linarith)
  have hp1 : chordFunc a c p = 0 := by
    dsimp [p, u]
    rw [chordFunc_affine a c _ _ (sub_add_cancel 1 _)]
    have hden : chordFunc a c (circleVertex n b) - chordFunc a c (circleVertex n d) ≠ 0 := by
      linarith
    field_simp
    ring
  have hq2 : chordFunc b d q = 0 := by
    dsimp [q, t]
    rw [chordFunc_affine b d _ _ (sub_add_cancel 1 _)]
    have hden : chordFunc b d (circleVertex n c) - chordFunc b d (circleVertex n a) ≠ 0 := by
      linarith
    field_simp
    ring
  have hp2 : chordFunc b d p = 0 := chordFunc_eq_zero_of_mem hp_mem
  have hq1 : chordFunc a c q = 0 := chordFunc_eq_zero_of_mem hq_mem
  have heq1 : (p 0 - q 0) * Real.cos (chordMid a c) -
      (p 1 - q 1) * Real.sin (chordMid a c) = 0 := by
    have hsub : chordFunc a c p - chordFunc a c q = 0 := by rw [hp1, hq1, sub_self]
    dsimp [chordFunc] at hsub
    linarith
  have heq2 : (p 0 - q 0) * Real.cos (chordMid b d) -
      (p 1 - q 1) * Real.sin (chordMid b d) = 0 := by
    have hsub : chordFunc b d p - chordFunc b d q = 0 := by rw [hp2, hq2, sub_self]
    dsimp [chordFunc] at hsub
    linarith
  have hmid_pos : 0 < chordMid b d - chordMid a c := by
    dsimp [chordMid]
    linarith [vertexAngle_strictMono hab, vertexAngle_strictMono hcd]
  have hmid_lt : chordMid b d - chordMid a c < Real.pi := by
    dsimp [chordMid]
    linarith [vertexAngle_strictMono hbc, vertexAngle_nonneg a, vertexAngle_lt_two_pi d]
  have hsin_ne : Real.sin (chordMid b d - chordMid a c) ≠ 0 :=
    ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hmid_pos hmid_lt)
  have hx0 : (p 0 - q 0) * Real.sin (chordMid b d - chordMid a c) = 0 := by
    rw [Real.sin_sub]
    linear_combination Real.sin (chordMid b d) * heq1 - Real.sin (chordMid a c) * heq2
  have hy0 : (p 1 - q 1) * Real.sin (chordMid b d - chordMid a c) = 0 := by
    rw [Real.sin_sub]
    linear_combination Real.cos (chordMid b d) * heq1 - Real.cos (chordMid a c) * heq2
  have hpq : p = q := by
    have h0 : p 0 = q 0 := sub_eq_zero.mp ((mul_eq_zero.mp hx0).resolve_right hsin_ne)
    have h1 : p 1 = q 1 := sub_eq_zero.mp ((mul_eq_zero.mp hy0).resolve_right hsin_ne)
    ext i
    fin_cases i
    · exact h0
    · exact h1
  exact ⟨p, hpq ▸ hq_mem, hp_mem⟩

private lemma isOrientedSeq_dup_head {α : Type*} [LinearOrder α] (a c d : α) :
    IsOrientedSeq [a, a, c, d] := by
  rcases le_total a c with hac | hca <;>
    rcases le_total c d with hcd | hdc <;>
    rcases le_total d a with hda | had
  · exact Or.inl ((isCyclicSeq_iff_exists_rotate_isChain _).mpr ⟨0, by simp [hac, hcd]⟩)
  · exact Or.inl ((isCyclicSeq_iff_exists_rotate_isChain _).mpr ⟨0, by simp [hac, hcd]⟩)
  · exact Or.inl ((isCyclicSeq_iff_exists_rotate_isChain _).mpr ⟨3, by simp [hda, hac]⟩)
  · exact Or.inr ((isAntiCyclicSeq_iff_exists_rotate_isChain _).mpr ⟨2, by simp [hdc, had]⟩)
  · exact Or.inl ((isCyclicSeq_iff_exists_rotate_isChain _).mpr ⟨2, by simp [hcd, hda]⟩)
  · exact Or.inr ((isAntiCyclicSeq_iff_exists_rotate_isChain _).mpr ⟨3, by simp [had, hca]⟩)
  · exact Or.inr ((isAntiCyclicSeq_iff_exists_rotate_isChain _).mpr ⟨0, by simp [hca, hdc]⟩)
  · exact Or.inr ((isAntiCyclicSeq_iff_exists_rotate_isChain _).mpr ⟨0, by simp [hca, hdc]⟩)

private lemma not_isOrientedSeq_abad {α : Type*} [LinearOrder α] {a b d : α}
    (hab : a ≠ b) (had : a ≠ d) : ¬ IsOrientedSeq [a, b, a, d] := by
  rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne had with h2 | h2
  · exact not_isOrientedSeq_quadruple_of_zig_zag h1 h1 h2 h2
  · exact (isOrientedSeq_rotate_iff [a, b, a, d] 3).not.mp
      (not_isOrientedSeq_quadruple_of_up_up_down_down h2 h1 h1 h2)
  · exact (isOrientedSeq_rotate_iff [a, b, a, d] 1).not.mp
      (not_isOrientedSeq_quadruple_of_up_up_down_down h1 h2 h2 h1)
  · exact not_isOrientedSeq_quadruple_of_zig_zag' h1 h1 h2 h2

private lemma isOrientedSeq_swap_ac {α : Type*} [LinearOrder α] (a b c d : α) :
    IsOrientedSeq [c, b, a, d] ↔ IsOrientedSeq [a, b, c, d] := by
  have hrot : ([a, b, c, d].reverse).rotate 1 = [c, b, a, d] := rfl
  rw [← hrot, isOrientedSeq_rotate_iff, isOrientedSeq_reverse_iff]

private lemma isOrientedSeq_swap_bd {α : Type*} [LinearOrder α] (a b c d : α) :
    IsOrientedSeq [a, d, c, b] ↔ IsOrientedSeq [a, b, c, d] := by
  have hrev : ([a, b, c, d].rotate 1).reverse = [a, d, c, b] := rfl
  rw [← hrev, isOrientedSeq_reverse_iff, isOrientedSeq_rotate_iff]

/-- Four points $a, b, c, d \in \mathrm{Fin}\,n$ placed clockwise around the unit circle have
intersecting Euclidean chords $ac$ and $bd$ if and only if the quadruple $[a, b, c, d]$ is
oriented. -/
theorem circleChord_inter_nonempty_iff_isOrientedSeq {n : ℕ} (a b c d : Fin n) :
    (circleChord n a c ∩ circleChord n b d).Nonempty ↔ IsOrientedSeq [a, b, c, d] := by
  by_cases hshare : a = b ∨ a = d ∨ c = b ∨ c = d
  · rcases hshare with rfl | rfl | rfl | rfl
    · exact iff_of_true ⟨circleVertex n a, left_mem_circleChord n a c, left_mem_circleChord n a d⟩
        (isOrientedSeq_dup_head a c d)
    · refine iff_of_true
        ⟨circleVertex n a, left_mem_circleChord n a c, right_mem_circleChord n b a⟩ ?_
      exact (isOrientedSeq_rotate_iff [a, b, c, a] 3).mp (isOrientedSeq_dup_head a b c)
    · refine iff_of_true
        ⟨circleVertex n c, right_mem_circleChord n a c, left_mem_circleChord n c d⟩ ?_
      exact (isOrientedSeq_rotate_iff [a, c, c, d] 1).mp (isOrientedSeq_dup_head c d a)
    · refine iff_of_true
        ⟨circleVertex n c, right_mem_circleChord n a c, right_mem_circleChord n b c⟩ ?_
      exact (isOrientedSeq_rotate_iff [a, b, c, c] 2).mp (isOrientedSeq_dup_head c a b)
  push Not at hshare
  rcases hshare with ⟨hab, had, hcb, hcd⟩
  rcases eq_or_ne a c with rfl | hac_ne
  · refine iff_of_false ?_ (not_isOrientedSeq_abad hab had)
    rw [circleChord_self, Set.singleton_inter_nonempty, circleVertex_mem_circleChord_iff]
    tauto
  rcases eq_or_ne b d with rfl | hbd_ne
  · refine iff_of_false ?_ ?_
    · rw [circleChord_self, Set.inter_singleton_nonempty, circleVertex_mem_circleChord_iff]
      tauto
    · exact (isOrientedSeq_rotate_iff [a, b, c, b] 1).not.mp
        (not_isOrientedSeq_abad hcb.symm hab.symm)
  suffices hord : ∀ a' b' c' d' : Fin n,
      a' < c' → b' < d' → a' ≠ b' → a' ≠ d' → c' ≠ b' → c' ≠ d' →
        ((circleChord n a' c' ∩ circleChord n b' d').Nonempty ↔
          IsOrientedSeq [a', b', c', d']) by
    rcases lt_or_gt_of_ne hac_ne with hac | hca <;> rcases lt_or_gt_of_ne hbd_ne with hbd | hdb
    · exact hord a b c d hac hbd hab had hcb hcd
    · rw [circleChord_comm n b d, ← isOrientedSeq_swap_bd]
      exact hord a d c b hac hdb had hab hcd hcb
    · rw [circleChord_comm n a c, ← isOrientedSeq_swap_ac]
      exact hord c b a d hca hbd hcb hcd hab had
    · rw [circleChord_comm n a c, circleChord_comm n b d,
        ← isOrientedSeq_swap_ac, ← isOrientedSeq_swap_bd]
      exact hord c d a b hca hdb hcd hcb had hab
  clear hab had hcb hcd hac_ne hbd_ne a b c d
  intro a b c d hac hbd hab had hcb hcd
  rcases lt_or_gt_of_ne hab with hab' | hba'
  · rcases lt_or_gt_of_ne hcb with hcb' | hbc'
    · have hbn := chordFunc_neg_of_outside hac (Or.inr hcb')
      have hdn := chordFunc_neg_of_outside hac (Or.inr (lt_trans hcb' hbd))
      exact iff_of_false (not_nonempty_inter_of_neg hbn hdn)
        (not_isOrientedSeq_quadruple_of_zig_zag hab' hcb' (lt_trans hcb' hbd) (lt_trans hab' hbd))
    · rcases lt_or_gt_of_ne hcd with hcd' | hdc'
      · refine iff_of_true (circleChord_inter_nonempty_of_lt hab' hbc' hcd') ?_
        exact Or.inl ((isCyclicSeq_iff_exists_rotate_isChain _).mpr
          ⟨0, by simp [le_of_lt hab', le_of_lt hbc', le_of_lt hcd']⟩)
      · have hbp := chordFunc_pos_of_between hab' hbc'
        have hdp := chordFunc_pos_of_between (lt_trans hab' hbd) hdc'
        exact iff_of_false (not_nonempty_inter_of_pos hbp hdp)
          (not_isOrientedSeq_quadruple_of_up_up_down_down hab' hbc' hdc' (lt_trans hab' hbd))
  · rcases lt_or_gt_of_ne had with had' | hda'
    · rcases lt_or_gt_of_ne hcd with hcd' | hdc'
      · have hbn := chordFunc_neg_of_outside hac (Or.inl hba')
        have hdn := chordFunc_neg_of_outside hac (Or.inr hcd')
        refine iff_of_false (not_nonempty_inter_of_neg hbn hdn) ?_
        exact (isOrientedSeq_rotate_iff [a, b, c, d] 1).not.mp
          (not_isOrientedSeq_quadruple_of_up_up_down_down
            (lt_trans hba' hac) hcd' had' hba')
      · rw [Set.inter_comm]
        refine iff_of_true (circleChord_inter_nonempty_of_lt hba' had' hdc') ?_
        exact Or.inr ((isAntiCyclicSeq_iff_exists_rotate_isChain _).mpr
          ⟨2, by simp [le_of_lt hdc', le_of_lt had', le_of_lt hba']⟩)
    · have hbn := chordFunc_neg_of_outside hac (Or.inl hba')
      have hdn := chordFunc_neg_of_outside hac (Or.inl hda')
      exact iff_of_false (not_nonempty_inter_of_neg hbn hdn)
        (not_isOrientedSeq_quadruple_of_zig_zag' hba' (lt_trans hba' hac) (lt_trans hda' hac) hda')

end ChordGeometry

/-! ### Characterizations via oriented quadruples and the chord submonoid -/

section QuadruplesAndChords

/-- A transformation $\alpha : \mathrm{Fin}\,n \to \mathrm{Fin}\,n$ has the chord property if and
only if it maps every oriented quadruple $[a, b, c, d]$ to an oriented quadruple
$[\alpha(a), \alpha(b), \alpha(c), \alpha(d)]$. -/
theorem hasChordProperty_iff_forall_quadruple_isOrientedSeq {n : ℕ} (α : Fin n → Fin n) :
    HasChordProperty α ↔
      ∀ a b c d : Fin n, IsOrientedSeq [a, b, c, d] → IsOrientedSeq [α a, α b, α c, α d] := by
  simp only [hasChordProperty_iff, circleChord_inter_nonempty_iff_isOrientedSeq]

private def cycShift {n : ℕ} (hn : 0 < n) (i : Fin n) (t : ℕ) : Fin n :=
  ⟨(i.val + t) % n, Nat.mod_lt _ hn⟩

private lemma cycShift_zero {n : ℕ} (hn : 0 < n) (i : Fin n) : cycShift hn i 0 = i :=
  Fin.ext (by simp [cycShift, Nat.mod_eq_of_lt i.isLt])

private lemma cycShift_self {n : ℕ} (hn : 0 < n) (i : Fin n) : cycShift hn i n = i :=
  Fin.ext (by simp [cycShift, Nat.mod_eq_of_lt i.isLt])

private lemma cycShift_add {n : ℕ} (hn : 0 < n) (i : Fin n) (t s : ℕ) :
    cycShift hn (cycShift hn i t) s = cycShift hn i (t + s) :=
  Fin.ext (by simp [cycShift, Nat.add_assoc])

private lemma cycShift_surj {n : ℕ} (hn : 0 < n) (i x : Fin n) :
    ∃ t < n, cycShift hn i t = x := by
  refine ⟨(x.val + n - i.val) % n, Nat.mod_lt _ hn, Fin.ext ?_⟩
  simp only [cycShift, Nat.add_mod_mod]
  have hsum : i.val + (x.val + n - i.val) = x.val + n := by omega
  rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]

private lemma isOrientedSeq_cycShift_quadruple {n : ℕ} (hn : 0 < n) (i : Fin n)
    {s₀ s₁ s₂ s₃ : ℕ} (h01 : s₀ < s₁) (h12 : s₁ < s₂) (h23 : s₂ < s₃) (h3n : s₃ < n) :
    IsOrientedSeq [cycShift hn i s₀, cycShift hn i s₁, cycShift hn i s₂, cycShift hn i s₃] := by
  have hfr : IsCyclicSeq (List.finRange n) := by
    have hid := isOrientationPreserving_iff.mp (isOrientationPreserving_id (n := n))
    rwa [List.map_id] at hid
  let R : List (Fin n) := (List.finRange n).rotate i.val
  have hR : IsCyclicSeq R := (isCyclicSeq_rotate_iff _ _).mpr hfr
  let idxs : List (Fin n) :=
    [⟨s₀, by omega⟩, ⟨s₁, by omega⟩, ⟨s₂, by omega⟩, ⟨s₃, by omega⟩]
  have hpw : idxs.Pairwise (· < ·) := by
    simp [idxs, h01, h12, h23, lt_trans h01 h12, lt_trans h12 h23,
      lt_trans h01 (lt_trans h12 h23)]
  have hnodup : idxs.Nodup := hpw.imp ne_of_lt
  have hsub_idx : idxs.Sublist (List.finRange n) :=
    List.sublist_of_subperm_of_pairwise
      (hnodup.subperm fun x _ ↦ List.mem_finRange x) hpw (List.pairwise_lt_finRange n)
  have hmap_R : (List.finRange n).map (fun u : Fin n ↦ cycShift hn i u.val) = R :=
    List.ext_getElem (by simp [R]) fun k hk1 hk2 ↦ by
      simp only [List.getElem_map, List.getElem_finRange, R, List.getElem_rotate,
        List.length_finRange, cycShift]
      congr 1
      exact Nat.add_comm i.val k ▸ rfl
  have hsub : [cycShift hn i s₀, cycShift hn i s₁, cycShift hn i s₂, cycShift hn i s₃].Sublist R :=
    hmap_R ▸ hsub_idx.map (fun u : Fin n ↦ cycShift hn i u.val)
  exact isOrientedSeq_iff.mpr (Or.inl (hR.sublist hsub))

private lemma four_le_of_not_mem_orientationSet {n : ℕ} {α : Fin n → Fin n}
    (hP : ¬ IsOrientationPreserving α) (hR : ¬ IsOrientationReversing α) : 4 ≤ n := by
  by_contra hlt
  have hle : n ≤ 3 := by omega
  rcases n with _ | _ | _ | _ | m
  · exact hP (isOrientationPreserving_iff.mpr (by simp))
  · exact hP (isOrientationPreserving_iff.mpr (isCyclicSeq_singleton (α 0)))
  · exact hP (isOrientationPreserving_iff.mpr (isCyclicSeq_pair (α 0) (α 1)))
  · have hor : IsOrientedSeq [α 0, α 1, α 2] := isOrientedSeq_triple (α 0) (α 1) (α 2)
    have hfr : (List.finRange 3).map α = [α 0, α 1, α 2] := rfl
    rcases isOrientedSeq_iff.mp hor with hc | ha
    · exact hP (isOrientationPreserving_iff.mpr (hfr.symm ▸ hc))
    · exact hR (isOrientationReversing_iff.mpr (hfr.symm ▸ ha))
  · omega

private lemma map_finRange_getElem {n : ℕ} (f : Fin n → Fin n) (k : ℕ)
    (hk : k < ((List.finRange n).map f).length) :
    ((List.finRange n).map f)[k]'hk = f ⟨k, by simpa using hk⟩ := by
  rw [List.getElem_map, List.getElem_finRange]
  congr 1

private lemma exists_two_drops {n : ℕ} (hn : 0 < n) {f : Fin n → Fin n}
    (hf : ¬ IsOrientationPreserving f) :
    ∃ x₁ x₂ : Fin n, x₁ ≠ x₂ ∧
      f (cycShift hn x₁ 1) < f x₁ ∧ f (cycShift hn x₂ 1) < f x₂ := by
  rw [isOrientationPreserving_iff, isCyclicSeq_iff, Set.not_subsingleton_iff] at hf
  obtain ⟨u₁, hu₁, u₂, hu₂, hne⟩ := hf
  have hlen : ((List.finRange n).map f).length = n := by simp
  let x₁ : Fin n := ⟨u₁.val, by simpa using u₁.isLt⟩
  let x₂ : Fin n := ⟨u₂.val, by simpa using u₂.isLt⟩
  refine ⟨x₁, x₂, fun heq ↦ hne (Fin.ext (congrArg (Fin.val : Fin n → ℕ) heq)), ?_, ?_⟩
  · rw [Set.mem_ofPred_eq, map_finRange_getElem, map_finRange_getElem] at hu₁
    convert hu₁ using 2
    ext; simp [cycShift, x₁, hlen]
  · rw [Set.mem_ofPred_eq, map_finRange_getElem, map_finRange_getElem] at hu₂
    convert hu₂ using 2
    ext; simp [cycShift, x₂, hlen]

private lemma exists_two_rises {n : ℕ} (hn : 0 < n) {f : Fin n → Fin n}
    (hf : ¬ IsOrientationReversing f) :
    ∃ x₁ x₂ : Fin n, x₁ ≠ x₂ ∧
      f x₁ < f (cycShift hn x₁ 1) ∧ f x₂ < f (cycShift hn x₂ 1) := by
  rw [isOrientationReversing_iff, isAntiCyclicSeq_iff, Set.not_subsingleton_iff] at hf
  obtain ⟨u₁, hu₁, u₂, hu₂, hne⟩ := hf
  have hlen : ((List.finRange n).map f).length = n := by simp
  let x₁ : Fin n := ⟨u₁.val, by simpa using u₁.isLt⟩
  let x₂ : Fin n := ⟨u₂.val, by simpa using u₂.isLt⟩
  refine ⟨x₁, x₂, fun heq ↦ hne (Fin.ext (congrArg (Fin.val : Fin n → ℕ) heq)), ?_, ?_⟩
  · rw [Set.mem_ofPred_eq, map_finRange_getElem, map_finRange_getElem] at hu₁
    convert hu₁ using 2
    ext; simp [cycShift, x₁, hlen]
  · rw [Set.mem_ofPred_eq, map_finRange_getElem, map_finRange_getElem] at hu₂
    convert hu₂ using 2
    ext; simp [cycShift, x₂, hlen]

private lemma mono_on_nat_range {β : Type*} [Preorder β] (g : ℕ → β) (a b : ℕ)
    (hstep : ∀ t, a ≤ t → t < b → g t ≤ g (t + 1)) :
    ∀ t, a ≤ t → t ≤ b → g a ≤ g t := by
  intro t hat htb
  induction t with
  | zero =>
    obtain rfl : a = 0 := by omega
    exact le_rfl
  | succ k ih =>
    rcases eq_or_lt_of_le hat with heq | hlt
    · rw [heq]
    · exact le_trans (ih (by omega) (by omega)) (hstep k (by omega) (by omega))

private lemma anti_on_nat_range {β : Type*} [Preorder β] (g : ℕ → β) (a b : ℕ)
    (hstep : ∀ t, a ≤ t → t < b → g (t + 1) ≤ g t) :
    ∀ t, a ≤ t → t ≤ b → g t ≤ g a := by
  intro t hat htb
  induction t with
  | zero =>
    obtain rfl : a = 0 := by omega
    exact le_rfl
  | succ k ih =>
    rcases eq_or_lt_of_le hat with heq | hlt
    · rw [heq]
    · exact le_trans (hstep k (by omega) (by omega)) (ih (by omega) (by omega))

private lemma exists_min_step_or_unoriented_quadruple {n : ℕ} (hn4 : 4 ≤ n)
    {f : Fin n → Fin n} (hfP : ¬ IsOrientationPreserving f)
    (hfR : ¬ IsOrientationReversing f) :
    (∃ a b c d : Fin n, IsOrientedSeq [a, b, c, d] ∧ ¬ IsOrientedSeq [f a, f b, f c, f d]) ∨
      ∃ i j : Fin n, (∀ x : Fin n, f i ≤ f x) ∧
        f i < f (cycShift (by omega) i 1) ∧ f (cycShift (by omega) i 1) < f j := by
  classical
  have hn : 0 < n := by omega
  have him_ne : (Finset.univ.image f).Nonempty :=
    ⟨f ⟨0, hn⟩, Finset.mem_image_of_mem f (Finset.mem_univ _)⟩
  let m : Fin n := (Finset.univ.image f).min' him_ne
  have hm_le : ∀ x : Fin n, m ≤ f x := fun x ↦
    Finset.min'_le _ _ (Finset.mem_image_of_mem f (Finset.mem_univ x))
  obtain ⟨x₀, -, hx₀⟩ := Finset.mem_image.mp (Finset.min'_mem (Finset.univ.image f) him_ne)
  have hex_ne_x : ∃ x₁ : Fin n, f x₁ ≠ m := by
    by_contra hall
    push Not at hall
    have hfeq : f = fun _ ↦ m := funext hall
    exact hfP (hfeq ▸ isOrientationPreserving_const m)
  obtain ⟨x₁, hx₁⟩ := hex_ne_x
  obtain ⟨t_ne, -, ht_ne_eq⟩ := cycShift_surj hn x₀ x₁
  have hex_ne_t : ∃ t, f (cycShift hn x₀ t) ≠ m := ⟨t_ne, ht_ne_eq.symm ▸ hx₁⟩
  let t₀ : ℕ := Nat.find hex_ne_t
  have ht₀_spec : f (cycShift hn x₀ t₀) ≠ m := Nat.find_spec hex_ne_t
  have ht₀_pos : 0 < t₀ := by
    by_contra h0
    have ht₀_eq : t₀ = 0 := by omega
    rw [ht₀_eq, cycShift_zero, hx₀] at ht₀_spec
    exact ht₀_spec rfl
  let i : Fin n := cycShift hn x₀ (t₀ - 1)
  have hfi : f i = m := by
    by_contra hne
    exact Nat.find_min hex_ne_t (by omega : t₀ - 1 < t₀) hne
  have hi_step : m < f (cycShift hn i 1) := by
    have heq : cycShift hn i 1 = cycShift hn x₀ t₀ := by
      rw [cycShift_add, Nat.sub_add_cancel ht₀_pos]
    rw [heq]
    exact lt_of_le_of_ne (hm_le _) ht₀_spec.symm
  let g : ℕ → Fin n := fun t ↦ f (cycShift hn i t)
  have hg0 : g 0 = m := by dsimp [g]; rw [cycShift_zero, hfi]
  have hgn : g n = m := by dsimp [g]; rw [cycShift_self, hfi]
  have hg01 : g 0 < g 1 := by rwa [hg0]
  obtain ⟨d_x₁, d_x₂, hd_ne, hd_drop₁, hd_drop₂⟩ := exists_two_drops hn hfP
  obtain ⟨d₁, hd₁_lt, rfl⟩ := cycShift_surj hn i d_x₁
  obtain ⟨d₂, hd₂_lt, rfl⟩ := cycShift_surj hn i d_x₂
  have hd12_ne : d₁ ≠ d₂ := fun heq ↦ hd_ne (heq ▸ rfl)
  rw [cycShift_add hn i d₁ 1] at hd_drop₁
  rw [cycShift_add hn i d₂ 1] at hd_drop₂
  change g (d₁ + 1) < g d₁ at hd_drop₁
  change g (d₂ + 1) < g d₂ at hd_drop₂
  have hd₁_ne0 : d₁ ≠ 0 := by
    intro h; rw [h, Nat.zero_add] at hd_drop₁; exact not_lt_of_ge (le_of_lt hg01) hd_drop₁
  have hd₂_ne0 : d₂ ≠ 0 := by
    intro h; rw [h, Nat.zero_add] at hd_drop₂; exact not_lt_of_ge (le_of_lt hg01) hd_drop₂
  have hex_j : ∃ t, 1 ≤ t ∧ t ≤ n - 2 ∧ g (t + 1) < g t := by
    by_cases h1 : d₁ = n - 1
    · exact ⟨d₂, by omega, by omega, hd_drop₂⟩
    · exact ⟨d₁, by omega, by omega, hd_drop₁⟩
  let t_j : ℕ := Nat.find hex_j
  obtain ⟨htj_ge1, htj_le, htj_drop⟩ := Nat.find_spec hex_j
  have hmono_j : ∀ t, 1 ≤ t → t ≤ t_j → g 1 ≤ g t :=
    mono_on_nat_range g 1 t_j fun t ht1 httj ↦ not_lt.mp fun hlt ↦
      Nat.find_min hex_j httj ⟨ht1, by omega, hlt⟩
  rcases lt_or_eq_of_le (hmono_j t_j htj_ge1 le_rfl) with hg1_lt | hg1_eq
  · exact Or.inr ⟨i, cycShift hn i t_j, fun x ↦ hfi ▸ hm_le x, hfi ▸ hi_step, hg1_lt⟩
  · obtain ⟨r_x₁, r_x₂, hr_ne, hr_rise₁, hr_rise₂⟩ := exists_two_rises hn hfR
    obtain ⟨r₁, hr₁_lt, rfl⟩ := cycShift_surj hn i r_x₁
    obtain ⟨r₂, hr₂_lt, rfl⟩ := cycShift_surj hn i r_x₂
    have hr12_ne : r₁ ≠ r₂ := fun heq ↦ hr_ne (heq ▸ rfl)
    rw [cycShift_add hn i r₁ 1] at hr_rise₁
    rw [cycShift_add hn i r₂ 1] at hr_rise₂
    change g r₁ < g (r₁ + 1) at hr_rise₁
    change g r₂ < g (r₂ + 1) at hr_rise₂
    have hex_r_pos : ∃ r, 1 ≤ r ∧ r < n ∧ g r < g (r + 1) := by
      by_cases h0 : r₁ = 0
      · exact ⟨r₂, by omega, hr₂_lt, hr_rise₂⟩
      · exact ⟨r₁, by omega, hr₁_lt, hr_rise₁⟩
    obtain ⟨r, hr_ge1, hr_lt_n, hr_rise⟩ := hex_r_pos
    have hr_gt_tj : t_j + 1 ≤ r := by
      by_contra hle
      rcases lt_or_eq_of_le (by omega : r ≤ t_j) with hlt | rfl
      · have hle1 : g (r + 1) ≤ g t_j := by
          by_contra hgt
          push Not at hgt
          have hle_tj := mono_on_nat_range g (r + 1) t_j (fun t _ httj ↦ not_lt.mp fun h ↦
            Nat.find_min hex_j httj ⟨by omega, by omega, h⟩) t_j (by omega) le_rfl
          exact not_lt_of_ge hle_tj hgt
        have hge1 : g 1 ≤ g r := hmono_j r hr_ge1 (by omega)
        exact absurd (lt_of_le_of_lt hge1 (lt_of_lt_of_le hr_rise (hg1_eq ▸ hle1))) (lt_irrefl _)
      · exact not_lt_of_ge (le_of_lt htj_drop) hr_rise
    have hr_le_n2 : r ≤ n - 2 := by
      by_contra hgt
      have heq : r + 1 = n := by omega
      rw [heq, hgn] at hr_rise
      exact not_lt_of_ge (hm_le _) hr_rise
    have hex_k : ∃ t, t_j + 1 ≤ t ∧ t ≤ n - 2 ∧ g t < g (t + 1) := ⟨r, hr_gt_tj, hr_le_n2, hr_rise⟩
    let t_k : ℕ := Nat.find hex_k
    obtain ⟨htk_ge, htk_le, htk_rise⟩ := Nat.find_spec hex_k
    have htk_le_j1 : g t_k ≤ g (t_j + 1) :=
      anti_on_nat_range g (t_j + 1) t_k (fun t ht httk ↦ not_lt.mp fun hlt ↦
        Nat.find_min hex_k httk ⟨ht, by omega, hlt⟩) t_k htk_ge le_rfl
    have hgk_lt_g1 : g t_k < g 1 := lt_of_le_of_lt htk_le_j1 (hg1_eq ▸ htj_drop)
    have hg0_lt_gk1 : g 0 < g (t_k + 1) := lt_of_le_of_lt (hg0 ▸ hm_le _) htk_rise
    exact Or.inl ⟨cycShift hn i 0, cycShift hn i 1, cycShift hn i t_k, cycShift hn i (t_k + 1),
      isOrientedSeq_cycShift_quadruple hn i (by omega) (by omega) (by omega) (by omega),
      not_isOrientedSeq_quadruple_of_zig_zag hg01 hgk_lt_g1 htk_rise hg0_lt_gk1⟩

/-- A transformation $\alpha : \mathrm{Fin}\,n \to \mathrm{Fin}\,n$ belongs to
$\mathcal{P}_n = \mathcal{OP}_n \cup \mathcal{OR}_n$ if and only if for every oriented quadruple
$[a, b, c, d]$, the image quadruple $[\alpha(a), \alpha(b), \alpha(c), \alpha(d)]$ is also
oriented. -/
theorem mem_orientationSet_iff_forall_quadruple_isOrientedSeq {n : ℕ} (α : Fin n → Fin n) :
    α ∈ orientationSet n ↔
      ∀ a b c d : Fin n, IsOrientedSeq [a, b, c, d] → IsOrientedSeq [α a, α b, α c, α d] := by
  refine ⟨fun hα a b c d hS ↦ ?_, fun hquad ↦ ?_⟩
  · rcases mem_orientationSet_iff.mp hα with hP | hR
    · exact hP.map_isOrientedSeq hS
    · exact hR.map_isOrientedSeq hS
  · by_contra hnot
    have hnotP : ¬ IsOrientationPreserving α := fun h ↦ hnot (mem_orientationSet_iff.mpr (Or.inl h))
    have hnotR : ¬ IsOrientationReversing α := fun h ↦ hnot (mem_orientationSet_iff.mpr (Or.inr h))
    have hn4 : 4 ≤ n := four_le_of_not_mem_orientationSet hnotP hnotR
    have hn : 0 < n := by omega
    let β : Fin n → Fin n := Fin.rev ∘ α
    have hcomp_rev : ∀ S : List (Fin n), (S.map β).map Fin.rev = S.map α := fun S ↦ by
      rw [List.map_map]
      exact congrArg S.map (funext fun x ↦ Fin.rev_rev (α x))
    have hβnotP : ¬ IsOrientationPreserving β := fun hβP ↦ hnotR <| by
      rw [isOrientationReversing_iff, ← hcomp_rev]
      exact (isOrientationReversing_rev n).map_isCyclicSeq (isOrientationPreserving_iff.mp hβP)
    have hβnotR : ¬ IsOrientationReversing β := fun hβR ↦ hnotP <| by
      rw [isOrientationPreserving_iff, ← hcomp_rev]
      exact (isOrientationReversing_rev n).map_isAntiCyclicSeq (isOrientationReversing_iff.mp hβR)
    rcases exists_min_step_or_unoriented_quadruple hn4 hnotP hnotR with
      ⟨a, b, c, d, hS, hnotS⟩ | ⟨i, j, hi_min, hi_step, hij⟩
    · exact hnotS (hquad a b c d hS)
    rcases exists_min_step_or_unoriented_quadruple hn4 hβnotP hβnotR with
      ⟨a, b, c, d, hS, hnotS⟩ | ⟨i', j', hi'_min, hi'_step, hi'j'⟩
    · apply hnotS
      exact (isOrientationReversing_rev n).map_isOrientedSeq (hquad a b c d hS)
    have hi'_max : ∀ x : Fin n, α x ≤ α i' := fun x ↦ Fin.rev_le_rev.mp (hi'_min x)
    have hi'_drop : α (cycShift hn i' 1) < α i' := Fin.rev_lt_rev.mp hi'_step
    have hi'j'_lt : α j' < α (cycShift hn i' 1) := Fin.rev_lt_rev.mp hi'j'
    have h2 : α (cycShift hn i 1) < α i' := lt_of_lt_of_le hij (hi'_max j)
    have h4 : α i < α (cycShift hn i' 1) := lt_of_le_of_lt (hi_min j') hi'j'_lt
    obtain ⟨s, hs_lt, hs_eq⟩ := cycShift_surj hn i i'
    have hs_ne0 : s ≠ 0 := by
      rintro rfl
      rw [cycShift_zero] at hs_eq
      subst hs_eq
      exact lt_irrefl _ (lt_trans hi_step h2)
    have hs_ne1 : s ≠ 1 := by
      rintro rfl
      subst hs_eq
      exact lt_irrefl _ h2
    have hs_ne_pred : s ≠ n - 1 := by
      intro hs_pred
      have hs1 : cycShift hn i' 1 = i := by
        rw [← hs_eq, cycShift_add, show s + 1 = n by omega, cycShift_self]
      rw [hs1] at h4
      exact lt_irrefl _ h4
    have hT_ori : IsOrientedSeq [i, cycShift hn i 1, i', cycShift hn i' 1] := by
      rw [← cycShift_zero hn i, ← hs_eq]
      simp only [cycShift_add, Nat.zero_add]
      exact isOrientedSeq_cycShift_quadruple hn i (by omega) (by omega) (by omega) (by omega)
    exact not_isOrientedSeq_quadruple_of_up_up_down_down hi_step h2 hi'_drop h4
      (hquad i (cycShift hn i 1) i' (cycShift hn i' 1) hT_ori)

/-- A transformation $\alpha : \mathrm{Fin}\,n \to \mathrm{Fin}\,n$ has the chord property if and
only if $\alpha \in \mathcal{P}_n = \mathcal{OP}_n \cup \mathcal{OR}_n$. -/
theorem hasChordProperty_iff_mem_orientationSet {n : ℕ} (α : Fin n → Fin n) :
    HasChordProperty α ↔ α ∈ orientationSet n :=
  (hasChordProperty_iff_forall_quadruple_isOrientedSeq α).trans
    (mem_orientationSet_iff_forall_quadruple_isOrientedSeq α).symm

/-- The submonoid of $\mathrm{End}(\mathrm{Fin}\,n)$ consisting of all transformations satisfying
the Euclidean chord intersection property. -/
def chordPropertySubmonoid (n : ℕ) : Submonoid (Function.End (Fin n)) where
  carrier := {α | HasChordProperty α}
  one_mem' := hasChordProperty_id
  mul_mem' hα hβ := hasChordProperty_iff.mpr fun a b c d h ↦
    hasChordProperty_iff.mp hα _ _ _ _ (hasChordProperty_iff.mp hβ a b c d h)

lemma chordPropertySubmonoid_def (n : ℕ) :
    (chordPropertySubmonoid n).carrier = {α | HasChordProperty α} := rfl

@[simp] lemma coe_chordPropertySubmonoid (n : ℕ) :
    (chordPropertySubmonoid n : Set (Function.End (Fin n))) = {α | HasChordProperty α} := rfl

@[simp, grind =] lemma mem_chordPropertySubmonoid_iff {n : ℕ} {α : Function.End (Fin n)} :
    α ∈ chordPropertySubmonoid n ↔ HasChordProperty α := Iff.rfl

/-- The submonoid of chord-intersection-preserving transformations on $\mathrm{Fin}\,n$ coincides
with the orientation submonoid $\mathcal{P}_n$. -/
theorem chordPropertySubmonoid_eq_orientationSubmonoid (n : ℕ) :
    chordPropertySubmonoid n = orientationSubmonoid n := by
  ext α
  rw [mem_chordPropertySubmonoid_iff, mem_orientationSubmonoid_iff]
  exact hasChordProperty_iff_mem_orientationSet α

end QuadruplesAndChords

/-! ### Four-point chord benchmarks and non-vacuity witnesses -/

section Figure1Examples

/-- On the four-point unit circle, the opposite chords $13$ and $02$ intersect. -/
theorem fig1_chords_intersect : (circleChord 4 1 3 ∩ circleChord 4 0 2).Nonempty := by
  rw [circleChord_inter_nonempty_iff_isOrientedSeq]
  exact isOrientedSeq_iff.mpr (Or.inr ((isAntiCyclicSeq_iff_exists_rotate_isChain _).mpr
    ⟨2, by decide⟩))

/-- The four-point transformation $0 \mapsto 0, 1 \mapsto 0, 2 \mapsto 3, 3 \mapsto 2$ on
$\mathrm{Fin}\,4$. -/
def fig1MapB : Fin 4 → Fin 4 := ![0, 0, 3, 2]

lemma fig1MapB_def : fig1MapB = ![0, 0, 3, 2] := rfl

@[simp, grind =] lemma fig1MapB_zero : fig1MapB 0 = 0 := rfl
@[simp, grind =] lemma fig1MapB_one : fig1MapB 1 = 0 := rfl
@[simp, grind =] lemma fig1MapB_two : fig1MapB 2 = 3 := rfl
@[simp, grind =] lemma fig1MapB_three : fig1MapB 3 = 2 := rfl

/-- The transformation `fig1MapB` is orientation-reversing ($\mathrm{fig1MapB} \in
\mathcal{OR}_4$). -/
theorem fig1MapB_mem_orientationReversingSet : fig1MapB ∈ orientationReversingSet 4 :=
  mem_orientationReversingSet_iff.mpr
    (isOrientationReversing_iff.mpr
      ((isAntiCyclicSeq_iff_exists_rotate_isChain _).mpr ⟨2, by decide⟩))

/-- The transformation `fig1MapB` belongs to $\mathcal{P}_4$. -/
theorem fig1MapB_mem_orientationSet : fig1MapB ∈ orientationSet 4 :=
  mem_orientationSet_iff.mpr (Or.inr fig1MapB_mem_orientationReversingSet)

/-- The transformation `fig1MapB` satisfies the Euclidean chord intersection property. -/
theorem hasChordProperty_fig1MapB : HasChordProperty fig1MapB :=
  (hasChordProperty_iff_mem_orientationSet fig1MapB).mpr fig1MapB_mem_orientationSet

/-- The transformation `fig1MapB` has image cardinality (rank) equal to $3$. -/
theorem card_image_fig1MapB : (Finset.univ.image fig1MapB).card = 3 := by decide

/-- Under `fig1MapB`, the image chords joining $1, 3$ and $0, 2$ have nonempty intersection. -/
theorem fig1MapB_chords_intersect :
    (circleChord 4 (fig1MapB 1) (fig1MapB 3) ∩
      circleChord 4 (fig1MapB 0) (fig1MapB 2)).Nonempty :=
  hasChordProperty_iff.mp hasChordProperty_fig1MapB 1 0 3 2 fig1_chords_intersect

/-- The four-point permutation $0 \mapsto 0, 1 \mapsto 1, 2 \mapsto 3, 3 \mapsto 2$ on
$\mathrm{Fin}\,4$. -/
def fig1MapC : Fin 4 → Fin 4 := ![0, 1, 3, 2]

lemma fig1MapC_def : fig1MapC = ![0, 1, 3, 2] := rfl

@[simp, grind =] lemma fig1MapC_zero : fig1MapC 0 = 0 := rfl
@[simp, grind =] lemma fig1MapC_one : fig1MapC 1 = 1 := rfl
@[simp, grind =] lemma fig1MapC_two : fig1MapC 2 = 3 := rfl
@[simp, grind =] lemma fig1MapC_three : fig1MapC 3 = 2 := rfl

/-- Under `fig1MapC`, the image chords joining $1, 3$ and $0, 2$ are disjoint. -/
theorem fig1MapC_chords_disjoint :
    Disjoint (circleChord 4 (fig1MapC 1) (fig1MapC 3))
      (circleChord 4 (fig1MapC 0) (fig1MapC 2)) := by
  rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty,
    circleChord_inter_nonempty_iff_isOrientedSeq]
  simp only [fig1MapC_one, fig1MapC_three, fig1MapC_zero, fig1MapC_two]
  exact (isOrientedSeq_rotate_iff ([1, 0, 2, 3] : List (Fin 4)) 1).not.mp
    (not_isOrientedSeq_quadruple_of_up_up_down_down
      (by decide) (by decide) (by decide) (by decide))

/-- The transformation `fig1MapC` does not satisfy the Euclidean chord intersection property. -/
theorem not_hasChordProperty_fig1MapC : ¬ HasChordProperty fig1MapC := by
  intro h
  have hne := hasChordProperty_iff.mp h 1 0 3 2 fig1_chords_intersect
  rw [Set.disjoint_iff_inter_eq_empty.mp fig1MapC_chords_disjoint] at hne
  exact hne.ne_empty rfl

/-- The transformation `fig1MapC` does not belong to $\mathcal{P}_4$. -/
theorem fig1MapC_notMem_orientationSet : fig1MapC ∉ orientationSet 4 :=
  mt (hasChordProperty_iff_mem_orientationSet fig1MapC).mpr not_hasChordProperty_fig1MapC

end Figure1Examples

end Papers.arxiv_2201_05879

end
