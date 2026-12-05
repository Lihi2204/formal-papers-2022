module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy Brazas, "Constructing arcs from
   paths using Zorn's Lemma", arXiv:2207.07242v1, https://arxiv.org/abs/2207.07242, DOI:
   https://doi.org/10.1216/rmj.2024.54.965. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_07242.Defs
public import Papers.arxiv_2207_07242.LoopReduction
public import Papers.arxiv_2207_07242.DeltaHausdorff
public import Mathlib.Order.Interval.Set.ProjIcc
public import Mathlib.Topology.Compactness.DeltaGeneratedSpace

/-!
# Example 7: $\Delta$-Generated and Arcwise Connected Counterexamples (Section 2)

Formalization of Section 2, Example 7 (`arxiv_Constructing_arcs_from_paths.tex:209-211`) of
Jeremy Brazas, *Constructing arcs from paths using Zorn's Lemma* (`arXiv:2207.07242v1`):

- The quotient space $X = [-1, 1]/\mathord{\sim}$ identifying $-\frac{n}{n+1} \sim \frac{n}{n+1}$
  for all $n \in \mathbb{N}$ (`Example7SpaceX`), together with proofs that $X$ is
  $\Delta$-generated (`deltaGeneratedSpace_example7SpaceX`) and path-connected, does not permit
  loop deletion (`not_permitsLoopDeletion_example7SpaceX`), is not $\Delta$-Hausdorff
  (`not_deltaHausdorffSpace_example7SpaceX`), and is not arcwise connected
  (`not_arcwiseConnectedSpace_example7SpaceX`).
- The quotient space $Y$ obtained by attaching a copy of $[0, 1]$ to $X$ at $0 \sim a = [-1]$ and
  $1 \sim b = [1]$ (`Example7SpaceY`), together with proofs that $Y$ is $\Delta$-generated
  (`deltaGeneratedSpace_example7SpaceY`), path-connected, and arcwise connected
  (`arcwiseConnectedSpace_example7SpaceY`), yet neither permits loop deletion
  (`not_permitsLoopDeletion_example7SpaceY`) nor is $\Delta$-Hausdorff
  (`not_deltaHausdorffSpace_example7SpaceY`), showing that the converse of Theorem 6 fails.

## Main declarations

- `Papers.arxiv_2207_07242.Example7SpaceX`,
  `Papers.arxiv_2207_07242.deltaGeneratedSpace_example7SpaceX`,
  `Papers.arxiv_2207_07242.not_permitsLoopDeletion_example7SpaceX`,
  `Papers.arxiv_2207_07242.not_deltaHausdorffSpace_example7SpaceX`,
  `Papers.arxiv_2207_07242.not_arcwiseConnectedSpace_example7SpaceX`
- `Papers.arxiv_2207_07242.Example7SpaceY`,
  `Papers.arxiv_2207_07242.isClosedEmbedding_example7AttachedArc`,
  `Papers.arxiv_2207_07242.deltaGeneratedSpace_example7SpaceY`,
  `Papers.arxiv_2207_07242.arcwiseConnectedSpace_example7SpaceY`,
  `Papers.arxiv_2207_07242.not_permitsLoopDeletion_example7SpaceY`,
  `Papers.arxiv_2207_07242.not_deltaHausdorffSpace_example7SpaceY`
-/

public section

open Filter Function Order Set Topology
open scoped unitInterval

namespace Papers.arxiv_2207_07242

/-! ### Example 7: Counterexamples $X = [-1, 1]/\mathord{\sim}$ and $Y$ (Section 2, L209-211) -/

/-- The positive identification point $\frac{n}{n+1} \in [-1, 1]$ in Example 7. -/
noncomputable def example7PosPt (n : ℕ) : Icc (-1 : ℝ) 1 :=
  ⟨(n : ℝ) / ((n : ℝ) + 1),
    (div_nonneg (Nat.cast_nonneg n) (by positivity)).trans' (by norm_num),
    (div_le_one (by positivity)).mpr (by linarith)⟩

/-- The negative identification point $-\frac{n}{n+1} \in [-1, 1]$ in Example 7. -/
noncomputable def example7NegPt (n : ℕ) : Icc (-1 : ℝ) 1 :=
  ⟨-(n : ℝ) / ((n : ℝ) + 1),
    by rw [neg_div, neg_le_neg_iff]; exact (div_le_one (by positivity)).mpr (by linarith),
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n))
      (by positivity)).trans (by norm_num)⟩

/-- The equivalence relation on $[-1, 1]$ identifying $-\frac{n}{n+1} \sim \frac{n}{n+1}$ for each
$n \in \mathbb{N}$ (Section 2, Example 7, L209-211). -/
def example7Rel (s t : Icc (-1 : ℝ) 1) : Prop :=
  s = t ∨
    ∃ n : ℕ,
      (s = example7NegPt n ∧ t = example7PosPt n) ∨
        (s = example7PosPt n ∧ t = example7NegPt n)

private theorem abs_example7PosPt (n : ℕ) :
    |(example7PosPt n : ℝ)| = (n : ℝ) / ((n : ℝ) + 1) :=
  abs_of_nonneg (div_nonneg (Nat.cast_nonneg n) (by positivity))

private theorem abs_example7NegPt (n : ℕ) :
    |(example7NegPt n : ℝ)| = (n : ℝ) / ((n : ℝ) + 1) := by
  dsimp [example7NegPt]; rw [neg_div, abs_neg]
  exact abs_of_nonneg (div_nonneg (Nat.cast_nonneg n) (by positivity))

private theorem abs_example7PosPt_lt_one (n : ℕ) : |(example7PosPt n : ℝ)| < 1 := by
  rw [abs_example7PosPt, div_lt_one (by positivity)]; linarith

private theorem abs_example7NegPt_lt_one (n : ℕ) : |(example7NegPt n : ℝ)| < 1 := by
  rw [abs_example7NegPt, div_lt_one (by positivity)]; linarith

private theorem example7Rel_neg_val {s t : Icc (-1 : ℝ) 1} {n : ℕ}
    (h : (s = example7NegPt n ∧ t = example7PosPt n) ∨
      (s = example7PosPt n ∧ t = example7NegPt n)) : (t : ℝ) = -(s : ℝ) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> · dsimp [example7NegPt, example7PosPt]; ring

private theorem example7Rel_abs_eq {s t : Icc (-1 : ℝ) 1} (h : example7Rel s t) :
    |(s : ℝ)| = |(t : ℝ)| := by
  rcases h with rfl | ⟨n, hn⟩
  · rfl
  · rw [example7Rel_neg_val hn, abs_neg]

theorem example7Rel_equivalence : Equivalence example7Rel where
  refl _ := Or.inl rfl
  symm h := by
    rcases h with rfl | ⟨n, hn | hn⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨n, Or.inr ⟨hn.2, hn.1⟩⟩
    · exact Or.inr ⟨n, Or.inl ⟨hn.2, hn.1⟩⟩
  trans h₁ h₂ := by
    rcases h₁ with rfl | ⟨n, hn⟩
    · exact h₂
    · rcases h₂ with rfl | ⟨m, hm⟩
      · exact Or.inr ⟨n, hn⟩
      · exact Or.inl (Subtype.ext (by linarith [example7Rel_neg_val hn, example7Rel_neg_val hm]))

/-- The setoid on $[-1, 1]$ identifying $-\frac{n}{n+1} \sim \frac{n}{n+1}$ for all
$n \in \mathbb{N}$ (defined as a `def` to avoid polluting global `Setoid` synthesis). -/
def example7Setoid : Setoid (Icc (-1 : ℝ) 1) where
  r := example7Rel
  iseqv := example7Rel_equivalence

/-- The quotient space $X = [-1, 1]/\mathord{\sim}$ of Section 2, Example 7 (L209-211), where
$-\frac{n}{n+1} \sim \frac{n}{n+1}$ for all $n \in \mathbb{N}$. -/
def Example7SpaceX : Type := Quotient example7Setoid

instance : TopologicalSpace Example7SpaceX :=
  inferInstanceAs (TopologicalSpace (Quotient example7Setoid))

/-- The quotient projection $q : [-1, 1] \to X$ in Example 7. -/
def example7QuotMap (s : Icc (-1 : ℝ) 1) : Example7SpaceX :=
  Quotient.mk example7Setoid s

private theorem continuous_example7QuotMap : Continuous example7QuotMap := by
  let _ := example7Setoid
  exact continuous_quotient_mk'

/-- The image $a = [-1] \in X$ in Example 7 (L210). -/
def example7PtA : Example7SpaceX :=
  example7QuotMap ⟨-1, by norm_num, by norm_num⟩

/-- The image $b = [1] \in X$ in Example 7 (L210). -/
def example7PtB : Example7SpaceX :=
  example7QuotMap ⟨1, by norm_num, by norm_num⟩

theorem example7PtA_ne_example7PtB : example7PtA ≠ example7PtB := by
  intro h
  rcases (Quotient.exact h : example7Rel _ _) with heq | ⟨n, ⟨h1, _⟩ | ⟨h1, _⟩⟩
  · have : (-1 : ℝ) = 1 := congrArg Subtype.val heq; norm_num at this
  · have := abs_example7NegPt_lt_one n; rw [← h1] at this; norm_num at this
  · have := abs_example7PosPt_lt_one n; rw [← h1] at this; norm_num at this

instance : Nonempty Example7SpaceX := ⟨example7PtA⟩

/-- Example 7 (Section 2, L209-211): $X = [-1, 1]/\mathord{\sim}$ is path-connected. -/
instance : PathConnectedSpace Example7SpaceX where
  nonempty := inferInstance
  joined x y := by
    refine Quotient.inductionOn₂ x y fun s t ↦ ?_
    exact ⟨{
      toFun := fun u : I ↦ example7QuotMap
        ⟨(1 - (u : ℝ)) * (s : ℝ) + (u : ℝ) * (t : ℝ),
          by nlinarith [u.2.1, u.2.2, s.2.1, t.2.1],
          by nlinarith [u.2.1, u.2.2, s.2.2, t.2.2]⟩
      continuous_toFun := continuous_example7QuotMap.comp (by fun_prop)
      source' := by congr 1; ext; simp
      target' := by congr 1; ext; simp }⟩

/-- Section 2, L210: "As a quotient of a closed interval, $X$ is $\Delta$-generated." -/
theorem deltaGeneratedSpace_example7SpaceX : DeltaGeneratedSpace Example7SpaceX := by
  have hR : DeltaGeneratedSpace ℝ :=
    (Homeomorph.funUnique (Fin 1) ℝ).isQuotientMap.isGeneratedBy
  have hIcc : DeltaGeneratedSpace (Icc (-1 : ℝ) 1) :=
    (isQuotientMap_projIcc (a := (-1 : ℝ)) (b := 1) (h := by norm_num)).isGeneratedBy
  let _ := example7Setoid
  exact Quotient.isGeneratedBy

instance : DeltaGeneratedSpace Example7SpaceX :=
  deltaGeneratedSpace_example7SpaceX

/-- The canonical quotient path $\alpha : [0, 1] \to X$ from $a = [-1]$ to $b = [1]$ given by
$t \mapsto [2t - 1]$. -/
noncomputable def example7Path : Path example7PtA example7PtB where
  toFun t := example7QuotMap ⟨2 * (t : ℝ) - 1, by linarith [t.2.1], by linarith [t.2.2]⟩
  continuous_toFun := continuous_example7QuotMap.comp (by fun_prop)
  source' := by dsimp [example7PtA]; congr 1; ext; norm_num
  target' := by dsimp [example7PtB]; congr 1; ext; norm_num

private noncomputable def example7SeqA (n : ℕ) : I :=
  ⟨1 / (2 * ((n : ℝ) + 2)), by positivity,
    (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩

private noncomputable def example7SeqB (n : ℕ) : I :=
  ⟨1 - 1 / (2 * ((n : ℝ) + 2)),
    sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])),
    sub_le_self 1 (by positivity)⟩

private theorem example7SeqA_antitone : Antitone example7SeqA := fun m n hmn ↦ by
  change (1 / (2 * ((n : ℝ) + 2))) ≤ 1 / (2 * ((m : ℝ) + 2))
  have hm : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

private theorem example7SeqB_monotone : Monotone example7SeqB := fun m n hmn ↦ by
  change (example7SeqB m : ℝ) ≤ (example7SeqB n : ℝ)
  exact sub_le_sub_left
    (show (example7SeqA n : ℝ) ≤ (example7SeqA m : ℝ) from example7SeqA_antitone hmn) 1

private theorem example7SeqA_zero_lt_SeqB_zero : example7SeqA 0 < example7SeqB 0 := by
  change (example7SeqA 0 : ℝ) < (example7SeqB 0 : ℝ)
  dsimp [example7SeqA, example7SeqB]; norm_num

private theorem example7SeqA_tendsto : Tendsto example7SeqA atTop (𝓝 0) := by
  rw [tendsto_subtype_rng]
  have h : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / ((n + 1 : ℕ) + 1 : ℝ))) atTop
      (𝓝 ((1 / 2 : ℝ) * 0)) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).const_mul _
  rw [mul_zero] at h
  refine h.congr fun n ↦ ?_
  change _ = (1 / (2 * ((n : ℝ) + 2)))
  push_cast
  have hne : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
  have hne2 : (n : ℝ) + 2 ≠ 0 := by positivity
  field_simp; ring

private theorem example7SeqB_tendsto : Tendsto example7SeqB atTop (𝓝 1) := by
  rw [tendsto_subtype_rng]
  have h := tendsto_const_nhds (x := (1 : ℝ)) |>.sub (tendsto_subtype_rng.mp example7SeqA_tendsto)
  change Tendsto (fun x : ℕ ↦ (1 : ℝ) - (example7SeqA x : ℝ)) atTop (𝓝 (1 : ℝ))
  simpa using h

private theorem example7Path_seqA_eq_seqB (n : ℕ) :
    example7Path (example7SeqA n) = example7Path (example7SeqB n) := by
  apply Quotient.sound
  refine Or.inr ⟨n + 1, Or.inl ⟨Subtype.ext ?_, Subtype.ext ?_⟩⟩
  · dsimp [example7SeqA, example7NegPt]; push_cast
    have hne : (n : ℝ) + 2 ≠ 0 := by positivity
    field_simp; ring
  · dsimp [example7SeqB, example7PosPt]; push_cast
    have hne : (n : ℝ) + 2 ≠ 0 := by positivity
    field_simp; ring

/-- Example 7 (Section 2, L209-211): $X = [-1, 1]/\mathord{\sim}$ does not permit loop
deletion. -/
theorem not_permitsLoopDeletion_example7SpaceX :
    ¬ PermitsLoopDeletion Example7SpaceX := fun _ ↦
  example7PtA_ne_example7PtB
    (PermitsLoopDeletion.eq_of_antitone_monotone_tendsto example7Path
      example7SeqA_antitone example7SeqB_monotone example7SeqA_zero_lt_SeqB_zero
      example7SeqA_tendsto example7SeqB_tendsto example7Path_seqA_eq_seqB)

/-- Example 7 (Section 2, L209-211): $X = [-1, 1]/\mathord{\sim}$ is not $\Delta$-Hausdorff. -/
theorem not_deltaHausdorffSpace_example7SpaceX :
    ¬ DeltaHausdorffSpace Example7SpaceX := fun _ ↦
  not_permitsLoopDeletion_example7SpaceX inferInstance

/-- The continuous absolute-value map $\pi : X \to [0, 1]$, $[x] \mapsto |x|$, used to prove that
no injective path joins $a = [-1]$ and $b = [1]$ in $X$. -/
def example7AbsMap : Example7SpaceX → I :=
  Quotient.lift
    (fun s : Icc (-1 : ℝ) 1 ↦ ⟨|(s : ℝ)|, abs_nonneg _, abs_le.mpr ⟨s.2.1, s.2.2⟩⟩)
    (fun _ _ h ↦ Subtype.ext (example7Rel_abs_eq h))

private theorem continuous_example7AbsMap : Continuous example7AbsMap := by
  let _ := example7Setoid
  exact Continuous.quotient_lift (by fun_prop) _

private theorem example7AbsMap_eq_one_iff (z : Example7SpaceX) :
    example7AbsMap z = 1 ↔ z = example7PtA ∨ z = example7PtB := by
  refine Quotient.inductionOn z fun s ↦ ?_
  constructor
  · intro h
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp (congrArg Subtype.val h) with hs1 | hs1
    · exact Or.inr (congrArg example7QuotMap (Subtype.ext hs1))
    · exact Or.inl (congrArg example7QuotMap (Subtype.ext hs1))
  · rintro (h | h) <;>
    · apply Subtype.ext; change |(s : ℝ)| = 1
      rw [example7Rel_abs_eq (Quotient.exact h)]; norm_num

private theorem example7AbsMap_eq_posPt_iff (n : ℕ) (z : Example7SpaceX) :
    (example7AbsMap z : ℝ) = (n : ℝ) / ((n : ℝ) + 1) ↔
      z = example7QuotMap (example7PosPt n) := by
  refine Quotient.inductionOn z fun s ↦ ?_
  constructor
  · intro h
    change |(s : ℝ)| = (n : ℝ) / ((n : ℝ) + 1) at h
    rcases abs_eq (div_nonneg (Nat.cast_nonneg n) (by positivity)) |>.mp h with hpos | hneg
    · exact Quotient.sound (Or.inl (Subtype.ext hpos))
    · refine Quotient.sound (Or.inr ⟨n, Or.inl ⟨Subtype.ext ?_, rfl⟩⟩)
      rw [hneg]; dsimp [example7NegPt]; ring
  · intro h
    change |(s : ℝ)| = (n : ℝ) / ((n : ℝ) + 1)
    rw [example7Rel_abs_eq (Quotient.exact h), abs_example7PosPt]

/-- In $X = [-1, 1]/\mathord{\sim}$, there is no injective path from $a = [-1]$ to $b = [1]$. -/
theorem not_exists_injective_path_example7SpaceX :
    ¬ ∃ γ : Path example7PtA example7PtB, Injective γ := by
  rintro ⟨γ, hγ⟩
  let mid : I := ⟨1 / 2, by norm_num, by norm_num⟩
  have hmid0 : mid ≠ 0 := fun h ↦ by
    have : (1 / 2 : ℝ) = 0 := congrArg Subtype.val h; norm_num at this
  have hmid1 : mid ≠ 1 := fun h ↦ by
    have : (1 / 2 : ℝ) = 1 := congrArg Subtype.val h; norm_num at this
  have habs_ne : example7AbsMap (γ mid) ≠ 1 := by
    rw [Ne, example7AbsMap_eq_one_iff]
    exact not_or.mpr ⟨fun h ↦ hmid0 (hγ (h.trans γ.source.symm)),
      fun h ↦ hmid1 (hγ (h.trans γ.target.symm))⟩
  have habs_lt : (example7AbsMap (γ mid) : ℝ) < 1 :=
    lt_of_le_of_ne (example7AbsMap (γ mid)).2.2 (fun h ↦ habs_ne (Subtype.ext h))
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr habs_lt)
  have hlt_n : (example7AbsMap (γ mid) : ℝ) < (n : ℝ) / ((n : ℝ) + 1) := by
    have : 1 - 1 / ((n : ℝ) + 1) = (n : ℝ) / ((n : ℝ) + 1) := by
      have hne : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp; ring
    linarith
  let v : I := ⟨(n : ℝ) / ((n : ℝ) + 1), div_nonneg (Nat.cast_nonneg n) (by positivity),
    (div_le_one (by positivity)).mpr (by linarith)⟩
  let g : I → I := example7AbsMap ∘ γ
  have hg : Continuous g := continuous_example7AbsMap.comp γ.continuous
  have hg0 : g 0 = 1 := by
    dsimp [g]; rw [γ.source, (example7AbsMap_eq_one_iff example7PtA).mpr (Or.inl rfl)]
  have hg1 : g 1 = 1 := by
    dsimp [g]; rw [γ.target, (example7AbsMap_eq_one_iff example7PtB).mpr (Or.inr rfl)]
  obtain ⟨s₁, hs₁_mem, hs₁_eq⟩ :=
    intermediate_value_Icc' (show (0 : I) ≤ mid from mid.2.1) hg.continuousOn
      (⟨hlt_n.le, hg0.symm ▸ v.2.2⟩ : v ∈ Icc (g mid) (g 0))
  obtain ⟨s₂, hs₂_mem, hs₂_eq⟩ :=
    intermediate_value_Icc (show mid ≤ (1 : I) from mid.2.2) hg.continuousOn
      (⟨hlt_n.le, hg1.symm ▸ v.2.2⟩ : v ∈ Icc (g mid) (g 1))
  have hs₁₂ : s₁ = s₂ := hγ (((example7AbsMap_eq_posPt_iff n (γ s₁)).mp
    (congrArg Subtype.val hs₁_eq)).trans ((example7AbsMap_eq_posPt_iff n (γ s₂)).mp
    (congrArg Subtype.val hs₂_eq)).symm)
  rw [le_antisymm hs₁_mem.2 (hs₁₂ ▸ hs₂_mem.1)] at hs₁_eq
  exact hlt_n.ne (congrArg Subtype.val hs₁_eq)

/-- Example 7 (Section 2, L209-211): $X = [-1, 1]/\mathord{\sim}$ is not arcwise connected. -/
theorem not_arcwiseConnectedSpace_example7SpaceX :
    ¬ ArcwiseConnectedSpace Example7SpaceX := by
  intro _
  obtain ⟨γ, hγ⟩ := ArcwiseConnectedSpace.exists_isEmbedding_path example7PtA_ne_example7PtB
  exact not_exists_injective_path_example7SpaceX ⟨γ, hγ.injective⟩

/-! #### The space $Y$ obtained by attaching $[0, 1]$ to $X$ at $0 \sim a$ and $1 \sim b$ -/

private def example7ClassA : Set (Icc (-1 : ℝ) 1 ⊕ I) :=
  {Sum.inl ⟨-1, by norm_num, by norm_num⟩, Sum.inr 0}

private def example7ClassB : Set (Icc (-1 : ℝ) 1 ⊕ I) :=
  {Sum.inl ⟨1, by norm_num, by norm_num⟩, Sum.inr 1}

private noncomputable def example7ClassPt (n : ℕ) : Set (Icc (-1 : ℝ) 1 ⊕ I) :=
  {Sum.inl (example7NegPt n), Sum.inl (example7PosPt n)}

/-- The equivalence relation on $[-1, 1] \sqcup [0, 1]$ defining the space $Y$ of Example 7
(Section 2, L210-211) by identifying $-\frac{n}{n+1} \sim \frac{n}{n+1}$ in $[-1, 1]$,
$0 \in [0, 1]$ with $-1 \in [-1, 1]$, and $1 \in [0, 1]$ with $1 \in [-1, 1]$. -/
def example7RelY (p q : Icc (-1 : ℝ) 1 ⊕ I) : Prop :=
  p = q ∨
    (p ∈ example7ClassA ∧ q ∈ example7ClassA) ∨
    (p ∈ example7ClassB ∧ q ∈ example7ClassB) ∨
    ∃ n : ℕ, p ∈ example7ClassPt n ∧ q ∈ example7ClassPt n

private theorem mem_classPt_abs {n : ℕ} {x : Icc (-1 : ℝ) 1 ⊕ I}
    (hx : x ∈ example7ClassPt n) :
    ∃ s : Icc (-1 : ℝ) 1, x = Sum.inl s ∧ |(s : ℝ)| = (n : ℝ) / ((n : ℝ) + 1) := by
  rcases hx with rfl | hpos
  · exact ⟨example7NegPt n, rfl, abs_example7NegPt n⟩
  · rw [mem_singleton_iff.mp hpos]; exact ⟨example7PosPt n, rfl, abs_example7PosPt n⟩

private theorem example7ClassA_disjoint_classB :
    Disjoint example7ClassA example7ClassB := Set.disjoint_left.mpr fun _ hxA hxB ↦ by
  rcases hxA with rfl | hxA <;> rcases hxB with hxB | hxB
  · have : (-1 : ℝ) = 1 := congrArg Subtype.val (Sum.inl.inj hxB); norm_num at this
  · exact Sum.inl_ne_inr (mem_singleton_iff.mp hxB)
  · rw [mem_singleton_iff.mp hxA] at hxB; exact Sum.inr_ne_inl hxB
  · have : (0 : ℝ) = 1 := congrArg Subtype.val
      (Sum.inr.inj ((mem_singleton_iff.mp hxA).symm.trans (mem_singleton_iff.mp hxB)))
    norm_num at this

private theorem class_disjoint_pt {a : Icc (-1 : ℝ) 1} {u : I} (ha : |(a : ℝ)| = 1) (n : ℕ) :
    Disjoint ({Sum.inl a, Sum.inr u} : Set (Icc (-1 : ℝ) 1 ⊕ I)) (example7ClassPt n) :=
  Set.disjoint_left.mpr fun _ hx hpt ↦ by
    rcases mem_classPt_abs hpt with ⟨s, rfl, hsn⟩
    rcases hx with h | h
    · have hlt : (n : ℝ) / ((n : ℝ) + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      rw [Sum.inl.inj h] at hsn; linarith
    · exact Sum.inl_ne_inr (mem_singleton_iff.mp h)

private theorem example7Pt_index_eq {n m : ℕ} {x : Icc (-1 : ℝ) 1 ⊕ I}
    (hn : x ∈ example7ClassPt n) (hm : x ∈ example7ClassPt m) : n = m := by
  rcases mem_classPt_abs hn with ⟨s, rfl, hsn⟩
  rcases mem_classPt_abs hm with ⟨t, hst, htm⟩
  cases Sum.inl.inj hst
  have heq : (n : ℝ) / ((n : ℝ) + 1) = (m : ℝ) / ((m : ℝ) + 1) := hsn.symm.trans htm
  have hmul := (div_eq_div_iff (by positivity : (0 : ℝ) < (n : ℝ) + 1).ne'
    (by positivity : (0 : ℝ) < (m : ℝ) + 1).ne').mp heq
  exact_mod_cast (by linarith : (n : ℝ) = (m : ℝ))

theorem example7RelY_equivalence : Equivalence example7RelY where
  refl _ := Or.inl rfl
  symm h := by
    rcases h with rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨n, h1, h2⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨h2, h1⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨n, h2, h1⟩))
  trans h₁ h₂ := by
    rcases h₁ with rfl | ⟨hpA, hqA⟩ | ⟨hpB, hqB⟩ | ⟨n, hpn, hqn⟩
    · exact h₂
    · rcases h₂ with rfl | ⟨_, hrA⟩ | ⟨hqB, _⟩ | ⟨m, hqm, _⟩
      · exact Or.inr (Or.inl ⟨hpA, hqA⟩)
      · exact Or.inr (Or.inl ⟨hpA, hrA⟩)
      · exact (Set.disjoint_left.mp example7ClassA_disjoint_classB hqA hqB).elim
      · exact (Set.disjoint_left.mp (class_disjoint_pt (by norm_num) m) hqA hqm).elim
    · rcases h₂ with rfl | ⟨hqA, _⟩ | ⟨_, hrB⟩ | ⟨m, hqm, _⟩
      · exact Or.inr (Or.inr (Or.inl ⟨hpB, hqB⟩))
      · exact (Set.disjoint_left.mp example7ClassA_disjoint_classB hqA hqB).elim
      · exact Or.inr (Or.inr (Or.inl ⟨hpB, hrB⟩))
      · exact (Set.disjoint_left.mp (class_disjoint_pt (by norm_num) m) hqB hqm).elim
    · rcases h₂ with rfl | ⟨hqA, _⟩ | ⟨hqB, _⟩ | ⟨m, hqm, hrm⟩
      · exact Or.inr (Or.inr (Or.inr ⟨n, hpn, hqn⟩))
      · exact (Set.disjoint_left.mp (class_disjoint_pt (by norm_num) n) hqA hqn).elim
      · exact (Set.disjoint_left.mp (class_disjoint_pt (by norm_num) n) hqB hqn).elim
      · cases example7Pt_index_eq hqn hqm; exact Or.inr (Or.inr (Or.inr ⟨n, hpn, hrm⟩))

/-- The setoid on $[-1, 1] \sqcup [0, 1]$ defining the space $Y$ of Example 7 (defined as a `def`
to avoid polluting global `Setoid` synthesis). -/
def example7SetoidY : Setoid (Icc (-1 : ℝ) 1 ⊕ I) where
  r := example7RelY
  iseqv := example7RelY_equivalence

/-- The quotient space $Y$ of Section 2, Example 7 (L210-211), obtained by attaching a copy of
$[0, 1]$ to $X = [-1, 1]/\mathord{\sim}$ via $0 \sim a = [-1]$ and $1 \sim b = [1]$. -/
def Example7SpaceY : Type := Quotient example7SetoidY

instance : TopologicalSpace Example7SpaceY :=
  inferInstanceAs (TopologicalSpace (Quotient example7SetoidY))

/-- The quotient projection $q_Y : [-1, 1] \sqcup [0, 1] \to Y$ in Example 7. -/
def example7QuotMapY (p : Icc (-1 : ℝ) 1 ⊕ I) : Example7SpaceY :=
  Quotient.mk example7SetoidY p

private theorem example7RelY_inl_iff (s t : Icc (-1 : ℝ) 1) :
    example7RelY (Sum.inl s) (Sum.inl t) ↔ example7Rel s t := by
  constructor
  · rintro (heq | ⟨hsA, htA⟩ | ⟨hsB, htB⟩ | ⟨n, hsn, htn⟩)
    · exact Or.inl (Sum.inl.inj heq)
    · rcases hsA with hs1 | hs2 <;> rcases htA with ht1 | ht2
      · exact Or.inl (Sum.inl.inj (hs1.trans ht1.symm))
      · exact (Sum.inl_ne_inr (mem_singleton_iff.mp ht2)).elim
      · exact (Sum.inl_ne_inr (mem_singleton_iff.mp hs2)).elim
      · exact (Sum.inl_ne_inr (mem_singleton_iff.mp hs2)).elim
    · rcases hsB with hs1 | hs2 <;> rcases htB with ht1 | ht2
      · exact Or.inl (Sum.inl.inj (hs1.trans ht1.symm))
      · exact (Sum.inl_ne_inr (mem_singleton_iff.mp ht2)).elim
      · exact (Sum.inl_ne_inr (mem_singleton_iff.mp hs2)).elim
      · exact (Sum.inl_ne_inr (mem_singleton_iff.mp hs2)).elim
    · rcases hsn with hs_neg | hs_pos <;> rcases htn with ht_neg | ht_pos
      · exact Or.inl (Sum.inl.inj (hs_neg.trans ht_neg.symm))
      · exact Or.inr ⟨n, Or.inl ⟨Sum.inl.inj hs_neg, Sum.inl.inj (mem_singleton_iff.mp ht_pos)⟩⟩
      · exact Or.inr ⟨n, Or.inr ⟨Sum.inl.inj (mem_singleton_iff.mp hs_pos), Sum.inl.inj ht_neg⟩⟩
      · exact Or.inl (Sum.inl.inj
          ((mem_singleton_iff.mp hs_pos).trans (mem_singleton_iff.mp ht_pos).symm))
  · rintro (rfl | ⟨n, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr ⟨n, Or.inl rfl, Or.inr (mem_singleton _)⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨n, Or.inr (mem_singleton _), Or.inl rfl⟩))

/-- The canonical inclusion $X \hookrightarrow Y$ in Example 7. -/
def example7Inl : Example7SpaceX → Example7SpaceY :=
  Quotient.map' Sum.inl fun _ _ h ↦ (example7RelY_inl_iff _ _).mpr h

theorem continuous_example7Inl : Continuous example7Inl := by
  let _ := example7Setoid
  let _ := example7SetoidY
  exact (continuous_quotient_mk'.comp continuous_inl).quotient_lift _

theorem example7Inl_injective : Injective example7Inl := fun x y hxy ↦
  Quotient.inductionOn₂ x y
    (fun s t h ↦ Quotient.sound ((example7RelY_inl_iff s t).mp (Quotient.exact h))) hxy

/-- The attached arc $[0, 1] \to Y$ joining $a = [-1]$ and $b = [1]$ in Example 7 (L210-211). -/
def example7AttachedArc : Path (example7Inl example7PtA) (example7Inl example7PtB) where
  toFun t := example7QuotMapY (Sum.inr t)
  continuous_toFun := by
    let _ := example7SetoidY
    exact continuous_quotient_mk'.comp continuous_inr
  source' := Quotient.sound (Or.inr (Or.inl ⟨Or.inr (mem_singleton _), Or.inl rfl⟩))
  target' := Quotient.sound (Or.inr (Or.inr (Or.inl ⟨Or.inr (mem_singleton _), Or.inl rfl⟩)))

@[simp]
theorem example7AttachedArc_apply (t : I) :
    example7AttachedArc t = example7QuotMapY (Sum.inr t) := by rfl

private theorem example7RelY_inr_iff (s t : I) :
    example7RelY (Sum.inr s) (Sum.inr t) ↔ s = t := by
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inl (congrArg Sum.inr h)⟩
  rcases h with heq | ⟨hsA, htA⟩ | ⟨hsB, htB⟩ | ⟨n, hsn, _⟩
  · exact Sum.inr.inj heq
  · rcases hsA with hs1 | hs2 <;> rcases htA with ht1 | ht2
    · exact (Sum.inr_ne_inl hs1).elim
    · exact (Sum.inr_ne_inl hs1).elim
    · exact (Sum.inr_ne_inl ht1).elim
    · exact Sum.inr.inj ((mem_singleton_iff.mp hs2).trans (mem_singleton_iff.mp ht2).symm)
  · rcases hsB with hs1 | hs2 <;> rcases htB with ht1 | ht2
    · exact (Sum.inr_ne_inl hs1).elim
    · exact (Sum.inr_ne_inl hs1).elim
    · exact (Sum.inr_ne_inl ht1).elim
    · exact Sum.inr.inj ((mem_singleton_iff.mp hs2).trans (mem_singleton_iff.mp ht2).symm)
  · rcases hsn with hs1 | hs2
    · exact (Sum.inr_ne_inl hs1).elim
    · exact (Sum.inr_ne_inl (mem_singleton_iff.mp hs2)).elim

/-- The attached path `example7AttachedArc` in $Y$ is injective. -/
theorem example7AttachedArc_injective : Injective example7AttachedArc := fun s t h ↦ by
  simp only [example7AttachedArc_apply] at h
  exact (example7RelY_inr_iff s t).mp (Quotient.exact h)

/-- The attached path `example7AttachedArc` in $Y$ is a closed embedding (hence an arc joining
$a = [-1]$ and $b = [1]$ in $Y$). -/
theorem isClosedEmbedding_example7AttachedArc :
    IsClosedEmbedding example7AttachedArc := by
  refine .of_continuous_injective_isClosedMap example7AttachedArc.continuous
    example7AttachedArc_injective fun C hC ↦ ?_
  rw [show IsClosed (example7AttachedArc '' C) ↔
      IsClosed (example7QuotMapY ⁻¹' (example7AttachedArc '' C)) from isClosed_coinduced,
    isClosed_sum_iff]
  constructor
  · have hsub : Sum.inl ⁻¹' (example7QuotMapY ⁻¹' (example7AttachedArc '' C)) ⊆
        ({⟨-1, by norm_num, by norm_num⟩, ⟨1, by norm_num, by norm_num⟩} :
          Set (Icc (-1 : ℝ) 1)) := by
      rintro s ⟨t, _, hst⟩
      rw [example7AttachedArc_apply] at hst
      rcases (Quotient.exact hst : example7RelY (Sum.inr t) (Sum.inl s)) with
        heq | ⟨_, hsA⟩ | ⟨_, hsB⟩ | ⟨n, htn, _⟩
      · exact (Sum.inr_ne_inl heq).elim
      · rcases hsA with hs1 | hs2
        · exact Or.inl (Sum.inl.inj hs1)
        · exact (Sum.inl_ne_inr (mem_singleton_iff.mp hs2)).elim
      · rcases hsB with hs1 | hs2
        · exact Or.inr (mem_singleton_iff.mpr (Sum.inl.inj hs1))
        · exact (Sum.inl_ne_inr (mem_singleton_iff.mp hs2)).elim
      · rcases htn with ht1 | ht2
        · exact (Sum.inr_ne_inl ht1).elim
        · exact (Sum.inr_ne_inl (mem_singleton_iff.mp ht2)).elim
    exact (((finite_singleton _).insert _).subset hsub).isClosed
  · have hpre : Sum.inr ⁻¹' (example7QuotMapY ⁻¹' (example7AttachedArc '' C)) = C := by
      ext t
      exact ⟨fun ⟨s, hsC, hst⟩ ↦ (example7AttachedArc_injective hst) ▸ hsC,
        fun htC ↦ ⟨t, htC, example7AttachedArc_apply t⟩⟩
    rwa [hpre]

instance : Nonempty Example7SpaceY := ⟨example7Inl example7PtA⟩

private theorem joined_example7Inl_ptA (y : Example7SpaceY) :
    Joined (example7Inl example7PtA) y := by
  refine Quotient.inductionOn y fun p ↦ ?_
  cases p with
  | inl s =>
    obtain ⟨γ⟩ := PathConnectedSpace.joined example7PtA (example7QuotMap s)
    exact ⟨γ.map continuous_example7Inl⟩
  | inr t =>
    exact ⟨{
      toFun := fun u : I ↦ example7AttachedArc (u * t)
      continuous_toFun := example7AttachedArc.continuous.comp (by fun_prop)
      source' := by simp
      target' := by simp; rfl }⟩

/-- Example 7 (Section 2, L210-211): The space $Y$ is path-connected. -/
instance : PathConnectedSpace Example7SpaceY where
  nonempty := inferInstance
  joined x y := (joined_example7Inl_ptA x).symm.trans (joined_example7Inl_ptA y)

/-- The space $Y$ of Example 7 is $\Delta$-generated as a quotient of $[-1, 1] \sqcup [0, 1]$. -/
theorem deltaGeneratedSpace_example7SpaceY : DeltaGeneratedSpace Example7SpaceY := by
  have hR : DeltaGeneratedSpace ℝ :=
    (Homeomorph.funUnique (Fin 1) ℝ).isQuotientMap.isGeneratedBy
  have hIcc : DeltaGeneratedSpace (Icc (-1 : ℝ) 1) :=
    (isQuotientMap_projIcc (a := (-1 : ℝ)) (b := 1) (h := by norm_num)).isGeneratedBy
  have hI : DeltaGeneratedSpace I :=
    (isQuotientMap_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).isGeneratedBy
  have hSum : DeltaGeneratedSpace (Icc (-1 : ℝ) 1 ⊕ I) := Sum.isGeneratedBy
  let _ := example7SetoidY
  exact Quotient.isGeneratedBy

instance : DeltaGeneratedSpace Example7SpaceY :=
  deltaGeneratedSpace_example7SpaceY

/-- Example 7 (Section 2, L210-211): The space $Y$ does not permit loop deletion. -/
theorem not_permitsLoopDeletion_example7SpaceY :
    ¬ PermitsLoopDeletion Example7SpaceY := by
  intro _
  have heq : example7Inl example7PtA = example7Inl example7PtB :=
    PermitsLoopDeletion.eq_of_antitone_monotone_tendsto
      (example7Path.map continuous_example7Inl)
      example7SeqA_antitone example7SeqB_monotone example7SeqA_zero_lt_SeqB_zero
      example7SeqA_tendsto example7SeqB_tendsto
      (fun n ↦ congrArg example7Inl (example7Path_seqA_eq_seqB n))
  exact example7PtA_ne_example7PtB (example7Inl_injective heq)

/-- Example 7 (Section 2, L210-211): The space $Y$ is not $\Delta$-Hausdorff. -/
theorem not_deltaHausdorffSpace_example7SpaceY :
    ¬ DeltaHausdorffSpace Example7SpaceY := fun _ ↦
  not_permitsLoopDeletion_example7SpaceY inferInstance

/-! #### Arcwise connectedness of $Y$ (Section 2, L210-211) -/

private theorem example7AttachedArc_zero :
    example7AttachedArc 0 = example7Inl example7PtA :=
  example7AttachedArc.source

private theorem example7AttachedArc_one :
    example7AttachedArc 1 = example7Inl example7PtB :=
  example7AttachedArc.target

private theorem example7RelY_inr_inl_iff (u : I) (s : Icc (-1 : ℝ) 1) :
    example7RelY (Sum.inr u) (Sum.inl s) ↔
      (u = 0 ∧ (s : ℝ) = -1) ∨ (u = 1 ∧ (s : ℝ) = 1) := by
  constructor
  · rintro (heq | ⟨huA, hsA⟩ | ⟨huB, hsB⟩ | ⟨n, hun, _⟩)
    · exact (Sum.inr_ne_inl heq).elim
    · refine Or.inl ⟨?_, ?_⟩
      · rcases huA with h | h
        · exact (Sum.inr_ne_inl h).elim
        · exact Sum.inr.inj (mem_singleton_iff.mp h)
      · rcases hsA with h | h
        · exact congrArg Subtype.val (Sum.inl.inj h)
        · exact (Sum.inl_ne_inr (mem_singleton_iff.mp h)).elim
    · refine Or.inr ⟨?_, ?_⟩
      · rcases huB with h | h
        · exact (Sum.inr_ne_inl h).elim
        · exact Sum.inr.inj (mem_singleton_iff.mp h)
      · rcases hsB with h | h
        · exact congrArg Subtype.val (Sum.inl.inj h)
        · exact (Sum.inl_ne_inr (mem_singleton_iff.mp h)).elim
    · rcases hun with h | h
      · exact (Sum.inr_ne_inl h).elim
      · exact (Sum.inr_ne_inl (mem_singleton_iff.mp h)).elim
  · rintro (⟨rfl, hs⟩ | ⟨rfl, hs⟩)
    · have : s = ⟨-1, by norm_num, by norm_num⟩ := Subtype.ext hs
      subst this
      exact Or.inr (Or.inl ⟨Or.inr (mem_singleton _), Or.inl rfl⟩)
    · have : s = ⟨1, by norm_num, by norm_num⟩ := Subtype.ext hs
      subst this
      exact Or.inr (Or.inr (Or.inl ⟨Or.inr (mem_singleton _), Or.inl rfl⟩))

private theorem example7AttachedArc_ne_inl {u : I} (hu : u ∈ Ioo (0 : I) 1)
    (x : Example7SpaceX) : example7AttachedArc u ≠ example7Inl x := by
  refine Quotient.inductionOn x fun s h ↦ ?_
  rcases (example7RelY_inr_inl_iff u s).mp (Quotient.exact h) with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact (lt_irrefl (0 : I) hu.1).elim
  · exact (lt_irrefl (1 : I) hu.2).elim

private def example7YAbsBase : Icc (-1 : ℝ) 1 ⊕ I → I :=
  Sum.elim (fun s : Icc (-1 : ℝ) 1 ↦ ⟨|(s : ℝ)|, abs_nonneg _, abs_le.mpr ⟨s.2.1, s.2.2⟩⟩)
    (fun _ : I ↦ 1)

private theorem example7YAbsBase_respects {p q : Icc (-1 : ℝ) 1 ⊕ I}
    (h : example7RelY p q) : example7YAbsBase p = example7YAbsBase q := by
  have hA : ∀ x ∈ example7ClassA, example7YAbsBase x = 1 := by
    rintro x (rfl | hx)
    · ext; change |(-1 : ℝ)| = 1; norm_num
    · rw [mem_singleton_iff.mp hx]; rfl
  have hB : ∀ x ∈ example7ClassB, example7YAbsBase x = 1 := by
    rintro x (rfl | hx)
    · ext; change |(1 : ℝ)| = 1; norm_num
    · rw [mem_singleton_iff.mp hx]; rfl
  have hPt : ∀ n x, x ∈ example7ClassPt n →
      (example7YAbsBase x : ℝ) = (n : ℝ) / ((n : ℝ) + 1) := by
    rintro n x (rfl | hx)
    · exact abs_example7NegPt n
    · rw [mem_singleton_iff.mp hx]; exact abs_example7PosPt n
  rcases h with rfl | ⟨hpA, hqA⟩ | ⟨hpB, hqB⟩ | ⟨n, hpn, hqn⟩
  · rfl
  · exact (hA p hpA).trans (hA q hqA).symm
  · exact (hB p hpB).trans (hB q hqB).symm
  · exact Subtype.ext ((hPt n p hpn).trans (hPt n q hqn).symm)

private def example7YAbsMap : Example7SpaceY → I :=
  Quotient.lift example7YAbsBase fun _ _ h ↦ example7YAbsBase_respects h

private theorem continuous_example7YAbsMap : Continuous example7YAbsMap := by
  let _ := example7SetoidY
  exact Continuous.quotient_lift
    (Continuous.sumElim (Continuous.subtype_mk (by fun_prop) _) continuous_const) _

private theorem example7YAbsMap_inl (x : Example7SpaceX) :
    example7YAbsMap (example7Inl x) = example7AbsMap x :=
  Quotient.inductionOn x fun _ ↦ rfl

private theorem isOpen_example7AttachedArc_Ioo {u' u'' : I}
    (hu' : 0 < u') (hu'' : u'' < 1) :
    IsOpen (example7AttachedArc '' Ioo u' u'') := by
  rw [show IsOpen (example7AttachedArc '' Ioo u' u'') ↔
      IsOpen (example7QuotMapY ⁻¹' (example7AttachedArc '' Ioo u' u'')) from isOpen_coinduced,
    isOpen_sum_iff]
  constructor
  · have hpre : Sum.inl ⁻¹' (example7QuotMapY ⁻¹' (example7AttachedArc '' Ioo u' u'')) = ∅ := by
      ext s
      simp only [mem_preimage, mem_image, mem_empty_iff_false, iff_false, not_exists, not_and]
      intro t ht hts
      exact example7AttachedArc_ne_inl ⟨hu'.trans ht.1, ht.2.trans hu''⟩ (example7QuotMap s) hts
    rw [hpre]
    exact isOpen_empty
  · have hpre :
        Sum.inr ⁻¹' (example7QuotMapY ⁻¹' (example7AttachedArc '' Ioo u' u'')) = Ioo u' u'' := by
      ext t
      simp only [mem_preimage, mem_image]
      exact ⟨fun ⟨_, hs, hst⟩ ↦ (example7AttachedArc_injective hst) ▸ hs,
        fun ht ↦ ⟨t, ht, example7AttachedArc_apply t⟩⟩
    rw [hpre]
    exact isOpen_Ioo

private theorem t2_separation_of_attachedArc_Ioo_aux {u : I} (hu : u ∈ Ioo (0 : I) 1)
    {y : Example7SpaceY} {d : ℝ} (hd : 0 < d)
    (hfar : ∀ v ∈ Ioo (0 : I) 1, y = example7AttachedArc v → d ≤ |(v : ℝ) - (u : ℝ)|) :
    ∃ U V : Set Example7SpaceY, IsOpen U ∧ IsOpen V ∧
      example7AttachedArc u ∈ U ∧ y ∈ V ∧ Disjoint U V := by
  let δ : ℝ := min (min (u : ℝ) (1 - (u : ℝ))) d / 2
  have hu0 : (0 : ℝ) < (u : ℝ) := hu.1
  have hu1 : (0 : ℝ) < 1 - (u : ℝ) := sub_pos.mpr hu.2
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hδ_le_u : δ ≤ (u : ℝ) / 2 :=
    div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) (by norm_num)
  have hδ_le_1u : δ ≤ (1 - (u : ℝ)) / 2 :=
    div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) (by norm_num)
  have hδ_le_d : δ ≤ d / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  let u' : I := ⟨(u : ℝ) - δ, by linarith, by linarith [u.2.2]⟩
  let u'' : I := ⟨(u : ℝ) + δ, by linarith [u.2.1], by linarith⟩
  have hu'_pos : 0 < u' := by change (0 : ℝ) < (u : ℝ) - δ; linarith
  have hu''_lt : u'' < 1 := by change (u : ℝ) + δ < 1; linarith
  refine ⟨example7AttachedArc '' Ioo u' u'', (example7AttachedArc '' Icc u' u'')ᶜ,
    isOpen_example7AttachedArc_Ioo hu'_pos hu''_lt,
    (isClosedEmbedding_example7AttachedArc.isClosedMap (Icc u' u'') isClosed_Icc).isOpen_compl,
    ⟨u, ⟨by change (u : ℝ) - δ < (u : ℝ); linarith,
         by change (u : ℝ) < (u : ℝ) + δ; linarith⟩, rfl⟩, ?_, ?_⟩
  · rintro ⟨v, hv, hvy⟩
    have hd_le := hfar v ⟨hu'_pos.trans_le hv.1, hv.2.trans_lt hu''_lt⟩ hvy.symm
    have hv1 : (u : ℝ) - δ ≤ (v : ℝ) := hv.1
    have hv2 : (v : ℝ) ≤ (u : ℝ) + δ := hv.2
    have habs_le : |(v : ℝ) - (u : ℝ)| ≤ δ := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  · rw [Set.disjoint_compl_right_iff_subset]
    exact image_mono Ioo_subset_Icc_self

private theorem t2_separation_of_attachedArc_Ioo {u : I} (hu : u ∈ Ioo (0 : I) 1)
    {y : Example7SpaceY} (hy : example7AttachedArc u ≠ y) :
    ∃ U V : Set Example7SpaceY, IsOpen U ∧ IsOpen V ∧
      example7AttachedArc u ∈ U ∧ y ∈ V ∧ Disjoint U V := by
  by_cases h : ∃ v ∈ Ioo (0 : I) 1, y = example7AttachedArc v
  · rcases h with ⟨v, _, rfl⟩
    refine t2_separation_of_attachedArc_Ioo_aux hu (abs_pos.mpr (sub_ne_zero.mpr fun huv ↦
      hy (congrArg example7AttachedArc (Subtype.ext huv.symm)))) fun w _ hw ↦ ?_
    rw [example7AttachedArc_injective hw]
  · exact t2_separation_of_attachedArc_Ioo_aux hu zero_lt_one fun w hw hwy ↦ (h ⟨w, hw, hwy⟩).elim

private theorem preimage_example7Inl_Ioo {a b : ℝ} (ha : -1 ≤ a) (hb : b ≤ 1)
    (havoid : ∀ n : ℕ,
      (n : ℝ) / ((n : ℝ) + 1) ∉ Ioo a b ∧ -(n : ℝ) / ((n : ℝ) + 1) ∉ Ioo a b) :
    let qY : Icc (-1 : ℝ) 1 ⊕ I → Example7SpaceY := example7QuotMapY
    let S : Set (Icc (-1 : ℝ) 1) := {s | (s : ℝ) ∈ Ioo a b}
    qY ⁻¹' (qY '' (Sum.inl '' S)) = Sum.inl '' S ∧ IsOpen (qY '' (Sum.inl '' S)) := by
  intro qY S
  have hpre : qY ⁻¹' (qY '' (Sum.inl '' S)) = Sum.inl '' S := by
    ext p
    refine ⟨?_, fun hp ↦ ⟨p, hp, rfl⟩⟩
    rintro ⟨_, ⟨s, hs, rfl⟩, hsq⟩
    rcases (Quotient.exact hsq : example7RelY (Sum.inl s) p) with
      rfl | ⟨hsA, _⟩ | ⟨hsB, _⟩ | ⟨n, hsn, _⟩
    · exact ⟨s, hs, rfl⟩
    · exfalso
      rcases hsA with h | h
      · have : (s : ℝ) = -1 := congrArg Subtype.val (Sum.inl.inj h)
        linarith [hs.1]
      · exact Sum.inl_ne_inr (mem_singleton_iff.mp h)
    · exfalso
      rcases hsB with h | h
      · have : (s : ℝ) = 1 := congrArg Subtype.val (Sum.inl.inj h)
        linarith [hs.2]
      · exact Sum.inl_ne_inr (mem_singleton_iff.mp h)
    · exfalso
      rcases hsn with hneg | hpos
      · have : (s : ℝ) = -(n : ℝ) / ((n : ℝ) + 1) := congrArg Subtype.val (Sum.inl.inj hneg)
        exact (havoid n).2 (this ▸ hs)
      · have : (s : ℝ) = (n : ℝ) / ((n : ℝ) + 1) :=
          congrArg Subtype.val (Sum.inl.inj (mem_singleton_iff.mp hpos))
        exact (havoid n).1 (this ▸ hs)
  refine ⟨hpre, ?_⟩
  rw [show IsOpen (qY '' (Sum.inl '' S)) ↔
      IsOpen (qY ⁻¹' (qY '' (Sum.inl '' S))) from isOpen_coinduced,
    isOpen_sum_iff]
  rw [hpre]
  refine ⟨?_, ?_⟩
  · have : Sum.inl ⁻¹' (Sum.inl '' S : Set (Icc (-1 : ℝ) 1 ⊕ I)) = S := by ext; simp
    rw [this]
    exact isOpen_Ioo.preimage continuous_subtype_val
  · have : Sum.inr ⁻¹' (Sum.inl '' S : Set (Icc (-1 : ℝ) 1 ⊕ I)) = ∅ := by ext; simp
    rw [this]
    exact isOpen_empty

private theorem t2_separation_of_range_inl_eq_abs {x₀ y₀ : Example7SpaceX} (hxy : x₀ ≠ y₀)
    (heq : example7AbsMap x₀ = example7AbsMap y₀)
    (hnot : ¬ ((x₀ = example7PtA ∧ y₀ = example7PtB) ∨
      (x₀ = example7PtB ∧ y₀ = example7PtA))) :
    ∃ U V : Set Example7SpaceY, IsOpen U ∧ IsOpen V ∧
      example7Inl x₀ ∈ U ∧ example7Inl y₀ ∈ V ∧ Disjoint U V := by
  let r : ℝ := (example7AbsMap x₀ : ℝ)
  have hr_ne_one : r ≠ 1 := by
    intro hr1
    have hx1 : example7AbsMap x₀ = 1 := Subtype.ext hr1
    have hy1 : example7AbsMap y₀ = 1 := heq.symm.trans hx1
    rcases (example7AbsMap_eq_one_iff x₀).mp hx1 with rfl | rfl <;>
      rcases (example7AbsMap_eq_one_iff y₀).mp hy1 with hya | hyb
    · exact hxy hya.symm
    · exact hnot (Or.inl ⟨rfl, hyb⟩)
    · exact hnot (Or.inr ⟨rfl, hya⟩)
    · exact hxy hyb.symm
  have hr_lt_one : r < 1 := lt_of_le_of_ne (example7AbsMap x₀).2.2 hr_ne_one
  have hr_ne_pt : ∀ n : ℕ, r ≠ (n : ℝ) / ((n : ℝ) + 1) := fun n hrn ↦
    hxy (((example7AbsMap_eq_posPt_iff n x₀).mp hrn).trans
      ((example7AbsMap_eq_posPt_iff n y₀).mp ((congrArg Subtype.val heq.symm).trans hrn)).symm)
  have hr_pos : 0 < r := lt_of_le_of_ne (example7AbsMap x₀).2.1
    fun h0 ↦ hr_ne_pt 0 (by simpa [r] using h0.symm)
  have hhalf_pos : 0 < (1 - r) / 2 := by linarith
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hhalf_pos
  have hN_gt : (1 + r) / 2 < (N : ℝ) / ((N : ℝ) + 1) := by
    have : 1 - 1 / ((N : ℝ) + 1) = (N : ℝ) / ((N : ℝ) + 1) := by
      have hne : (N : ℝ) + 1 ≠ 0 := by positivity
      field_simp; ring
    linarith
  let δ₀ : ℝ := min (r / 2) ((1 - r) / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min (by positivity) hhalf_pos
  let S : Finset ℝ :=
    insert δ₀ ((Finset.range N).image fun n : ℕ ↦ |(n : ℝ) / ((n : ℝ) + 1) - r|)
  let δ : ℝ := S.min' (Finset.insert_nonempty _ _)
  have hδ_pos : 0 < δ := by
    rw [Finset.lt_min'_iff]
    rintro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd_img
    · exact hδ₀_pos
    · rcases Finset.mem_image.mp hd_img with ⟨n, _, rfl⟩
      exact abs_pos.mpr (sub_ne_zero.mpr (hr_ne_pt n).symm)
  have hδ_le_δ₀ : δ ≤ δ₀ := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  have hδ_le_half_r : δ ≤ r / 2 := hδ_le_δ₀.trans (min_le_left _ _)
  have hδ_le_half_1r : δ ≤ (1 - r) / 2 := hδ_le_δ₀.trans (min_le_right _ _)
  have h_avoid : ∀ n : ℕ, (n : ℝ) / ((n : ℝ) + 1) ∉ Ioo (r - δ) (r + δ) := by
    intro n hn_mem
    by_cases hnN : n < N
    · have hle := Finset.min'_le S _
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hnN)))
      have hlt : |(n : ℝ) / ((n : ℝ) + 1) - r| < δ :=
        abs_lt.mpr ⟨by linarith [hn_mem.1], by linarith [hn_mem.2]⟩
      linarith
    · have hmono : (N : ℝ) / ((N : ℝ) + 1) ≤ (n : ℝ) / ((n : ℝ) + 1) := by
        have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_of_not_lt hnN
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      linarith [hn_mem.2]
  have havoid_pos : ∀ n : ℕ, (n : ℝ) / ((n : ℝ) + 1) ∉ Ioo (r - δ) (r + δ) ∧
      -(n : ℝ) / ((n : ℝ) + 1) ∉ Ioo (r - δ) (r + δ) := fun n ↦
    ⟨h_avoid n, fun h ↦ by
      have : -(n : ℝ) / ((n : ℝ) + 1) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n)) (by positivity)
      linarith [h.1]⟩
  have havoid_neg : ∀ n : ℕ, (n : ℝ) / ((n : ℝ) + 1) ∉ Ioo (-r - δ) (-r + δ) ∧
      -(n : ℝ) / ((n : ℝ) + 1) ∉ Ioo (-r - δ) (-r + δ) := fun n ↦
    ⟨fun h ↦ by
      have : 0 ≤ (n : ℝ) / ((n : ℝ) + 1) := div_nonneg (Nat.cast_nonneg n) (by positivity)
      linarith [h.2],
     fun h ↦ h_avoid n
       ⟨by rw [neg_div] at h; linarith [h.2], by rw [neg_div] at h; linarith [h.1]⟩⟩
  let qY : Icc (-1 : ℝ) 1 ⊕ I → Example7SpaceY := example7QuotMapY
  let Upos : Set Example7SpaceY := qY '' (Sum.inl '' {s | (s : ℝ) ∈ Ioo (r - δ) (r + δ)})
  let Uneg : Set Example7SpaceY := qY '' (Sum.inl '' {s | (s : ℝ) ∈ Ioo (-r - δ) (-r + δ)})
  obtain ⟨hpre_pos, hUpos_open⟩ := preimage_example7Inl_Ioo (by linarith) (by linarith) havoid_pos
  obtain ⟨_, hUneg_open⟩ := preimage_example7Inl_Ioo (by linarith) (by linarith) havoid_neg
  have hdisj : Disjoint Upos Uneg := by
    rw [Set.disjoint_left]
    rintro z hz_pos ⟨_, ⟨t, ht_neg, rfl⟩, htz⟩
    have ht_mem : Sum.inl t ∈ qY ⁻¹' Upos := by simpa [htz] using hz_pos
    rw [hpre_pos] at ht_mem
    rcases ht_mem with ⟨s, hs_pos, hst⟩
    cases Sum.inl.inj hst
    linarith [hs_pos.1, ht_neg.2]
  obtain ⟨s, rfl⟩ := Quotient.exists_rep x₀
  obtain ⟨t, rfl⟩ := Quotient.exists_rep y₀
  have hs_abs : |(s : ℝ)| = r := rfl
  have ht_abs : |(t : ℝ)| = r := (congrArg Subtype.val heq.symm).trans hs_abs
  have mem_pos : ∀ z : Icc (-1 : ℝ) 1, (z : ℝ) = r → example7Inl (example7QuotMap z) ∈ Upos :=
    fun z hz ↦ ⟨Sum.inl z, ⟨z, ⟨by linarith, by linarith⟩, rfl⟩, rfl⟩
  have mem_neg : ∀ z : Icc (-1 : ℝ) 1, (z : ℝ) = -r → example7Inl (example7QuotMap z) ∈ Uneg :=
    fun z hz ↦ ⟨Sum.inl z, ⟨z, ⟨by linarith, by linarith⟩, rfl⟩, rfl⟩
  rcases abs_eq hr_pos.le |>.mp hs_abs with hsr | hsr <;>
    rcases abs_eq hr_pos.le |>.mp ht_abs with htr | htr
  · exact (hxy (congrArg example7QuotMap (Subtype.ext (hsr.trans htr.symm)))).elim
  · exact ⟨Upos, Uneg, hUpos_open, hUneg_open, mem_pos s hsr, mem_neg t htr, hdisj⟩
  · exact ⟨Uneg, Upos, hUneg_open, hUpos_open, mem_neg s hsr, mem_pos t htr, hdisj.symm⟩
  · exact (hxy (congrArg example7QuotMap (Subtype.ext (hsr.trans htr.symm)))).elim

private theorem example7SpaceY_mem_range_inl_of_not_Ioo {z : Example7SpaceY}
    (hz : ¬ ∃ u ∈ Ioo (0 : I) 1, z = example7AttachedArc u) :
    ∃ x : Example7SpaceX, z = example7Inl x := by
  refine Quotient.inductionOn z (fun p hp ↦ ?_) hz
  cases p with
  | inl s => exact ⟨example7QuotMap s, rfl⟩
  | inr u =>
    by_cases hu0 : u = 0
    · subst hu0; exact ⟨example7PtA, example7AttachedArc_zero⟩
    · by_cases hu1 : u = 1
      · subst hu1; exact ⟨example7PtB, example7AttachedArc_one⟩
      · exact (hp ⟨u, ⟨lt_of_le_of_ne u.2.1 (Ne.symm hu0),
          lt_of_le_of_ne u.2.2 hu1⟩, rfl⟩).elim

private theorem t2_separation_of_not_ab_pair {x y : Example7SpaceY} (hxy : x ≠ y)
    (hnot : ¬ ((x = example7Inl example7PtA ∧ y = example7Inl example7PtB) ∨
      (x = example7Inl example7PtB ∧ y = example7Inl example7PtA))) :
    ∃ U V : Set Example7SpaceY, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧ Disjoint U V := by
  by_cases hx : ∃ u ∈ Ioo (0 : I) 1, x = example7AttachedArc u
  · rcases hx with ⟨u, hu, rfl⟩
    exact t2_separation_of_attachedArc_Ioo hu hxy
  · by_cases hy : ∃ v ∈ Ioo (0 : I) 1, y = example7AttachedArc v
    · rcases hy with ⟨v, hv, rfl⟩
      obtain ⟨V, U, hV, hU, hvV, hxU, hVU⟩ := t2_separation_of_attachedArc_Ioo hv hxy.symm
      exact ⟨U, V, hU, hV, hxU, hvV, hVU.symm⟩
    · obtain ⟨x₀, rfl⟩ := example7SpaceY_mem_range_inl_of_not_Ioo hx
      obtain ⟨y₀, rfl⟩ := example7SpaceY_mem_range_inl_of_not_Ioo hy
      have hxy₀ : x₀ ≠ y₀ := fun h ↦ hxy (congrArg example7Inl h)
      by_cases habs : example7YAbsMap (example7Inl x₀) = example7YAbsMap (example7Inl y₀)
      · rw [example7YAbsMap_inl, example7YAbsMap_inl] at habs
        have hnot₀ : ¬ ((x₀ = example7PtA ∧ y₀ = example7PtB) ∨
            (x₀ = example7PtB ∧ y₀ = example7PtA)) := by
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact hnot (Or.inl ⟨rfl, rfl⟩)
          · exact hnot (Or.inr ⟨rfl, rfl⟩)
        exact t2_separation_of_range_inl_eq_abs hxy₀ habs hnot₀
      · obtain ⟨U₀, V₀, hU₀, hV₀, hxU₀, hyV₀, hUV₀⟩ := t2_separation habs
        exact ⟨example7YAbsMap ⁻¹' U₀, example7YAbsMap ⁻¹' V₀,
          hU₀.preimage continuous_example7YAbsMap, hV₀.preimage continuous_example7YAbsMap,
          hxU₀, hyV₀, hUV₀.preimage example7YAbsMap⟩

private theorem t2Space_subtype_ne_ptB :
    T2Space {y : Example7SpaceY // y ≠ example7Inl example7PtB} where
  t2 u v huv := by
    have hnot : ¬ ((u.1 = example7Inl example7PtA ∧ v.1 = example7Inl example7PtB) ∨
        (u.1 = example7Inl example7PtB ∧ v.1 = example7Inl example7PtA)) := by
      rintro (⟨_, hvB⟩ | ⟨huB, _⟩)
      · exact v.2 hvB
      · exact u.2 huB
    obtain ⟨U, V, hU, hV, huU, hvV, hUV⟩ :=
      t2_separation_of_not_ab_pair (fun h ↦ huv (Subtype.ext h)) hnot
    exact ⟨Subtype.val ⁻¹' U, Subtype.val ⁻¹' V,
      hU.preimage continuous_subtype_val, hV.preimage continuous_subtype_val,
      huU, hvV, hUV.preimage Subtype.val⟩

private theorem isEmbedding_of_injective_path_ne_ptB {x y : Example7SpaceY}
    (γ : Path x y) (hγ : Injective γ) (hne : ∀ t : I, γ t ≠ example7Inl example7PtB) :
    IsEmbedding γ := by
  have : T2Space {y : Example7SpaceY // y ≠ example7Inl example7PtB} := t2Space_subtype_ne_ptB
  have hcont : Continuous
      (fun t ↦ (⟨γ t, hne t⟩ : {y : Example7SpaceY // y ≠ example7Inl example7PtB})) :=
    γ.continuous.subtype_mk hne
  exact IsEmbedding.subtypeVal.comp
    (hcont.isClosedEmbedding fun _ _ h ↦ hγ (congrArg Subtype.val h)).isEmbedding

private def example7SwapBase : Icc (-1 : ℝ) 1 ⊕ I → Icc (-1 : ℝ) 1 ⊕ I :=
  Sum.elim (fun s : Icc (-1 : ℝ) 1 ↦ Sum.inl ⟨-(s : ℝ), by linarith [s.2.2], by linarith [s.2.1]⟩)
    (fun u : I ↦ Sum.inr (σ u))

private theorem example7SwapBase_involutive : Involutive example7SwapBase := by
  intro p
  cases p with
  | inl s => apply congrArg Sum.inl; ext; simp
  | inr u => apply congrArg Sum.inr; simp

private theorem continuous_example7SwapBase : Continuous example7SwapBase :=
  Continuous.sumElim
    (continuous_inl.comp (Continuous.subtype_mk continuous_subtype_val.neg _))
    (continuous_inr.comp unitInterval.continuous_symm)

private theorem example7SwapBase_respects {p q : Icc (-1 : ℝ) 1 ⊕ I}
    (h : example7RelY p q) : example7RelY (example7SwapBase p) (example7SwapBase q) := by
  have hA : ∀ x ∈ example7ClassA, example7SwapBase x ∈ example7ClassB := by
    rintro x (rfl | hx)
    · exact Or.inl (congrArg Sum.inl (by ext; norm_num))
    · rw [mem_singleton_iff.mp hx]
      exact Or.inr (mem_singleton_iff.mpr (congrArg Sum.inr (by simp)))
  have hB : ∀ x ∈ example7ClassB, example7SwapBase x ∈ example7ClassA := by
    rintro x (rfl | hx)
    · exact Or.inl (congrArg Sum.inl (by ext; norm_num))
    · rw [mem_singleton_iff.mp hx]
      exact Or.inr (mem_singleton_iff.mpr (congrArg Sum.inr (by simp)))
  have hPt : ∀ n x, x ∈ example7ClassPt n → example7SwapBase x ∈ example7ClassPt n := by
    rintro n x (rfl | hx)
    · refine Or.inr (mem_singleton_iff.mpr (congrArg Sum.inl (Subtype.ext ?_)))
      dsimp [example7SwapBase, example7NegPt, example7PosPt]; ring
    · rw [mem_singleton_iff.mp hx]
      refine Or.inl (congrArg Sum.inl (Subtype.ext ?_))
      dsimp [example7SwapBase, example7NegPt, example7PosPt]; ring
  rcases h with rfl | ⟨hpA, hqA⟩ | ⟨hpB, hqB⟩ | ⟨n, hpn, hqn⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inl ⟨hA p hpA, hA q hqA⟩))
  · exact Or.inr (Or.inl ⟨hB p hpB, hB q hqB⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨n, hPt n p hpn, hPt n q hqn⟩))

private def example7SwapFun : Example7SpaceY → Example7SpaceY :=
  Quotient.map' example7SwapBase fun _ _ h ↦ example7SwapBase_respects h

private theorem example7SwapFun_involutive : Involutive example7SwapFun := fun y ↦
  Quotient.inductionOn y fun p ↦
    congrArg (Quotient.mk example7SetoidY) (example7SwapBase_involutive p)

private def example7Swap : Example7SpaceY ≃ₜ Example7SpaceY where
  toFun := example7SwapFun
  invFun := example7SwapFun
  left_inv := example7SwapFun_involutive
  right_inv := example7SwapFun_involutive
  continuous_toFun := by
    let _ := example7SetoidY
    exact (continuous_quotient_mk'.comp continuous_example7SwapBase).quotient_lift _
  continuous_invFun := by
    let _ := example7SetoidY
    exact (continuous_quotient_mk'.comp continuous_example7SwapBase).quotient_lift _

private theorem example7Swap_ptB :
    example7Swap (example7Inl example7PtB) = example7Inl example7PtA :=
  Quotient.sound (Or.inr (Or.inl ⟨Or.inl (congrArg Sum.inl (by ext; norm_num)), Or.inl rfl⟩))

private theorem example7Swap_ptA :
    example7Swap (example7Inl example7PtA) = example7Inl example7PtB := by
  rw [← example7Swap_ptB]
  change example7SwapFun (example7SwapFun (example7Inl example7PtB)) = example7Inl example7PtB
  exact example7SwapFun_involutive _

private theorem example7Swap_inl_quotMap (s : Icc (-1 : ℝ) 1) :
    example7Swap (example7Inl (example7QuotMap s)) =
      example7Inl (example7QuotMap ⟨-(s : ℝ), by linarith [s.2.2], by linarith [s.2.1]⟩) :=
  rfl

private noncomputable def affineIccPath {a b : ℝ} (s t : Icc a b) : Path s t where
  toFun u :=
    ⟨(1 - (u : ℝ)) * (s : ℝ) + (u : ℝ) * (t : ℝ),
      by nlinarith [u.2.1, u.2.2, s.2.1, t.2.1],
      by nlinarith [u.2.1, u.2.2, s.2.2, t.2.2]⟩
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _
  source' := by ext; simp
  target' := by ext; simp

private theorem affineIccPath_injective {a b : ℝ} {s t : Icc a b} (hst : s ≠ t) :
    Injective (affineIccPath s t) := by
  intro u₁ u₂ hu
  have hval : (1 - (u₁ : ℝ)) * (s : ℝ) + (u₁ : ℝ) * (t : ℝ) =
      (1 - (u₂ : ℝ)) * (s : ℝ) + (u₂ : ℝ) * (t : ℝ) := congrArg Subtype.val hu
  have hmul : ((u₁ : ℝ) - (u₂ : ℝ)) * ((t : ℝ) - (s : ℝ)) = 0 := by linarith
  have hne : (t : ℝ) - (s : ℝ) ≠ 0 := sub_ne_zero.mpr fun h ↦ hst (Subtype.ext h.symm)
  exact Subtype.ext (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hne))

private theorem affineIccPath_lt_one {a b : ℝ} {s t : Icc a b}
    (hs : (s : ℝ) < 1) (ht : (t : ℝ) < 1) (u : I) :
    (affineIccPath s t u : ℝ) < 1 := by
  dsimp [affineIccPath]
  have h1 : 0 ≤ (1 - (u : ℝ)) * (1 - (s : ℝ)) :=
    mul_nonneg (sub_nonneg.mpr u.2.2) (sub_pos.mpr hs).le
  have h2 : 0 ≤ (u : ℝ) * (1 - (t : ℝ)) := mul_nonneg u.2.1 (sub_pos.mpr ht).le
  have hpos : 0 < (1 - (u : ℝ)) * (1 - (s : ℝ)) + (u : ℝ) * (1 - (t : ℝ)) := by
    by_cases hu0 : (u : ℝ) = 0
    · rw [hu0]; linarith
    · exact add_pos_of_nonneg_of_pos h1
        (mul_pos (lt_of_le_of_ne u.2.1 (Ne.symm hu0)) (sub_pos.mpr ht))
  linarith

private theorem affineIccPath_mem_Icc_of_le {a b : ℝ} {s t : Icc a b} (hst : s ≤ t) (u : I) :
    affineIccPath s t u ∈ Icc s t :=
  ⟨by change (s : ℝ) ≤ (1 - (u : ℝ)) * (s : ℝ) + (u : ℝ) * (t : ℝ)
      nlinarith [u.2.1, u.2.2, show (s : ℝ) ≤ (t : ℝ) from hst],
   by change (1 - (u : ℝ)) * (s : ℝ) + (u : ℝ) * (t : ℝ) ≤ (t : ℝ)
      nlinarith [u.2.1, u.2.2, show (s : ℝ) ≤ (t : ℝ) from hst]⟩

private theorem affineIccPath_mem_Icc_of_ge {a b : ℝ} {s t : Icc a b} (hts : t ≤ s) (u : I) :
    affineIccPath s t u ∈ Icc t s :=
  ⟨by change (t : ℝ) ≤ (1 - (u : ℝ)) * (s : ℝ) + (u : ℝ) * (t : ℝ)
      nlinarith [u.2.1, u.2.2, show (t : ℝ) ≤ (s : ℝ) from hts],
   by change (1 - (u : ℝ)) * (s : ℝ) + (u : ℝ) * (t : ℝ) ≤ (s : ℝ)
      nlinarith [u.2.1, u.2.2, show (t : ℝ) ≤ (s : ℝ) from hts]⟩

private theorem path_trans_injective {Z : Type*} [TopologicalSpace Z] {x z y : Z}
    {γ₁ : Path x z} {γ₂ : Path z y} (h₁ : Injective γ₁) (h₂ : Injective γ₂)
    (hmeet : ∀ t₁ t₂ : I, γ₁ t₁ = γ₂ t₂ → γ₁ t₁ = z) :
    Injective (γ₁.trans γ₂) := by
  intro t₁ t₂ h
  by_cases ht₁ : (t₁ : ℝ) ≤ 1 / 2 <;> by_cases ht₂ : (t₂ : ℝ) ≤ 1 / 2
  · simp only [Path.trans_apply, ht₁, ht₂, ↓reduceDIte] at h
    have hval := congrArg Subtype.val (h₁ h); dsimp at hval; exact Subtype.ext (by linarith)
  · simp only [Path.trans_apply, ht₁, ht₂, ↓reduceDIte] at h
    have hz : γ₂ ⟨2 * (t₂ : ℝ) - 1, _⟩ = z := h.symm.trans (hmeet _ _ h)
    have hval := congrArg Subtype.val (h₂ (hz.trans γ₂.source.symm))
    dsimp at hval; exfalso; linarith
  · simp only [Path.trans_apply, ht₁, ht₂, ↓reduceDIte] at h
    have hz : γ₂ ⟨2 * (t₁ : ℝ) - 1, _⟩ = z := h.trans (hmeet _ _ h.symm)
    have hval := congrArg Subtype.val (h₂ (hz.trans γ₂.source.symm))
    dsimp at hval; exfalso; linarith
  · simp only [Path.trans_apply, ht₁, ht₂, ↓reduceDIte] at h
    have hval := congrArg Subtype.val (h₂ h); dsimp at hval; exact Subtype.ext (by linarith)

private theorem isEmbedding_symm_path {Z : Type*} [TopologicalSpace Z] {x y : Z}
    {γ : Path y x} (hγ : IsEmbedding γ) : IsEmbedding γ.symm := by
  have heq : ⇑γ.symm = γ ∘ unitInterval.symmHomeomorph := by ext t; simp
  rw [heq]
  exact hγ.comp unitInterval.symmHomeomorph.isEmbedding

private theorem example7Rel_injOn_same_sign {s t : Icc (-1 : ℝ) 1}
    (hsame : ((s : ℝ) ≤ 0 ∧ (t : ℝ) ≤ 0) ∨ (0 ≤ (s : ℝ) ∧ 0 ≤ (t : ℝ)))
    (hrel : example7Rel s t) : s = t := by
  rcases hrel with rfl | ⟨_, h⟩
  · rfl
  · have := example7Rel_neg_val h
    rcases hsame with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> exact Subtype.ext (by linarith)

private noncomputable def example7InlSegPath (s t : Icc (-1 : ℝ) 1) :
    Path (example7Inl (example7QuotMap s)) (example7Inl (example7QuotMap t)) :=
  (affineIccPath s t).map (continuous_example7Inl.comp continuous_example7QuotMap)

private theorem example7InlSegPath_injective {s t : Icc (-1 : ℝ) 1} (hst : s ≠ t)
    (hsame : ((s : ℝ) ≤ 0 ∧ (t : ℝ) ≤ 0) ∨ (0 ≤ (s : ℝ) ∧ 0 ≤ (t : ℝ))) :
    Injective (example7InlSegPath s t) := fun u₁ u₂ hu ↦ by
  have hrel : example7Rel (affineIccPath s t u₁) (affineIccPath s t u₂) :=
    Quotient.exact (example7Inl_injective hu)
  refine affineIccPath_injective hst (example7Rel_injOn_same_sign ?_ hrel)
  rcases hsame with ⟨hs, ht⟩ | ⟨hs, ht⟩
  · exact Or.inl ⟨by dsimp [affineIccPath]; nlinarith [u₁.2.1, u₁.2.2, hs, ht],
      by dsimp [affineIccPath]; nlinarith [u₂.2.1, u₂.2.2, hs, ht]⟩
  · exact Or.inr ⟨by dsimp [affineIccPath]; nlinarith [u₁.2.1, u₁.2.2, hs, ht],
      by dsimp [affineIccPath]; nlinarith [u₂.2.1, u₂.2.2, hs, ht]⟩

private theorem example7InlSegPath_ne_ptB {s t : Icc (-1 : ℝ) 1}
    (hs : (s : ℝ) < 1) (ht : (t : ℝ) < 1) (u : I) :
    example7InlSegPath s t u ≠ example7Inl example7PtB := by
  intro h
  have hrel : example7Rel (affineIccPath s t u) ⟨1, by norm_num, by norm_num⟩ :=
    Quotient.exact (example7Inl_injective h)
  have hlt := affineIccPath_lt_one hs ht u
  rcases hrel with heq | ⟨n, ⟨_, hpos⟩ | ⟨_, hneg⟩⟩
  · exact hlt.ne (congrArg Subtype.val heq)
  · have := abs_example7PosPt_lt_one n; rw [← hpos] at this; norm_num at this
  · have := abs_example7NegPt_lt_one n; rw [← hneg] at this; norm_num at this

private theorem prepend_attachedArc {u : I} (hu : (u : ℝ) < 1) {y : Example7SpaceY}
    (γ₂ : Path (example7Inl example7PtA) y) (hγ₂_inj : Injective γ₂)
    (hγ₂_inl : ∀ t, ∃ x : Example7SpaceX, γ₂ t = example7Inl x)
    (hγ₂_neB : ∀ t, γ₂ t ≠ example7Inl example7PtB) :
    ∃ γ : Path (example7AttachedArc u) y, IsEmbedding γ := by
  by_cases hu0 : u = 0
  · subst hu0
    exact ⟨γ₂.cast example7AttachedArc_zero rfl,
      isEmbedding_of_injective_path_ne_ptB _ hγ₂_inj hγ₂_neB⟩
  · let γ₁ : Path (example7AttachedArc u) (example7Inl example7PtA) :=
      ((affineIccPath u 0).map example7AttachedArc.continuous).cast
        rfl example7AttachedArc_zero.symm
    have hγ₁_inj : Injective γ₁ :=
      example7AttachedArc_injective.comp (affineIccPath_injective hu0)
    have hγ₁_lt_one : ∀ t : I, ((affineIccPath u 0 t : I) : ℝ) < 1 :=
      affineIccPath_lt_one hu (by norm_num)
    have hγ₁_neB : ∀ t, γ₁ t ≠ example7Inl example7PtB := fun t h ↦ by
      have := hγ₁_lt_one t
      rw [example7AttachedArc_injective (h.trans example7AttachedArc_one.symm)] at this
      norm_num at this
    have hmeet : ∀ t₁ t₂ : I, γ₁ t₁ = γ₂ t₂ → γ₁ t₁ = example7Inl example7PtA := by
      intro t₁ t₂ h
      obtain ⟨w, hw⟩ := hγ₂_inl t₂
      obtain ⟨p, rfl⟩ := Quotient.exists_rep w
      rcases (example7RelY_inr_inl_iff _ p).mp (Quotient.exact (h.trans hw)) with
        ⟨h0, _⟩ | ⟨h1, _⟩
      · exact (congrArg example7AttachedArc h0).trans example7AttachedArc_zero
      · exfalso; have := hγ₁_lt_one t₁; rw [h1] at this; norm_num at this
    let γ := γ₁.trans γ₂
    refine ⟨γ, isEmbedding_of_injective_path_ne_ptB γ
      (path_trans_injective hγ₁_inj hγ₂_inj hmeet) fun t ↦ ?_⟩
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · simp only [γ, Path.trans_apply, ht, ↓reduceDIte]; exact hγ₁_neB _
    · simp only [γ, Path.trans_apply, ht, ↓reduceDIte]; exact hγ₂_neB _

private theorem exists_isEmbedding_path_attachedArc_ne_one_to_inl {u : I} (hu : (u : ℝ) < 1)
    {s : Icc (-1 : ℝ) 1} (hs_gt : -1 < (s : ℝ)) (hs_lt : (s : ℝ) < 1) :
    ∃ γ : Path (example7AttachedArc u) (example7Inl (example7QuotMap s)), IsEmbedding γ := by
  let aIcc : Icc (-1 : ℝ) 1 := ⟨-1, by norm_num, by norm_num⟩
  have hptA_eq : example7Inl (example7QuotMap aIcc) = example7Inl example7PtA := rfl
  by_cases hs0 : (s : ℝ) ≤ 0
  · have hsa : aIcc ≠ s := fun h ↦ hs_gt.ne (congrArg Subtype.val h)
    exact prepend_attachedArc hu ((example7InlSegPath aIcc s).cast hptA_eq.symm rfl)
      (example7InlSegPath_injective (s := aIcc) (t := s) hsa (Or.inl ⟨by norm_num, hs0⟩))
      (fun t ↦ ⟨example7QuotMap (affineIccPath aIcc s t), rfl⟩)
      (example7InlSegPath_ne_ptB (by norm_num) hs_lt)
  · push Not at hs0
    obtain ⟨k₀, hk₀⟩ := exists_nat_one_div_lt (sub_pos.mpr hs_lt)
    let k : ℕ := k₀ + 1
    have hk_lt : (s : ℝ) < (k : ℝ) / ((k : ℝ) + 1) := by
      have h1 : 1 / ((k : ℝ) + 1) < 1 - (s : ℝ) := by
        have hk₀_le : ((k₀ : ℝ) + 1) ≤ (k : ℝ) + 1 := by dsimp [k]; push_cast; linarith
        exact (one_div_le_one_div_of_le (by positivity) hk₀_le).trans_lt hk₀
      have hdiv : 1 - 1 / ((k : ℝ) + 1) = (k : ℝ) / ((k : ℝ) + 1) := by
        have hne : (k : ℝ) + 1 ≠ 0 := by positivity
        field_simp; ring
      linarith
    let L : Icc (-1 : ℝ) 1 := example7NegPt k
    let R : Icc (-1 : ℝ) 1 := example7PosPt k
    have hL_eq_R : example7Inl (example7QuotMap L) = example7Inl (example7QuotMap R) :=
      congrArg example7Inl (Quotient.sound (Or.inr ⟨k, Or.inl ⟨rfl, rfl⟩⟩))
    have haL : aIcc ≠ L := fun h ↦ by
      have := abs_example7NegPt_lt_one k
      have hval : (aIcc : ℝ) = (example7NegPt k : ℝ) := congrArg Subtype.val h
      rw [← hval] at this; norm_num at this
    have hRs : R ≠ s := fun h ↦ hk_lt.ne' (congrArg Subtype.val h)
    have hL_nonpos : (L : ℝ) ≤ 0 := by
      dsimp [L, example7NegPt]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg k)) (by positivity)
    have hR_nonneg : 0 ≤ (R : ℝ) := by dsimp [R, example7PosPt]; positivity
    let γ₂ : Path (example7Inl example7PtA) (example7Inl (example7QuotMap L)) :=
      (example7InlSegPath aIcc L).cast hptA_eq.symm rfl
    let γ₃ : Path (example7Inl (example7QuotMap L)) (example7Inl (example7QuotMap s)) :=
      (example7InlSegPath R s).cast hL_eq_R rfl
    have hγ₂_inj : Injective γ₂ :=
      example7InlSegPath_injective (s := aIcc) (t := L) haL (Or.inl ⟨by norm_num, hL_nonpos⟩)
    have hγ₃_inj : Injective γ₃ :=
      example7InlSegPath_injective (s := R) (t := s) hRs (Or.inr ⟨hR_nonneg, hs0.le⟩)
    have hmeet₂₃ : ∀ t₁ t₂ : I, γ₂ t₁ = γ₃ t₂ → γ₂ t₁ = example7Inl (example7QuotMap L) := by
      intro t₁ t₂ h
      let z₁ : Example7SpaceX := example7QuotMap (affineIccPath aIcc L t₁)
      let z₂ : Example7SpaceX := example7QuotMap (affineIccPath R s t₂)
      have hz_eq : z₁ = z₂ := example7Inl_injective h
      have hm₁ := affineIccPath_mem_Icc_of_le (show aIcc ≤ L from L.2.1) t₁
      have hm₂ := affineIccPath_mem_Icc_of_ge (show s ≤ R from hk_lt.le) t₂
      have habs₁ : (k : ℝ) / ((k : ℝ) + 1) ≤ (example7AbsMap z₁ : ℝ) := by
        change (k : ℝ) / ((k : ℝ) + 1) ≤ |(affineIccPath aIcc L t₁ : ℝ)|
        have hle_L : (affineIccPath aIcc L t₁ : ℝ) ≤ -(k : ℝ) / ((k : ℝ) + 1) := hm₁.2
        have hle_neg : (k : ℝ) / ((k : ℝ) + 1) ≤ -(affineIccPath aIcc L t₁ : ℝ) := by
          rw [neg_div] at hle_L; linarith
        exact hle_neg.trans (neg_le_abs _)
      have habs₂ : (example7AbsMap z₂ : ℝ) ≤ (k : ℝ) / ((k : ℝ) + 1) := by
        change |(affineIccPath R s t₂ : ℝ)| ≤ (k : ℝ) / ((k : ℝ) + 1)
        rw [abs_of_nonneg (hs0.le.trans hm₂.1)]
        exact hm₂.2
      have hz_pt := (example7AbsMap_eq_posPt_iff k z₁).mp (le_antisymm (hz_eq ▸ habs₂) habs₁)
      change example7Inl z₁ = example7Inl (example7QuotMap L)
      rw [hz_pt, ← hL_eq_R]
    let γ₂₃ := γ₂.trans γ₃
    refine prepend_attachedArc hu γ₂₃ (path_trans_injective hγ₂_inj hγ₃_inj hmeet₂₃)
      (fun t ↦ ?_) fun t ↦ ?_
    · by_cases ht : (t : ℝ) ≤ 1 / 2
      · simp only [γ₂₃, Path.trans_apply, ht, ↓reduceDIte]
        exact ⟨example7QuotMap (affineIccPath aIcc L _), rfl⟩
      · simp only [γ₂₃, Path.trans_apply, ht, ↓reduceDIte]
        exact ⟨example7QuotMap (affineIccPath R s _), rfl⟩
    · by_cases ht : (t : ℝ) ≤ 1 / 2
      · simp only [γ₂₃, Path.trans_apply, ht, ↓reduceDIte]
        exact example7InlSegPath_ne_ptB (by norm_num) (by linarith) _
      · simp only [γ₂₃, Path.trans_apply, ht, ↓reduceDIte]
        exact example7InlSegPath_ne_ptB (lt_of_abs_lt (abs_example7PosPt_lt_one k)) hs_lt _

private theorem exists_isEmbedding_path_opposite_signs {s t : Icc (-1 : ℝ) 1}
    (hs_gt : -1 < (s : ℝ)) (hs_lt0 : (s : ℝ) < 0) (ht_pos : 0 < (t : ℝ)) (ht_lt : (t : ℝ) < 1)
    (hs_avoid : ∀ n : ℕ, -(s : ℝ) ≠ (n : ℝ) / ((n : ℝ) + 1))
    (ht_avoid : ∀ n : ℕ, (t : ℝ) ≠ (n : ℝ) / ((n : ℝ) + 1)) :
    ∃ γ : Path (example7Inl (example7QuotMap s)) (example7Inl (example7QuotMap t)),
      IsEmbedding γ := by
  classical
  let M : ℝ := max (-(s : ℝ)) (t : ℝ)
  have hM_lt_one : M < 1 := max_lt (by linarith) ht_lt
  have hM_avoid : ∀ n : ℕ, M ≠ (n : ℝ) / ((n : ℝ) + 1) := fun n ↦ by
    rcases le_total (-(s : ℝ)) (t : ℝ) with hle | hle
    · dsimp only [M]; rw [max_eq_right hle]; exact ht_avoid n
    · dsimp only [M]; rw [max_eq_left hle]; exact hs_avoid n
  have hex : ∃ k : ℕ, M < (k : ℝ) / ((k : ℝ) + 1) := by
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hM_lt_one)
    have hdiv : 1 - 1 / ((k : ℝ) + 1) = (k : ℝ) / ((k : ℝ) + 1) := by
      have hne : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp; ring
    exact ⟨k, by linarith⟩
  let k : ℕ := Nat.find hex
  have hk_gt : M < (k : ℝ) / ((k : ℝ) + 1) := Nat.find_spec hex
  have hk_min : ∀ m : ℕ, m < k → (m : ℝ) / ((m : ℝ) + 1) < M := fun m hm ↦
    lt_of_le_of_ne (not_lt.mp (Nat.find_min hex hm)) (hM_avoid m).symm
  let L : Icc (-1 : ℝ) 1 := example7NegPt k
  let R : Icc (-1 : ℝ) 1 := example7PosPt k
  have hL_eq_R : example7Inl (example7QuotMap L) = example7Inl (example7QuotMap R) :=
    congrArg example7Inl (Quotient.sound (Or.inr ⟨k, Or.inl ⟨rfl, rfl⟩⟩))
  have hLs : (L : ℝ) < (s : ℝ) := by
    have : -(s : ℝ) < (k : ℝ) / ((k : ℝ) + 1) := lt_of_le_of_lt (le_max_left _ _) hk_gt
    dsimp [L, example7NegPt]; rw [neg_div]; linarith
  have htR : (t : ℝ) < (R : ℝ) := lt_of_le_of_lt (le_max_right _ _) hk_gt
  have hL_nonpos : (L : ℝ) ≤ 0 := by
    dsimp [L, example7NegPt]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg k)) (by positivity)
  have hR_nonneg : 0 ≤ (R : ℝ) := by dsimp [R, example7PosPt]; positivity
  have hsL_ne : s ≠ L := fun h ↦ hLs.ne' (congrArg Subtype.val h)
  have hRt_ne : R ≠ t := fun h ↦ htR.ne' (congrArg Subtype.val h)
  let γ₁ : Path (example7Inl (example7QuotMap s)) (example7Inl (example7QuotMap L)) :=
    example7InlSegPath s L
  let γ₂ : Path (example7Inl (example7QuotMap L)) (example7Inl (example7QuotMap t)) :=
    (example7InlSegPath R t).cast hL_eq_R rfl
  have hγ₁_inj : Injective γ₁ := example7InlSegPath_injective (s := s) (t := L) hsL_ne
    (Or.inl ⟨hs_lt0.le, hL_nonpos⟩)
  have hγ₂_inj : Injective γ₂ := example7InlSegPath_injective (s := R) (t := t) hRt_ne
    (Or.inr ⟨hR_nonneg, ht_pos.le⟩)
  have hmeet : ∀ u₁ u₂ : I,
      γ₁ u₁ = γ₂ u₂ → γ₁ u₁ = example7Inl (example7QuotMap L) := by
    intro u₁ u₂ h
    have hrel : example7Rel (affineIccPath s L u₁) (affineIccPath R t u₂) :=
      Quotient.exact (example7Inl_injective h)
    have hm₁ := affineIccPath_mem_Icc_of_ge hLs.le u₁
    have hm₂ := affineIccPath_mem_Icc_of_ge htR.le u₂
    have hneg₁ : (affineIccPath s L u₁ : ℝ) < 0 :=
      (show (affineIccPath s L u₁ : ℝ) ≤ (s : ℝ) from hm₁.2).trans_lt hs_lt0
    have hpos₂ : 0 < (affineIccPath R t u₂ : ℝ) :=
      ht_pos.trans_le (show (t : ℝ) ≤ (affineIccPath R t u₂ : ℝ) from hm₂.1)
    rcases hrel with heq | ⟨m, ⟨h_neg, h_pos⟩ | ⟨h_pos, _⟩⟩
    · exfalso
      have : (affineIccPath s L u₁ : ℝ) = (affineIccPath R t u₂ : ℝ) := congrArg Subtype.val heq
      linarith
    · have hm_le : m ≤ k := by
        by_contra hgt
        push Not at hgt
        have hval : (affineIccPath R t u₂ : ℝ) = (m : ℝ) / ((m : ℝ) + 1) :=
          congrArg Subtype.val h_pos
        have hlt_m : (k : ℝ) / ((k : ℝ) + 1) < (m : ℝ) / ((m : ℝ) + 1) := by
          have hk_lt_m : (k : ℝ) < (m : ℝ) := by exact_mod_cast hgt
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        have hle_k : (affineIccPath R t u₂ : ℝ) ≤ (k : ℝ) / ((k : ℝ) + 1) := hm₂.2
        linarith
      rcases eq_or_lt_of_le hm_le with rfl | hmk
      · change example7Inl (example7QuotMap (affineIccPath s L u₁)) =
            example7Inl (example7QuotMap L)
        rw [h_neg]
      · exfalso
        have hval₁ : (affineIccPath s L u₁ : ℝ) = -(m : ℝ) / ((m : ℝ) + 1) :=
          congrArg Subtype.val h_neg
        have hval₂ : (affineIccPath R t u₂ : ℝ) = (m : ℝ) / ((m : ℝ) + 1) :=
          congrArg Subtype.val h_pos
        have hm₁_le : -(s : ℝ) ≤ (m : ℝ) / ((m : ℝ) + 1) := by
          have : (affineIccPath s L u₁ : ℝ) ≤ (s : ℝ) := hm₁.2
          rw [hval₁, neg_div] at this; linarith
        have hm₂_le : (t : ℝ) ≤ (m : ℝ) / ((m : ℝ) + 1) := by
          have : (t : ℝ) ≤ (affineIccPath R t u₂ : ℝ) := hm₂.1; linarith
        linarith [hk_min m hmk, max_le hm₁_le hm₂_le]
    · exfalso
      have : (affineIccPath s L u₁ : ℝ) = (m : ℝ) / ((m : ℝ) + 1) := congrArg Subtype.val h_pos
      have hnonneg : 0 ≤ (m : ℝ) / ((m : ℝ) + 1) := div_nonneg (Nat.cast_nonneg m) (by positivity)
      linarith
  let γ := γ₁.trans γ₂
  refine ⟨γ, isEmbedding_of_injective_path_ne_ptB γ
    (path_trans_injective hγ₁_inj hγ₂_inj hmeet) fun u ↦ ?_⟩
  by_cases hu : (u : ℝ) ≤ 1 / 2
  · simp only [γ, Path.trans_apply, hu, ↓reduceDIte]
    exact example7InlSegPath_ne_ptB (hs_lt0.trans zero_lt_one) (by linarith [hL_nonpos]) _
  · simp only [γ, Path.trans_apply, hu, ↓reduceDIte]
    exact example7InlSegPath_ne_ptB (lt_of_abs_lt (abs_example7PosPt_lt_one k)) ht_lt _

private theorem exists_isEmbedding_path_inl_of_identified {s t : Icc (-1 : ℝ) 1}
    (hs_id : ∃ n : ℕ, s = example7PosPt n ∨ s = example7NegPt n) (ht_lt : (t : ℝ) < 1)
    (hxy : example7Inl (example7QuotMap s) ≠ example7Inl (example7QuotMap t)) :
    ∃ γ : Path (example7Inl (example7QuotMap s)) (example7Inl (example7QuotMap t)),
      IsEmbedding γ := by
  have hrep : ∃ n : ℕ, example7Inl (example7QuotMap s) =
      example7Inl (example7QuotMap
        (if 0 ≤ (t : ℝ) then example7PosPt n else example7NegPt n)) := by
    rcases hs_id with ⟨n, rfl | rfl⟩
    · refine ⟨n, ?_⟩
      split_ifs with ht0
      · rfl
      · exact congrArg example7Inl (Quotient.sound (Or.inr ⟨n, Or.inr ⟨rfl, rfl⟩⟩))
    · refine ⟨n, ?_⟩
      split_ifs with ht0
      · exact congrArg example7Inl (Quotient.sound (Or.inr ⟨n, Or.inl ⟨rfl, rfl⟩⟩))
      · rfl
  rcases hrep with ⟨n, hs_eq⟩
  let s' : Icc (-1 : ℝ) 1 := if 0 ≤ (t : ℝ) then example7PosPt n else example7NegPt n
  have hne : s' ≠ t :=
    fun h ↦ hxy (hs_eq.trans (congrArg (fun z ↦ example7Inl (example7QuotMap z)) h))
  have hs'_lt : (s' : ℝ) < 1 := by
    dsimp only [s']; split_ifs
    · exact lt_of_abs_lt (abs_example7PosPt_lt_one n)
    · exact lt_of_abs_lt (abs_example7NegPt_lt_one n)
  have hsame : ((s' : ℝ) ≤ 0 ∧ (t : ℝ) ≤ 0) ∨ (0 ≤ (s' : ℝ) ∧ 0 ≤ (t : ℝ)) := by
    dsimp only [s']; split_ifs with ht0
    · exact Or.inr ⟨by dsimp [example7PosPt]; positivity, ht0⟩
    · refine Or.inl ⟨?_, le_of_not_ge ht0⟩
      dsimp [example7NegPt]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n)) (by positivity)
  exact ⟨(example7InlSegPath s' t).cast hs_eq rfl, isEmbedding_of_injective_path_ne_ptB _
    (example7InlSegPath_injective (s := s') (t := t) hne hsame)
    (example7InlSegPath_ne_ptB hs'_lt ht_lt)⟩

private theorem exists_isEmbedding_path_inl_Ioo_to_inl_Ioo {s t : Icc (-1 : ℝ) 1}
    (hs_gt : -1 < (s : ℝ)) (hs_lt : (s : ℝ) < 1) (ht_gt : -1 < (t : ℝ)) (ht_lt : (t : ℝ) < 1)
    (hxy : example7Inl (example7QuotMap s) ≠ example7Inl (example7QuotMap t)) :
    ∃ γ : Path (example7Inl (example7QuotMap s)) (example7Inl (example7QuotMap t)),
      IsEmbedding γ := by
  by_cases hs_id : ∃ n : ℕ, s = example7PosPt n ∨ s = example7NegPt n
  · exact exists_isEmbedding_path_inl_of_identified hs_id ht_lt hxy
  · by_cases ht_id : ∃ m : ℕ, t = example7PosPt m ∨ t = example7NegPt m
    · obtain ⟨γ, hγ⟩ := exists_isEmbedding_path_inl_of_identified ht_id hs_lt hxy.symm
      exact ⟨γ.symm, isEmbedding_symm_path hγ⟩
    · push Not at hs_id ht_id
      have hs_ne0 : (s : ℝ) ≠ 0 := fun h ↦
        (hs_id 0).1 (Subtype.ext (by simpa [example7PosPt] using h))
      have ht_ne0 : (t : ℝ) ≠ 0 := fun h ↦
        (ht_id 0).1 (Subtype.ext (by simpa [example7PosPt] using h))
      have hs_avoid : ∀ n : ℕ, -(s : ℝ) ≠ (n : ℝ) / ((n : ℝ) + 1) := fun n h ↦
        (hs_id n).2 (Subtype.ext (by dsimp [example7NegPt]; rw [neg_div]; linarith))
      have ht_avoid : ∀ n : ℕ, (t : ℝ) ≠ (n : ℝ) / ((n : ℝ) + 1) := fun n h ↦
        (ht_id n).1 (Subtype.ext (by dsimp [example7PosPt]; exact h))
      have hs_avoid_pos : ∀ n : ℕ, (s : ℝ) ≠ (n : ℝ) / ((n : ℝ) + 1) := fun n h ↦
        (hs_id n).1 (Subtype.ext (by dsimp [example7PosPt]; exact h))
      have ht_avoid_neg : ∀ n : ℕ, -(t : ℝ) ≠ (n : ℝ) / ((n : ℝ) + 1) := fun n h ↦
        (ht_id n).2 (Subtype.ext (by dsimp [example7NegPt]; rw [neg_div]; linarith))
      have hst : s ≠ t := fun h ↦ hxy (congrArg (fun z ↦ example7Inl (example7QuotMap z)) h)
      rcases lt_or_gt_of_ne hs_ne0 with hs_neg | hs_pos <;>
        rcases lt_or_gt_of_ne ht_ne0 with ht_neg | ht_pos
      · exact ⟨example7InlSegPath s t, isEmbedding_of_injective_path_ne_ptB _
          (example7InlSegPath_injective hst (Or.inl ⟨hs_neg.le, ht_neg.le⟩))
          (example7InlSegPath_ne_ptB hs_lt ht_lt)⟩
      · exact exists_isEmbedding_path_opposite_signs hs_gt hs_neg ht_pos ht_lt hs_avoid ht_avoid
      · obtain ⟨γ, hγ⟩ := exists_isEmbedding_path_opposite_signs
          ht_gt ht_neg hs_pos hs_lt ht_avoid_neg hs_avoid_pos
        exact ⟨γ.symm, isEmbedding_symm_path hγ⟩
      · exact ⟨example7InlSegPath s t, isEmbedding_of_injective_path_ne_ptB _
          (example7InlSegPath_injective hst (Or.inr ⟨hs_pos.le, ht_pos.le⟩))
          (example7InlSegPath_ne_ptB hs_lt ht_lt)⟩

private theorem example7SpaceY_cases (z : Example7SpaceY) :
    (∃ u : I, z = example7AttachedArc u) ∨
      (∃ s : Icc (-1 : ℝ) 1, -1 < (s : ℝ) ∧ (s : ℝ) < 1 ∧
        z = example7Inl (example7QuotMap s)) := by
  refine Quotient.inductionOn z fun p ↦ ?_
  cases p with
  | inr u => exact Or.inl ⟨u, rfl⟩
  | inl s =>
    by_cases hs1 : (s : ℝ) = -1
    · have hs' : s = ⟨-1, by norm_num, by norm_num⟩ := Subtype.ext hs1
      subst hs'; exact Or.inl ⟨0, example7AttachedArc_zero.symm⟩
    · by_cases hs2 : (s : ℝ) = 1
      · have hs' : s = ⟨1, by norm_num, by norm_num⟩ := Subtype.ext hs2
        subst hs'; exact Or.inl ⟨1, example7AttachedArc_one.symm⟩
      · exact Or.inr ⟨s, lt_of_le_of_ne s.2.1 (Ne.symm hs1), lt_of_le_of_ne s.2.2 hs2, rfl⟩

private theorem exists_isEmbedding_path_attachedArc_to_inl_Ioo (u : I)
    {s : Icc (-1 : ℝ) 1} (hs_gt : -1 < (s : ℝ)) (hs_lt : (s : ℝ) < 1) :
    ∃ γ : Path (example7AttachedArc u) (example7Inl (example7QuotMap s)), IsEmbedding γ := by
  by_cases hu1 : (u : ℝ) < 1
  · exact exists_isEmbedding_path_attachedArc_ne_one_to_inl hu1 hs_gt hs_lt
  · have hu_eq : u = 1 := Subtype.ext (le_antisymm u.2.2 (not_lt.mp hu1))
    subst hu_eq
    let s' : Icc (-1 : ℝ) 1 := ⟨-(s : ℝ), by linarith [s.2.2], by linarith [s.2.1]⟩
    obtain ⟨γ, hγ⟩ := exists_isEmbedding_path_attachedArc_ne_one_to_inl
      (u := (0 : I)) (by norm_num) (s := s') (by dsimp [s']; linarith) (by dsimp [s']; linarith)
    have hsrc : example7AttachedArc 1 = example7Swap (example7AttachedArc 0) := by
      rw [example7AttachedArc_zero, example7AttachedArc_one, example7Swap_ptA]
    have hdst : example7Inl (example7QuotMap s) =
        example7Swap (example7Inl (example7QuotMap s')) := by
      rw [example7Swap_inl_quotMap]; congr 2; ext; dsimp [s']; ring
    exact ⟨(γ.map example7Swap.continuous).cast hsrc hdst, example7Swap.isEmbedding.comp hγ⟩

/-- Example 7 (Section 2, L210-211): "Now $Y$ is arcwise connected". -/
theorem arcwiseConnectedSpace_example7SpaceY : ArcwiseConnectedSpace Example7SpaceY where
  exists_isEmbedding_path {x y} hxy := by
    rcases example7SpaceY_cases x with ⟨u, rfl⟩ | ⟨s, hs_gt, hs_lt, rfl⟩ <;>
      rcases example7SpaceY_cases y with ⟨v, rfl⟩ | ⟨t, ht_gt, ht_lt, rfl⟩
    · have huv : u ≠ v := fun h ↦ hxy (congrArg example7AttachedArc h)
      have h_emb_aff : IsEmbedding (affineIccPath u v) :=
        ((affineIccPath u v).continuous.isClosedEmbedding
          (affineIccPath_injective huv)).isEmbedding
      exact ⟨(affineIccPath u v).map example7AttachedArc.continuous,
        isClosedEmbedding_example7AttachedArc.isEmbedding.comp h_emb_aff⟩
    · exact exists_isEmbedding_path_attachedArc_to_inl_Ioo u ht_gt ht_lt
    · obtain ⟨γ, hγ⟩ := exists_isEmbedding_path_attachedArc_to_inl_Ioo v hs_gt hs_lt
      exact ⟨γ.symm, isEmbedding_symm_path hγ⟩
    · exact exists_isEmbedding_path_inl_Ioo_to_inl_Ioo hs_gt hs_lt ht_gt ht_lt hxy

/-- Typeclass instance form of Example 7 (Section 2, L210-211): $Y$ is arcwise connected. -/
instance : ArcwiseConnectedSpace Example7SpaceY :=
  arcwiseConnectedSpace_example7SpaceY

end Papers.arxiv_2207_07242
