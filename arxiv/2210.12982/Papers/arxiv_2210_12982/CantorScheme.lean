module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Perling, "Unfocused notes on the
   Markoff equation and T-Singularities", arXiv:2210.12982, https://arxiv.org/abs/2210.12982.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Instances.BrouwerCantor
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Topology.Instances.CantorSpace

/-!
# Binary Cantor Interval Schemes and Local Hausdorff Measure (Appendix C, Part I)

Formalization of binary Cantor interval schemes, topological coding, Brouwer Cantor equivalence,
Lebesgue measure-zero and gap-sum criteria, and Baek's local Hausdorff measure and dimension from
Appendix C of Markus Perling, *Unfocused notes on the Markoff equation
and T-Singularities* (`arXiv:2210.12982v1`), in `namespace Papers.arxiv_2210_12982` under
standard Lean axioms.

## Main declarations

- **Prefix words**: `prefixWord`, `prefixWord_length`, `prefixWord_getElem`,
  `prefixWord_take_of_le`, `prefixWord_isPrefix_of_le`, `mem_wordCylinder_prefixWord`,
  `mem_wordCylinder_iff_prefixWord`.
- **Binary Cantor interval schemes**: `BinaryCantorScheme`, `BinaryCantorScheme.interval`,
  `BinaryCantorScheme.gapInterval`, `BinaryCantorScheme.len`, `BinaryCantorScheme.ratio`,
  `BinaryCantorScheme.levelSet`, `BinaryCantorScheme.cantorSet`, `BinaryCantorScheme.point`,
  `BinaryCantorScheme.cantorSet_eq_interval_nil_sdiff_iUnion_gapInterval`,
  `BinaryCantorScheme.homeomorph`, `BinaryCantorScheme.nonempty_homeomorph_cantorSet`,
  `BinaryCantorScheme.no_isolated_points_cantorSet`.
- **Lebesgue measure & gap sum**: `BinaryCantorScheme.volume_cantorSet_eq_zero_of_ratio_sum_le`,
  `BinaryCantorScheme.tsum_gapLen_eq_len_nil_of_volume_eq_zero`,
  `BinaryCantorScheme.tsum_gapLen_eq_len_nil_of_ratio_sum_le`.
- **Local Hausdorff measure & dimension**: `BinaryCantorScheme.localHausdorffMeasure`,
  `BinaryCantorScheme.localHausdorffDim`, `BinaryCantorScheme.localHausdorffMeasure_antitone`,
  `BinaryCantorScheme.localHausdorffMeasure_eq_zero_of_dim_lt`,
  `BinaryCantorScheme.localHausdorffMeasure_eq_zero_of_eventually_le`,
  `BinaryCantorScheme.localHausdorffDim_eq_zero_of_forall_eventually_le`.

## Source correspondence & errata

- `markov_notes.tex` (`arXiv:2210.12982v1`), Appendix C
  (`\label{cantorappendix}`, lines 2586–2642): binary Cantor interval schemes, coding map,
  Lebesgue measure-zero and gap-sum criteria, and Baek's local Hausdorff measure and dimension.
- Source discrepancies: None.
-/

@[expose] public section
open Filter Function MeasureTheory Metric PiNat Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2210_12982

section PrefixWords
/-- Finite prefix word of length `n` of an infinite binary sequence `p : ℕ → Bool`. -/
def prefixWord (p : ℕ → Bool) (n : ℕ) : List Bool := (List.range n).map p
/-- Definitional map-range formula for `prefixWord`. -/
lemma prefixWord_def (p : ℕ → Bool) (n : ℕ) : prefixWord p n = (List.range n).map p := rfl
/-- Prefix word of length `0` is the empty list. -/
@[simp, grind =] lemma prefixWord_zero (p : ℕ → Bool) : prefixWord p 0 = [] := by simp [prefixWord]
/-- Prefix word of length `n + 1` appends `p n` to `prefixWord p n`. -/
@[simp, grind =] lemma prefixWord_succ (p : ℕ → Bool) (n : ℕ) :
    prefixWord p (n + 1) = prefixWord p n ++ [p n] := by simp [prefixWord, List.range_succ]
/-- Length of `prefixWord p n` equals `n`. -/
@[simp, grind =] lemma prefixWord_length (p : ℕ → Bool) (n : ℕ) : (prefixWord p n).length = n := by
  simp [prefixWord]
/-- Accessing coordinate `i < n` of `prefixWord p n` yields `p i`. -/
lemma prefixWord_getElem (p : ℕ → Bool) {n i : ℕ} (hi : i < n) :
    (prefixWord p n)[i]'(by simpa using hi) = p i := by simp [prefixWord]
/-- Taking the first `m ≤ n` entries of `prefixWord p n` yields `prefixWord p m`. -/
lemma prefixWord_take_of_le (p : ℕ → Bool) {m n : ℕ} (hmn : m ≤ n) :
    (prefixWord p n).take m = prefixWord p m := by
  refine List.ext_getElem (by simp [hmn]) fun i _ h2 ↦ ?_
  have hi : i < m := by simpa using h2
  rw [List.getElem_take, prefixWord_getElem p (hi.trans_le hmn), prefixWord_getElem p hi]
/-- Monotonicity of `prefixWord` with respect to `List.IsPrefix`. -/
lemma prefixWord_isPrefix_of_le (p : ℕ → Bool) {m n : ℕ} (hmn : m ≤ n) :
    prefixWord p m <+: prefixWord p n := by
  rw [← prefixWord_take_of_le p hmn]; exact List.take_prefix m (prefixWord p n)
/-- Every sequence `p` belongs to the cylinder of its `n`-prefix. -/
@[simp] lemma mem_wordCylinder_prefixWord (p : ℕ → Bool) (n : ℕ) :
    p ∈ wordCylinder (prefixWord p n) :=
  mem_wordCylinder_iff.mpr fun i hi ↦ (prefixWord_getElem p (by simpa using hi)).symm
/-- Membership in `wordCylinder w` is equivalent to `prefixWord p w.length = w`. -/
lemma mem_wordCylinder_iff_prefixWord {p : ℕ → Bool} {w : List Bool} :
    p ∈ wordCylinder w ↔ prefixWord p w.length = w := by
  rw [mem_wordCylinder_iff]
  refine ⟨fun h ↦ List.ext_getElem (by simp) fun i _ h2 ↦ ?_, fun h i hi ↦ ?_⟩
  · rw [prefixWord_getElem p h2]; exact h i h2
  · calc p i = (prefixWord p w.length)[i]'(by simpa using hi) := (prefixWord_getElem p hi).symm
      _ = w[i]'hi := by simp [h]
end PrefixWords

section BinaryCantorSchemeDef
/-- A binary Cantor interval scheme on `ℝ`, assigning closed intervals `[left w, right w]` to
finite binary words `w : List Bool` such that each step splits `I_w` around an open middle gap
`(right (w ++ [false]), left (w ++ [true]))` and branch diameters tend to `0`. -/
@[ext]
structure BinaryCantorScheme where
  /-- Left endpoint of the interval associated to a finite binary word. -/
  left : List Bool → ℝ
  /-- Right endpoint of the interval associated to a finite binary word. -/
  right : List Bool → ℝ
  /-- Every interval has strictly positive length. -/
  left_lt_right : ∀ w, left w < right w
  /-- Left child interval shares its left endpoint with the parent interval. -/
  left_false_eq : ∀ w, left (w ++ [false]) = left w
  /-- Open middle gap separates the left and right child intervals. -/
  right_false_lt_left_true : ∀ w, right (w ++ [false]) < left (w ++ [true])
  /-- Right child interval shares its right endpoint with the parent interval. -/
  right_true_eq : ∀ w, right (w ++ [true]) = right w
  /-- Diameters along every infinite branch tend to `0`. -/
  diam_tendsto_zero : ∀ p : ℕ → Bool,
    Tendsto (fun n ↦ right (prefixWord p n) - left (prefixWord p n)) atTop (𝓝 0)

namespace BinaryCantorScheme
variable (S : BinaryCantorScheme)

/-- Closed interval `I_w = [left w, right w]` associated to a finite word `w`. -/
def interval (w : List Bool) : Set ℝ := Set.Icc (S.left w) (S.right w)
/-- Definitional `Set.Icc` formula for `S.interval w`. -/
lemma interval_def (w : List Bool) : S.interval w = Set.Icc (S.left w) (S.right w) := rfl
/-- Open middle gap interval `J_w = (right (w ++ [false]), left (w ++ [true]))` removed at `w`. -/
def gapInterval (w : List Bool) : Set ℝ :=
  Set.Ioo (S.right (w ++ [false])) (S.left (w ++ [true]))
/-- Definitional `Set.Ioo` formula for `S.gapInterval w`. -/
lemma gapInterval_def (w : List Bool) :
    S.gapInterval w = Set.Ioo (S.right (w ++ [false])) (S.left (w ++ [true])) := rfl
/-- Length `|I_w| = right w - left w` of the closed interval `S.interval w`. -/
def len (w : List Bool) : ℝ := S.right w - S.left w
/-- Definitional difference formula for `S.len w`. -/
lemma len_def (w : List Bool) : S.len w = S.right w - S.left w := rfl
/-- Relative length ratio `d_{wb} = |I_{wb}| / |I_w|` of the `b`-child of `w`. -/
noncomputable def ratio (w : List Bool) (b : Bool) : ℝ := S.len (w ++ [b]) / S.len w
/-- Definitional quotient formula for `S.ratio w b`. -/
lemma ratio_def (w : List Bool) (b : Bool) : S.ratio w b = S.len (w ++ [b]) / S.len w := rfl
/-- Union `C_n` of all closed intervals at level `n`. -/
def levelSet (n : ℕ) : Set ℝ := ⋃ w : {w : List Bool // w.length = n}, S.interval w.1
/-- Definitional indexed-union formula for `S.levelSet n`. -/
lemma levelSet_def (n : ℕ) :
    S.levelSet n = ⋃ w : {w : List Bool // w.length = n}, S.interval w.1 := rfl
/-- The Cantor set `⋂ n, C_n` determined by the binary interval scheme `S`. -/
def cantorSet : Set ℝ := ⋂ n : ℕ, S.levelSet n
/-- Definitional intersection formula for `S.cantorSet`. -/
lemma cantorSet_def : S.cantorSet = ⋂ n : ℕ, S.levelSet n := rfl
/-- Point `x_p` coded by `p : ℕ → Bool`, defined as the supremum of left endpoints along `p|_n`. -/
noncomputable def point (p : ℕ → Bool) : ℝ := ⨆ n, S.left (prefixWord p n)
/-- Definitional `iSup` formula for `S.point p`. -/
lemma point_def (p : ℕ → Bool) : S.point p = ⨆ n, S.left (prefixWord p n) := rfl

/-! ### Interval Nesting, Disjointness, and Gap Decomposition -/

/-- Every interval `S.interval w` has strictly positive length. -/
lemma len_pos (w : List Bool) : 0 < S.len w := sub_pos.mpr (S.left_lt_right w)
/-- Every open middle gap `S.gapInterval w` has strictly positive length. -/
lemma gapLen_pos (w : List Bool) : 0 < S.left (w ++ [true]) - S.right (w ++ [false]) :=
  sub_pos.mpr (S.right_false_lt_left_true w)
/-- Endpoint ordering chain for a parent word `w` and its two children. -/
lemma endpoint_chain (w : List Bool) :
    S.left w = S.left (w ++ [false]) ∧ S.left (w ++ [false]) < S.right (w ++ [false]) ∧
      S.right (w ++ [false]) < S.left (w ++ [true]) ∧
      S.left (w ++ [true]) < S.right (w ++ [true]) ∧ S.right (w ++ [true]) = S.right w :=
  ⟨(S.left_false_eq w).symm, S.left_lt_right _, S.right_false_lt_left_true w,
    S.left_lt_right _, S.right_true_eq w⟩
/-- Length decomposition `|I_w| = |I_{wL}| + |J_w| + |I_{wR}|`. -/
lemma len_decomp (w : List Bool) :
    S.len (w ++ [false]) + (S.left (w ++ [true]) - S.right (w ++ [false])) +
      S.len (w ++ [true]) = S.len w := by
  simp only [len_def, S.left_false_eq, S.right_true_eq]; ring
/-- Every child interval is strictly shorter than its parent interval. -/
lemma len_append_singleton_lt (w : List Bool) (b : Bool) : S.len (w ++ [b]) < S.len w := by
  have h := S.len_decomp w; have hf := S.len_pos (w ++ [false])
  have hg := S.gapLen_pos w; have ht := S.len_pos (w ++ [true])
  cases b <;> linarith
/-- Every length ratio `S.ratio w b` is strictly positive. -/
lemma ratio_pos (w : List Bool) (b : Bool) : 0 < S.ratio w b :=
  div_pos (S.len_pos (w ++ [b])) (S.len_pos w)
/-- Every length ratio `S.ratio w b` is strictly less than `1`. -/
lemma ratio_lt_one (w : List Bool) (b : Bool) : S.ratio w b < 1 :=
  (div_lt_one (S.len_pos w)).mpr (S.len_append_singleton_lt w b)
/-- Product identity `S.ratio w b * S.len w = S.len (w ++ [b])`. -/
@[simp] lemma ratio_mul_len (w : List Bool) (b : Bool) :
    S.ratio w b * S.len w = S.len (w ++ [b]) := div_mul_cancel₀ _ (S.len_pos w).ne'
/-- Inclusion of each child interval `S.interval (w ++ [b])` inside `S.interval w`. -/
lemma interval_subset_append_singleton (w : List Bool) (b : Bool) :
    S.interval (w ++ [b]) ⊆ S.interval w := by
  obtain ⟨h1, _, _, _, h5⟩ := S.endpoint_chain w
  cases b
  · exact Set.Icc_subset_Icc h1.le (by linarith [S.endpoint_chain w])
  · exact Set.Icc_subset_Icc (by linarith [S.endpoint_chain w]) h5.le
/-- Antitone inclusion of intervals along prefix extension `v <+: w`. -/
lemma interval_subset_of_isPrefix {v w : List Bool} (h : v <+: w) :
    S.interval w ⊆ S.interval v := by
  obtain ⟨u, rfl⟩ := h
  induction u using List.reverseRecOn with
  | nil => simp
  | append_singleton u b ih =>
    rw [← List.append_assoc]; exact (S.interval_subset_append_singleton (v ++ u) b).trans ih
/-- Left endpoints are monotone with respect to `List.IsPrefix`. -/
lemma left_le_of_isPrefix {v w : List Bool} (h : v <+: w) : S.left v ≤ S.left w :=
  (S.interval_subset_of_isPrefix h (Set.left_mem_Icc.mpr (S.left_lt_right w).le)).1
/-- Right endpoints are antitone with respect to `List.IsPrefix`. -/
lemma right_le_of_isPrefix {v w : List Bool} (h : v <+: w) : S.right w ≤ S.right v :=
  (S.interval_subset_of_isPrefix h (Set.right_mem_Icc.mpr (S.left_lt_right w).le)).2
/-- Removing the gap interval from `I_w` leaves `I_{wL} ∪ I_{wR}`. -/
lemma interval_sdiff_gapInterval (w : List Bool) :
    S.interval w \ S.gapInterval w = S.interval (w ++ [false]) ∪ S.interval (w ++ [true]) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := S.endpoint_chain w; ext x
  simp only [interval_def, gapInterval_def, Set.mem_sdiff, Set.mem_Icc, Set.mem_Ioo,
    Set.mem_union, not_and, not_lt]
  refine ⟨fun ⟨⟨hx1, hx2⟩, hgap⟩ ↦ ?_, ?_⟩
  · rcases le_or_gt x (S.right (w ++ [false])) with hle | hgt
    · exact Or.inl ⟨h1 ▸ hx1, hle⟩
    · exact Or.inr ⟨hgap hgt, h5.symm ▸ hx2⟩
  · rintro (⟨hx1, hx2⟩ | ⟨hx1, hx2⟩)
    · exact ⟨⟨h1.symm ▸ hx1, by linarith⟩, fun hgt ↦ (not_lt_of_ge hx2 hgt).elim⟩
    · exact ⟨⟨by linarith, h5 ▸ hx2⟩, fun _ ↦ hx1⟩
/-- Every open middle gap `S.gapInterval w` is contained in `S.interval w`. -/
lemma gapInterval_subset_interval (w : List Bool) : S.gapInterval w ⊆ S.interval w := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := S.endpoint_chain w
  exact Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc (by linarith) (by linarith))
/-- Strict separation `x < y` between points of `S.interval (w ++ [false])` and
`S.interval (w ++ [true])`. -/
lemma lt_of_mem_interval_append_false_true (w : List Bool) {x y : ℝ}
    (hx : x ∈ S.interval (w ++ [false])) (hy : y ∈ S.interval (w ++ [true])) : x < y :=
  lt_of_le_of_lt hx.2 (lt_of_lt_of_le (S.right_false_lt_left_true w) hy.1)
/-- Disjointness of sibling intervals `S.interval (w ++ [false])` and `S.interval (w ++ [true])`. -/
lemma disjoint_interval_append_false_true (w : List Bool) :
    Disjoint (S.interval (w ++ [false])) (S.interval (w ++ [true])) :=
  Set.disjoint_left.mpr fun _ hx hy ↦ (S.lt_of_mem_interval_append_false_true w hx hy).ne rfl

private lemma exists_first_diff_of_not_isPrefix {v w : List Bool}
    (h : ¬ (v <+: w ∨ w <+: v)) :
    ∃ k : ℕ, ∃ (hv : k < v.length) (hw : k < w.length),
      (∀ i (hi : i < k), v[i]'(hi.trans hv) = w[i]'(hi.trans hw)) ∧ v[k] ≠ w[k] := by
  classical
  have hex : ∃ i, ∃ (hv : i < v.length) (hw : i < w.length), v[i] ≠ w[i] := by
    by_contra hall; push Not at hall; apply h
    rcases le_or_gt v.length w.length with hvw | hwv
    · left
      rw [show v = w.take v.length from List.ext_getElem (by simp [hvw]) fun i h1 _ ↦ by
        rw [List.getElem_take]; exact hall i h1 (h1.trans_le hvw)]
      exact List.take_prefix v.length w
    · right
      rw [show w = v.take w.length from List.ext_getElem (by simp [hwv.le]) fun i h1 _ ↦ by
        rw [List.getElem_take]; exact (hall i (h1.trans_le hwv.le) h1).symm]
      exact List.take_prefix w.length v
  let k := Nat.find hex
  obtain ⟨hv, hw, hne⟩ := Nat.find_spec hex
  refine ⟨k, hv, hw, fun i hi ↦ ?_, hne⟩
  by_contra hdiff; exact Nat.find_min hex hi ⟨hi.trans hv, hi.trans hw, hdiff⟩

/-- Intervals of incomparable words (neither a prefix of the other) are disjoint. -/
lemma disjoint_interval_of_not_isPrefix {v w : List Bool} (h : ¬ (v <+: w ∨ w <+: v)) :
    Disjoint (S.interval v) (S.interval w) := by
  obtain ⟨k, hv, hw, hpref, hne⟩ := exists_first_diff_of_not_isPrefix h
  let u : List Bool := v.take k
  have hu_eq : w.take k = u :=
    List.ext_getElem (by simp [u, hv.le, hw.le]) fun i _ h2 ↦ by
      have hi : i < k := by simpa [u, hv.le] using h2
      rw [List.getElem_take, List.getElem_take]; exact (hpref i hi).symm
  have hpv : u ++ [v[k]] <+: v :=
    (List.take_succ_eq_append_getElem hv) ▸ List.take_prefix (k + 1) v
  have hpw : u ++ [w[k]] <+: w :=
    hu_eq ▸ (List.take_succ_eq_append_getElem hw) ▸ List.take_prefix (k + 1) w
  cases hvk : v[k] <;> cases hwk : w[k]
  · exact absurd (hvk.trans hwk.symm) hne
  · rw [hvk] at hpv; rw [hwk] at hpw
    exact (S.disjoint_interval_append_false_true u).mono
      (S.interval_subset_of_isPrefix hpv) (S.interval_subset_of_isPrefix hpw)
  · rw [hvk] at hpv; rw [hwk] at hpw
    exact (S.disjoint_interval_append_false_true u).symm.mono
      (S.interval_subset_of_isPrefix hpv) (S.interval_subset_of_isPrefix hpw)
  · exact absurd (hvk.trans hwk.symm) hne
/-- Distinct finite words of equal length have disjoint intervals. -/
lemma disjoint_interval_of_length_eq {v w : List Bool} (hlen : v.length = w.length)
    (hne : v ≠ w) : Disjoint (S.interval v) (S.interval w) := by
  refine S.disjoint_interval_of_not_isPrefix fun h ↦ hne ?_
  rcases h with h | h
  · exact h.eq_of_length_le hlen.symm.le
  · exact (h.eq_of_length_le hlen.le).symm

private lemma disjoint_gapInterval_interval_append (w : List Bool) (b : Bool) :
    Disjoint (S.gapInterval w) (S.interval (w ++ [b])) := by
  refine Set.disjoint_left.mpr fun x hxgap hxint ↦ ?_
  have hmem : x ∈ S.interval (w ++ [false]) ∪ S.interval (w ++ [true]) := by
    cases b <;> [exact Or.inl hxint; exact Or.inr hxint]
  rw [← S.interval_sdiff_gapInterval w] at hmem; exact hmem.2 hxgap

/-- Distinct finite words have disjoint open middle gap intervals. -/
lemma disjoint_gapInterval_of_ne {v w : List Bool} (hne : v ≠ w) :
    Disjoint (S.gapInterval v) (S.gapInterval w) := by
  wlog hlen : v.length ≤ w.length generalizing v w
  · exact (this hne.symm (le_of_not_ge hlen)).symm
  by_cases hvw : v <+: w
  · have hlt : v.length < w.length :=
      lt_of_le_of_ne hlen fun heq ↦ hne (hvw.eq_of_length_le heq.symm.le)
    have hstep : v ++ [w[v.length]] <+: w := by
      have htake : w.take v.length = v := by obtain ⟨u, rfl⟩ := hvw; simp
      have hp := List.take_prefix (v.length + 1) w
      rwa [List.take_succ_eq_append_getElem hlt, htake] at hp
    exact (S.disjoint_gapInterval_interval_append v w[v.length]).mono_right
      ((S.gapInterval_subset_interval w).trans (S.interval_subset_of_isPrefix hstep))
  · have hnot : ¬ (v <+: w ∨ w <+: v) :=
      fun h ↦ h.elim hvw fun hwv ↦ hne (hwv.eq_of_length_le hlen).symm
    exact (S.disjoint_interval_of_not_isPrefix hnot).mono
      (S.gapInterval_subset_interval v) (S.gapInterval_subset_interval w)
/-- Level `0` of `S` is the root interval `S.interval []`. -/
@[simp] lemma levelSet_zero : S.levelSet 0 = S.interval [] := by
  ext x; simp only [levelSet_def, Set.mem_iUnion, Subtype.exists, List.length_eq_zero_iff]
  exact ⟨fun ⟨w, hw, hx⟩ ↦ hw ▸ hx, fun hx ↦ ⟨[], rfl, hx⟩⟩
/-- Level `n + 1` removes all level-`n` open gap intervals from level `n`. -/
lemma levelSet_succ (n : ℕ) :
    S.levelSet (n + 1) =
      S.levelSet n \ ⋃ w : {w : List Bool // w.length = n}, S.gapInterval w.1 := by
  ext x; simp only [levelSet_def, Set.mem_sdiff, Set.mem_iUnion, Subtype.exists, not_exists]
  constructor
  · rintro ⟨w, hlen, hxw⟩
    have hw_ne : w ≠ [] := by intro h; simp [h] at hlen
    let u := w.dropLast; let b := w.getLast hw_ne
    have hu_len : u.length = n := by simp [u, hlen]
    have hw_eq : u ++ [b] = w := List.dropLast_append_getLast hw_ne
    have hxu : x ∈ S.interval u := S.interval_subset_append_singleton u b (hw_eq ▸ hxw)
    refine ⟨⟨u, hu_len, hxu⟩, fun v hv hxv ↦ ?_⟩
    by_cases huv : u = v
    · subst huv
      exact (S.disjoint_gapInterval_interval_append u b).notMem_of_mem_right (hw_eq ▸ hxw) hxv
    · exact ((S.disjoint_interval_of_length_eq (hu_len.trans hv.symm) huv).mono_right
        (S.gapInterval_subset_interval v)).notMem_of_mem_left hxu hxv
  · rintro ⟨⟨u, hu_len, hxu⟩, hnot⟩
    have hmem : x ∈ S.interval u \ S.gapInterval u := ⟨hxu, hnot u hu_len⟩
    rw [S.interval_sdiff_gapInterval u] at hmem
    rcases hmem with hmem | hmem <;> [exact ⟨u ++ [false], by simp [hu_len], hmem⟩;
      exact ⟨u ++ [true], by simp [hu_len], hmem⟩]
/-- The level sets `S.levelSet n` form an antitone sequence of sets. -/
lemma levelSet_antitone : Antitone S.levelSet :=
  antitone_nat_of_succ_le fun n ↦ by rw [S.levelSet_succ n]; exact Set.sdiff_subset
/-- `S.cantorSet` is the initial closed interval minus the union of all open middle gaps. -/
theorem cantorSet_eq_interval_nil_sdiff_iUnion_gapInterval :
    S.cantorSet = S.interval [] \ ⋃ w : List Bool, S.gapInterval w := by
  ext x; simp only [cantorSet_def, Set.mem_iInter, Set.mem_sdiff, Set.mem_iUnion, not_exists]
  constructor
  · intro hx
    refine ⟨S.levelSet_zero ▸ hx 0, fun w hxw ↦ ?_⟩
    have hxn1 := hx (w.length + 1); rw [S.levelSet_succ w.length] at hxn1
    exact hxn1.2 (Set.mem_iUnion.mpr ⟨⟨w, rfl⟩, hxw⟩)
  · rintro ⟨hx0, hnot⟩ n
    induction n with
    | zero => simpa [S.levelSet_zero] using hx0
    | succ n ih =>
      rw [S.levelSet_succ n]; refine ⟨ih, ?_⟩
      simp only [Set.mem_iUnion, Subtype.exists, not_exists]; exact fun w _ hxw ↦ hnot w hxw

/-! ### Coding Map `S.point`, Order, Continuity, and Brouwer Cantor Equivalence -/

private lemma left_prefixWord_lt_right_prefixWord (p : ℕ → Bool) (m n : ℕ) :
    S.left (prefixWord p m) < S.right (prefixWord p n) := by
  have hm := S.left_le_of_isPrefix (prefixWord_isPrefix_of_le p (le_max_left m n))
  have hk := S.left_lt_right (prefixWord p (max m n))
  have hn := S.right_le_of_isPrefix (prefixWord_isPrefix_of_le p (le_max_right m n))
  exact lt_of_le_of_lt hm (lt_of_lt_of_le hk hn)

/-- For every `n`, the coded point `S.point p` belongs to `S.interval (prefixWord p n)`. -/
theorem point_mem_interval (p : ℕ → Bool) (n : ℕ) :
    S.point p ∈ S.interval (prefixWord p n) := by
  have hbdd : BddAbove (Set.range fun m ↦ S.left (prefixWord p m)) :=
    ⟨S.right (prefixWord p 0),
      fun _ ⟨m, hm⟩ ↦ hm ▸ (S.left_prefixWord_lt_right_prefixWord p m 0).le⟩
  exact ⟨le_ciSup hbdd n, ciSup_le fun m ↦ (S.left_prefixWord_lt_right_prefixWord p m n).le⟩
/-- Every coded point `S.point p` belongs to `S.cantorSet`. -/
theorem point_mem_cantorSet (p : ℕ → Bool) : S.point p ∈ S.cantorSet :=
  Set.mem_iInter.mpr fun n ↦ Set.mem_iUnion.mpr
    ⟨⟨prefixWord p n, prefixWord_length p n⟩, S.point_mem_interval p n⟩
/-- The intersection of nested intervals along `p` is the singleton `{S.point p}`. -/
theorem iInter_interval_prefixWord (p : ℕ → Bool) :
    (⋂ n : ℕ, S.interval (prefixWord p n)) = {S.point p} := by
  refine Set.Subset.antisymm ?_ (Set.subset_iInter fun n ↦ Set.singleton_subset_iff.mpr
    (S.point_mem_interval p n))
  intro x hx; rw [Set.mem_singleton_iff]; rw [Set.mem_iInter] at hx
  have hbound : ∀ n, |x - S.point p| ≤ S.right (prefixWord p n) - S.left (prefixWord p n) :=
    fun n ↦ abs_sub_le_iff.mpr ⟨by linarith [(hx n).2, (S.point_mem_interval p n).1],
      by linarith [(hx n).1, (S.point_mem_interval p n).2]⟩
  have hle : |x - S.point p| ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds
    (S.diam_tendsto_zero p) (Eventually.of_forall hbound)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)
/-- Singleton `{S.point p}` expressed as the intersection of branch intervals. -/
theorem singleton_point_eq_iInter_interval (p : ℕ → Bool) :
    {S.point p} = ⋂ n : ℕ, S.interval (prefixWord p n) := (S.iInter_interval_prefixWord p).symm

private noncomputable def wordAt (x : ℝ) : ℕ → List Bool
  | 0 => []
  | n + 1 =>
    let w := wordAt x n
    if x ≤ S.right (w ++ [false]) then w ++ [false] else w ++ [true]
private lemma wordAt_length (x : ℝ) (n : ℕ) : (S.wordAt x n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => dsimp only [wordAt]; split_ifs <;> simp [ih]
private lemma mem_interval_wordAt {x : ℝ} (hx : x ∈ S.cantorSet) (n : ℕ) :
    x ∈ S.interval (S.wordAt x n) := by
  induction n with
  | zero => simpa [wordAt, S.levelSet_zero] using Set.mem_iInter.mp hx 0
  | succ n ih =>
    have hxn1 := Set.mem_iInter.mp hx (n + 1); rw [S.levelSet_succ n] at hxn1
    have hnot : x ∉ S.gapInterval (S.wordAt x n) := fun hgap ↦
      hxn1.2 (Set.mem_iUnion.mpr ⟨⟨S.wordAt x n, S.wordAt_length x n⟩, hgap⟩)
    have hmem : x ∈ S.interval (S.wordAt x n) \ S.gapInterval (S.wordAt x n) := ⟨ih, hnot⟩
    rw [S.interval_sdiff_gapInterval] at hmem; dsimp only [wordAt]
    split_ifs with hle
    · rcases hmem with hf | ht
      · exact hf
      · rw [S.interval_def, Set.mem_Icc] at ht
        exact absurd ((S.right_false_lt_left_true _).trans_le ht.1) (not_lt_of_ge hle)
    · rcases hmem with hf | ht
      · rw [S.interval_def, Set.mem_Icc] at hf; exact absurd hf.2 hle
      · exact ht

/-- The image of `S.point` equals `S.cantorSet`. -/
theorem range_point : Set.range S.point = S.cantorSet := by
  refine Set.Subset.antisymm (Set.range_subset_iff.mpr S.point_mem_cantorSet) fun x hx ↦ ?_
  let p : ℕ → Bool := fun n ↦ if x ≤ S.right (S.wordAt x n ++ [false]) then false else true
  have hpref : ∀ n, prefixWord p n = S.wordAt x n := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => rw [prefixWord_succ, ih]; dsimp only [wordAt, p]; split_ifs <;> rfl
  have hx_iInter : x ∈ ⋂ n : ℕ, S.interval (prefixWord p n) :=
    Set.mem_iInter.mpr fun n ↦ hpref n ▸ S.mem_interval_wordAt hx n
  rw [S.iInter_interval_prefixWord p, Set.mem_singleton_iff] at hx_iInter
  exact ⟨p, hx_iInter.symm⟩
/-- Strict order-preservation at the first differing coordinate (`false` before `true`). -/
theorem point_lt_of_prefix {p q : ℕ → Bool} {n : ℕ} (hpref : ∀ i < n, p i = q i)
    (hp : p n = false) (hq : q n = true) : S.point p < S.point q := by
  have hword : prefixWord p n = prefixWord q n :=
    List.ext_getElem (by simp) fun i _ hi ↦ by
      have hi' : i < n := by simpa using hi
      rw [prefixWord_getElem p hi', prefixWord_getElem q hi', hpref i hi']
  have hpx : S.point p ∈ S.interval (prefixWord p n ++ [false]) := by
    simpa [prefixWord_succ, hp] using S.point_mem_interval p (n + 1)
  have hqy : S.point q ∈ S.interval (prefixWord p n ++ [true]) := by
    simpa [prefixWord_succ, hword, hq] using S.point_mem_interval q (n + 1)
  exact S.lt_of_mem_interval_append_false_true (prefixWord p n) hpx hqy
/-- `S.point` is strictly order-preserving for the lexicographic order on `ℕ → Bool`. -/
theorem strictMono_point_lex : StrictMono (fun p : Lex (ℕ → Bool) ↦ S.point (ofLex p)) := by
  rintro p q ⟨n, hpref, hlt⟩
  change ofLex p n < ofLex q n at hlt
  cases hp : ofLex p n <;> cases hq : ofLex q n <;> rw [hp, hq] at hlt
  · exact absurd hlt (by decide)
  · exact S.point_lt_of_prefix hpref hp hq
  · exact absurd hlt (by decide)
  · exact absurd hlt (by decide)
/-- Lexicographic order characterization `S.point p < S.point q ↔ toLex p < toLex q`. -/
theorem point_lt_iff_lex {p q : ℕ → Bool} : S.point p < S.point q ↔ toLex p < toLex q :=
  S.strictMono_point_lex.lt_iff_lt
/-- `S.point` is injective. -/
theorem injective_point : Function.Injective S.point := fun _ _ h ↦
  toLex.injective (S.strictMono_point_lex.injective h)
/-- `S.point : (ℕ → Bool) → ℝ` is continuous. -/
@[fun_prop] theorem continuous_point : Continuous S.point := by
  rw [continuous_iff_continuousAt]; intro p; rw [Metric.continuousAt_iff']; intro ε hε
  obtain ⟨n, hn⟩ := ((S.diam_tendsto_zero p).eventually (gt_mem_nhds hε)).exists
  refine Filter.mem_of_superset ((isOpen_wordCylinder (prefixWord p n)).mem_nhds
    (mem_wordCylinder_prefixWord p n)) fun q hq ↦ ?_
  have hq_pref : prefixWord q n = prefixWord p n :=
    (mem_wordCylinder_iff_prefixWord.mp hq).symm.trans (by simp) |>.symm
  have h1 := S.point_mem_interval p n
  have h2 := hq_pref ▸ S.point_mem_interval q n
  have hdist : dist (S.point q) (S.point p) ≤
      S.right (prefixWord p n) - S.left (prefixWord p n) := by
    rw [Real.dist_eq, abs_le]; exact ⟨by linarith [h1.2, h2.1], by linarith [h1.1, h2.2]⟩
  exact hdist.trans_lt hn
/-- Preimage of `S.interval w` under `S.point` equals `wordCylinder w`. -/
@[simp] theorem preimage_point_interval (w : List Bool) :
    S.point ⁻¹' S.interval w = wordCylinder w := by
  ext p; refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
  · rw [mem_wordCylinder_iff_prefixWord]; by_contra hne
    exact (S.disjoint_interval_of_length_eq (prefixWord_length p w.length)
      hne).notMem_of_mem_left (S.point_mem_interval p w.length) hp
  · rw [mem_wordCylinder_iff_prefixWord] at hp; simpa [hp] using S.point_mem_interval p w.length
/-- Image of `wordCylinder w` under `S.point` equals `S.cantorSet ∩ S.interval w`. -/
theorem image_point_wordCylinder (w : List Bool) :
    S.point '' wordCylinder w = S.cantorSet ∩ S.interval w := by
  rw [← S.preimage_point_interval w, Set.image_preimage_eq_inter_range, S.range_point,
    Set.inter_comm]
/-- Canonical homeomorphism `(ℕ → Bool) ≃ₜ S.cantorSet` induced by `S.point`. -/
noncomputable def homeomorph : (ℕ → Bool) ≃ₜ S.cantorSet :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (fun p ↦ ⟨S.point p, S.point_mem_cantorSet p⟩)
      ⟨fun _ _ h ↦ S.injective_point (congrArg Subtype.val h), fun y ↦
        let ⟨p, hp⟩ := S.range_point.symm.subset y.2; ⟨p, Subtype.ext hp⟩⟩)
    (S.continuous_point.subtype_mk S.point_mem_cantorSet)
/-- Coercion of `S.homeomorph p` to `ℝ` equals `S.point p`. -/
@[simp] lemma homeomorph_apply_coe (p : ℕ → Bool) : (S.homeomorph p : ℝ) = S.point p := rfl
/-- Left inverse `S.homeomorph.symm` on `⟨S.point p, _⟩` recovers `p`. -/
@[simp] lemma homeomorph_symm_apply_point (p : ℕ → Bool) :
    S.homeomorph.symm ⟨S.point p, S.point_mem_cantorSet p⟩ = p := S.homeomorph.symm_apply_apply p
/-- Right inverse `S.point (S.homeomorph.symm x) = x` on `S.cantorSet`. -/
@[simp] lemma point_homeomorph_symm (x : S.cantorSet) : S.point (S.homeomorph.symm x) = x :=
  congrArg Subtype.val (S.homeomorph.apply_symm_apply x)
/-- `S.cantorSet` is compact. -/
theorem isCompact_cantorSet : IsCompact S.cantorSet := by
  rw [← S.range_point]; exact isCompact_range S.continuous_point
/-- Compactness of `S.cantorSet` as a topological space. -/
instance instCompactSpaceCantorSet : CompactSpace S.cantorSet :=
  isCompact_iff_compactSpace.mp S.isCompact_cantorSet
/-- `S.cantorSet` is closed in `ℝ`. -/
theorem isClosed_cantorSet : IsClosed S.cantorSet := S.isCompact_cantorSet.isClosed
/-- `S.cantorSet` is homeomorphic to the ternary Cantor set `_root_.cantorSet`. -/
theorem nonempty_homeomorph_cantorSet : Nonempty (S.cantorSet ≃ₜ _root_.cantorSet) :=
  ⟨S.homeomorph.symm.trans cantorSetHomeomorphNatToBool.symm⟩
/-- `S.cantorSet` is totally disconnected as a subspace of `ℝ`. -/
theorem totallyDisconnectedSpace_cantorSet : TotallyDisconnectedSpace S.cantorSet :=
  ((nonempty_homeomorph_cantorSet_iff S.cantorSet).mp S.nonempty_homeomorph_cantorSet).2.2.2.1
/-- `S.cantorSet` is totally disconnected as a subset of `ℝ`. -/
theorem isTotallyDisconnected_cantorSet : IsTotallyDisconnected S.cantorSet :=
  totallyDisconnectedSpace_subtype_iff.mp S.totallyDisconnectedSpace_cantorSet
/-- No singleton `{x}` is open in `S.cantorSet`. -/
theorem not_isOpen_singleton_cantorSet (x : S.cantorSet) : ¬ IsOpen ({x} : Set S.cantorSet) :=
  ((nonempty_homeomorph_cantorSet_iff S.cantorSet).mp
    S.nonempty_homeomorph_cantorSet).2.2.2.2.2 x
/-- Every point of `S.cantorSet` is a limit point of `S.cantorSet` (no isolated points). -/
theorem no_isolated_points_cantorSet {x : ℝ} (hx : x ∈ S.cantorSet) {ε : ℝ} (hε : 0 < ε) :
    ∃ y ∈ S.cantorSet, y ≠ x ∧ |y - x| < ε := by
  obtain ⟨p, rfl⟩ := S.range_point.symm.subset hx
  obtain ⟨n, hn⟩ := ((S.diam_tendsto_zero p).eventually (gt_mem_nhds hε)).exists
  let q : ℕ → Bool := Function.update p n (!p n)
  have hne : q ≠ p := fun h ↦ by have hqn := congrFun h n; simp [q] at hqn
  have hpref : prefixWord q n = prefixWord p n :=
    List.ext_getElem (by simp) fun i _ hi ↦ by
      have hi' : i < n := by simpa using hi
      rw [prefixWord_getElem q hi', prefixWord_getElem p hi']
      exact Function.update_of_ne hi'.ne _ _
  have hp_mem := S.point_mem_interval p n
  have hq_mem : S.point q ∈ S.interval (prefixWord p n) := hpref ▸ S.point_mem_interval q n
  rw [S.interval_def, Set.mem_Icc] at hp_mem hq_mem
  refine ⟨S.point q, S.point_mem_cantorSet q, fun h ↦ hne (S.injective_point h), ?_⟩
  exact (abs_sub_le_iff.mpr ⟨by linarith [hp_mem.2, hq_mem.1],
    by linarith [hp_mem.1, hq_mem.2]⟩).trans_lt hn

/-! ### Lebesgue Measure Zero and Gap Sum Identity -/

private noncomputable def wordsOfLength (n : ℕ) : Finset (List Bool) :=
  by classical exact (Finset.univ : Finset (Fin n → Bool)).image List.ofFn
private lemma mem_wordsOfLength {n : ℕ} {w : List Bool} :
    w ∈ wordsOfLength n ↔ w.length = n := by
  classical
  simp only [wordsOfLength, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun ⟨f, hf⟩ ↦ hf ▸ List.length_ofFn, fun h ↦ ⟨fun i ↦ w[i.1]'(h ▸ i.2), ?_⟩⟩
  exact List.ext_getElem (by simp [h]) fun i _ hi ↦ by rw [List.getElem_ofFn]
private lemma sum_wordsOfLength {n : ℕ} (f : List Bool → ℝ) :
    ∑ w ∈ wordsOfLength n, f w = ∑ g : Fin n → Bool, f (List.ofFn g) := by
  classical
  exact Finset.sum_image fun _ _ _ _ h ↦ funext fun i ↦ by
    have := congrArg (fun l : List Bool ↦ l[i.1]?) h
    simpa [List.getElem?_eq_getElem] using this
private lemma sum_wordsOfLength_succ (f : List Bool → ℝ) (n : ℕ) :
    ∑ w ∈ wordsOfLength (n + 1), f w =
      ∑ w ∈ wordsOfLength n, (f (w ++ [false]) + f (w ++ [true])) := by
  classical
  rw [sum_wordsOfLength, sum_wordsOfLength]
  let e : (Fin n → Bool) × Bool ≃ (Fin (n + 1) → Bool) :=
    { toFun := fun gb ↦ Fin.snoc gb.1 gb.2
      invFun := fun h ↦ (fun i ↦ h (Fin.castSucc i), h (Fin.last n))
      left_inv := fun gb ↦ Prod.ext (funext fun i ↦ by simp) (by simp)
      right_inv := fun h ↦ funext fun i ↦ Fin.lastCases (by simp) (fun j ↦ by simp) i }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  have hofFn : ∀ b : Bool, List.ofFn (Fin.snoc g b) = List.ofFn g ++ [b] := fun b ↦ by
    rw [List.ofFn_succ', List.concat_eq_append]; simp
  simp only [e, Equiv.coe_fn_mk, Fintype.sum_bool, hofFn]; rw [add_comm]
private lemma sum_wordsOfLength_len_decomp (n : ℕ) :
    ∑ w ∈ wordsOfLength n, S.len w = ∑ w ∈ wordsOfLength (n + 1), S.len w +
      ∑ w ∈ wordsOfLength n, (S.left (w ++ [true]) - S.right (w ++ [false])) := by
  rw [sum_wordsOfLength_succ, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun w _ ↦ by linarith [S.len_decomp w]
private lemma levelSet_eq_biUnion_wordsOfLength (n : ℕ) :
    S.levelSet n = ⋃ w ∈ wordsOfLength n, S.interval w := by
  ext x; simp only [levelSet_def, Set.mem_iUnion, Subtype.exists, mem_wordsOfLength, exists_prop]
private lemma volume_levelSet (n : ℕ) :
    volume (S.levelSet n) = ENNReal.ofReal (∑ w ∈ wordsOfLength n, S.len w) := by
  rw [S.levelSet_eq_biUnion_wordsOfLength n]
  have hdisj : (wordsOfLength n : Set (List Bool)).PairwiseDisjoint S.interval :=
    fun v hv w hw hne ↦ S.disjoint_interval_of_length_eq
      ((mem_wordsOfLength.mp hv).trans (mem_wordsOfLength.mp hw).symm) hne
  rw [measure_biUnion_finset hdisj fun w _ ↦ measurableSet_Icc]
  simp_rw [interval_def, Real.volume_Icc, ← len_def]
  rw [ENNReal.ofReal_sum_of_nonneg fun w _ ↦ (S.len_pos w).le]
private lemma sumLen_tendsto_zero_of_volume_eq_zero (hvol : volume S.cantorSet = 0) :
    Tendsto (fun n ↦ ∑ w ∈ wordsOfLength n, S.len w) atTop (𝓝 0) := by
  have htend : Tendsto (fun n ↦ volume (S.levelSet n)) atTop (𝓝 (volume S.cantorSet)) :=
    tendsto_measure_iInter_atTop (fun n ↦ by
      rw [S.levelSet_eq_biUnion_wordsOfLength n]
      exact (Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_Icc).nullMeasurableSet)
      S.levelSet_antitone ⟨0, by simp [S.levelSet_zero, interval_def, Real.volume_Icc]⟩
  rw [hvol] at htend; simp_rw [S.volume_levelSet] at htend
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ :=
    eventually_atTop.mp (htend.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε)))
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun w _ ↦ (S.len_pos w).le)]
  exact (ENNReal.ofReal_lt_ofReal_iff hε).mp (hN n hn)

/-- Lebesgue measure-zero criterion: if there exists `c < 1` such that
`|I_{wL}| + |I_{wR}| ≤ c |I_w|` for all `w`, then `S.cantorSet` has Lebesgue measure `0`. -/
theorem volume_cantorSet_eq_zero_of_ratio_sum_le {c : ℝ} (hc : c < 1)
    (hle : ∀ w, S.len (w ++ [false]) + S.len (w ++ [true]) ≤ c * S.len w) :
    volume S.cantorSet = 0 := by
  have hc_pos : 0 < c := by
    have h0 := hle []
    have hl : 0 < S.len ([] ++ [false]) + S.len ([] ++ [true]) :=
      add_pos (S.len_pos _) (S.len_pos _)
    nlinarith [S.len_pos []]
  have hstep : ∀ n : ℕ, ∑ w ∈ wordsOfLength n, S.len w ≤ c ^ n * S.len [] := fun n ↦ by
    induction n with
    | zero =>
      have hw0 : wordsOfLength 0 = {[]} := by ext w; simp [mem_wordsOfLength]
      simp [hw0]
    | succ n ih =>
      rw [sum_wordsOfLength_succ]
      calc ∑ w ∈ wordsOfLength n, (S.len (w ++ [false]) + S.len (w ++ [true]))
          ≤ ∑ w ∈ wordsOfLength n, c * S.len w := Finset.sum_le_sum fun w _ ↦ hle w
        _ = c * ∑ w ∈ wordsOfLength n, S.len w := by rw [Finset.mul_sum]
        _ ≤ c * (c ^ n * S.len []) := mul_le_mul_of_nonneg_left ih hc_pos.le
        _ = c ^ (n + 1) * S.len [] := by ring
  have hlim : Tendsto (fun n ↦ ENNReal.ofReal (c ^ n * S.len [])) atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ ↦ c ^ n * S.len []) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc_pos.le hc).mul_const (S.len [])
    simpa [ENNReal.ofReal_zero, Function.comp_def] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hpow
  refine nonpos_iff_eq_zero.mp (ge_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_))
  refine (measure_mono (Set.iInter_subset S.levelSet n)).trans ?_
  rw [S.volume_levelSet]; exact ENNReal.ofReal_le_ofReal (hstep n)
/-- Gap sum identity from Lebesgue measure zero: if `volume S.cantorSet = 0`, then the sum of all
removed open middle gap lengths equals `S.len []`. -/
theorem tsum_gapLen_eq_len_nil_of_volume_eq_zero (hvol : volume S.cantorSet = 0) :
    ∑' w : List Bool, (S.left (w ++ [true]) - S.right (w ++ [false])) = S.len [] := by
  classical
  let g : List Bool → ℝ := fun w ↦ S.left (w ++ [true]) - S.right (w ++ [false])
  let wordsLt : ℕ → Finset (List Bool) := fun N ↦ (Finset.range N).biUnion wordsOfLength
  have hsum_lt : ∀ N : ℕ,
      ∑ w ∈ wordsLt N, g w = S.len [] - ∑ w ∈ wordsOfLength N, S.len w := fun N ↦ by
    have hpair : (Finset.range N : Set ℕ).PairwiseDisjoint wordsOfLength := fun m _ n _ hmn ↦
      Finset.disjoint_left.mpr fun w hwm hwn ↦
        hmn ((mem_wordsOfLength.mp hwm).symm.trans (mem_wordsOfLength.mp hwn))
    rw [Finset.sum_biUnion hpair]
    simp_rw [show ∀ k : ℕ, ∑ w ∈ wordsOfLength k, g w =
      ∑ w ∈ wordsOfLength k, S.len w - ∑ w ∈ wordsOfLength (k + 1), S.len w from
      fun k ↦ by linarith [S.sum_wordsOfLength_len_decomp k]]
    rw [Finset.sum_range_sub' (fun k ↦ ∑ w ∈ wordsOfLength k, S.len w) N]
    have hw0 : wordsOfLength 0 = {[]} := by ext w; simp [mem_wordsOfLength]
    simp [hw0]
  have hbdd : ∀ F : Finset (List Bool), ∑ w ∈ F, g w ≤ S.len [] := fun F ↦ by
    let N := F.sup List.length + 1
    have hsub : F ⊆ wordsLt N := fun w hw ↦ Finset.mem_biUnion.mpr
      ⟨w.length, Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hw)),
        mem_wordsOfLength.mpr rfl⟩
    calc ∑ w ∈ F, g w ≤ ∑ w ∈ wordsLt N, g w :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun w _ _ ↦ (S.gapLen_pos w).le
      _ = S.len [] - ∑ w ∈ wordsOfLength N, S.len w := hsum_lt N
      _ ≤ S.len [] := by
          linarith [Finset.sum_nonneg fun w (_ : w ∈ wordsOfLength N) ↦ (S.len_pos w).le]
  have hsum : Summable g := summable_of_sum_le (fun w ↦ (S.gapLen_pos w).le) hbdd
  refine le_antisymm (Real.tsum_le_of_sum_le (fun w ↦ (S.gapLen_pos w).le) hbdd) ?_
  have htend :
      Tendsto (fun N ↦ S.len [] - ∑ w ∈ wordsOfLength N, S.len w) atTop (𝓝 (S.len [])) := by
    simpa using tendsto_const_nhds.sub (S.sumLen_tendsto_zero_of_volume_eq_zero hvol)
  exact le_of_tendsto htend (Eventually.of_forall fun N ↦ by
    rw [← hsum_lt N]; exact hsum.sum_le_tsum (wordsLt N) fun w _ ↦ (S.gapLen_pos w).le)
/-- Gap sum identity under a uniform child-ratio bound `|I_{wL}| + |I_{wR}| ≤ c |I_w|` (`c < 1`). -/
theorem tsum_gapLen_eq_len_nil_of_ratio_sum_le {c : ℝ} (hc : c < 1)
    (hle : ∀ w, S.len (w ++ [false]) + S.len (w ++ [true]) ≤ c * S.len w) :
    ∑' w : List Bool, (S.left (w ++ [true]) - S.right (w ++ [false])) = S.len [] :=
  S.tsum_gapLen_eq_len_nil_of_volume_eq_zero (S.volume_cantorSet_eq_zero_of_ratio_sum_le hc hle)

/-! ### Local Hausdorff Measure and Dimension -/

/-- Baek's local `s`-dimensional Hausdorff measure `h^s(x_p)` at the branch `p : ℕ → Bool`. -/
noncomputable def localHausdorffMeasure (s : ℝ) (p : ℕ → Bool) : ℝ≥0∞ :=
  Filter.liminf (fun k ↦ ENNReal.ofReal (∏ i ∈ Finset.range (k + 1),
    (S.ratio (prefixWord p i) false ^ s + S.ratio (prefixWord p i) true ^ s))) atTop
/-- Definitional `liminf` formula for `S.localHausdorffMeasure s p`. -/
lemma localHausdorffMeasure_def (s : ℝ) (p : ℕ → Bool) :
    S.localHausdorffMeasure s p =
      Filter.liminf (fun k ↦ ENNReal.ofReal (∏ i ∈ Finset.range (k + 1),
        (S.ratio (prefixWord p i) false ^ s + S.ratio (prefixWord p i) true ^ s))) atTop := rfl
/-- Baek's local Hausdorff dimension `h(x_p) = inf {s ≥ 0 | h^s(x_p) = 0}` at `p`. -/
noncomputable def localHausdorffDim (p : ℕ → Bool) : ℝ≥0∞ :=
  ⨅ (s : ℝ≥0) (_ : S.localHausdorffMeasure s p = 0), (s : ℝ≥0∞)
/-- Definitional `iInf` formula for `S.localHausdorffDim p`. -/
lemma localHausdorffDim_def (p : ℕ → Bool) :
    S.localHausdorffDim p = ⨅ (s : ℝ≥0) (_ : S.localHausdorffMeasure s p = 0), (s : ℝ≥0∞) := rfl
/-- `S.localHausdorffMeasure s p` is antitone in `s : ℝ`. -/
theorem localHausdorffMeasure_antitone (p : ℕ → Bool) {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) :
    S.localHausdorffMeasure s₂ p ≤ S.localHausdorffMeasure s₁ p := by
  refine liminf_le_liminf (Eventually.of_forall fun k ↦ ENNReal.ofReal_le_ofReal ?_)
  refine Finset.prod_le_prod₀ (fun i _ ↦ add_nonneg (Real.rpow_nonneg (S.ratio_pos _ _).le s₂)
      (Real.rpow_nonneg (S.ratio_pos _ _).le s₂)) fun i _ ↦ add_le_add
    (Real.rpow_le_rpow_of_exponent_ge (S.ratio_pos _ _) (S.ratio_lt_one _ _).le hs)
    (Real.rpow_le_rpow_of_exponent_ge (S.ratio_pos _ _) (S.ratio_lt_one _ _).le hs)
/-- If `S.localHausdorffDim p < s` (`s : ℝ≥0`), then `S.localHausdorffMeasure s p = 0`. -/
theorem localHausdorffMeasure_eq_zero_of_dim_lt {p : ℕ → Bool} {s : ℝ≥0}
    (h : S.localHausdorffDim p < s) : S.localHausdorffMeasure s p = 0 := by
  rw [localHausdorffDim_def] at h; simp only [iInf_lt_iff, ENNReal.coe_lt_coe] at h
  obtain ⟨t, ht0, hts⟩ := h
  exact nonpos_iff_eq_zero.mp (ht0 ▸ S.localHausdorffMeasure_antitone p hts.le)
/-- Criterion for `S.localHausdorffMeasure s p = 0` from an eventual uniform bound `≤ ρ < 1`
on the branch step sums. -/
theorem localHausdorffMeasure_eq_zero_of_eventually_le {s : ℝ} {p : ℕ → Bool} {N : ℕ} {ρ : ℝ}
    (hρ : ρ < 1)
    (h : ∀ i ≥ N, S.ratio (prefixWord p i) false ^ s + S.ratio (prefixWord p i) true ^ s ≤ ρ) :
    S.localHausdorffMeasure s p = 0 := by
  let f : ℕ → ℝ := fun i ↦ S.ratio (prefixWord p i) false ^ s + S.ratio (prefixWord p i) true ^ s
  have hf_pos : ∀ i, 0 < f i := fun i ↦
    add_pos (Real.rpow_pos_of_pos (S.ratio_pos _ _) s) (Real.rpow_pos_of_pos (S.ratio_pos _ _) s)
  have hρ_pos : 0 < ρ := (hf_pos N).trans_le (h N le_rfl)
  let C : ℝ := ∏ i ∈ Finset.range N, f i
  have hprod_le : ∀ k ≥ N, ∏ i ∈ Finset.range (k + 1), f i ≤ C * ρ ^ (k + 1 - N) := fun k hk ↦ by
    have hsplit : Finset.range (k + 1) = Finset.range N ∪ Finset.Ico N (k + 1) := by
      ext i; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range N) (Finset.Ico N (k + 1)) :=
      Finset.disjoint_left.mpr fun i h1 h2 ↦ by
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
    rw [hsplit, Finset.prod_union hdisj]
    refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun i _ ↦ (hf_pos i).le)
    calc ∏ i ∈ Finset.Ico N (k + 1), f i ≤ ∏ _ ∈ Finset.Ico N (k + 1), ρ :=
          Finset.prod_le_prod₀ (fun i _ ↦ (hf_pos i).le) fun i hi ↦ h i (Finset.mem_Ico.mp hi).1
      _ = ρ ^ (k + 1 - N) := by simp
  have htend_pow : Tendsto (fun k : ℕ ↦ C * ρ ^ (k + 1 - N)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ ρ ^ (k + 1 - N)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_pos.le hρ).comp
        (tendsto_atTop_atTop.mpr fun m ↦ ⟨m + N, fun k hk ↦ by omega⟩)
    simpa using h1.const_mul C
  have htend_ofReal :
      Tendsto (fun k ↦ ENNReal.ofReal (∏ i ∈ Finset.range (k + 1), f i)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa [ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto 0).comp htend_pow)
      (Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [eventually_ge_atTop N] with k hk
    exact ENNReal.ofReal_le_ofReal (hprod_le k hk)
  exact htend_ofReal.liminf_eq
/-- Criterion for `S.localHausdorffMeasure s p = 0` when the branch step sums tend to `0`. -/
theorem localHausdorffMeasure_eq_zero_of_tendsto {s : ℝ} {p : ℕ → Bool}
    (htend : Tendsto
      (fun i ↦ S.ratio (prefixWord p i) false ^ s + S.ratio (prefixWord p i) true ^ s)
      atTop (𝓝 0)) :
    S.localHausdorffMeasure s p = 0 := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  exact S.localHausdorffMeasure_eq_zero_of_eventually_le (by norm_num) fun i hi ↦ (hN i hi).le
/-- Criterion for `S.localHausdorffDim p = 0` from eventual `< 1` bounds for every `s > 0`. -/
theorem localHausdorffDim_eq_zero_of_forall_eventually_le {p : ℕ → Bool}
    (h : ∀ s : ℝ, 0 < s → ∃ N : ℕ, ∃ ρ < 1,
      ∀ i ≥ N, S.ratio (prefixWord p i) false ^ s + S.ratio (prefixWord p i) true ^ s ≤ ρ) :
    S.localHausdorffDim p = 0 := by
  refine nonpos_iff_eq_zero.mp (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_)
  rw [zero_add, localHausdorffDim_def]
  obtain ⟨N, ρ, hρ, hN⟩ := h ε (NNReal.coe_pos.mpr hε)
  exact iInf₂_le ε (S.localHausdorffMeasure_eq_zero_of_eventually_le hρ hN)
/-- Criterion for `S.localHausdorffDim p = 0` when branch step sums tend to `0` for all `s > 0`. -/
theorem localHausdorffDim_eq_zero_of_forall_tendsto {p : ℕ → Bool}
    (htend : ∀ s : ℝ, 0 < s → Tendsto
      (fun i ↦ S.ratio (prefixWord p i) false ^ s + S.ratio (prefixWord p i) true ^ s)
      atTop (𝓝 0)) :
    S.localHausdorffDim p = 0 :=
  S.localHausdorffDim_eq_zero_of_forall_eventually_le fun s hs ↦ by
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((htend s hs).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
    exact ⟨N, 1 / 2, by norm_num, fun i hi ↦ (hN i hi).le⟩
end BinaryCantorScheme
end BinaryCantorSchemeDef

end Papers.arxiv_2210_12982
