module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Praveen, S. Hitarth, "Window Expressions
   for Stream Data Processing", arXiv:2209.04244v1, https://arxiv.org/abs/2209.04244v1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2209_04244.KSLA
public import Mathlib.Data.Fintype.Powerset

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# Closure Properties of `k`-Symbolic Lookback Automata

This module proves Lemmas 1–4 from Section 2 (and Appendix A) of arXiv:2209.04244v1
(*Window Expressions for Stream Data Processing*): closure of `k`-SLA languages under
determinization, complementation, intersection, union, `k`-concatenation, and Kleene plus. It also
formalizes a counterexample to the literal `k`-concatenation automaton in Appendix A when the
initial state of `S₁` is final.

## Main results

* `Papers.arxiv_2209_04244.KSLA.ksla_determinization`: Lemma 1 (`lem:determinization`).
* `Papers.arxiv_2209_04244.KSLA.ksla_complementation`: Lemma 2 (`lem:complementation`).
* `Papers.arxiv_2209_04244.KSLA.language_product`: Lemma 3 (Intersection).
* `Papers.arxiv_2209_04244.KSLA.language_union`: Closure under union (`main.tex:399-400`).
* `Papers.arxiv_2209_04244.KSLA.ksla_concatenation`: Lemma 4 (`lem:concatenation`).
* `Papers.arxiv_2209_04244.KSLA.literal_concat_counterexample`: Discrepancy witness for
  the literal Appendix A construction (`main.tex:1434-1443`) when `q₀¹ ∈ F₁`.
* `Papers.arxiv_2209_04244.KSLA.ksla_kPlus`: Closure under `k`-Kleene plus.
-/

public section

namespace Papers.arxiv_2209_04244

/-! ### `k`-Concatenation and `k`-Kleene Plus on Languages -/

section Languages

variable {α : Type*}

/-- `k`-concatenation `L₁ ·_k L₂` of two languages (`main.tex:401-410`):
`w ∈ L₁ ·_k L₂` iff `w = u ++ v ++ u'` with `u ≠ []`, `u' ≠ []`, `v.length = k`,
`u ++ v ∈ L₁`, and `v ++ u' ∈ L₂`. -/
def kConcatLang (k : ℕ) (L₁ L₂ : Set (List α)) : Set (List α) :=
  { w | ∃ u v u' : List α, w = u ++ v ++ u' ∧ u ≠ [] ∧ u' ≠ [] ∧
    v.length = k ∧ u ++ v ∈ L₁ ∧ v ++ u' ∈ L₂ }

/-- Positive `k`-concatenation power `L^{n+1}` (`n = 0` is `L`, `n + 1` is `L^{n+1} ·_k L`). -/
def kPowLang (k : ℕ) (L : Set (List α)) : ℕ → Set (List α)
  | 0 => L
  | n + 1 => kConcatLang k (kPowLang k L n) L

/-- `k`-Kleene plus `L^+ = ⋃ n : ℕ, L^{n+1}` (nonempty iterated `k`-concatenation). -/
def kPlusLang (k : ℕ) (L : Set (List α)) : Set (List α) :=
  ⋃ n : ℕ, kPowLang k L n

/-- Characterization of `kConcatLang`. -/
theorem mem_kConcatLang_iff {k : ℕ} {L₁ L₂ : Set (List α)} {w : List α} :
    w ∈ kConcatLang k L₁ L₂ ↔
      ∃ u v u' : List α, w = u ++ v ++ u' ∧ u ≠ [] ∧ u' ≠ [] ∧
        v.length = k ∧ u ++ v ∈ L₁ ∧ v ++ u' ∈ L₂ :=
  Iff.rfl

/-- Characterization of `kPowLang` at `0`. -/
theorem kPowLang_zero (k : ℕ) (L : Set (List α)) : kPowLang k L 0 = L := by
  rfl

/-- Characterization of `kPowLang` at `n + 1`. -/
theorem kPowLang_succ (k : ℕ) (L : Set (List α)) (n : ℕ) :
    kPowLang k L (n + 1) = kConcatLang k (kPowLang k L n) L := by
  rfl

/-- Characterization of `kPlusLang`. -/
theorem mem_kPlusLang_iff {k : ℕ} {L : Set (List α)} {w : List α} :
    w ∈ kPlusLang k L ↔ ∃ n : ℕ, w ∈ kPowLang k L n :=
  Set.mem_iUnion

/-- Splitting a word `w` of length `≥ k + 1` whose `blockList k w` decomposes as
`bs₁ ++ bs₂` with `bs₁ ≠ []` and `bs₂ ≠ []` yields a `k`-concatenation split `w = u ++ v ++ u'`. -/
theorem exists_kConcat_split_of_blockList_eq {k : ℕ} {w : List α}
    {bs₁ bs₂ : List (Fin (k + 1) → α)}
    (hbs₁ : bs₁ ≠ []) (hbs₂ : bs₂ ≠ []) (h : blockList k w = bs₁ ++ bs₂) :
    ∃ u v u' : List α, w = u ++ v ++ u' ∧ u ≠ [] ∧ u' ≠ [] ∧ v.length = k ∧
      blockList k (u ++ v) = bs₁ ∧ blockList k (v ++ u') = bs₂ := by
  have hlen_tot : w.length - k = bs₁.length + bs₂.length := by
    have := congr_arg List.length h
    simpa [length_blockList] using this
  have h1pos : 0 < bs₁.length := List.length_pos_iff.mpr hbs₁
  have h2pos : 0 < bs₂.length := List.length_pos_iff.mpr hbs₂
  let u := w.take bs₁.length
  let v := (w.drop bs₁.length).take k
  let u' := w.drop (bs₁.length + k)
  have hu_len : u.length = bs₁.length := by simp [u]; omega
  have hv_len : v.length = k := by simp [v]; omega
  have hu'_len : u'.length = bs₂.length := by simp [u']; omega
  have hw_eq : w = u ++ v ++ u' := by
    have h1 : u ++ v = w.take (bs₁.length + k) := by
      simp only [u, v, List.take_add]
    rw [h1, List.take_append_drop]
  have hbl := blockList_kConcat u v u' hv_len
  rw [← hw_eq, h] at hbl
  have hbl1_len : (blockList k (u ++ v)).length = bs₁.length := by
    simp [length_blockList, hu_len, hv_len]
  have hpair := List.append_inj hbl.symm hbl1_len
  refine ⟨u, v, u', hw_eq, ?_, ?_, hv_len, hpair.1, hpair.2⟩
  · intro hu0; simp [hu0] at hu_len; omega
  · intro hu'0; simp [hu'0] at hu'_len; omega

/-- `k`-concatenation is associative. -/
theorem kConcatLang_assoc (k : ℕ) (L₁ L₂ L₃ : Set (List α)) :
    kConcatLang k (kConcatLang k L₁ L₂) L₃ = kConcatLang k L₁ (kConcatLang k L₂ L₃) := by
  ext w
  constructor
  · rintro ⟨u₁₂, v₂, u₃, rfl, hu₁₂, hu₃, hv₂, ⟨u₁, v₁, u₂, huv, hu₁, hu₂, hv₁, hL₁, hL₂⟩, hL₃⟩
    have hbl := blockList_kConcat u₁₂ v₂ u₃ hv₂
    have hbl12 : blockList k (u₁₂ ++ v₂) = blockList k (u₁ ++ v₁) ++ blockList k (v₁ ++ u₂) := by
      rw [huv, blockList_kConcat u₁ v₁ u₂ hv₁]
    have hbl' : blockList k (u₁₂ ++ v₂ ++ u₃) =
        blockList k (u₁ ++ v₁) ++ (blockList k (v₁ ++ u₂) ++ blockList k (v₂ ++ u₃)) := by
      rw [hbl, hbl12, List.append_assoc]
    have h1ne : blockList k (u₁ ++ v₁) ≠ [] := by
      rw [blockList_ne_nil_iff]; simp only [List.length_append, hv₁]
      have := List.length_pos_iff.mpr hu₁; omega
    have h2ne : blockList k (v₁ ++ u₂) ≠ [] := by
      rw [blockList_ne_nil_iff]; simp only [List.length_append, hv₁]
      have := List.length_pos_iff.mpr hu₂; omega
    have h3ne : blockList k (v₂ ++ u₃) ≠ [] := by
      rw [blockList_ne_nil_iff]; simp only [List.length_append, hv₂]
      have := List.length_pos_iff.mpr hu₃; omega
    have h23ne : blockList k (v₁ ++ u₂) ++ blockList k (v₂ ++ u₃) ≠ [] :=
      fun h0 ↦ h2ne (List.append_eq_nil_iff.mp h0).1
    obtain ⟨a, b, c, habc, ha, hc, hb, hba, hbc⟩ :=
      exists_kConcat_split_of_blockList_eq h1ne h23ne hbl'
    have hab_eq : a ++ b = u₁ ++ v₁ := eq_of_blockList_eq
      (by simp only [List.length_append, hb]; have := List.length_pos_iff.mpr ha; omega) hba
    obtain ⟨x, y, z, hxyz, hx, hz, hy, hxy, hyz⟩ :=
      exists_kConcat_split_of_blockList_eq h2ne h3ne hbc
    have hxy_eq : x ++ y = v₁ ++ u₂ := eq_of_blockList_eq
      (by simp only [List.length_append, hy]; have := List.length_pos_iff.mpr hx; omega) hxy
    have hyz_eq : y ++ z = v₂ ++ u₃ := eq_of_blockList_eq
      (by simp only [List.length_append, hy]; have := List.length_pos_iff.mpr hz; omega) hyz
    exact ⟨a, b, c, habc, ha, hc, hb, hab_eq ▸ hL₁,
      ⟨x, y, z, hxyz, hx, hz, hy, hxy_eq ▸ hL₂, hyz_eq ▸ hL₃⟩⟩
  · rintro ⟨u₁, v₁, u₂₃, rfl, hu₁, hu₂₃, hv₁, hL₁, ⟨u₂, v₂, u₃, huv, hu₂, hu₃, hv₂, hL₂, hL₃⟩⟩
    have hbl := blockList_kConcat u₁ v₁ u₂₃ hv₁
    have hbl23 : blockList k (v₁ ++ u₂₃) = blockList k (u₂ ++ v₂) ++ blockList k (v₂ ++ u₃) := by
      rw [huv, blockList_kConcat u₂ v₂ u₃ hv₂]
    have hbl' : blockList k (u₁ ++ v₁ ++ u₂₃) =
        (blockList k (u₁ ++ v₁) ++ blockList k (u₂ ++ v₂)) ++ blockList k (v₂ ++ u₃) := by
      rw [hbl, hbl23, ← List.append_assoc]
    have h1ne : blockList k (u₁ ++ v₁) ≠ [] := by
      rw [blockList_ne_nil_iff]; simp only [List.length_append, hv₁]
      have := List.length_pos_iff.mpr hu₁; omega
    have h2ne : blockList k (u₂ ++ v₂) ≠ [] := by
      rw [blockList_ne_nil_iff]; simp only [List.length_append, hv₂]
      have := List.length_pos_iff.mpr hu₂; omega
    have h3ne : blockList k (v₂ ++ u₃) ≠ [] := by
      rw [blockList_ne_nil_iff]; simp only [List.length_append, hv₂]
      have := List.length_pos_iff.mpr hu₃; omega
    have h12ne : blockList k (u₁ ++ v₁) ++ blockList k (u₂ ++ v₂) ≠ [] :=
      fun h0 ↦ h1ne (List.append_eq_nil_iff.mp h0).1
    obtain ⟨a, b, c, habc, ha, hc, hb, hba, hbc⟩ :=
      exists_kConcat_split_of_blockList_eq h12ne h3ne hbl'
    have hbc_eq : b ++ c = v₂ ++ u₃ := eq_of_blockList_eq
      (by simp only [List.length_append, hb]; have := List.length_pos_iff.mpr hc; omega) hbc
    obtain ⟨x, y, z, hxyz, hx, hz, hy, hxy, hyz⟩ :=
      exists_kConcat_split_of_blockList_eq h1ne h2ne hba
    have hxy_eq : x ++ y = u₁ ++ v₁ := eq_of_blockList_eq
      (by simp only [List.length_append, hy]; have := List.length_pos_iff.mpr hx; omega) hxy
    have hyz_eq : y ++ z = u₂ ++ v₂ := eq_of_blockList_eq
      (by simp only [List.length_append, hy]; have := List.length_pos_iff.mpr hz; omega) hyz
    exact ⟨a, b, c, habc, ha, hc, hb,
      ⟨x, y, z, hxyz, hx, hz, hy, hxy_eq ▸ hL₁, hyz_eq ▸ hL₂⟩, hbc_eq ▸ hL₃⟩

/-- `L ⊆ L^+`. -/
theorem subset_kPlusLang (k : ℕ) (L : Set (List α)) : L ⊆ kPlusLang k L :=
  fun _ hw ↦ Set.mem_iUnion.mpr ⟨0, hw⟩

/-- `L^+` is closed under `k`-concatenation with `L` on the right. -/
theorem kConcatLang_kPlus_right {k : ℕ} {L : Set (List α)} {w : List α}
    (hw : w ∈ kConcatLang k (kPlusLang k L) L) : w ∈ kPlusLang k L := by
  rcases hw with ⟨u, v, u', rfl, hu, hu', hv, h1, h2⟩
  rcases Set.mem_iUnion.mp h1 with ⟨n, hn⟩
  exact Set.mem_iUnion.mpr ⟨n + 1, u, v, u', rfl, hu, hu', hv, hn, h2⟩

/-- `L^+` is closed under `k`-concatenation with `L` on the left. -/
theorem kConcatLang_kPlus_left {k : ℕ} {L : Set (List α)} {w : List α}
    (hw : w ∈ kConcatLang k L (kPlusLang k L)) : w ∈ kPlusLang k L := by
  rcases hw with ⟨u, v, u', rfl, hu, hu', hv, h1, h2⟩
  rcases Set.mem_iUnion.mp h2 with ⟨n, hn⟩
  suffices ∀ m, kConcatLang k L (kPowLang k L m) = kPowLang k L (m + 1) by
    exact Set.mem_iUnion.mpr ⟨n + 1, this n ▸ ⟨u, v, u', rfl, hu, hu', hv, h1, hn⟩⟩
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    change kConcatLang k L (kConcatLang k (kPowLang k L m) L) =
      kConcatLang k (kPowLang k L (m + 1)) L
    rw [← kConcatLang_assoc, ih]

end Languages

/-! ### `k`-SLA Closure Constructions -/

namespace KSLA

universe u v

variable {α Ψ : Type*} {Q : Type u} {Q₁ : Type u} {Q₂ : Type v}
variable {k : ℕ} {𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ}

/-! #### 1. Determinization (Lemma 1, `lem:determinization`) -/

/-- Powerset determinization `S'` of a `k`-SLA `S` (`main.tex:368-373, 1382-1416`).
For each pair of state subsets `(s, s')`, the guard asserts that `s'` equals the exact set of
`S`-successors of states in `s`. This guarantees both determinism and totality. -/
noncomputable def determinize [Fintype Q] [DecidableEq Q] (S : KSLA k 𝒜 Q) :
    KSLA k 𝒜 (Finset Q) where
  init := {S.init}
  final := { s : Finset Q | ∃ q ∈ s, q ∈ S.final }
  delta s s' :=
    𝒜.and
      (𝒜.finsetAnd s' (fun q' ↦ 𝒜.finsetOr s (fun q ↦ S.delta q q')))
      (𝒜.finsetAnd (Finset.univ \ s')
        (fun q' ↦ 𝒜.finsetAnd s (fun q ↦ 𝒜.not (S.delta q q'))))

/-- Exact guard semantics of `determinize S`: `b ⊨ δ'(s, s')` iff `s'` is the exact image
of `s` under `b`-enabled transitions of `S`. -/
theorem models_delta_determinize [Fintype Q] [DecidableEq Q] (S : KSLA k 𝒜 Q)
    (s s' : Finset Q) (b : Fin (k + 1) → α) :
    𝒜.models b (S.determinize.delta s s') ↔
      ∀ q' : Q, q' ∈ s' ↔ ∃ q ∈ s, 𝒜.models b (S.delta q q') := by
  simp only [determinize, 𝒜.models_and, 𝒜.models_finsetAnd, 𝒜.models_finsetOr,
    𝒜.models_not, Finset.mem_sdiff, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩ q'
    constructor
    · exact h1 q'
    · intro hex
      by_contra hnot
      rcases hex with ⟨q, hq, hmod⟩
      exact h2 q' hnot q hq hmod
  · intro h
    refine ⟨fun q' hq' ↦ (h q').mp hq', fun q' hq' q hq hmod ↦ hq' ((h q').mpr ⟨q, hq, hmod⟩)⟩

/-- `determinize S` is deterministic (`main.tex:1407-1414`). -/
theorem isDeterministic_determinize [Fintype Q] [DecidableEq Q] (S : KSLA k 𝒜 Q) :
    S.determinize.IsDeterministic := by
  rw [isDeterministic_iff]
  intro s s₁ s₂ b h₁ h₂
  rw [models_delta_determinize] at h₁ h₂
  ext q'
  rw [h₁ q', h₂ q']

/-- `determinize S` is total (every subset has a successor for every lookback valuation). -/
theorem isTotal_determinize [Fintype Q] [DecidableEq Q] (S : KSLA k 𝒜 Q) :
    S.determinize.IsTotal := by
  classical
  rw [isTotal_iff]
  intro s b
  refine ⟨Finset.univ.filter (fun q' ↦ ∃ q ∈ s, 𝒜.models b (S.delta q q')), ?_⟩
  rw [models_delta_determinize]
  intro q'
  simp

/-- Reachability invariant of `determinize S`: `s --bs--> s'` iff `s'` is the exact set of
states reachable from `s` along `bs`. -/
theorem reachable_determinize_iff [Fintype Q] [DecidableEq Q] (S : KSLA k 𝒜 Q)
    (s s' : Finset Q) (bs : List (Fin (k + 1) → α)) :
    S.determinize.Reachable s bs s' ↔
      ∀ q' : Q, q' ∈ s' ↔ ∃ q ∈ s, S.Reachable q bs q' := by
  classical
  induction bs generalizing s with
  | nil =>
    simp only [reachable_nil]
    constructor
    · rintro rfl q'
      simp
    · intro h
      ext q'
      simpa using (h q').symm
  | cons b bs ih =>
    simp only [reachable_cons]
    let next : Finset Q := Finset.univ.filter (fun q₁ ↦ ∃ q ∈ s, 𝒜.models b (S.delta q q₁))
    have hnext : 𝒜.models b (S.determinize.delta s next) := by
      rw [models_delta_determinize]
      intro q₁
      simp [next]
    constructor
    · rintro ⟨s₁, hs₁, hrest⟩ q'
      have heq : s₁ = next :=
        (S.determinize.isDeterministic_iff.mp S.isDeterministic_determinize)
          s s₁ next b hs₁ hnext
      subst heq
      rw [(ih next).mp hrest q']
      constructor
      · rintro ⟨q₁, hq₁, hreach⟩
        rcases (Finset.mem_filter.mp hq₁).2 with ⟨q, hq, hmod⟩
        exact ⟨q, hq, q₁, hmod, hreach⟩
      · rintro ⟨q, hq, q₁, hmod, hreach⟩
        exact ⟨q₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, q, hq, hmod⟩, hreach⟩
    · intro h
      refine ⟨next, hnext, (ih next).mpr ?_⟩
      intro q'
      rw [h q']
      constructor
      · rintro ⟨q, hq, q₁, hmod, hreach⟩
        exact ⟨q₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, q, hq, hmod⟩, hreach⟩
      · rintro ⟨q₁, hq₁, hreach⟩
        rcases (Finset.mem_filter.mp hq₁).2 with ⟨q, hq, hmod⟩
        exact ⟨q, hq, q₁, hmod, hreach⟩

/-- `determinize S` accepts the exact same language as `S`. -/
theorem language_determinize [Fintype Q] [DecidableEq Q] (S : KSLA k 𝒜 Q) :
    S.determinize.language = S.language := by
  classical
  ext w
  rw [mem_language_iff, mem_language_iff]
  constructor
  · rintro ⟨s, ⟨qf, hqf_s, hqf_fin⟩, hlen, hreach⟩
    rw [reachable_determinize_iff] at hreach
    obtain ⟨q₀, hq₀, hr⟩ := (hreach qf).mp hqf_s
    have hq₀_eq : q₀ = S.init := Finset.mem_singleton.mp hq₀
    subst hq₀_eq
    exact ⟨qf, hqf_fin, hlen, hr⟩
  · rintro ⟨qf, hqf_fin, hlen, hreach⟩
    let s := S.determinize.runBlocks S.isTotal_determinize S.determinize.init (blockList k w)
    have hdet_reach : S.determinize.Reachable S.determinize.init (blockList k w) s :=
      (S.determinize.reachable_iff_runBlocks
        S.isDeterministic_determinize S.isTotal_determinize _ _ _).mpr rfl
    have hqf_s : qf ∈ s := by
      rw [reachable_determinize_iff] at hdet_reach
      exact (hdet_reach qf).mpr ⟨S.init, Finset.mem_singleton_self _, hreach⟩
    exact ⟨s, ⟨qf, hqf_s, hqf_fin⟩, hlen, hdet_reach⟩

/-- Lemma 1 (Determinization, `lem:determinization`, `main.tex:368-373`): every finite `k`-SLA
has an equivalent finite deterministic (and total) `k`-SLA. -/
theorem ksla_determinization [Finite Q] (S : KSLA k 𝒜 Q) :
    ∃ (Q' : Type u) (_ : Fintype Q') (S' : KSLA k 𝒜 Q'),
      S'.IsDeterministic ∧ S'.IsTotal ∧ S'.language = S.language := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  exact ⟨Finset Q, inferInstance, S.determinize, S.isDeterministic_determinize,
    S.isTotal_determinize, S.language_determinize⟩

/-! #### 2. Complementation (Lemma 2, `lem:complementation`) -/

/-- Complement of a deterministic total `k`-SLA obtained by complementing `F`
(`main.tex:1418-1428`). -/
def complementOfDet (S : KSLA k 𝒜 Q) : KSLA k 𝒜 Q where
  init := S.init
  final := S.finalᶜ
  delta := S.delta

/-- `complementOfDet` is deterministic when `S` is deterministic. -/
theorem isDeterministic_complementOfDet (S : KSLA k 𝒜 Q) (hdet : S.IsDeterministic) :
    S.complementOfDet.IsDeterministic :=
  (isDeterministic_iff S.complementOfDet).mpr fun q q₁ q₂ b h₁ h₂ ↦
    (isDeterministic_iff S).mp hdet q q₁ q₂ b h₁ h₂

/-- `complementOfDet` is total when `S` is total. -/
theorem isTotal_complementOfDet (S : KSLA k 𝒜 Q) (htot : S.IsTotal) :
    S.complementOfDet.IsTotal :=
  (isTotal_iff S.complementOfDet).mpr fun q b ↦ (isTotal_iff S).mp htot q b

/-- Language of `complementOfDet` for a deterministic total `k`-SLA. -/
theorem language_complementOfDet (S : KSLA k 𝒜 Q) (hdet : S.IsDeterministic) (htot : S.IsTotal) :
    S.complementOfDet.language = { w : List α | k + 1 ≤ w.length } \ S.language := by
  have hreach : ∀ q bs q', S.complementOfDet.Reachable q bs q' ↔ S.Reachable q bs q' := by
    intro q bs
    induction bs generalizing q with
    | nil => intro q'; simp only [reachable_nil]
    | cons b bs ih =>
      intro q'
      simp only [reachable_cons, ih]
      rfl
  ext w
  rw [mem_language_iff, Set.mem_sdiff, Set.mem_ofPred_eq, mem_language_iff]
  constructor
  · rintro ⟨qf, hqf, hlen, hr⟩
    refine ⟨hlen, ?_⟩
    rintro ⟨qf', hqf', _, hr'⟩
    have heq := S.reachable_unique hdet ((hreach _ _ _).mp hr) hr'
    subst heq
    exact hqf hqf'
  · rintro ⟨hlen, hnot⟩
    let qf := S.runBlocks htot S.init (blockList k w)
    have hr : S.Reachable S.init (blockList k w) qf :=
      (S.reachable_iff_runBlocks hdet htot _ _ _).mpr rfl
    have hqf : qf ∉ S.final := fun hfin ↦ hnot ⟨qf, hfin, hlen, hr⟩
    exact ⟨qf, hqf, hlen, (hreach _ _ _).mpr hr⟩

/-- General complementation of a finite `k`-SLA via determinization (`main.tex:377-381`). -/
noncomputable def complement [Fintype Q] [DecidableEq Q] (S : KSLA k 𝒜 Q) :
    KSLA k 𝒜 (Finset Q) :=
  S.determinize.complementOfDet

/-- Language of `complement S`. -/
theorem language_complement [Fintype Q] [DecidableEq Q] (S : KSLA k 𝒜 Q) :
    S.complement.language = { w : List α | k + 1 ≤ w.length } \ S.language := by
  rw [complement, language_complementOfDet _ S.isDeterministic_determinize S.isTotal_determinize,
    S.language_determinize]

/-- Lemma 2 (Complementation, `lem:complementation`, `main.tex:377-381`): every finite `k`-SLA
has a `k`-SLA accepting `(α^{k+1} · α*) \ L(S)`. -/
theorem ksla_complementation [Finite Q] (S : KSLA k 𝒜 Q) :
    ∃ (Q' : Type u) (_ : Fintype Q') (S' : KSLA k 𝒜 Q'),
      S'.language = { w : List α | k + 1 ≤ w.length } \ S.language := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  exact ⟨Finset Q, inferInstance, S.complement, S.language_complement⟩

/-! #### 3. Intersection (Lemma 3) and Union -/

/-- Product `k`-SLA `S₁ × S₂` accepting `L(S₁) ∩ L(S₂)` (`main.tex:384-397`). -/
def product (S₁ : KSLA k 𝒜 Q₁) (S₂ : KSLA k 𝒜 Q₂) : KSLA k 𝒜 (Q₁ × Q₂) where
  init := (S₁.init, S₂.init)
  final := S₁.final ×ˢ S₂.final
  delta p q := 𝒜.and (S₁.delta p.1 q.1) (S₂.delta p.2 q.2)

/-- Reachability in `product S₁ S₂` decomposes componentwise. -/
theorem reachable_product_iff (S₁ : KSLA k 𝒜 Q₁) (S₂ : KSLA k 𝒜 Q₂)
    (p q : Q₁ × Q₂) (bs : List (Fin (k + 1) → α)) :
    (S₁.product S₂).Reachable p bs q ↔
      S₁.Reachable p.1 bs q.1 ∧ S₂.Reachable p.2 bs q.2 := by
  induction bs generalizing p with
  | nil =>
    simp [Prod.ext_iff]
  | cons b bs ih =>
    simp only [reachable_cons, ih]
    simp only [product, 𝒜.models_and]
    constructor
    · rintro ⟨⟨r₁, r₂⟩, ⟨h1, h2⟩, hr1, hr2⟩
      exact ⟨⟨r₁, h1, hr1⟩, ⟨r₂, h2, hr2⟩⟩
    · rintro ⟨⟨r₁, h1, hr1⟩, ⟨r₂, h2, hr2⟩⟩
      exact ⟨(r₁, r₂), ⟨h1, h2⟩, hr1, hr2⟩

/-- Lemma 3 (Intersection, `main.tex:392-397`): `L(S₁.product S₂) = L(S₁) ∩ L(S₂)`. -/
theorem language_product (S₁ : KSLA k 𝒜 Q₁) (S₂ : KSLA k 𝒜 Q₂) :
    (S₁.product S₂).language = S₁.language ∩ S₂.language := by
  ext w
  rw [mem_language_iff, Set.mem_inter_iff, mem_language_iff, mem_language_iff]
  constructor
  · rintro ⟨⟨q₁, q₂⟩, ⟨hf₁, hf₂⟩, hlen, hr⟩
    rw [reachable_product_iff] at hr
    exact ⟨⟨q₁, hf₁, hlen, hr.1⟩, ⟨q₂, hf₂, hlen, hr.2⟩⟩
  · rintro ⟨⟨q₁, hf₁, hlen, hr₁⟩, ⟨q₂, hf₂, _, hr₂⟩⟩
    exact ⟨(q₁, q₂), ⟨hf₁, hf₂⟩, hlen, (reachable_product_iff S₁ S₂ _ _ _).mpr ⟨hr₁, hr₂⟩⟩

/-- Determinism is preserved by `product`. -/
theorem isDeterministic_product {S₁ : KSLA k 𝒜 Q₁} {S₂ : KSLA k 𝒜 Q₂}
    (h₁ : S₁.IsDeterministic) (h₂ : S₂.IsDeterministic) :
    (S₁.product S₂).IsDeterministic := by
  rw [isDeterministic_iff] at h₁ h₂ ⊢
  intro p q r b hpq hpr
  simp only [product, 𝒜.models_and] at hpq hpr
  exact Prod.ext (h₁ p.1 q.1 r.1 b hpq.1 hpr.1) (h₂ p.2 q.2 r.2 b hpq.2 hpr.2)

/-- Disjoint union `k`-SLA `S₁ ∪ S₂` with fresh initial state (`main.tex:399-400`). -/
def union (S₁ : KSLA k 𝒜 Q₁) (S₂ : KSLA k 𝒜 Q₂) : KSLA k 𝒜 (Option (Q₁ ⊕ Q₂)) where
  init := none
  final := { x | match x with
    | none => False
    | some (Sum.inl q₁) => q₁ ∈ S₁.final
    | some (Sum.inr q₂) => q₂ ∈ S₂.final }
  delta
    | none, some (Sum.inl q₁) => S₁.delta S₁.init q₁
    | none, some (Sum.inr q₂) => S₂.delta S₂.init q₂
    | some (Sum.inl q₁), some (Sum.inl q₁') => S₁.delta q₁ q₁'
    | some (Sum.inr q₂), some (Sum.inr q₂') => S₂.delta q₂ q₂'
    | _, _ => 𝒜.bot

private lemma reachable_union_inl (S₁ : KSLA k 𝒜 Q₁) (S₂ : KSLA k 𝒜 Q₂)
    (q₁ : Q₁) (bs : List (Fin (k + 1) → α)) (x : Option (Q₁ ⊕ Q₂)) :
    (S₁.union S₂).Reachable (some (Sum.inl q₁)) bs x ↔
      ∃ q₁', x = some (Sum.inl q₁') ∧ S₁.Reachable q₁ bs q₁' := by
  induction bs generalizing q₁ with
  | nil => simp [eq_comm]
  | cons b bs ih =>
    simp only [reachable_cons]
    constructor
    · rintro ⟨y, hy, hrest⟩
      rcases y with _ | (y₁ | y₂)
      · exact False.elim (𝒜.models_bot b hy)
      · obtain ⟨q₁', rfl, hr⟩ := (ih y₁).mp hrest
        exact ⟨q₁', rfl, y₁, hy, hr⟩
      · exact False.elim (𝒜.models_bot b hy)
    · rintro ⟨q₁', rfl, y₁, hy, hr⟩
      exact ⟨some (Sum.inl y₁), hy, (ih y₁).mpr ⟨q₁', rfl, hr⟩⟩

private lemma reachable_union_inr (S₁ : KSLA k 𝒜 Q₁) (S₂ : KSLA k 𝒜 Q₂)
    (q₂ : Q₂) (bs : List (Fin (k + 1) → α)) (x : Option (Q₁ ⊕ Q₂)) :
    (S₁.union S₂).Reachable (some (Sum.inr q₂)) bs x ↔
      ∃ q₂', x = some (Sum.inr q₂') ∧ S₂.Reachable q₂ bs q₂' := by
  induction bs generalizing q₂ with
  | nil => simp [eq_comm]
  | cons b bs ih =>
    simp only [reachable_cons]
    constructor
    · rintro ⟨y, hy, hrest⟩
      rcases y with _ | (y₁ | y₂)
      · exact False.elim (𝒜.models_bot b hy)
      · exact False.elim (𝒜.models_bot b hy)
      · obtain ⟨q₂', rfl, hr⟩ := (ih y₂).mp hrest
        exact ⟨q₂', rfl, y₂, hy, hr⟩
    · rintro ⟨q₂', rfl, y₂, hy, hr⟩
      exact ⟨some (Sum.inr y₂), hy, (ih y₂).mpr ⟨q₂', rfl, hr⟩⟩

/-- Closure under union (`main.tex:399-400`): `L(S₁.union S₂) = L(S₁) ∪ L(S₂)`. -/
theorem language_union (S₁ : KSLA k 𝒜 Q₁) (S₂ : KSLA k 𝒜 Q₂) :
    (S₁.union S₂).language = S₁.language ∪ S₂.language := by
  ext w
  rw [mem_language_iff, Set.mem_union, mem_language_iff, mem_language_iff]
  constructor
  · rintro ⟨qf, hqf, hlen, hr⟩
    have hne : blockList k w ≠ [] := (blockList_ne_nil_iff k w).mpr hlen
    rcases List.exists_cons_of_ne_nil hne with ⟨b, bs, hbs⟩
    rw [hbs, reachable_cons] at hr
    rcases hr with ⟨y, hy, hrest⟩
    rcases y with _ | (y₁ | y₂)
    · exact False.elim (𝒜.models_bot b hy)
    · obtain ⟨q₁', rfl, hr₁⟩ := (reachable_union_inl S₁ S₂ y₁ bs qf).mp hrest
      exact Or.inl ⟨q₁', hqf, hlen, by rw [hbs, reachable_cons]; exact ⟨y₁, hy, hr₁⟩⟩
    · obtain ⟨q₂', rfl, hr₂⟩ := (reachable_union_inr S₁ S₂ y₂ bs qf).mp hrest
      exact Or.inr ⟨q₂', hqf, hlen, by rw [hbs, reachable_cons]; exact ⟨y₂, hy, hr₂⟩⟩
  · rintro (⟨q₁', hqf₁, hlen, hr₁⟩ | ⟨q₂', hqf₂, hlen, hr₂⟩)
    · have hne : blockList k w ≠ [] := (blockList_ne_nil_iff k w).mpr hlen
      rcases List.exists_cons_of_ne_nil hne with ⟨b, bs, hbs⟩
      rw [hbs, reachable_cons] at hr₁
      rcases hr₁ with ⟨y₁, hy₁, hrest₁⟩
      refine ⟨some (Sum.inl q₁'), hqf₁, hlen, ?_⟩
      rw [hbs, reachable_cons]
      exact ⟨some (Sum.inl y₁), hy₁, (reachable_union_inl S₁ S₂ y₁ bs _).mpr ⟨q₁', rfl, hrest₁⟩⟩
    · have hne : blockList k w ≠ [] := (blockList_ne_nil_iff k w).mpr hlen
      rcases List.exists_cons_of_ne_nil hne with ⟨b, bs, hbs⟩
      rw [hbs, reachable_cons] at hr₂
      rcases hr₂ with ⟨y₂, hy₂, hrest₂⟩
      refine ⟨some (Sum.inr q₂'), hqf₂, hlen, ?_⟩
      rw [hbs, reachable_cons]
      exact ⟨some (Sum.inr y₂), hy₂, (reachable_union_inr S₁ S₂ y₂ bs _).mpr ⟨q₂', rfl, hrest₂⟩⟩

/-! #### 4. `k`-Concatenation (Lemma 4, `lem:concatenation`) -/

/-- `k`-concatenation automaton `S₁ ·_k S₂` with a fresh initial state `none` so that at least
one transition must be executed in `S₁` before switching to `S₂` (repairing the `q₀¹ ∈ F₁`
edge case in `main.tex:1434-1443`). -/
noncomputable def concat (S₁ : KSLA k 𝒜 Q₁) (S₂ : KSLA k 𝒜 Q₂) :
    KSLA k 𝒜 (Option (Q₁ ⊕ Q₂)) where
  init := none
  final := { x | match x with
    | some (Sum.inr q₂) => q₂ ∈ S₂.final
    | _ => False }
  delta := by
    classical
    exact fun x y ↦ match x, y with
      | none, some (Sum.inl q₁') => S₁.delta S₁.init q₁'
      | some (Sum.inl q₁), some (Sum.inl q₁') => S₁.delta q₁ q₁'
      | some (Sum.inl q₁), some (Sum.inr q₂') =>
          if q₁ ∈ S₁.final then S₂.delta S₂.init q₂' else 𝒜.bot
      | some (Sum.inr q₂), some (Sum.inr q₂') => S₂.delta q₂ q₂'
      | _, _ => 𝒜.bot

private lemma reachable_concat_inr (S₁ : KSLA k 𝒜 Q₁) (S₂ : KSLA k 𝒜 Q₂)
    (q₂ : Q₂) (bs : List (Fin (k + 1) → α)) (x : Option (Q₁ ⊕ Q₂)) :
    (S₁.concat S₂).Reachable (some (Sum.inr q₂)) bs x ↔
      ∃ q₂', x = some (Sum.inr q₂') ∧ S₂.Reachable q₂ bs q₂' := by
  induction bs generalizing q₂ with
  | nil => simp [eq_comm]
  | cons b bs ih =>
    simp only [reachable_cons]
    constructor
    · rintro ⟨y, hy, hrest⟩
      rcases y with _ | (y₁ | y₂)
      · exact False.elim (𝒜.models_bot b hy)
      · exact False.elim (𝒜.models_bot b hy)
      · obtain ⟨q₂', rfl, hr⟩ := (ih y₂).mp hrest
        exact ⟨q₂', rfl, y₂, hy, hr⟩
    · rintro ⟨q₂', rfl, y₂, hy, hr⟩
      exact ⟨some (Sum.inr y₂), hy, (ih y₂).mpr ⟨q₂', rfl, hr⟩⟩

private lemma reachable_concat_inl_to_inr (S₁ : KSLA k 𝒜 Q₁) (S₂ : KSLA k 𝒜 Q₂)
    (q₁ : Q₁) (bs : List (Fin (k + 1) → α)) (q₂' : Q₂) :
    (S₁.concat S₂).Reachable (some (Sum.inl q₁)) bs (some (Sum.inr q₂')) ↔
      ∃ bs₁ bs₂, bs = bs₁ ++ bs₂ ∧ bs₂ ≠ [] ∧
        (∃ qf₁ ∈ S₁.final, S₁.Reachable q₁ bs₁ qf₁) ∧ S₂.Reachable S₂.init bs₂ q₂' := by
  classical
  induction bs generalizing q₁ with
  | nil =>
    simp
  | cons b bs ih =>
    simp only [reachable_cons]
    constructor
    · rintro ⟨y, hy, hrest⟩
      rcases y with _ | (y₁ | y₂)
      · exact False.elim (𝒜.models_bot b hy)
      · obtain ⟨bs₁, bs₂, rfl, hbs₂, ⟨qf₁, hqf₁, hr₁⟩, hr₂⟩ := (ih y₁).mp hrest
        exact ⟨b :: bs₁, bs₂, rfl, hbs₂,
          ⟨qf₁, hqf₁, (S₁.reachable_cons _ _ _ _).mpr ⟨y₁, hy, hr₁⟩⟩, hr₂⟩
      · simp only [concat] at hy
        by_cases hfin : q₁ ∈ S₁.final
        · simp only [hfin, ↓reduceIte] at hy
          obtain ⟨q₂'', hEq, hr₂⟩ := (reachable_concat_inr S₁ S₂ y₂ bs _).mp hrest
          have hEq' : q₂' = q₂'' := Sum.inr.inj (Option.some.inj hEq)
          subst hEq'
          exact ⟨[], b :: bs, rfl, List.cons_ne_nil _ _,
            ⟨q₁, hfin, (S₁.reachable_nil _ _).mpr rfl⟩,
            (S₂.reachable_cons _ _ _ _).mpr ⟨y₂, hy, hr₂⟩⟩
        · simp only [hfin, ↓reduceIte] at hy
          exact False.elim (𝒜.models_bot b hy)
    · rintro ⟨bs₁, bs₂, hEq, hbs₂, ⟨qf₁, hqf₁, hr₁⟩, hr₂⟩
      cases bs₁ with
      | nil =>
        rw [reachable_nil] at hr₁
        subst hr₁
        simp only [List.nil_append] at hEq
        subst hEq
        rw [reachable_cons] at hr₂
        rcases hr₂ with ⟨y₂, hy₂, hrest₂⟩
        refine ⟨some (Sum.inr y₂), ?_,
          (reachable_concat_inr S₁ S₂ y₂ bs _).mpr ⟨q₂', rfl, hrest₂⟩⟩
        simpa [concat, hqf₁] using hy₂
      | cons b₁ bs₁' =>
        simp only [List.cons_append, List.cons.injEq] at hEq
        rcases hEq with ⟨rfl, rfl⟩
        rw [reachable_cons] at hr₁
        rcases hr₁ with ⟨y₁, hy₁, hrest₁⟩
        exact ⟨some (Sum.inl y₁), hy₁,
          (ih y₁).mpr ⟨bs₁', bs₂, rfl, hbs₂, ⟨qf₁, hqf₁, hrest₁⟩, hr₂⟩⟩

/-- Language of `S₁.concat S₂` is `kConcatLang k S₁.language S₂.language`. -/
theorem language_concat (S₁ : KSLA k 𝒜 Q₁) (S₂ : KSLA k 𝒜 Q₂) :
    (S₁.concat S₂).language = kConcatLang k S₁.language S₂.language := by
  ext w
  rw [mem_language_iff, mem_kConcatLang_iff]
  constructor
  · rintro ⟨qf, hqf, hlen, hr⟩
    rcases qf with _ | (q₁ | q₂)
    · exact False.elim hqf
    · exact False.elim hqf
    · have hne : blockList k w ≠ [] := (blockList_ne_nil_iff k w).mpr hlen
      rcases List.exists_cons_of_ne_nil hne with ⟨b, bs, hbs⟩
      rw [hbs, reachable_cons] at hr
      rcases hr with ⟨y, hy, hrest⟩
      rcases y with _ | (y₁ | y₂)
      · exact False.elim (𝒜.models_bot b hy)
      · obtain ⟨bs₁, bs₂, rfl, hbs₂, ⟨qf₁, hqf₁, hr₁⟩, hr₂⟩ :=
          (reachable_concat_inl_to_inr S₁ S₂ y₁ bs q₂).mp hrest
        have hsplit : blockList k w = (b :: bs₁) ++ bs₂ := hbs
        obtain ⟨u, v, u', hw_eq, hu, hu', hv, hbuv, hbvu'⟩ :=
          exists_kConcat_split_of_blockList_eq (List.cons_ne_nil _ _) hbs₂ hsplit
        refine ⟨u, v, u', hw_eq, hu, hu', hv, ?_, ?_⟩
        · rw [mem_language_iff]
          refine ⟨qf₁, hqf₁, ?_, ?_⟩
          · simp only [List.length_append, hv]; have := List.length_pos_iff.mpr hu; omega
          · rw [hbuv, reachable_cons]; exact ⟨y₁, hy, hr₁⟩
        · rw [mem_language_iff]
          refine ⟨q₂, hqf, ?_, ?_⟩
          · simp only [List.length_append, hv]; have := List.length_pos_iff.mpr hu'; omega
          · rw [hbvu']; exact hr₂
      · exact False.elim (𝒜.models_bot b hy)
  · rintro ⟨u, v, u', rfl, hu, hu', hv, h1, h2⟩
    rw [mem_language_iff] at h1 h2
    rcases h1 with ⟨qf₁, hqf₁, _, hr₁⟩
    rcases h2 with ⟨qf₂, hqf₂, _, hr₂⟩
    have hbl := blockList_kConcat u v u' hv
    have h1ne : blockList k (u ++ v) ≠ [] := by
      rw [blockList_ne_nil_iff]; simp only [List.length_append, hv]
      have := List.length_pos_iff.mpr hu; omega
    have h2ne : blockList k (v ++ u') ≠ [] := by
      rw [blockList_ne_nil_iff]; simp only [List.length_append, hv]
      have := List.length_pos_iff.mpr hu'; omega
    rcases List.exists_cons_of_ne_nil h1ne with ⟨b, bs₁, hbs₁⟩
    rw [hbs₁, reachable_cons] at hr₁
    rcases hr₁ with ⟨y₁, hy₁, hrest₁⟩
    refine ⟨some (Sum.inr qf₂), hqf₂, ?_, ?_⟩
    · simp only [List.length_append, hv]; have := List.length_pos_iff.mpr hu; omega
    · rw [hbl, hbs₁, List.cons_append, reachable_cons]
      exact ⟨some (Sum.inl y₁), hy₁,
        (reachable_concat_inl_to_inr S₁ S₂ y₁ _ qf₂).mpr
          ⟨bs₁, blockList k (v ++ u'), rfl, h2ne, ⟨qf₁, hqf₁, hrest₁⟩, hr₂⟩⟩

/-- Lemma 4 (`lem:concatenation`, `main.tex:411-414`): `k`-SLA languages are closed under
`k`-concatenation. -/
theorem ksla_concatenation [Finite Q₁] [Finite Q₂] (S₁ : KSLA k 𝒜 Q₁) (S₂ : KSLA k 𝒜 Q₂) :
    ∃ (Q' : Type (max u v)) (_ : Fintype Q') (S' : KSLA k 𝒜 Q'),
      S'.language = kConcatLang k S₁.language S₂.language := by
  let _ : Fintype Q₁ := Fintype.ofFinite Q₁
  let _ : Fintype Q₂ := Fintype.ofFinite Q₂
  exact ⟨Option (Q₁ ⊕ Q₂), inferInstance, S₁.concat S₂, S₁.language_concat S₂⟩

/-- Literal Appendix A `k`-concatenation construction (`main.tex:1434-1443`) on `Q₁ ⊕ Q₂`
without a fresh initial state. -/
noncomputable def literalConcat (S₁ : KSLA k 𝒜 Q₁) (S₂ : KSLA k 𝒜 Q₂) :
    KSLA k 𝒜 (Q₁ ⊕ Q₂) where
  init := Sum.inl S₁.init
  final := { x | match x with | Sum.inr q₂ => q₂ ∈ S₂.final | Sum.inl _ => False }
  delta := by
    classical
    exact fun x y ↦ match x, y with
      | Sum.inl q₁, Sum.inl q₁' => S₁.delta q₁ q₁'
      | Sum.inr q₂, Sum.inr q₂' => S₂.delta q₂ q₂'
      | Sum.inl q₁, Sum.inr q₂' => if q₁ ∈ S₁.final then S₂.delta S₂.init q₂' else 𝒜.bot
      | Sum.inr _, Sum.inl _ => 𝒜.bot

/-- Counterexample showing the literal Appendix A `k`-concatenation construction
(`main.tex:1434-1443`) is unsound when `S₁.init ∈ S₁.final`: with `S₁` having empty language
(all guards `⊥`) and `S₁.init ∈ S₁.final`, `kConcatLang k L(S₁) L(S₂) = ∅`, yet
`literalConcat S₁ S₂` jumps immediately into `S₂` on step 1 and accepts words of length `k + 1`. -/
theorem literal_concat_counterexample [Nonempty α] (𝒜 : AlphabetTheory α (Fin (k + 1)) Ψ) :
    let S₁ : KSLA k 𝒜 Unit := ⟨(), Set.univ, fun _ _ ↦ 𝒜.bot⟩
    let S₂ : KSLA k 𝒜 Unit := ⟨(), Set.univ, fun _ _ ↦ 𝒜.top⟩
    (S₁.literalConcat S₂).language ≠ kConcatLang k S₁.language S₂.language := by
  intro S₁ S₂ hEq
  obtain ⟨a⟩ := ‹Nonempty α›
  let w : List α := List.replicate (k + 1) a
  have hw_in : w ∈ (S₁.literalConcat S₂).language := by
    rw [mem_language_iff]
    refine ⟨Sum.inr (), trivial, by simp [w], ?_⟩
    rw [blockList_of_length_eq (by simp [w]), reachable_singleton]
    simp [literalConcat, S₁, S₂, 𝒜.models_top]
  rw [hEq, mem_kConcatLang_iff] at hw_in
  rcases hw_in with ⟨u, v, u', _, hu, _, hv, h1, _⟩
  rw [mem_language_iff] at h1
  rcases h1 with ⟨_, _, _, hr₁⟩
  have h1ne : blockList k (u ++ v) ≠ [] := by
    rw [blockList_ne_nil_iff]; simp only [List.length_append, hv]
    have := List.length_pos_iff.mpr hu; omega
  rcases List.exists_cons_of_ne_nil h1ne with ⟨b, bs, hbs⟩
  rw [hbs, reachable_cons] at hr₁
  rcases hr₁ with ⟨_, hb, _⟩
  exact 𝒜.models_bot b hb

/-! #### 5. `k`-Kleene Plus and Atomic Guard Automaton (for SRE Equivalence) -/

/-- Two-state `k`-SLA accepting `{ w | w.length = k + 1 ∧ block w ⊨ φ }`. -/
def ofGuard (φ : Ψ) : KSLA k 𝒜 Bool where
  init := false
  final := {true}
  delta
    | false, true => φ
    | _, _ => 𝒜.bot

/-- Language of `ofGuard φ` (`main.tex:424-425`). -/
theorem language_ofGuard (φ : Ψ) :
    (ofGuard (k := k) (𝒜 := 𝒜) φ).language =
      { w : List α | ∃ h : w.length = k + 1,
        𝒜.models (fun j : Fin (k + 1) ↦ w[j.val]'(by omega)) φ } := by
  ext w
  rw [mem_language_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨qf, hqf, hlen, hr⟩
    have hqf_eq : qf = true := hqf
    subst hqf_eq
    have hne : blockList k w ≠ [] := (blockList_ne_nil_iff k w).mpr hlen
    rcases List.exists_cons_of_ne_nil hne with ⟨b, bs, hbs⟩
    rw [hbs, reachable_cons] at hr
    rcases hr with ⟨q₁, hq₁, hrest⟩
    cases q₁ with
    | false => exact False.elim (𝒜.models_bot b hq₁)
    | true =>
      cases bs with
      | nil =>
        have hwlen : w.length = k + 1 := by
          have := congr_arg List.length hbs
          simp only [length_blockList, List.length_singleton] at this
          omega
        refine ⟨hwlen, ?_⟩
        rw [blockList_of_length_eq hwlen] at hbs
        have hb_eq : b = fun j : Fin (k + 1) ↦ w[j.val]'(by omega) :=
          (List.cons.inj hbs).1.symm
        simpa [ofGuard, hb_eq] using hq₁
      | cons b₂ bs₂ =>
        rw [reachable_cons] at hrest
        rcases hrest with ⟨q₂, hq₂, _⟩
        cases q₂ <;> exact False.elim (𝒜.models_bot b₂ hq₂)
  · rintro ⟨hwlen, hmod⟩
    refine ⟨true, rfl, by omega, ?_⟩
    rw [blockList_of_length_eq hwlen, reachable_singleton]
    exact hmod

/-- `k`-Kleene plus automaton `S^+` accepting `kPlusLang k L(S)`. -/
noncomputable def kPlus (S : KSLA k 𝒜 Q) : KSLA k 𝒜 (Option Q) where
  init := none
  final := { x | match x with | some q => q ∈ S.final | none => False }
  delta := by
    classical
    exact fun x y ↦ match x, y with
      | none, some q' => S.delta S.init q'
      | some q, some q' => if q ∈ S.final then 𝒜.or (S.delta q q') (S.delta S.init q')
          else S.delta q q'
      | _, none => 𝒜.bot

private lemma reachable_kPlus_some_iff (S : KSLA k 𝒜 Q) (q q' : Q)
    (bs : List (Fin (k + 1) → α)) :
    S.kPlus.Reachable (some q) bs (some q') ↔
      S.Reachable q bs q' ∨
        ∃ bs₁ bs₂, bs = bs₁ ++ bs₂ ∧ bs₂ ≠ [] ∧
          (∃ qf ∈ S.final, S.Reachable q bs₁ qf) ∧
          S.kPlus.Reachable none bs₂ (some q') := by
  classical
  induction bs generalizing q with
  | nil =>
    simp
  | cons b bs ih =>
    simp only [reachable_cons]
    constructor
    · rintro ⟨y, hy, hrest⟩
      rcases y with _ | q₁
      · exact False.elim (𝒜.models_bot b hy)
      · by_cases hfin : q ∈ S.final
        · simp only [kPlus, hfin, ↓reduceIte, 𝒜.models_or] at hy
          rcases hy with hstep | hrestart
          · rcases (ih q₁).mp hrest with hr | ⟨bs₁, bs₂, rfl, hbs₂, ⟨qf, hqf, hr₁⟩, hr₂⟩
            · exact Or.inl ⟨q₁, hstep, hr⟩
            · exact Or.inr ⟨b :: bs₁, bs₂, rfl, hbs₂,
                ⟨qf, hqf, (S.reachable_cons _ _ _ _).mpr ⟨q₁, hstep, hr₁⟩⟩, hr₂⟩
          · exact Or.inr ⟨[], b :: bs, rfl, List.cons_ne_nil _ _,
              ⟨q, hfin, (S.reachable_nil _ _).mpr rfl⟩,
              (S.kPlus.reachable_cons _ _ _ _).mpr ⟨some q₁, hrestart, hrest⟩⟩
        · simp only [kPlus, hfin, ↓reduceIte] at hy
          rcases (ih q₁).mp hrest with hr | ⟨bs₁, bs₂, rfl, hbs₂, ⟨qf, hqf, hr₁⟩, hr₂⟩
          · exact Or.inl ⟨q₁, hy, hr⟩
          · exact Or.inr ⟨b :: bs₁, bs₂, rfl, hbs₂,
              ⟨qf, hqf, (S.reachable_cons _ _ _ _).mpr ⟨q₁, hy, hr₁⟩⟩, hr₂⟩
    · rintro (⟨q₁, hstep, hr⟩ | ⟨bs₁, bs₂, hEq, hbs₂, ⟨qf, hqf, hr₁⟩, hr₂⟩)
      · refine ⟨some q₁, ?_, (ih q₁).mpr (Or.inl hr)⟩
        by_cases hfin : q ∈ S.final
        · simp [kPlus, hfin, 𝒜.models_or, hstep]
        · simp [kPlus, hfin, hstep]
      · cases bs₁ with
        | nil =>
          rw [reachable_nil] at hr₁
          subst hr₁
          simp only [List.nil_append] at hEq
          subst hEq
          rw [reachable_cons] at hr₂
          rcases hr₂ with ⟨y, hy, hrest⟩
          rcases y with _ | q₁
          · exact False.elim (𝒜.models_bot b hy)
          · refine ⟨some q₁, ?_, hrest⟩
            simp only [kPlus, hqf, ↓reduceIte, 𝒜.models_or]
            exact Or.inr hy
        | cons b₁ bs₁' =>
          simp only [List.cons_append, List.cons.injEq] at hEq
          rcases hEq with ⟨rfl, rfl⟩
          rw [reachable_cons] at hr₁
          rcases hr₁ with ⟨q₁, hstep, hrest₁⟩
          refine ⟨some q₁, ?_,
            (ih q₁).mpr (Or.inr ⟨bs₁', bs₂, rfl, hbs₂, ⟨qf, hqf, hrest₁⟩, hr₂⟩)⟩
          by_cases hfin : q ∈ S.final
          · simp [kPlus, hfin, 𝒜.models_or, hstep]
          · simp [kPlus, hfin, hstep]

/-- Language of `S.kPlus` is `kPlusLang k S.language`. -/
theorem language_kPlus (S : KSLA k 𝒜 Q) :
    S.kPlus.language = kPlusLang k S.language := by
  ext w
  constructor
  · intro hw
    suffices ∀ n (w : List α), w.length = n → w ∈ S.kPlus.language → w ∈ kPlusLang k S.language from
      this w.length w rfl hw
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro w rfl hw'
      rw [mem_language_iff] at hw'
      rcases hw' with ⟨qf, hqf, hlen, hr⟩
      rcases qf with _ | qf'
      · exact False.elim hqf
      · have hne : blockList k w ≠ [] := (blockList_ne_nil_iff k w).mpr hlen
        rcases List.exists_cons_of_ne_nil hne with ⟨b, bs, hbs⟩
        rw [hbs, reachable_cons] at hr
        rcases hr with ⟨y, hy, hrest⟩
        rcases y with _ | q₁
        · exact False.elim (𝒜.models_bot b hy)
        · rcases (reachable_kPlus_some_iff S q₁ qf' bs).mp hrest with
            hr₁ | ⟨bs₁, bs₂, rfl, hbs₂, ⟨qf₁, hqf₁, hr₁⟩, hr₂⟩
          · exact subset_kPlusLang k S.language
              ((S.mem_language_iff w).mpr
                ⟨qf', hqf, hlen, by rw [hbs, reachable_cons]; exact ⟨q₁, hy, hr₁⟩⟩)
          · have hsplit : blockList k w = (b :: bs₁) ++ bs₂ := hbs
            obtain ⟨u, v, u', hw_eq, hu, hu', hv, hbuv, hbvu'⟩ :=
              exists_kConcat_split_of_blockList_eq (List.cons_ne_nil _ _) hbs₂ hsplit
            have h1 : u ++ v ∈ S.language := by
              rw [mem_language_iff]
              refine ⟨qf₁, hqf₁, ?_, ?_⟩
              · simp only [List.length_append, hv]; have := List.length_pos_iff.mpr hu; omega
              · rw [hbuv, reachable_cons]; exact ⟨q₁, hy, hr₁⟩
            have h2_kplus : v ++ u' ∈ S.kPlus.language := by
              rw [mem_language_iff]
              refine ⟨some qf', hqf, ?_, ?_⟩
              · simp only [List.length_append, hv]; have := List.length_pos_iff.mpr hu'; omega
              · rw [hbvu']; exact hr₂
            have hlt : (v ++ u').length < w.length := by
              rw [hw_eq]
              simp only [List.length_append]
              have := List.length_pos_iff.mpr hu
              omega
            have h2 := ih (v ++ u').length hlt (v ++ u') rfl h2_kplus
            exact kConcatLang_kPlus_left ⟨u, v, u', hw_eq, hu, hu', hv, h1, h2⟩
  · intro hw
    rcases (mem_kPlusLang_iff).mp hw with ⟨n, hn⟩
    clear hw
    induction n generalizing w with
    | zero =>
      rw [kPowLang_zero, mem_language_iff] at hn
      rcases hn with ⟨qf, hqf, hlen, hr⟩
      have hne : blockList k w ≠ [] := (blockList_ne_nil_iff k w).mpr hlen
      rcases List.exists_cons_of_ne_nil hne with ⟨b, bs, hbs⟩
      rw [hbs, reachable_cons] at hr
      rcases hr with ⟨q₁, hstep, hrest⟩
      rw [mem_language_iff]
      refine ⟨some qf, hqf, hlen, ?_⟩
      rw [hbs, reachable_cons]
      exact ⟨some q₁, hstep, (reachable_kPlus_some_iff S q₁ qf bs).mpr (Or.inl hrest)⟩
    | succ n ih =>
      rw [kPowLang_succ, mem_kConcatLang_iff] at hn
      rcases hn with ⟨u, v, u', rfl, hu, hu', hv, h1, h2⟩
      have h1' := ih (u ++ v) h1
      rw [mem_language_iff] at h1' h2
      rcases h1' with ⟨qf₁, hqf₁, _, hr₁⟩
      rcases qf₁ with _ | q₁'
      · exact False.elim hqf₁
      · rcases h2 with ⟨qf₂, hqf₂, _, hr₂⟩
        have h2ne : blockList k (v ++ u') ≠ [] := by
          rw [blockList_ne_nil_iff]; simp only [List.length_append, hv]
          have := List.length_pos_iff.mpr hu'; omega
        rcases List.exists_cons_of_ne_nil h2ne with ⟨b₂, bs₂, hbs₂⟩
        rw [hbs₂, reachable_cons] at hr₂
        rcases hr₂ with ⟨r₂, hr₂_step, hr₂_rest⟩
        have hqf₁' : q₁' ∈ S.final := hqf₁
        have hstep2 : S.kPlus.Reachable (some q₁') (blockList k (v ++ u')) (some qf₂) := by
          rw [hbs₂, reachable_cons]
          refine ⟨some r₂, ?_, (reachable_kPlus_some_iff S r₂ qf₂ bs₂).mpr (Or.inl hr₂_rest)⟩
          simp only [kPlus, hqf₁', ↓reduceIte, 𝒜.models_or]
          exact Or.inr hr₂_step
        rw [mem_language_iff]
        refine ⟨some qf₂, hqf₂, ?_, ?_⟩
        · simp only [List.length_append, hv]; have := List.length_pos_iff.mpr hu; omega
        · rw [blockList_kConcat u v u' hv, reachable_append]
          exact ⟨some q₁', hr₁, hstep2⟩

/-- Closure of finite `k`-SLAs under `k`-Kleene plus. -/
theorem ksla_kPlus [Finite Q] (S : KSLA k 𝒜 Q) :
    ∃ (Q' : Type u) (_ : Fintype Q') (S' : KSLA k 𝒜 Q'),
      S'.language = kPlusLang k S.language := by
  let _ : Fintype Q := Fintype.ofFinite Q
  exact ⟨Option Q, inferInstance, S.kPlus, S.language_kPlus⟩

end KSLA

end Papers.arxiv_2209_04244
