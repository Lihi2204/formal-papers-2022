module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guilherme D. da Fonseca, Yan Gerard,
   Bastien Rivier, "On the Longest Flip Sequence to Untangle Segments in the Plane",
   arXiv:2210.12036v2, https://arxiv.org/abs/2210.12036v2. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12036.MatchingReductions

import Mathlib.Data.Fintype.Prod
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Red-Blue-to-TSP Reduction and Theorem 2.1 (`arXiv:2210.12036`, §2)

Under standard Lean axioms, this module completes Section 2 (`main.tex:116-162`) and the
Introduction reduction sandwiches (`main.tex:65, 67`) of Guilherme D. da Fonseca, Yan Gerard, and
Bastien Rivier, *"On the Longest Flip Sequence to Untangle Segments in the Plane"*
(`arXiv:2210.12036`):

* `two_mul_D_RB_le_D_TSP`: duplicating each red vertex into adjacent tour vertices `r_i, r'_i`
  linked around `b_{σ(i)}` and reversing intermediate arcs via 2-opt establishes
  `2 * D_RB(n) ≤ D_TSP(3 * n)` for all `0 < n` (`main.tex:122, 150-161`).
* `thm_reduction`: **Theorem 2.1 (`thm:reduction`, `main.tex:116-124`)** combining all six
  inequalities for `0 < n`.
* `D_MM_le_D_RB_two_mul`, `D_MM_le_D_TSP_six_mul`, and `one_le_D_MM_two`: Introduction corollaries
  and concrete non-vacuity lower-bound witness.
-/

public section

open scoped Affine Sym2

namespace Papers.arxiv_2210_12036

open PaperLib PaperLib.EuclideanGeometry

/-! ### Reduction 3: `2 * D_RB(n) ≤ D_TSP(3 * n)` (`main.tex:122, 150-161`) -/

/-- General 2-opt tour reversal on non-wrapping edges `(u, u + 1)` and `(v, v + 1)`
(`u + 1 < v` and `v + 1 < N`): reversing the tour arc `[u + 1, v]` preserves `IsTSPTourOn` and
replaces `{s(c u, c (u + 1)), s(c v, c (v + 1))}` by `{s(c u, c v), s(c (u + 1), c (v + 1))}`. -/
private theorem isTSPTourOn_twoOpt_reverse {P' : Finset Plane} {N : ℕ}
    (hP'card : P'.card = N) (hN3 : 3 ≤ N)
    {c : Fin N → Plane} (hc_inj : Function.Injective c) (hc_mem : ∀ k : Fin N, c k ∈ P')
    {u v : ℕ} (huv : u + 1 < v) (hvN : v + 1 < N) :
    let e : Fin N → Sym2 Plane :=
      fun k ↦ s(c k, c ⟨(k.1 + 1) % N, Nat.mod_lt _ (by omega)⟩)
    let uF : Fin N := ⟨u, by omega⟩
    let u1F : Fin N := ⟨u + 1, by omega⟩
    let vF : Fin N := ⟨v, by omega⟩
    let v1F : Fin N := ⟨v + 1, by omega⟩
    let R := (((Finset.univ : Finset (Fin N)).erase uF).erase vF).val.map e
    (Finset.univ : Finset (Fin N)).val.map e = s(c uF, c u1F) ::ₘ s(c vF, c v1F) ::ₘ R ∧
      IsTSPTourOn P' N (s(c uF, c vF) ::ₘ s(c u1F, c v1F) ::ₘ R) := by
  intro e uF u1F vF v1F R
  have huF_ne_vF : uF ≠ vF := by intro h; have := congrArg Fin.val h; simp [uF, vF] at this; omega
  have he_u : e uF = s(c uF, c u1F) := by
    dsimp [e, uF, u1F]; congr 2; ext; exact Nat.mod_eq_of_lt (by omega)
  have he_v : e vF = s(c vF, c v1F) := by
    dsimp [e, vF, v1F]; congr 2; ext; exact Nat.mod_eq_of_lt hvN
  have hdecomp0 : (Finset.univ : Finset (Fin N)).val.map e =
      s(c uF, c u1F) ::ₘ s(c vF, c v1F) ::ₘ R := by
    rw [univ_map_decomp_pair e huF_ne_vF, he_u, he_v]
  refine ⟨hdecomp0, ?_⟩
  let revIdx : Fin N → Fin N := fun k ↦
    if _ : u + 1 ≤ k.1 ∧ k.1 ≤ v then ⟨u + 1 + v - k.1, by omega⟩ else k
  have hrev_pos : ∀ {k : Fin N} (hk : u + 1 ≤ k.1 ∧ k.1 ≤ v),
      revIdx k = ⟨u + 1 + v - k.1, by omega⟩ := by
    intro k hk; dsimp only [revIdx]; split_ifs; rfl
  have hrev_neg : ∀ {k : Fin N} (hk : ¬ (u + 1 ≤ k.1 ∧ k.1 ≤ v)), revIdx k = k := by
    intro k hk; dsimp only [revIdx]; split_ifs; rfl
  have hrev_invol : Function.Involutive revIdx := by
    intro k
    by_cases hk : u + 1 ≤ k.1 ∧ k.1 ≤ v
    · rw [hrev_pos hk]
      have hk' : u + 1 ≤ (⟨u + 1 + v - k.1, by omega⟩ : Fin N).1 ∧
          (⟨u + 1 + v - k.1, by omega⟩ : Fin N).1 ≤ v := by dsimp only; omega
      rw [hrev_pos hk']
      ext; dsimp only; omega
    · rw [hrev_neg hk, hrev_neg hk]
  let c' : Fin N → Plane := c ∘ revIdx
  have hc'_inj : Function.Injective c' := hc_inj.comp hrev_invol.injective
  have hc'_mem : ∀ k : Fin N, c' k ∈ P' := fun k ↦ hc_mem (revIdx k)
  let e' : Fin N → Sym2 Plane :=
    fun k ↦ s(c' k, c' ⟨(k.1 + 1) % N, Nat.mod_lt _ (by omega)⟩)
  rw [isTSPTourOn_iff]
  refine ⟨hP'card, hN3, c', hc'_inj, hc'_mem, ?_⟩
  change _ = (Finset.univ : Finset (Fin N)).val.map e'
  rw [univ_map_decomp_pair e' huF_ne_vF]
  have he'_u : e' uF = s(c uF, c vF) := by
    dsimp only [e', c', Function.comp]
    have h1 : ¬ (u + 1 ≤ uF.1 ∧ uF.1 ≤ v) := by dsimp only [uF]; omega
    have h2 : u + 1 ≤ (⟨(uF.1 + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N).1 ∧
        (⟨(uF.1 + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N).1 ≤ v := by
      dsimp only [uF]
      rw [Nat.mod_eq_of_lt (by omega : u + 1 < N)]
      omega
    rw [hrev_neg h1, hrev_pos h2]
    congr 2; ext; dsimp only [uF, vF]
    rw [Nat.mod_eq_of_lt (by omega : u + 1 < N)]
    omega
  have he'_v : e' vF = s(c u1F, c v1F) := by
    dsimp only [e', c', Function.comp]
    have h1 : u + 1 ≤ vF.1 ∧ vF.1 ≤ v := by dsimp only [vF]; omega
    have h2 : ¬ (u + 1 ≤ (⟨(vF.1 + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N).1 ∧
        (⟨(vF.1 + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N).1 ≤ v) := by
      dsimp only [vF]
      rw [Nat.mod_eq_of_lt hvN]
      omega
    rw [hrev_pos h1, hrev_neg h2]
    congr 2
    · ext; dsimp only [u1F, vF]; omega
    · ext; dsimp only [v1F, vF]; exact Nat.mod_eq_of_lt hvN
  rw [he'_u, he'_v]
  congr 2
  let S'' := ((Finset.univ : Finset (Fin N)).erase uF).erase vF
  let edgeBij : Fin N → Fin N := fun k ↦
    if _ : u + 1 ≤ k.1 ∧ k.1 < v then ⟨u + v - k.1, by omega⟩ else k
  have hbij_pos : ∀ {k : Fin N} (hk : u + 1 ≤ k.1 ∧ k.1 < v),
      edgeBij k = ⟨u + v - k.1, by omega⟩ := by
    intro k hk; dsimp only [edgeBij]; split_ifs; rfl
  have hbij_neg : ∀ {k : Fin N} (hk : ¬ (u + 1 ≤ k.1 ∧ k.1 < v)), edgeBij k = k := by
    intro k hk; dsimp only [edgeBij]; split_ifs; rfl
  have hbij_invol : Function.Involutive edgeBij := by
    intro k
    by_cases hk : u + 1 ≤ k.1 ∧ k.1 < v
    · rw [hbij_pos hk]
      have hk' : u + 1 ≤ (⟨u + v - k.1, by omega⟩ : Fin N).1 ∧
          (⟨u + v - k.1, by omega⟩ : Fin N).1 < v := by dsimp only; omega
      rw [hbij_pos hk']
      ext; dsimp only; omega
    · rw [hbij_neg hk, hbij_neg hk]
  have hbij_mem : ∀ k ∈ S'', edgeBij k ∈ S'' := by
    intro k hk
    dsimp [edgeBij]
    split_ifs with hmid
    · refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
      · intro h; have := congrArg Fin.val h; simp [vF] at this; omega
      · intro h; have := congrArg Fin.val h; simp [uF] at this; omega
    · exact hk
  have himg : S''.image edgeBij = S'' := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
      exact hbij_mem k hk
    · rw [Finset.card_image_of_injective _ hbij_invol.injective]
  have hmap_bij : S''.val.map e = S''.val.map (e ∘ edgeBij) := by
    calc S''.val.map e = (S''.image edgeBij).val.map e := by rw [himg]
      _ = (S''.val.map edgeBij).map e := by
            rw [Finset.image_val_of_injOn hbij_invol.injective.injOn]
      _ = S''.val.map (e ∘ edgeBij) := Multiset.map_map e edgeBij S''.val
  change S''.val.map e = S''.val.map e'
  rw [hmap_bij]
  refine Multiset.map_congr rfl fun k hk ↦ ?_
  have hk' : k ∈ S'' := Finset.mem_val.mp hk
  have hkv : k.1 ≠ v := fun h ↦ (Finset.mem_erase.mp hk').1 (Fin.ext h)
  have hku : k.1 ≠ u := fun h ↦
    (Finset.mem_erase.mp (Finset.mem_erase.mp hk').2).1 (Fin.ext h)
  by_cases hmid : u + 1 ≤ k.1 ∧ k.1 < v
  · rw [Function.comp_apply, hbij_pos hmid]
    dsimp only [e', e, c', Function.comp]
    have h1 : u + 1 ≤ k.1 ∧ k.1 ≤ v := ⟨hmid.1, hmid.2.le⟩
    have hmod : (k.1 + 1) % N = k.1 + 1 := Nat.mod_eq_of_lt (by omega)
    have h2 : u + 1 ≤ (⟨(k.1 + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N).1 ∧
        (⟨(k.1 + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N).1 ≤ v := by
      dsimp only; rw [hmod]; omega
    rw [hrev_pos h1, hrev_pos h2, Sym2.eq_swap]
    congr 2
    · ext; dsimp only
      rw [Nat.mod_eq_of_lt (by omega : u + v - k.1 + 1 < N)]
      omega
    · ext; dsimp only; rw [hmod]; omega
  · rw [Function.comp_apply, hbij_neg hmid]
    dsimp only [e', e, c', Function.comp]
    have h1 : ¬ (u + 1 ≤ k.1 ∧ k.1 ≤ v) := by omega
    have h2 : ¬ (u + 1 ≤ (⟨(k.1 + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N).1 ∧
        (⟨(k.1 + 1) % N, Nat.mod_lt _ (by omega)⟩ : Fin N).1 ≤ v) := by
      dsimp only
      by_cases hkn : k.1 + 1 < N
      · rw [Nat.mod_eq_of_lt hkn]; omega
      · have hk_eq : k.1 + 1 = N := by omega
        rw [hk_eq, Nat.mod_self]; omega
    rw [hrev_neg h1, hrev_neg h2]

/-- Extract a red-to-blue matching permutation `σ₀` from `IsRedBlueMatchingOn R B n M₀`. -/
private theorem exists_perm_of_isRedBlueMatchingOn {R B : Finset Plane} {n : ℕ}
    {rPt bPt : Fin n → Plane}
    (hr_inj : Function.Injective rPt) (hb_inj : Function.Injective bPt)
    (hr_mem : ∀ i, rPt i ∈ R) (hb_mem : ∀ i, bPt i ∈ B)
    (hr_surj : ∀ r ∈ R, ∃ i, rPt i = r) (hb_surj : ∀ b ∈ B, ∃ j, bPt j = b)
    {M : Multiset (Sym2 Plane)} (hrb : IsRedBlueMatchingOn R B n M) :
    ∃ σ : Equiv.Perm (Fin n),
      M = (Finset.univ : Finset (Fin n)).val.map fun i ↦ s(rPt i, bPt (σ i)) := by
  classical
  rcases isRedBlueMatchingOn_iff.mp hrb with ⟨hdisj, _, _, hmm, hedges⟩
  rcases isMonochromaticMatchingOn_iff.mp hmm with ⟨hmg, _, hdeg⟩
  rcases isMultigraphOn_iff.mp hmg with ⟨hcard, _⟩
  have hrb_ne : ∀ i j : Fin n, rPt i ≠ bPt j :=
    fun i j h ↦ Finset.disjoint_left.mp hdisj (hr_mem i) (h ▸ hb_mem j)
  obtain ⟨g, hg⟩ := exists_univ_map_of_card_eq hcard
  have hg_form : ∀ u : Fin n, ∃ i j : Fin n, g u = s(rPt i, bPt j) := by
    intro u
    have hmem : g u ∈ M := by rw [hg]; exact Multiset.mem_map.mpr ⟨u, Finset.mem_univ u, rfl⟩
    rcases hedges (g u) hmem with ⟨r, hrR, b, hbB, heq⟩
    obtain ⟨i, rfl⟩ := hr_surj r hrR
    obtain ⟨j, rfl⟩ := hb_surj b hbB
    exact ⟨i, j, heq⟩
  choose α β hg_eq using hg_form
  have hα_surj : Function.Surjective α := by
    intro i
    have hd : vertexDegree M (rPt i) = 1 :=
      hdeg (rPt i) (Finset.mem_union_left B (hr_mem i))
    rw [hg, vertexDegree_finset_map] at hd
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (hd.symm ▸ Nat.zero_lt_one)
    have hmem_gu := (Finset.mem_filter.mp hu).2
    rw [hg_eq u, Sym2.mem_iff] at hmem_gu
    rcases hmem_gu with heq | heq
    · exact ⟨u, (hr_inj heq).symm⟩
    · exact absurd heq (hrb_ne i (β u))
  have hβ_surj : Function.Surjective β := by
    intro j
    have hd : vertexDegree M (bPt j) = 1 :=
      hdeg (bPt j) (Finset.mem_union_right R (hb_mem j))
    rw [hg, vertexDegree_finset_map] at hd
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (hd.symm ▸ Nat.zero_lt_one)
    have hmem_gu := (Finset.mem_filter.mp hu).2
    rw [hg_eq u, Sym2.mem_iff] at hmem_gu
    rcases hmem_gu with heq | heq
    · exact absurd heq.symm (hrb_ne (α u) j)
    · exact ⟨u, (hb_inj heq).symm⟩
  let eα : Equiv.Perm (Fin n) := Equiv.ofBijective α (Finite.surjective_iff_bijective.mp hα_surj)
  let eβ : Equiv.Perm (Fin n) := Equiv.ofBijective β (Finite.surjective_iff_bijective.mp hβ_surj)
  refine ⟨eα.symm.trans eβ, ?_⟩
  rw [hg]
  have himg : (Finset.univ : Finset (Fin n)).image eα = Finset.univ :=
    Finset.eq_univ_of_forall fun i ↦ Finset.mem_image.mpr ⟨eα.symm i, Finset.mem_univ _,
      eα.apply_symm_apply i⟩
  calc (Finset.univ : Finset (Fin n)).val.map g
      = (Finset.univ : Finset (Fin n)).val.map (fun u ↦ s(rPt (eα u), bPt (eβ u))) :=
          Multiset.map_congr rfl fun u _ ↦ hg_eq u
    _ = ((Finset.univ : Finset (Fin n)).val.map eα).map
          (fun i ↦ s(rPt i, bPt ((eα.symm.trans eβ) i))) := by
          rw [Multiset.map_map]
          refine Multiset.map_congr rfl fun u _ ↦ ?_
          simp [Equiv.trans_apply]
    _ = ((Finset.univ : Finset (Fin n)).image eα).val.map
          (fun i ↦ s(rPt i, bPt ((eα.symm.trans eβ) i))) := by
          rw [Finset.image_val_of_injOn eα.injective.injOn]
    _ = (Finset.univ : Finset (Fin n)).val.map
          (fun i ↦ s(rPt i, bPt ((eα.symm.trans eβ) i))) := by rw [himg]

/-- Single-step characterization of a red-blue flip on `rPt`/`bPt`. -/
private theorem rb_step_perm_swap {P R B : Finset Plane} {n : ℕ}
    {rPt bPt : Fin n → Plane}
    (hr_mem : ∀ i, rPt i ∈ R) (hb_mem : ∀ i, bPt i ∈ B)
    (hdisj : Disjoint R B)
    (σ : Equiv.Perm (Fin n)) {f : Flip}
    (ha : f.Applicable P ((Finset.univ : Finset (Fin n)).val.map fun i ↦ s(rPt i, bPt (σ i))))
    (hrb_next : IsRedBlueMatchingOn R B n
      (f.apply ((Finset.univ : Finset (Fin n)).val.map fun i ↦ s(rPt i, bPt (σ i))))) :
    ∃ i₁ i₂ : Fin n, i₁ < i₂ ∧
      SegmentsCross s(rPt i₁, bPt (σ i₁)) s(rPt i₂, bPt (σ i₂)) ∧
      f.apply ((Finset.univ : Finset (Fin n)).val.map fun i ↦ s(rPt i, bPt (σ i))) =
        (Finset.univ : Finset (Fin n)).val.map
          fun i ↦ s(rPt i, bPt ((σ * Equiv.swap i₁ i₂) i)) := by
  classical
  let M := (Finset.univ : Finset (Fin n)).val.map fun i ↦ s(rPt i, bPt (σ i))
  change f.Applicable P M at ha
  rcases flip_applicable_iff.mp ha with ⟨hval, hm1, hm2⟩
  rcases flip_isValidOn_iff.mp hval with ⟨p₁, _, p₂, _, p₃, _, p₄, _, hcr, hs1, hs2, hs1', hs2'⟩
  rcases Multiset.mem_map.mp (show f.s₁ ∈ (Finset.univ : Finset (Fin n)).val.map _ from hm1) with
    ⟨q₁, _, hq₁⟩
  have hrest : f.s₂ ∈ ((Finset.univ : Finset (Fin n)).erase q₁).val.map
      (fun i ↦ s(rPt i, bPt (σ i))) := by
    have hsp : M = s(rPt q₁, bPt (σ q₁)) ::ₘ
        ((Finset.univ : Finset (Fin n)).erase q₁).val.map (fun i ↦ s(rPt i, bPt (σ i))) := by
      dsimp [M]
      have hq1_mem : q₁ ∈ (Finset.univ : Finset (Fin n)).val :=
        Finset.mem_val.mpr (Finset.mem_univ q₁)
      conv_lhs => rw [← Multiset.cons_erase hq1_mem, Multiset.map_cons]
    rw [hsp, hq₁] at hm2
    exact (Multiset.mem_cons.mp hm2).resolve_left hval.segmentsCross.ne.symm
  rcases Multiset.mem_map.mp hrest with ⟨q₂, hq₂_er, hq₂⟩
  have hq12 : q₁ ≠ q₂ := (Finset.mem_erase.mp (Finset.mem_val.mp hq₂_er)).1.symm
  obtain ⟨i₁, i₂, hi12, hpair_mem⟩ :
      ∃ i₁ i₂ : Fin n, i₁ < i₂ ∧
        ((f.s₁ = s(rPt i₁, bPt (σ i₁)) ∧ f.s₂ = s(rPt i₂, bPt (σ i₂))) ∨
         (f.s₁ = s(rPt i₂, bPt (σ i₂)) ∧ f.s₂ = s(rPt i₁, bPt (σ i₁)))) := by
    rcases lt_trichotomy q₁ q₂ with hlt | rfl | hgt
    · exact ⟨q₁, q₂, hlt, Or.inl ⟨hq₁.symm, hq₂.symm⟩⟩
    · exact absurd rfl hq12
    · exact ⟨q₂, q₁, hgt, Or.inr ⟨hq₁.symm, hq₂.symm⟩⟩
  have hi_ne : i₁ ≠ i₂ := hi12.ne
  have hcr_rb : SegmentsCross s(rPt i₁, bPt (σ i₁)) s(rPt i₂, bPt (σ i₂)) := by
    rcases hpair_mem with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2, hs1, hs2]; exact hcr
    · rw [← h2, ← h1, hs1, hs2]; exact hcr.symm
  let S'' := ((Finset.univ : Finset (Fin n)).erase i₁).erase i₂
  let R_rem := S''.val.map fun i ↦ s(rPt i, bPt (σ i))
  have hM_decomp : M = s(rPt i₁, bPt (σ i₁)) ::ₘ s(rPt i₂, bPt (σ i₂)) ::ₘ R_rem :=
    univ_map_decomp_pair _ hi_ne
  have htarget_decomp :
      ((Finset.univ : Finset (Fin n)).val.map
        fun i ↦ s(rPt i, bPt ((σ * Equiv.swap i₁ i₂) i))) =
      s(rPt i₁, bPt (σ i₂)) ::ₘ s(rPt i₂, bPt (σ i₁)) ::ₘ R_rem := by
    rw [univ_map_decomp_pair _ hi_ne]
    change s(rPt i₁, bPt (σ (Equiv.swap i₁ i₂ i₁))) ::ₘ
      s(rPt i₂, bPt (σ (Equiv.swap i₁ i₂ i₂))) ::ₘ _ = _
    simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
    congr 2
    refine Multiset.map_congr rfl fun i hi ↦ ?_
    have hi' : i ∈ S'' := Finset.mem_val.mp hi
    have hi2 : i ≠ i₂ := (Finset.mem_erase.mp hi').1
    have hi1 : i ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi').2).1
    change s(rPt i, bPt (σ (Equiv.swap i₁ i₂ i))) = _
    rw [Equiv.swap_apply_of_ne_of_ne hi1 hi2]
  have hnot_rr : ∀ a b : Fin n, ¬ (∃ r ∈ R, ∃ bl ∈ B, s(rPt a, rPt b) = s(r, bl)) := by
    rintro a b ⟨r, hr, bl, hbl, heq⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact Finset.disjoint_left.mp hdisj (hr_mem b) (h2 ▸ hbl)
    · exact Finset.disjoint_left.mp hdisj (hr_mem a) (h1 ▸ hbl)
  have hnot_bb : ∀ a b : Fin n, ¬ (∃ r ∈ R, ∃ bl ∈ B, s(bPt a, bPt b) = s(r, bl)) := by
    rintro a b ⟨r, hr, _, _, heq⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact Finset.disjoint_left.mp hdisj (h1 ▸ hr) (hb_mem a)
    · exact Finset.disjoint_left.mp hdisj (h2 ▸ hr) (hb_mem b)
  have hs1'_rb : ∃ r ∈ R, ∃ bl ∈ B, f.s₁' = s(r, bl) := by
    have hedges_next := (isRedBlueMatchingOn_iff.mp hrb_next).2.2.2.2
    obtain ⟨_, _, happ⟩ := ha.exists_decomp
    exact hedges_next f.s₁' (by rw [happ]; exact Multiset.mem_cons_self _ _)
  have hadded_pair :
      (f.s₁' = s(rPt i₁, bPt (σ i₂)) ∧ f.s₂' = s(rPt i₂, bPt (σ i₁))) ∨
      (f.s₁' = s(rPt i₂, bPt (σ i₁)) ∧ f.s₂' = s(rPt i₁, bPt (σ i₂))) := by
    rcases hpair_mem with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hs1] at h1; rw [hs2] at h2
      rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases Sym2.eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨hs1', hs2'⟩
      · exact absurd (hs1' ▸ hs1'_rb) (hnot_rr i₁ i₂)
      · exact absurd (hs1' ▸ hs1'_rb) (hnot_bb (σ i₁) (σ i₂))
      · exact Or.inr ⟨by rw [hs1', Sym2.eq_swap], by rw [hs2', Sym2.eq_swap]⟩
    · rw [hs1] at h1; rw [hs2] at h2
      rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases Sym2.eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr ⟨hs1', hs2'⟩
      · exact absurd (hs1' ▸ hs1'_rb) (hnot_rr i₂ i₁)
      · exact absurd (hs1' ▸ hs1'_rb) (hnot_bb (σ i₂) (σ i₁))
      · exact Or.inl ⟨by rw [hs1', Sym2.eq_swap], by rw [hs2', Sym2.eq_swap]⟩
  refine ⟨i₁, i₂, hi12, hcr_rb, ?_⟩
  change f.apply M = _
  rw [htarget_decomp]
  rcases hpair_mem with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hM_eq : M = f.s₁ ::ₘ f.s₂ ::ₘ R_rem := by rw [hM_decomp, h1, h2]
    rw [hM_eq, (hval.apply_cons_cons R_rem).2]
    rcases hadded_pair with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩
    · rw [ha1, ha2]
    · rw [ha1, ha2, Multiset.cons_swap]
  · have hM_eq : M = f.s₁ ::ₘ f.s₂ ::ₘ R_rem := by
      rw [hM_decomp, Multiset.cons_swap, h1, h2]
    rw [hM_eq, (hval.apply_cons_cons R_rem).2]
    rcases hadded_pair with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩
    · rw [ha1, ha2]
    · rw [ha1, ha2, Multiset.cons_swap]

private def tspCycleOfPerm {n : ℕ} (lift : Fin n × Fin 3 → Plane)
    (σ : Equiv.Perm (Fin n)) (t : Fin (3 * n)) : Plane :=
  let q : Fin n := ⟨t.1 / 3, by omega⟩
  if t.1 % 3 = 0 then lift (q, 0)
  else if t.1 % 3 = 1 then lift (σ q, 1)
  else lift (q, 2)

private theorem injective_tspCycleOfPerm {n : ℕ}
    {lift : Fin n × Fin 3 → Plane} (hlift_inj : Function.Injective lift)
    (σ : Equiv.Perm (Fin n)) :
    Function.Injective (tspCycleOfPerm lift σ) := by
  intro t₁ t₂ heq
  dsimp only [tspCycleOfPerm] at heq
  split_ifs at heq with h10 h11 h20 h21 h20' h21'
  all_goals
    have hinj := Prod.mk.inj (hlift_inj heq)
    try { have := hinj.2; norm_num at this }
  · have hq : t₁.1 / 3 = t₂.1 / 3 := congrArg Fin.val hinj.1
    ext; omega
  · have hq : t₁.1 / 3 = t₂.1 / 3 := congrArg Fin.val (σ.injective hinj.1)
    ext; omega
  · have hq : t₁.1 / 3 = t₂.1 / 3 := congrArg Fin.val hinj.1
    ext; omega

private noncomputable def tspEdgesOfPerm {n : ℕ} (hn : 0 < n)
    (lift : Fin n × Fin 3 → Plane) (σ : Equiv.Perm (Fin n)) : Multiset (Sym2 Plane) :=
  (Finset.univ : Finset (Fin (3 * n))).val.map fun t : Fin (3 * n) ↦
    s(tspCycleOfPerm lift σ t,
      tspCycleOfPerm lift σ ⟨(t.1 + 1) % (3 * n), Nat.mod_lt _ (by omega)⟩)

private theorem isTSPTourOn_tspEdgesOfPerm {n : ℕ} (hn : 0 < n)
    {lift : Fin n × Fin 3 → Plane} (hlift_inj : Function.Injective lift)
    (σ : Equiv.Perm (Fin n)) :
    IsTSPTourOn (Finset.univ.image lift) (3 * n) (tspEdgesOfPerm hn lift σ) := by
  classical
  have hcard : (Finset.univ.image lift).card = 3 * n := by
    rw [Finset.card_image_of_injective _ hlift_inj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
    ring
  rw [isTSPTourOn_iff]
  refine ⟨hcard, by omega, tspCycleOfPerm lift σ,
    injective_tspCycleOfPerm hlift_inj σ, ?_, rfl⟩
  intro t
  dsimp [tspCycleOfPerm]
  split_ifs <;> exact Finset.mem_image_of_mem lift (Finset.mem_univ _)

private theorem tspEdgesOfPerm_decomp_swap {n : ℕ} (hn : 0 < n)
    (lift : Fin n × Fin 3 → Plane) (σ : Equiv.Perm (Fin n))
    {i j : Fin n} (hij : i < j) :
    ∃ R_other : Multiset (Sym2 Plane),
      tspEdgesOfPerm hn lift σ =
        s(lift (i, 0), lift (σ i, 1)) ::ₘ s(lift (j, 2), lift (σ j, 1)) ::ₘ
          s(lift (i, 2), lift (σ i, 1)) ::ₘ s(lift (j, 0), lift (σ j, 1)) ::ₘ R_other ∧
      tspEdgesOfPerm hn lift (σ * Equiv.swap i j) =
        s(lift (i, 2), lift (σ j, 1)) ::ₘ s(lift (j, 0), lift (σ i, 1)) ::ₘ
          s(lift (i, 0), lift (σ j, 1)) ::ₘ s(lift (j, 2), lift (σ i, 1)) ::ₘ R_other := by
  classical
  let e₀ : Fin (3 * n) → Sym2 Plane := fun t ↦
    s(tspCycleOfPerm lift σ t,
      tspCycleOfPerm lift σ ⟨(t.1 + 1) % (3 * n), Nat.mod_lt _ (by omega)⟩)
  let σ' := σ * Equiv.swap i j
  let e₁ : Fin (3 * n) → Sym2 Plane := fun t ↦
    s(tspCycleOfPerm lift σ' t,
      tspCycleOfPerm lift σ' ⟨(t.1 + 1) % (3 * n), Nat.mod_lt _ (by omega)⟩)
  let t1 : Fin (3 * n) := ⟨3 * i.1, by omega⟩
  let t2 : Fin (3 * n) := ⟨3 * j.1 + 1, by omega⟩
  let t3 : Fin (3 * n) := ⟨3 * i.1 + 1, by omega⟩
  let t4 : Fin (3 * n) := ⟨3 * j.1, by omega⟩
  have h12 : t1 ≠ t2 := by intro h; have := congrArg Fin.val h; simp [t1, t2] at this; omega
  have h13 : t1 ≠ t3 := by intro h; have := congrArg Fin.val h; simp [t1, t3] at this
  have h14 : t1 ≠ t4 := by intro h; have := congrArg Fin.val h; simp [t1, t4] at this; omega
  have h23 : t2 ≠ t3 := by intro h; have := congrArg Fin.val h; simp [t2, t3] at this; omega
  have h24 : t2 ≠ t4 := by intro h; have := congrArg Fin.val h; simp [t2, t4] at this
  have h34 : t3 ≠ t4 := by intro h; have := congrArg Fin.val h; simp [t3, t4] at this; omega
  let S4 := ((((Finset.univ : Finset (Fin (3 * n))).erase t1).erase t2).erase t3).erase t4
  have hval4 : (Finset.univ : Finset (Fin (3 * n))).val =
      t1 ::ₘ t2 ::ₘ t3 ::ₘ t4 ::ₘ S4.val := by
    have m1 : t1 ∈ (Finset.univ : Finset (Fin (3 * n))).val :=
      Finset.mem_val.mpr (Finset.mem_univ t1)
    have m2 : t2 ∈ ((Finset.univ : Finset (Fin (3 * n))).erase t1).val :=
      Finset.mem_val.mpr (Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ _⟩)
    have m3 : t3 ∈ (((Finset.univ : Finset (Fin (3 * n))).erase t1).erase t2).val :=
      Finset.mem_val.mpr
        (Finset.mem_erase.mpr ⟨h23.symm, Finset.mem_erase.mpr ⟨h13.symm, Finset.mem_univ _⟩⟩)
    have m4 : t4 ∈ ((((Finset.univ : Finset (Fin (3 * n))).erase t1).erase t2).erase t3).val :=
      Finset.mem_val.mpr (Finset.mem_erase.mpr ⟨h34.symm, Finset.mem_erase.mpr ⟨h24.symm,
        Finset.mem_erase.mpr ⟨h14.symm, Finset.mem_univ _⟩⟩⟩)
    calc (Finset.univ : Finset (Fin (3 * n))).val
        = t1 ::ₘ ((Finset.univ : Finset (Fin (3 * n))).erase t1).val :=
            (Multiset.cons_erase m1).symm
      _ = t1 ::ₘ t2 ::ₘ (((Finset.univ : Finset (Fin (3 * n))).erase t1).erase t2).val := by
            congr 1; exact (Multiset.cons_erase m2).symm
      _ = t1 ::ₘ t2 ::ₘ t3 ::ₘ
            ((((Finset.univ : Finset (Fin (3 * n))).erase t1).erase t2).erase t3).val := by
            congr 2; exact (Multiset.cons_erase m3).symm
      _ = t1 ::ₘ t2 ::ₘ t3 ::ₘ t4 ::ₘ S4.val := by
            dsimp [S4]; congr 3; exact (Multiset.cons_erase m4).symm
  have he_eval : ∀ τ : Equiv.Perm (Fin n),
      let eτ : Fin (3 * n) → Sym2 Plane := fun t ↦
        s(tspCycleOfPerm lift τ t,
          tspCycleOfPerm lift τ ⟨(t.1 + 1) % (3 * n), Nat.mod_lt _ (by omega)⟩)
      eτ t1 = s(lift (i, 0), lift (τ i, 1)) ∧
      eτ t2 = s(lift (j, 2), lift (τ j, 1)) ∧
      eτ t3 = s(lift (i, 2), lift (τ i, 1)) ∧
      eτ t4 = s(lift (j, 0), lift (τ j, 1)) := by
    intro τ eτ
    have mod1 : (3 * i.1 + 1) % (3 * n) = 3 * i.1 + 1 := Nat.mod_eq_of_lt (by omega)
    have mod2 : (3 * j.1 + 1 + 1) % (3 * n) = 3 * j.1 + 2 :=
      (congrArg (· % (3 * n)) (by ring : 3 * j.1 + 1 + 1 = 3 * j.1 + 2)).trans
        (Nat.mod_eq_of_lt (by omega))
    have mod3 : (3 * i.1 + 1 + 1) % (3 * n) = 3 * i.1 + 2 :=
      (congrArg (· % (3 * n)) (by ring : 3 * i.1 + 1 + 1 = 3 * i.1 + 2)).trans
        (Nat.mod_eq_of_lt (by omega))
    have mod4 : (3 * j.1 + 1) % (3 * n) = 3 * j.1 + 1 := Nat.mod_eq_of_lt (by omega)
    have qi0 : (⟨(3 * i.1) / 3, by omega⟩ : Fin n) = i := by ext; dsimp only; omega
    have qi1 : (⟨(3 * i.1 + 1) / 3, by omega⟩ : Fin n) = i := by ext; dsimp only; omega
    have qi2 : (⟨(3 * i.1 + 2) / 3, by omega⟩ : Fin n) = i := by ext; dsimp only; omega
    have qj0 : (⟨(3 * j.1) / 3, by omega⟩ : Fin n) = j := by ext; dsimp only; omega
    have qj1 : (⟨(3 * j.1 + 1) / 3, by omega⟩ : Fin n) = j := by ext; dsimp only; omega
    have qj2 : (⟨(3 * j.1 + 2) / 3, by omega⟩ : Fin n) = j := by ext; dsimp only; omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp [eτ, tspCycleOfPerm, t1]
      simp only [mod1, Nat.mul_mod_right, ↓reduceIte, qi0, qi1,
        show (3 * i.1 + 1) % 3 = 1 by omega, one_ne_zero]
    · dsimp [eτ, tspCycleOfPerm, t2]
      simp only [mod2, show (3 * j.1 + 1) % 3 = 1 by omega,
        show (3 * j.1 + 2) % 3 = 2 by omega, one_ne_zero,
        show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte, qj1, qj2]
      exact Sym2.eq_swap
    · dsimp [eτ, tspCycleOfPerm, t3]
      simp only [mod3, show (3 * i.1 + 1) % 3 = 1 by omega,
        show (3 * i.1 + 2) % 3 = 2 by omega, one_ne_zero,
        show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte, qi1, qi2]
      exact Sym2.eq_swap
    · dsimp [eτ, tspCycleOfPerm, t4]
      simp only [mod4, Nat.mul_mod_right, ↓reduceIte, qj0, qj1,
        show (3 * j.1 + 1) % 3 = 1 by omega, one_ne_zero]
  have hS4_eq : S4.val.map e₁ = S4.val.map e₀ := by
    refine Multiset.map_congr rfl fun t ht ↦ ?_
    have ht' : t ∈ S4 := Finset.mem_val.mp ht
    have ht4 : t ≠ t4 := (Finset.mem_erase.mp ht').1
    have ht3 : t ≠ t3 := (Finset.mem_erase.mp (Finset.mem_erase.mp ht').2).1
    have ht2 : t ≠ t2 :=
      (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp ht').2).2).1
    have ht1 : t ≠ t1 := (Finset.mem_erase.mp
      (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp ht').2).2).2).1
    have hpt_eq : ∀ s : Fin (3 * n),
        (s.1 % 3 = 1 → (⟨s.1 / 3, by omega⟩ : Fin n) ≠ i ∧
          (⟨s.1 / 3, by omega⟩ : Fin n) ≠ j) →
        tspCycleOfPerm lift σ' s = tspCycleOfPerm lift σ s := by
      intro s hs
      dsimp [tspCycleOfPerm, σ']
      by_cases hs0 : s.1 % 3 = 0
      · simp [hs0]
      · by_cases hs1 : s.1 % 3 = 1
        · rcases hs hs1 with ⟨hni, hnj⟩
          simp [hs1, Equiv.swap_apply_of_ne_of_ne hni hnj]
        · simp [hs0, hs1]
    have ht_ok : t.1 % 3 = 1 →
        (⟨t.1 / 3, by omega⟩ : Fin n) ≠ i ∧ (⟨t.1 / 3, by omega⟩ : Fin n) ≠ j := by
      intro hmod
      refine ⟨fun hi ↦ ht3 ?_, fun hj ↦ ht2 ?_⟩
      · have hq : t.1 / 3 = i.1 := congrArg Fin.val hi; ext; simp [t3]; omega
      · have hq : t.1 / 3 = j.1 := congrArg Fin.val hj; ext; simp [t2]; omega
    let t_next : Fin (3 * n) := ⟨(t.1 + 1) % (3 * n), Nat.mod_lt _ (by omega)⟩
    have hnext_ok : t_next.1 % 3 = 1 →
        (⟨t_next.1 / 3, by omega⟩ : Fin n) ≠ i ∧ (⟨t_next.1 / 3, by omega⟩ : Fin n) ≠ j := by
      intro hmod
      have ht_lt : t.1 + 1 < 3 * n := by
        by_contra hge
        have heq : t.1 + 1 = 3 * n := by omega
        have : t_next.1 = 0 := by simp [t_next, heq]
        omega
      have htn_val : t_next.1 = t.1 + 1 := Nat.mod_eq_of_lt ht_lt
      refine ⟨fun hi ↦ ht1 ?_, fun hj ↦ ht4 ?_⟩
      · have hq : (t.1 + 1) / 3 = i.1 := by rw [← htn_val]; exact congrArg Fin.val hi
        ext; simp [t1]; omega
      · have hq : (t.1 + 1) / 3 = j.1 := by rw [← htn_val]; exact congrArg Fin.val hj
        ext; simp [t4]; omega
    dsimp [e₁, e₀]
    rw [hpt_eq t ht_ok, hpt_eq t_next hnext_ok]
  rcases he_eval σ with ⟨he0_1, he0_2, he0_3, he0_4⟩
  rcases he_eval σ' with ⟨he1_1, he1_2, he1_3, he1_4⟩
  have hσ'_i : σ' i = σ j := by dsimp [σ']; rw [Equiv.swap_apply_left]
  have hσ'_j : σ' j = σ i := by dsimp [σ']; rw [Equiv.swap_apply_right]
  rw [hσ'_i] at he1_1 he1_3
  rw [hσ'_j] at he1_2 he1_4
  refine ⟨S4.val.map e₀, ?_, ?_⟩
  · dsimp [tspEdgesOfPerm]
    rw [hval4, Multiset.map_cons, Multiset.map_cons, Multiset.map_cons, Multiset.map_cons]
    exact congrArg₂ _ he0_1 (congrArg₂ _ he0_2 (congrArg₂ _ he0_3 (congrArg₂ _ he0_4 rfl)))
  · dsimp [tspEdgesOfPerm]
    rw [hval4, Multiset.map_cons, Multiset.map_cons, Multiset.map_cons, Multiset.map_cons]
    dsimp only [σ'] at he1_1 he1_2 he1_3 he1_4
    rw [hS4_eq, he1_1, he1_2, he1_3, he1_4]
    calc s(lift (i, 0), lift (σ j, 1)) ::ₘ s(lift (j, 2), lift (σ i, 1)) ::ₘ
          s(lift (i, 2), lift (σ j, 1)) ::ₘ s(lift (j, 0), lift (σ i, 1)) ::ₘ S4.val.map e₀
        = s(lift (i, 0), lift (σ j, 1)) ::ₘ s(lift (i, 2), lift (σ j, 1)) ::ₘ
            s(lift (j, 2), lift (σ i, 1)) ::ₘ s(lift (j, 0), lift (σ i, 1)) ::ₘ S4.val.map e₀ := by
            rw [Multiset.cons_swap (s(lift (j, 2), lift (σ i, 1)))
              (s(lift (i, 2), lift (σ j, 1)))]
      _ = s(lift (i, 2), lift (σ j, 1)) ::ₘ s(lift (i, 0), lift (σ j, 1)) ::ₘ
            s(lift (j, 0), lift (σ i, 1)) ::ₘ s(lift (j, 2), lift (σ i, 1)) ::ₘ S4.val.map e₀ := by
            rw [Multiset.cons_swap (s(lift (i, 0), lift (σ j, 1)))
                  (s(lift (i, 2), lift (σ j, 1))),
              Multiset.cons_swap (s(lift (j, 2), lift (σ i, 1)))
                  (s(lift (j, 0), lift (σ i, 1)))]
      _ = s(lift (i, 2), lift (σ j, 1)) ::ₘ s(lift (j, 0), lift (σ i, 1)) ::ₘ
            s(lift (i, 0), lift (σ j, 1)) ::ₘ s(lift (j, 2), lift (σ i, 1)) ::ₘ S4.val.map e₀ := by
            rw [Multiset.cons_swap (s(lift (i, 0), lift (σ j, 1)))
              (s(lift (j, 0), lift (σ i, 1)))]

/-- **Left Inequality of (3) in Theorem 2.1 (`main.tex:122, 150-161`)**:
`2 * D_RB(n) ≤ D_TSP(3 * n)` for every positive integer `n`. -/
theorem two_mul_D_RB_le_D_TSP {n : ℕ} (hn : 0 < n) : 2 * D_RB n ≤ D_TSP (3 * n) := by
  classical
  suffices hdiv : D_RB n ≤ D_TSP (3 * n) / 2 by omega
  refine D_RB_le_of_forall fun {P R B m} seq hRB _ hst ↦ ?_
  suffices h2m : 2 * m ≤ D_TSP (3 * n) by omega
  rcases isRedBlueMatchingOn_iff.mp (hst 0) with ⟨hdisj, hRcard, hBcard, _, _⟩
  let eR : Fin n ≃ R := (Fintype.equivFinOfCardEq (by simpa using hRcard)).symm
  let eB : Fin n ≃ B := (Fintype.equivFinOfCardEq (by simpa using hBcard)).symm
  let rPt : Fin n → Plane := fun q ↦ (eR q).1
  let bPt : Fin n → Plane := fun q ↦ (eB q).1
  have hr_inj : Function.Injective rPt := fun a b h ↦ eR.injective (Subtype.ext h)
  have hb_inj : Function.Injective bPt := fun a b h ↦ eB.injective (Subtype.ext h)
  have hr_mem : ∀ q, rPt q ∈ R := fun q ↦ (eR q).2
  have hb_mem : ∀ q, bPt q ∈ B := fun q ↦ (eB q).2
  have hr_P : ∀ q, rPt q ∈ P := fun q ↦ hRB ▸ Finset.mem_union_left B (hr_mem q)
  have hb_P : ∀ q, bPt q ∈ P := fun q ↦ hRB ▸ Finset.mem_union_right R (hb_mem q)
  have hr_surj : ∀ r ∈ R, ∃ q, rPt q = r := fun r hr ↦ ⟨eR.symm ⟨r, hr⟩, by simp [rPt]⟩
  have hb_surj : ∀ b ∈ B, ∃ q, bPt q = b := fun b hb ↦ ⟨eB.symm ⟨b, hb⟩, by simp [bPt]⟩
  obtain ⟨σ₀, hσ₀⟩ := exists_perm_of_isRedBlueMatchingOn hr_inj hb_inj hr_mem hb_mem
    hr_surj hb_surj (hst 0)
  have hσ_chain : ∀ k : ℕ, (hk : k ≤ m) →
      ∃ σseq : Fin (k + 1) → Equiv.Perm (Fin n),
        (∀ t : Fin (k + 1), seq.states ⟨t.1, by omega⟩ =
          (Finset.univ : Finset (Fin n)).val.map fun q ↦ s(rPt q, bPt (σseq t q))) ∧
        (∀ s : Fin k, ∃ i j : Fin n, i < j ∧
          SegmentsCross s(rPt i, bPt (σseq s.castSucc i)) s(rPt j, bPt (σseq s.castSucc j)) ∧
          σseq s.succ = σseq s.castSucc * Equiv.swap i j) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ ↦ σ₀, fun t ↦ ?_, fun s ↦ s.elim0⟩
      have ht0 : (⟨t.1, by omega⟩ : Fin (m + 1)) = 0 := by
        ext; have := t.2; simp
      rw [ht0, hσ₀]
    | succ k ih =>
      intro hk
      obtain ⟨σseq, hst_eq, hswaps⟩ := ih (Nat.le_of_succ_le hk)
      let i_m : Fin m := ⟨k, hk⟩
      have hstate_k : seq.states i_m.castSucc =
          ((Finset.univ : Finset (Fin n)).val.map
            fun q ↦ s(rPt q, bPt (σseq (Fin.last k) q))) := by
        have hraw := hst_eq (Fin.last k)
        have hidx : (⟨(Fin.last k).1, by omega⟩ : Fin (m + 1)) = i_m.castSucc := by
          ext; simp [i_m]
        rwa [hidx] at hraw
      have ha_k : (seq.flips i_m).Applicable P
          ((Finset.univ : Finset (Fin n)).val.map
            fun q ↦ s(rPt q, bPt (σseq (Fin.last k) q))) :=
        hstate_k ▸ seq.applicable i_m
      have hrb_next : IsRedBlueMatchingOn R B n
          ((seq.flips i_m).apply ((Finset.univ : Finset (Fin n)).val.map
            fun q ↦ s(rPt q, bPt (σseq (Fin.last k) q)))) := by
        rw [← hstate_k, ← seq.step_eq i_m]; exact hst i_m.succ
      obtain ⟨i₁, i₂, hi12, hcr_step, happly_eq⟩ :=
        rb_step_perm_swap hr_mem hb_mem hdisj (σseq (Fin.last k)) ha_k hrb_next
      let σ_next := σseq (Fin.last k) * Equiv.swap i₁ i₂
      refine ⟨Fin.snoc σseq σ_next, ?_, ?_⟩
      · intro t
        by_cases ht : t = Fin.last (k + 1)
        · subst ht
          simp only [Fin.val_last, Fin.snoc_last]
          have hsu : (⟨k + 1, by omega⟩ : Fin (m + 1)) = i_m.succ := rfl
          rw [hsu, seq.step_eq i_m, hstate_k, happly_eq]
        · obtain ⟨t₀, rfl⟩ := Fin.exists_castSucc_eq.mpr ht
          simp only [Fin.val_castSucc, Fin.snoc_castSucc]
          exact hst_eq t₀
      · intro s
        by_cases hs : s = Fin.last k
        · subst hs
          have hsu : (Fin.last k).succ = Fin.last (k + 1) := rfl
          simp only [hsu, Fin.snoc_last, Fin.snoc_castSucc]
          exact ⟨i₁, i₂, hi12, hcr_step, rfl⟩
        · obtain ⟨s₀, rfl⟩ := Fin.exists_castSucc_eq.mpr hs
          have hsu : s₀.castSucc.succ = (s₀.succ).castSucc := by ext; rfl
          simp only [hsu, Fin.snoc_castSucc]
          exact hswaps s₀
  obtain ⟨σseq, _, hswaps⟩ := hσ_chain m le_rfl
  let center : Fin n × Fin 3 → Plane := fun qd ↦
    if qd.2 = 1 then bPt qd.1 else rPt qd.1
  obtain ⟨ε, hε, _, hstab⟩ := exists_perturbation_radius_of_finite P
  obtain ⟨lift, hlift_inj, hlift_dist, hlift_gp⟩ := exists_generalPosition_lifts center hε
  let P' : Finset Plane := Finset.univ.image lift
  have hP'_gp : EuclideanSpace.InAffineGeneralPosition (P' : Set Plane) := by
    have hcoe : (P' : Set Plane) = Set.range lift := by simp [P']
    rwa [hcoe]
  have hP'_card : P'.card = 3 * n := by
    rw [Finset.card_image_of_injective _ hlift_inj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
    ring
  let N : Fin (m + 1) → Multiset (Sym2 Plane) := fun t ↦ tspEdgesOfPerm hn lift (σseq t)
  have hN_tsp : ∀ t : Fin (m + 1), IsTSPTourOn P' (3 * n) (N t) :=
    fun t ↦ isTSPTourOn_tspEdgesOfPerm hn hlift_inj (σseq t)
  have hstep_tsp : ∀ s : Fin m,
      ∃ (mid : Multiset (Sym2 Plane)) (f₁ f₂ : Flip),
        IsTSPTourOn P' (3 * n) mid ∧
        (f₁.Applicable P' (N s.castSucc) ∧ f₁.apply (N s.castSucc) = mid) ∧
        (f₂.Applicable P' mid ∧ f₂.apply mid = N s.succ) := by
    intro s
    obtain ⟨i, j, hij, hcr_ij, hσ_succ⟩ := hswaps s
    let σ := σseq s.castSucc
    obtain ⟨R_other, hpre4, hpost4⟩ := tspEdgesOfPerm_decomp_swap hn lift σ hij
    let f₁ : Flip :=
      ⟨s(lift (i, 0), lift (σ i, 1)), s(lift (j, 2), lift (σ j, 1)),
       s(lift (i, 0), lift (σ j, 1)), s(lift (j, 2), lift (σ i, 1))⟩
    let f₂ : Flip :=
      ⟨s(lift (i, 2), lift (σ i, 1)), s(lift (j, 0), lift (σ j, 1)),
       s(lift (i, 2), lift (σ j, 1)), s(lift (j, 0), lift (σ i, 1))⟩
    have hf₁_val : f₁.IsValidOn P' := by
      have hcr1 : SegmentsCross s(lift (i, 0), lift (σ i, 1)) s(lift (j, 2), lift (σ j, 1)) :=
        hstab (rPt i) (hr_P i) (rPt j) (hr_P j) (bPt (σ i)) (hb_P _) (bPt (σ j)) (hb_P _) hcr_ij
          _ _ _ _
          (by simpa [center] using hlift_dist (i, 0))
          (by simpa [center] using hlift_dist (j, 2))
          (by simpa [center] using hlift_dist (σ i, 1))
          (by simpa [center] using hlift_dist (σ j, 1))
      exact flip_isValidOn_iff.mpr
        ⟨lift (i, 0), Finset.mem_image_of_mem lift (Finset.mem_univ _),
         lift (j, 2), Finset.mem_image_of_mem lift (Finset.mem_univ _),
         lift (σ i, 1), Finset.mem_image_of_mem lift (Finset.mem_univ _),
         lift (σ j, 1), Finset.mem_image_of_mem lift (Finset.mem_univ _),
         hcr1, rfl, rfl, rfl, rfl⟩
    have hf₂_val : f₂.IsValidOn P' := by
      have hcr2 : SegmentsCross s(lift (i, 2), lift (σ i, 1)) s(lift (j, 0), lift (σ j, 1)) :=
        hstab (rPt i) (hr_P i) (rPt j) (hr_P j) (bPt (σ i)) (hb_P _) (bPt (σ j)) (hb_P _) hcr_ij
          _ _ _ _
          (by simpa [center] using hlift_dist (i, 2))
          (by simpa [center] using hlift_dist (j, 0))
          (by simpa [center] using hlift_dist (σ i, 1))
          (by simpa [center] using hlift_dist (σ j, 1))
      exact flip_isValidOn_iff.mpr
        ⟨lift (i, 2), Finset.mem_image_of_mem lift (Finset.mem_univ _),
         lift (j, 0), Finset.mem_image_of_mem lift (Finset.mem_univ _),
         lift (σ i, 1), Finset.mem_image_of_mem lift (Finset.mem_univ _),
         lift (σ j, 1), Finset.mem_image_of_mem lift (Finset.mem_univ _),
         hcr2, rfl, rfl, rfl, rfl⟩
    let mid : Multiset (Sym2 Plane) :=
      s(lift (i, 0), lift (σ j, 1)) ::ₘ s(lift (j, 2), lift (σ i, 1)) ::ₘ
        (s(lift (i, 2), lift (σ i, 1)) ::ₘ s(lift (j, 0), lift (σ j, 1)) ::ₘ R_other)
    have hcons1 := hf₁_val.apply_cons_cons
      (s(lift (i, 2), lift (σ i, 1)) ::ₘ s(lift (j, 0), lift (σ j, 1)) ::ₘ R_other)
    change f₁.Applicable P' _ ∧ f₁.apply _ = mid at hcons1
    rw [← hpre4] at hcons1
    have hmid_swap : mid =
        s(lift (i, 2), lift (σ i, 1)) ::ₘ s(lift (j, 0), lift (σ j, 1)) ::ₘ
          (s(lift (i, 0), lift (σ j, 1)) ::ₘ s(lift (j, 2), lift (σ i, 1)) ::ₘ R_other) := by
      dsimp [mid]
      calc s(lift (i, 0), lift (σ j, 1)) ::ₘ s(lift (j, 2), lift (σ i, 1)) ::ₘ
            s(lift (i, 2), lift (σ i, 1)) ::ₘ s(lift (j, 0), lift (σ j, 1)) ::ₘ R_other
          = s(lift (i, 0), lift (σ j, 1)) ::ₘ s(lift (i, 2), lift (σ i, 1)) ::ₘ
              s(lift (j, 2), lift (σ i, 1)) ::ₘ s(lift (j, 0), lift (σ j, 1)) ::ₘ R_other := by
              rw [Multiset.cons_swap (s(lift (j, 2), lift (σ i, 1)))
                (s(lift (i, 2), lift (σ i, 1)))]
        _ = s(lift (i, 2), lift (σ i, 1)) ::ₘ s(lift (i, 0), lift (σ j, 1)) ::ₘ
              s(lift (j, 0), lift (σ j, 1)) ::ₘ s(lift (j, 2), lift (σ i, 1)) ::ₘ R_other := by
              rw [Multiset.cons_swap (s(lift (i, 0), lift (σ j, 1)))
                    (s(lift (i, 2), lift (σ i, 1))),
                Multiset.cons_swap (s(lift (j, 2), lift (σ i, 1)))
                    (s(lift (j, 0), lift (σ j, 1)))]
        _ = s(lift (i, 2), lift (σ i, 1)) ::ₘ s(lift (j, 0), lift (σ j, 1)) ::ₘ
              s(lift (i, 0), lift (σ j, 1)) ::ₘ s(lift (j, 2), lift (σ i, 1)) ::ₘ R_other := by
              rw [Multiset.cons_swap (s(lift (i, 0), lift (σ j, 1)))
                (s(lift (j, 0), lift (σ j, 1)))]
    have hcons2 := hf₂_val.apply_cons_cons
      (s(lift (i, 0), lift (σ j, 1)) ::ₘ s(lift (j, 2), lift (σ i, 1)) ::ₘ R_other)
    change f₂.Applicable P' _ ∧ f₂.apply _ = _ at hcons2
    have hsucc_eq : N s.succ = tspEdgesOfPerm hn lift (σ * Equiv.swap i j) := by
      dsimp [N]; rw [hσ_succ]
    rw [← hmid_swap, ← hpost4, ← hsucc_eq] at hcons2
    have hmid_tsp : IsTSPTourOn P' (3 * n) mid := by
      have h2opt := isTSPTourOn_twoOpt_reverse hP'_card (by omega)
        (injective_tspCycleOfPerm hlift_inj σ)
        (fun k ↦ by
          dsimp [tspCycleOfPerm]
          split_ifs <;> exact Finset.mem_image_of_mem lift (Finset.mem_univ _))
        (u := 3 * i.1) (v := 3 * j.1 + 1) (by omega) (by omega)
      rcases h2opt with ⟨h2opt_pre, h2opt_tsp⟩
      change tspEdgesOfPerm hn lift σ = _ at h2opt_pre
      have qi0 : (⟨3 * i.1 / 3, by omega⟩ : Fin n) = i := by ext; dsimp only; omega
      have qi1 : (⟨(3 * i.1 + 1) / 3, by omega⟩ : Fin n) = i := by ext; dsimp only; omega
      have qj1 : (⟨(3 * j.1 + 1) / 3, by omega⟩ : Fin n) = j := by ext; dsimp only; omega
      have qj2 : (⟨(3 * j.1 + 1 + 1) / 3, by omega⟩ : Fin n) = j := by ext; dsimp only; omega
      have hcu : tspCycleOfPerm lift σ ⟨3 * i.1, by omega⟩ = lift (i, 0) := by
        dsimp [tspCycleOfPerm]
        simp only [Nat.mul_mod_right, ↓reduceIte, qi0]
      have hcu1 : tspCycleOfPerm lift σ ⟨3 * i.1 + 1, by omega⟩ = lift (σ i, 1) := by
        dsimp [tspCycleOfPerm]
        simp only [show (3 * i.1 + 1) % 3 = 1 by omega, one_ne_zero, ↓reduceIte, qi1]
      have hcv : tspCycleOfPerm lift σ ⟨3 * j.1 + 1, by omega⟩ = lift (σ j, 1) := by
        dsimp [tspCycleOfPerm]
        simp only [show (3 * j.1 + 1) % 3 = 1 by omega, one_ne_zero, ↓reduceIte, qj1]
      have hcv1 : tspCycleOfPerm lift σ ⟨3 * j.1 + 1 + 1, by omega⟩ = lift (j, 2) := by
        dsimp [tspCycleOfPerm]
        simp only [show (3 * j.1 + 1 + 1) % 3 = 2 by omega,
          show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ↓reduceIte, qj2]
      rw [hcu, hcu1, hcv, hcv1, Sym2.eq_swap (a := lift (σ j, 1))] at h2opt_pre
      rw [hcu, hcu1, hcv, hcv1, Sym2.eq_swap (a := lift (σ i, 1))] at h2opt_tsp
      have hR_eq :=
        (Multiset.cons_inj_right _).mp ((Multiset.cons_inj_right _).mp (hpre4.symm.trans h2opt_pre))
      dsimp [mid]
      rwa [hR_eq]
    exact ⟨mid, f₁, f₂, hmid_tsp, hcons1, hcons2⟩
  choose N_mid f₁ f₂ hmid_tsp hf₁ hf₂ using hstep_tsp
  exact le_D_TSP (doubleFlipSequence N N_mid f₁ f₂ hf₁ hf₂) hP'_gp
    (doubleFlipSequence_states_mem hN_tsp hmid_tsp)

/-! ### Main Theorem 2.1 (`thm:reduction`), Introduction Corollaries, and Non-Vacuity Witness -/

/-- **Theorem 2.1 (`thm:reduction`, `main.tex:116-124`)**: for every positive integer `n`,
* `D_MM(n) = D_G(n)`,
* `2 * D_MM(n) ≤ D_RB(2 * n) ≤ D_MM(2 * n)`, and
* `2 * D_RB(n) ≤ D_TSP(3 * n) ≤ D_MM(3 * n)`. -/
theorem thm_reduction {n : ℕ} (hn : 0 < n) :
    D_MM n = D_G n ∧
      (2 * D_MM n ≤ D_RB (2 * n) ∧ D_RB (2 * n) ≤ D_MM (2 * n)) ∧
      (2 * D_RB n ≤ D_TSP (3 * n) ∧ D_TSP (3 * n) ≤ D_MM (3 * n)) :=
  ⟨D_MM_eq_D_G n,
   ⟨two_mul_D_MM_le_D_RB n, D_RB_le_D_MM (2 * n)⟩,
   ⟨two_mul_D_RB_le_D_TSP hn, D_TSP_le_D_MM (3 * n)⟩⟩

/-- **Introduction Red-Blue Sandwich (`main.tex:67`)**: `D_MM(n) ≤ D_RB(2 * n) ≤ D_MM(2 * n)`
for every `n : ℕ`. -/
theorem D_MM_le_D_RB_two_mul (n : ℕ) :
    D_MM n ≤ D_RB (2 * n) ∧ D_RB (2 * n) ≤ D_MM (2 * n) :=
  ⟨(Nat.le_mul_of_pos_left _ two_pos).trans (two_mul_D_MM_le_D_RB n), D_RB_le_D_MM (2 * n)⟩

/-- **Introduction TSP Sandwich (`main.tex:65`)**: `D_MM(n) ≤ D_TSP(6 * n) ≤ D_MM(6 * n)`
for every positive integer `n`. -/
theorem D_MM_le_D_TSP_six_mul {n : ℕ} (hn : 0 < n) :
    D_MM n ≤ D_TSP (6 * n) ∧ D_TSP (6 * n) ≤ D_MM (6 * n) := by
  have h1 : 2 * D_MM n ≤ D_RB (2 * n) := two_mul_D_MM_le_D_RB n
  have h2 : 2 * D_RB (2 * n) ≤ D_TSP (3 * (2 * n)) := two_mul_D_RB_le_D_TSP (by omega)
  have h6 : 3 * (2 * n) = 6 * n := by ring
  rw [h6] at h2
  exact ⟨by omega, D_TSP_le_D_MM (6 * n)⟩

/-- Concrete non-vacuity lower bound on the unit square: `1 ≤ D_MM 2` (hence `2 ≤ D_RB 4` and
`4 ≤ D_TSP 12` via `thm_reduction`). -/
theorem one_le_D_MM_two : 1 ≤ D_MM 2 := by
  classical
  let p₁ : Plane := pt2 0 0
  let p₂ : Plane := pt2 1 0
  let p₃ : Plane := pt2 1 1
  let p₄ : Plane := pt2 0 1
  let P : Finset Plane := {p₁, p₂, p₃, p₄}
  have hp12 : p₁ ≠ p₂ := fun h ↦ by have := congrArg (fun q ↦ q 0) h; norm_num [p₁, p₂] at this
  have hp13 : p₁ ≠ p₃ := fun h ↦ by have := congrArg (fun q ↦ q 0) h; norm_num [p₁, p₃] at this
  have hp14 : p₁ ≠ p₄ := fun h ↦ by have := congrArg (fun q ↦ q 1) h; norm_num [p₁, p₄] at this
  have hp23 : p₂ ≠ p₃ := fun h ↦ by have := congrArg (fun q ↦ q 1) h; norm_num [p₂, p₃] at this
  have hp24 : p₂ ≠ p₄ := fun h ↦ by have := congrArg (fun q ↦ q 0) h; norm_num [p₂, p₄] at this
  have hp34 : p₃ ≠ p₄ := fun h ↦ by have := congrArg (fun q ↦ q 0) h; norm_num [p₃, p₄] at this
  have hPcard : P.card = 4 := by
    dsimp [P]
    rw [Finset.card_insert_of_notMem (by simp [hp12, hp13, hp14]),
      Finset.card_insert_of_notMem (by simp [hp23, hp24]),
      Finset.card_pair hp34]
  have hgp : EuclideanSpace.InAffineGeneralPosition (P : Set Plane) := by
    rw [inAffineGeneralPosition_fin_two_iff_cross2D_ne_zero]
    intro a ha b hb c hc hab hac hbc
    simp only [P, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb hc
    rcases ha with rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl <;>
      rcases hc with rfl | rfl | rfl | rfl
    all_goals
      first
      | contradiction
      | (simp only [p₁, p₂, p₃, p₄, sub_pt2, cross2D_pt2]; norm_num)
  have hcr : SegmentsCross s(p₁, p₃) s(p₂, p₄) := by
    rw [segmentsCross_iff_cross2D]
    simp only [p₁, p₂, p₃, p₄, sub_pt2, cross2D_pt2]
    norm_num
  let f : Flip := ⟨s(p₁, p₃), s(p₂, p₄), s(p₁, p₄), s(p₂, p₃)⟩
  let M₀ : Multiset (Sym2 Plane) := s(p₁, p₃) ::ₘ s(p₂, p₄) ::ₘ 0
  let M₁ : Multiset (Sym2 Plane) := s(p₁, p₄) ::ₘ s(p₂, p₃) ::ₘ 0
  have hf_val : f.IsValidOn P :=
    flip_isValidOn_iff.mpr ⟨p₁, by simp [P], p₂, by simp [P], p₃, by simp [P], p₄, by simp [P],
      hcr, rfl, rfl, rfl, rfl⟩
  have hcons := hf_val.apply_cons_cons 0
  let seq : FlipSequence P 1 :=
    { states := ![M₀, M₁]
      flips := fun _ ↦ f
      applicable := fun i ↦ by fin_cases i; exact hcons.1
      step_eq := fun i ↦ by fin_cases i; exact hcons.2.symm }
  refine le_D_MM seq hgp fun k ↦ ?_
  have hmm0 : IsMonochromaticMatchingOn P 2 M₀ := by
    refine isMonochromaticMatchingOn_iff.mpr ⟨isMultigraphOn_iff.mpr ⟨by simp [M₀], ?_⟩,
      hPcard, ?_⟩
    · intro s hs
      simp only [M₀, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hs
      rcases hs with rfl | rfl
      · exact validSeg_mk_iff.mpr ⟨hp13, by simp [P], by simp [P]⟩
      · exact validSeg_mk_iff.mpr ⟨hp24, by simp [P], by simp [P]⟩
    · intro v hv
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hv
      dsimp [M₀]
      rw [vertexDegree_cons, ← Multiset.cons_zero, vertexDegree_cons, vertexDegree_zero]
      simp only [Sym2.mem_iff]
      rcases hv with rfl | rfl | rfl | rfl <;>
        simp [hp12, hp12.symm, hp13, hp13.symm, hp14, hp14.symm, hp23, hp23.symm,
          hp24, hp24.symm, hp34, hp34.symm]
  fin_cases k
  · exact hmm0
  · change IsMonochromaticMatchingOn P 2 (seq.states 1)
    have hst1 : seq.states 1 = f.apply M₀ := seq.step_eq 0
    rw [hst1, isMonochromaticMatchingOn_iff]
    rcases isMonochromaticMatchingOn_iff.mp hmm0 with ⟨hmg0, _, hdeg0⟩
    rcases isMultigraphOn_iff.mp hmg0 with ⟨hc0, hv0⟩
    exact ⟨isMultigraphOn_iff.mpr ⟨hcons.1.card_apply.trans hc0, hcons.1.validSeg_apply hv0⟩,
      hPcard, fun v hv ↦ (hcons.1.vertexDegree_apply v).trans (hdeg0 v hv)⟩

end Papers.arxiv_2210_12036
