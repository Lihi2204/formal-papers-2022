module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Araujo, Kareem Benaissa, Richard Bi,
   Sean English, Shengan Wu, Pai Zheng, "Rainbow Connection for Complete Multipartite Graphs",
   arXiv:2210.12291, https://arxiv.org/abs/2210.12291, DOI:
   https://doi.org/10.2140/involve.2025.18.755. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.EdgeColoring.RainbowConnectivity
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite

/-!
# Part-Size Increment Preservation for Rainbow $2$-Connection Number $2$

This module formalizes Theorem 4.1 from Section 4 of Igor Araujo, Kareem Benaissa, Richard Bi,
Sean English, Shengan Wu, and Pai Zheng, *Rainbow Connection for Complete Multipartite Graphs*
(`arXiv:2210.12291`):

- **Part-size increment preservation**
  (`rainbowKConnectionNumber_completeMultipartiteGraph_add_one_add_one`): if $t \ge 3$ and
  $\mathrm{rc}_2(K_{n_1, n_2, \dots, n_t}) = 2$, then incrementing the first two part sizes yields
  $\mathrm{rc}_2(K_{n_1 + 1, n_2 + 1, n_3, \dots, n_t}) = 2$.

## Main declarations

- `Papers.arxiv_2210_12291.rainbowKConnectionNumber_completeMultipartiteGraph_add_one_add_one`

## Source correspondence

Corresponds to Theorem 4.1 (`main.tex`, lines 522–538).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_12291

open SimpleGraph

/-! ### Short Rainbow Path Witnesses and Homomorphism Transport -/

private lemma cmpAdj {ι : Type*} {V : ι → Type*} {u v : Σ i, V i} (h : u.1 ≠ v.1) :
    (completeMultipartiteGraph V).Adj u v := h

private lemma walk_copy_witness {V α : Type*} {G : SimpleGraph V} {c : G.EdgeLabeling α}
    {u v u' v' : V} (hu : u = u') (hv : v = v')
    (h : ∃ P : Fin 2 → G.Walk u v, Function.Injective P ∧ (∀ r, (P r).IsPath) ∧
      (∀ r, (P r).IsRainbow c) ∧ Pairwise fun r s ↦ (P r).InternallyDisjoint (P s)) :
    ∃ P : Fin 2 → G.Walk u' v', Function.Injective P ∧ (∀ r, (P r).IsPath) ∧
      (∀ r, (P r).IsRainbow c) ∧ Pairwise fun r s ↦ (P r).InternallyDisjoint (P s) := by
  subst hu; subst hv; exact h

private lemma twoStepPairWitness {V : Type*} {G : SimpleGraph V} {c₀ : Sym2 V → Fin 2}
    {u v w₀ w₁ : V} (huv : u ≠ v) (hw : w₀ ≠ w₁)
    (h0a : G.Adj u w₀) (h0b : G.Adj w₀ v) (h1a : G.Adj u w₁) (h1b : G.Adj w₁ v)
    (hrb0 : c₀ s(u, w₀) ≠ c₀ s(w₀, v)) (hrb1 : c₀ s(u, w₁) ≠ c₀ s(w₁, v)) :
    ∃ P : Fin 2 → G.Walk u v, Function.Injective P ∧ (∀ t, (P t).IsPath) ∧
      (∀ t, (P t).IsRainbow (EdgeLabeling.ofSym2 G c₀)) ∧
      Pairwise fun s t ↦ (P s).InternallyDisjoint (P t) := by
  let P : Fin 2 → G.Walk u v := fun t ↦
    if t.val = 0 then Walk.twoStep h0a h0b else Walk.twoStep h1a h1b
  let S : Fin 2 → Set V := fun t ↦ if t.val = 0 then {w₀} else {w₁}
  obtain ⟨hinj, hdisj⟩ := Walk.injective_and_pairwise_internallyDisjoint_of_sets (P := P) (S := S)
    (fun t ↦ by fin_cases t <;> simp [P, S])
    (fun t x hx ↦ by
      fin_cases t
      · have hx' : x = w₀ := by simpa [S] using hx
        subst hx'; exact ⟨h0a.ne.symm, h0b.ne⟩
      · have hx' : x = w₁ := by simpa [S] using hx
        subst hx'; exact ⟨h1a.ne.symm, h1b.ne⟩)
    (fun t x hx ↦ by
      fin_cases t
      · have hx' : x = u ∨ x = w₀ ∨ x = v := by simpa [P] using hx
        rcases hx' with rfl | rfl | rfl <;> simp [S]
      · have hx' : x = u ∨ x = w₁ ∨ x = v := by simpa [P] using hx
        rcases hx' with rfl | rfl | rfl <;> simp [S])
    (fun s t hst ↦ by
      fin_cases s <;> fin_cases t
      · exact (hst rfl).elim
      · simpa [Function.onFun, S] using hw
      · simpa [Function.onFun, S] using hw.symm
      · exact (hst rfl).elim)
  refine ⟨P, hinj, fun t ↦ ?_, fun t ↦ ?_, hdisj⟩
  · fin_cases t <;> simp [P, huv]
  · fin_cases t <;> simp [P, Walk.isRainbow_twoStep, EdgeLabeling.ofSym2_apply, hrb0, hrb1]

private def flipFin2 (x : Fin 2) : Fin 2 := ⟨1 - x.val, by omega⟩

private lemma flipFin2_ne (x : Fin 2) : flipFin2 x ≠ x := fun h ↦ by
  have hv := congrArg Fin.val h; simp only [flipFin2] at hv; have := x.isLt; omega

private def addOneTwo {t : ℕ} (n : Fin t → ℕ) : Fin t → ℕ :=
  fun i ↦ n i + if i.val = 0 ∨ i.val = 1 then 1 else 0

private abbrev PartVert {t : ℕ} (n : Fin t → ℕ) := Σ i : Fin t, Fin (n i)

private def embPos {t : ℕ} (n : Fin t → ℕ) (u : PartVert n) : PartVert (addOneTwo n) :=
  ⟨u.1, Fin.castLE (Nat.le_add_right _ _) u.2⟩

private lemma embPos_injective {t : ℕ} (n : Fin t → ℕ) : Function.Injective (embPos n) := by
  intro ⟨iu, xu⟩ ⟨iv, xv⟩ h
  obtain ⟨rfl, hval⟩ := Sigma.mk.inj_iff.mp h
  have hle := Nat.le_add_right (n iu) (if iu.val = 0 ∨ iu.val = 1 then 1 else 0)
  have hcast : Fin.castLE hle xu = Fin.castLE hle xv := eq_of_heq hval
  exact Sigma.mk.inj_iff.mpr ⟨rfl, heq_of_eq (Fin.castLE_injective hle hcast)⟩

private def embPosHom {t : ℕ} (n : Fin t → ℕ) :
    completeMultipartiteGraph (fun i ↦ Fin (n i)) →g
      completeMultipartiteGraph (fun i ↦ Fin (addOneTwo n i)) where
  toFun := embPos n
  map_rel' := id

private lemma sym2_endpoints_not_mem_edges_of_isPath_of_length_ne_one
    {V : Type*} {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) (hlen : p.length ≠ 1) : s(u, v) ∉ p.edges := by
  cases p with
  | nil => simp
  | @cons _ w _ hadj q =>
    simp only [Walk.edges_cons, List.mem_cons, Sym2.eq_iff, not_or]
    refine ⟨⟨fun ⟨_, hw⟩ ↦ ?_, fun ⟨hu, _⟩ ↦ hadj.ne hu⟩, ?_⟩
    · subst hw
      rcases eq_or_ne q.length 0 with hq0 | hq0
      · exact hlen (by simp [hq0])
      · have hnd := hp.support_nodup
        cases q with
        | nil => simp at hq0
        | cons _ _ => simp at hnd
    · intro hmem
      have hstart : u ∈ q.support := Walk.fst_mem_support_of_mem_edges q hmem
      have hnd := hp.support_nodup
      simp [hstart] at hnd

private lemma exists_hom_paths {t : ℕ} (n : Fin t → ℕ)
    {c₀' : Sym2 (PartVert n) → Fin 2} {c₀ : Sym2 (PartVert (addOneTwo n)) → Fin 2}
    (hc' : (completeMultipartiteGraph (fun i ↦ Fin (n i))).IsRainbowKConnectedColoring 2
      (EdgeLabeling.ofSym2 _ c₀'))
    {p₀ q₀ : PartVert n} (hpq : p₀ ≠ q₀) {x y : PartVert (addOneTwo n)}
    (f : completeMultipartiteGraph (fun i ↦ Fin (n i)) →g
      completeMultipartiteGraph (fun i ↦ Fin (addOneTwo n i)))
    (hf_inj : Function.Injective f) (hfp : f p₀ = x) (hfq : f q₀ = y)
    (hc_f : ∀ u v : PartVert n, (completeMultipartiteGraph (fun i ↦ Fin (n i))).Adj u v →
      s(u, v) ≠ s(p₀, q₀) → c₀ s(f u, f v) = c₀' s(u, v)) :
    ∃ P : Fin 2 →
        (completeMultipartiteGraph (fun i ↦ Fin (addOneTwo n i))).Walk x y,
      Function.Injective P ∧ (∀ r, (P r).IsPath) ∧
      (∀ r, (P r).IsRainbow (EdgeLabeling.ofSym2 _ c₀)) ∧
      Pairwise fun r s ↦ (P r).InternallyDisjoint (P s) := by
  let G := completeMultipartiteGraph (fun i ↦ Fin (n i))
  let G' := completeMultipartiteGraph (fun i ↦ Fin (addOneTwo n i))
  obtain ⟨P₀, hinj₀, hpath₀, hrb₀, hdisj₀⟩ := hc' hpq
  refine walk_copy_witness hfp hfq ⟨fun r ↦ (P₀ r).map f,
    (Walk.map_injective_of_injective hf_inj p₀ q₀).comp hinj₀,
    fun r ↦ (Walk.isPath_map_iff_of_injective hf_inj).mpr (hpath₀ r),
    fun r ↦ ?_,
    fun r s hrs ↦ (hdisj₀ hrs).map_of_injective hf_inj⟩
  rcases eq_or_ne (P₀ r).length 1 with hlen | hlen
  · cases hq : P₀ r with
    | nil => simp [hq] at hlen
    | @cons _ w _ hadj rest =>
      cases rest with
      | nil =>
        dsimp only
        rw [hq]
        exact Walk.isRainbow_toWalk (f.map_adj hadj) _
      | cons _ _ => simp [hq] at hlen
  · have hnot_mem : s(p₀, q₀) ∉ (P₀ r).edges :=
      sym2_endpoints_not_mem_edges_of_isPath_of_length_ne_one (hpath₀ r) hlen
    dsimp only
    rw [Walk.isRainbow_iff, Walk.edgeList_map, List.map_map]
    have hcongr : List.map ((EdgeLabeling.ofSym2 G' c₀) ∘ f.mapEdgeSet) (P₀ r).edgeList =
        List.map (EdgeLabeling.ofSym2 G c₀') (P₀ r).edgeList := by
      refine List.map_congr_left fun e he ↦ ?_
      have he_edges : e.1 ∈ (P₀ r).edges := Walk.mem_edgeList_iff.mp he
      obtain ⟨e₁, he₁⟩ := e
      induction e₁ using Sym2.ind with
      | _ u v =>
        have hne_pq : s(u, v) ≠ s(p₀, q₀) := fun h ↦ hnot_mem (h ▸ he_edges)
        have hadj_uv : G.Adj u v := G.mem_edgeSet.mp he₁
        change c₀ s(f u, f v) = c₀' s(u, v)
        exact hc_f u v hadj_uv hne_pq
    rw [hcongr]
    exact Walk.isRainbow_iff.mp (hrb₀ r)

private def projPos {t : ℕ} (n : Fin t → ℕ) (p_def : PartVert n)
    (v : PartVert (addOneTwo n)) : PartVert n :=
  if hv : v.2.val < n v.1 then ⟨v.1, ⟨v.2.val, hv⟩⟩ else p_def

private lemma projPos_embPos {t : ℕ} (n : Fin t → ℕ) (p_def : PartVert n) (u : PartVert n) :
    projPos n p_def (embPos n u) = u := by
  rcases u with ⟨iu, xu⟩
  dsimp only [projPos]
  split_ifs with h
  · exact Sigma.mk.inj_iff.mpr ⟨rfl, heq_of_eq (Fin.ext rfl)⟩
  · exact (h xu.isLt).elim

private def posVert0 {t : ℕ} (ht : 3 ≤ t) (n : Fin t → ℕ) : PartVert (addOneTwo n) :=
  ⟨⟨0, by omega⟩, ⟨n ⟨0, by omega⟩, by simp [addOneTwo]⟩⟩

private def posVert1 {t : ℕ} (ht : 3 ≤ t) (n : Fin t → ℕ) : PartVert (addOneTwo n) :=
  ⟨⟨1, by omega⟩, ⟨n ⟨1, by omega⟩, by simp [addOneTwo]⟩⟩

private lemma embPos_projPos_of_ne {t : ℕ} (ht : 3 ≤ t) (n : Fin t → ℕ) (p_def : PartVert n)
    {v : PartVert (addOneTwo n)} (hv1 : v ≠ posVert0 ht n) (hv2 : v ≠ posVert1 ht n) :
    embPos n (projPos n p_def v) = v := by
  have ht0 : 0 < t := by omega
  have ht1 : 1 < t := by omega
  rcases v with ⟨iv, xv⟩
  have hlt : xv.val < n iv := by
    have hlt' : xv.val < n iv + if iv.val = 0 ∨ iv.val = 1 then 1 else 0 := xv.isLt
    by_cases h0 : iv = ⟨0, ht0⟩
    · subst h0
      have hlt0 : xv.val < n ⟨0, ht0⟩ + 1 := hlt'
      have hne0 : xv.val ≠ n ⟨0, ht0⟩ := fun hval ↦
        hv1 (Sigma.mk.inj_iff.mpr ⟨rfl, heq_of_eq (Fin.ext hval)⟩)
      omega
    · by_cases h1 : iv = ⟨1, ht1⟩
      · subst h1
        have hlt1 : xv.val < n ⟨1, ht1⟩ + 1 := hlt'
        have hne1 : xv.val ≠ n ⟨1, ht1⟩ := fun hval ↦
          hv2 (Sigma.mk.inj_iff.mpr ⟨rfl, heq_of_eq (Fin.ext hval)⟩)
        omega
      · have h0v : iv.val ≠ 0 := fun h ↦ h0 (Fin.ext h)
        have h1v : iv.val ≠ 1 := fun h ↦ h1 (Fin.ext h)
        simp only [h0v, h1v, or_self, ↓reduceIte, add_zero] at hlt'
        exact hlt'
  have hp : projPos n p_def ⟨iv, xv⟩ = ⟨iv, ⟨xv.val, hlt⟩⟩ := by simp [projPos, hlt]
  rw [hp]
  exact Sigma.mk.inj_iff.mpr ⟨rfl, heq_of_eq (Fin.ext rfl)⟩

/-! ### Twin-Extension Coloring and Rainbow `2`-Connectivity -/

private lemma pair_symm_iff {α : Type*} (u v x y : α) :
    ((u = x ∧ v = y) ∨ (u = y ∧ v = x)) ↔ ((v = x ∧ u = y) ∨ (v = y ∧ u = x)) := by
  tauto

private def thm41OrdColor {t : ℕ} (ht : 3 ≤ t) (n : Fin t → ℕ)
    (p₁' p₂' : PartVert n) (c₀' : Sym2 (PartVert n) → Fin 2)
    (u v : PartVert (addOneTwo n)) : Fin 2 :=
  let a₁ := posVert0 ht n
  let a₂ := posVert1 ht n
  let a₁' := embPos n p₁'
  let a₂' := embPos n p₂'
  let γ₀ : Fin 2 := c₀' s(p₁', p₂')
  let γ₁ : Fin 2 := flipFin2 γ₀
  if (u = a₁ ∧ v = a₂) ∨ (u = a₂ ∧ v = a₁) then γ₀
  else if (u = a₁ ∧ v = a₂') ∨ (u = a₂' ∧ v = a₁) then γ₁
  else if (u = a₁' ∧ v = a₂) ∨ (u = a₂ ∧ v = a₁') then γ₁
  else if u = a₁ ∨ v = a₁ then
    c₀' s(p₁', projPos n p₁' (if u = a₁ then v else u))
  else if u = a₂ ∨ v = a₂ then
    c₀' s(p₂', projPos n p₁' (if u = a₂ then v else u))
  else c₀' s(projPos n p₁' u, projPos n p₁' v)

private lemma thm41OrdColor_symm {t : ℕ} (ht : 3 ≤ t) (n : Fin t → ℕ)
    (p₁' p₂' : PartVert n) (c₀' : Sym2 (PartVert n) → Fin 2)
    (u v : PartVert (addOneTwo n)) :
    thm41OrdColor ht n p₁' p₂' c₀' u v = thm41OrdColor ht n p₁' p₂' c₀' v u := by
  dsimp only [thm41OrdColor]
  set a₁ := posVert0 ht n
  set a₂ := posVert1 ht n
  set a₁' := embPos n p₁'
  set a₂' := embPos n p₂'
  simp only [pair_symm_iff u v a₁ a₂, pair_symm_iff u v a₁ a₂', pair_symm_iff u v a₁' a₂,
    @or_comm (u = a₁) (v = a₁), @or_comm (u = a₂) (v = a₂)]
  split_ifs with h1 h2 h3 h4 h4u h4v h5 h5u h5v <;> simp_all [Sym2.eq_swap]

private def thm41Coloring {t : ℕ} (ht : 3 ≤ t) (n : Fin t → ℕ)
    (p₁' p₂' : PartVert n) (c₀' : Sym2 (PartVert n) → Fin 2) :
    Sym2 (PartVert (addOneTwo n)) → Fin 2 :=
  Sym2.lift ⟨thm41OrdColor ht n p₁' p₂' c₀', thm41OrdColor_symm ht n p₁' p₂' c₀'⟩

private lemma hasRainbowKConnectedColoring_add_one_add_one_of_templates {t : ℕ} (ht : 3 ≤ t)
    (n : Fin t → ℕ) {c₀' : Sym2 (PartVert n) → Fin 2}
    (hc' : (completeMultipartiteGraph (fun i ↦ Fin (n i))).IsRainbowKConnectedColoring 2
      (EdgeLabeling.ofSym2 _ c₀'))
    (p₁' p₂' : PartVert n) (hp12 : p₁'.1 ≠ p₂'.1)
    (hp1_ne1 : p₁'.1 ≠ ⟨1, by omega⟩) (hp2_ne0 : p₂'.1 ≠ ⟨0, by omega⟩)
    (hp1_adj : ∀ z : PartVert n, z.1 ≠ p₁'.1 → z.1 ≠ ⟨0, by omega⟩)
    (hp2_adj : ∀ z : PartVert n, z.1 ≠ p₂'.1 → z.1 ≠ ⟨1, by omega⟩) :
    (completeMultipartiteGraph (fun i ↦ Fin (addOneTwo n i))).HasRainbowKConnectedColoring 2 2 := by
  let G := completeMultipartiteGraph (fun i ↦ Fin (n i))
  let G' := completeMultipartiteGraph (fun i ↦ Fin (addOneTwo n i))
  let c₀ := thm41Coloring ht n p₁' p₂' c₀'
  let c := EdgeLabeling.ofSym2 G' c₀
  let i₀ : Fin t := ⟨0, by omega⟩
  let i₁ : Fin t := ⟨1, by omega⟩
  let a₁ : PartVert (addOneTwo n) := posVert0 ht n
  let a₂ : PartVert (addOneTwo n) := posVert1 ht n
  let a₁' : PartVert (addOneTwo n) := embPos n p₁'
  let a₂' : PartVert (addOneTwo n) := embPos n p₂'
  let γ₀ : Fin 2 := c₀' s(p₁', p₂')
  let γ₁ : Fin 2 := flipFin2 γ₀
  have hi01 : i₀ ≠ i₁ := fun h ↦ by have := congrArg Fin.val h; simp [i₀, i₁] at this
  have hγ : γ₀ ≠ γ₁ := (flipFin2_ne γ₀).symm
  have hp12_ne : p₁' ≠ p₂' := fun h ↦ hp12 (congrArg Sigma.fst h)
  have hemb_ne_a1 : ∀ u : PartVert n, embPos n u ≠ a₁ := fun ⟨iu, xu⟩ h ↦ by
    have hi : iu = i₀ := congrArg Sigma.fst h
    subst hi
    exact absurd (congrArg (fun z ↦ z.2.val) h : xu.val = n i₀) (ne_of_lt xu.isLt)
  have hemb_ne_a2 : ∀ u : PartVert n, embPos n u ≠ a₂ := fun ⟨iu, xu⟩ h ↦ by
    have hi : iu = i₁ := congrArg Sigma.fst h
    subst hi
    exact absurd (congrArg (fun z ↦ z.2.val) h : xu.val = n i₁) (ne_of_lt xu.isLt)
  have ha1_a2 : a₁ ≠ a₂ := fun h ↦ hi01 (congrArg Sigma.fst h)
  have ha1_a1' : a₁ ≠ a₁' := (hemb_ne_a1 p₁').symm
  have ha1_a2' : a₁ ≠ a₂' := (hemb_ne_a1 p₂').symm
  have ha2_a1' : a₂ ≠ a₁' := (hemb_ne_a2 p₁').symm
  have ha2_a2' : a₂ ≠ a₂' := (hemb_ne_a2 p₂').symm
  have ha1'_a2' : a₁' ≠ a₂' := fun h ↦ hp12_ne (embPos_injective n h)
  have hc_a1_a2 : c₀ s(a₁, a₂) = γ₀ := by
    change thm41OrdColor ht n p₁' p₂' c₀' a₁ a₂ = γ₀
    dsimp only [thm41OrdColor]
    exact ite_eq_left_iff.mpr fun h ↦ (h (Or.inl ⟨rfl, rfl⟩)).elim
  have hc_a1_a2' : c₀ s(a₁, a₂') = γ₁ := by
    change thm41OrdColor ht n p₁' p₂' c₀' a₁ a₂' = γ₁
    dsimp only [thm41OrdColor]
    have hneg1 : ¬ ((a₁ = posVert0 ht n ∧ a₂' = posVert1 ht n) ∨
        (a₁ = posVert1 ht n ∧ a₂' = posVert0 ht n)) := by
      rintro (⟨_, h⟩ | ⟨h, _⟩)
      · exact ha2_a2' h.symm
      · exact ha1_a2 h
    rw [ite_eq_right_iff.mpr hneg1.elim]
    exact ite_eq_left_iff.mpr fun h ↦ (h (Or.inl ⟨rfl, rfl⟩)).elim
  have hc_a1'_a2 : c₀ s(a₁', a₂) = γ₁ := by
    change thm41OrdColor ht n p₁' p₂' c₀' a₁' a₂ = γ₁
    dsimp only [thm41OrdColor]
    have hneg1 : ¬ ((a₁' = posVert0 ht n ∧ a₂ = posVert1 ht n) ∨
        (a₁' = posVert1 ht n ∧ a₂ = posVert0 ht n)) := by
      rintro (⟨h, _⟩ | ⟨h, _⟩)
      · exact ha1_a1' h.symm
      · exact ha2_a1' h.symm
    have hneg2 : ¬ ((a₁' = posVert0 ht n ∧ a₂ = embPos n p₂') ∨
        (a₁' = embPos n p₂' ∧ a₂ = posVert0 ht n)) := by
      rintro (⟨h, _⟩ | ⟨h, _⟩)
      · exact ha1_a1' h.symm
      · exact ha1'_a2' h
    rw [ite_eq_right_iff.mpr hneg1.elim, ite_eq_right_iff.mpr hneg2.elim]
    exact ite_eq_left_iff.mpr fun h ↦ (h (Or.inl ⟨rfl, rfl⟩)).elim
  have hc_emb : ∀ u v : PartVert n, c₀ s(embPos n u, embPos n v) = c₀' s(u, v) := fun u v ↦ by
    change thm41OrdColor ht n p₁' p₂' c₀' (embPos n u) (embPos n v) = c₀' s(u, v)
    dsimp only [thm41OrdColor]
    simp [show embPos n u ≠ posVert0 ht n from hemb_ne_a1 u,
      show embPos n u ≠ posVert1 ht n from hemb_ne_a2 u,
      show embPos n v ≠ posVert0 ht n from hemb_ne_a1 v,
      show embPos n v ≠ posVert1 ht n from hemb_ne_a2 v, projPos_embPos]
  have hc_a1_emb : ∀ v₀ : PartVert n, v₀ ≠ p₂' → c₀ s(a₁, embPos n v₀) = c₀' s(p₁', v₀) := by
    intro v₀ hv₀
    change thm41OrdColor ht n p₁' p₂' c₀' a₁ (embPos n v₀) = c₀' s(p₁', v₀)
    dsimp only [thm41OrdColor]
    simp [a₁, show embPos n v₀ ≠ posVert0 ht n from hemb_ne_a1 v₀,
      show embPos n v₀ ≠ posVert1 ht n from hemb_ne_a2 v₀,
      show embPos n v₀ ≠ embPos n p₂' from fun h ↦ hv₀ (embPos_injective n h),
      show a₁ ≠ posVert1 ht n from ha1_a2,
      show a₁ ≠ embPos n p₁' from ha1_a1', projPos_embPos]
  have hc_a2_emb : ∀ v₀ : PartVert n, v₀ ≠ p₁' → c₀ s(a₂, embPos n v₀) = c₀' s(p₂', v₀) := by
    intro v₀ hv₀
    change thm41OrdColor ht n p₁' p₂' c₀' a₂ (embPos n v₀) = c₀' s(p₂', v₀)
    dsimp only [thm41OrdColor]
    simp [a₂, show embPos n v₀ ≠ posVert0 ht n from hemb_ne_a1 v₀,
      show embPos n v₀ ≠ posVert1 ht n from hemb_ne_a2 v₀,
      show embPos n v₀ ≠ embPos n p₁' from fun h ↦ hv₀ (embPos_injective n h),
      show a₂ ≠ posVert0 ht n from ha1_a2.symm,
      show a₂ ≠ embPos n p₂' from ha2_a2', projPos_embPos]
  let hom₁ : G →g G' :=
    { toFun := fun z ↦ if z = p₁' then a₁ else embPos n z
      map_rel' := fun {u v} huv ↦ by
        change (if u = p₁' then a₁ else embPos n u).1 ≠ (if v = p₁' then a₁ else embPos n v).1
        by_cases hu : u = p₁' <;> by_cases hv : v = p₁' <;> simp only [hu, hv, ↓reduceIte]
        · exact (huv (congrArg Sigma.fst (hu.trans hv.symm))).elim
        · exact (hp1_adj v (hu ▸ huv).symm).symm
        · exact hp1_adj u (hv ▸ huv)
        · exact huv }
  have hhom₁_inj : Function.Injective hom₁ := fun x y hxy ↦ by
    change (if x = p₁' then a₁ else embPos n x) = (if y = p₁' then a₁ else embPos n y) at hxy
    by_cases hx : x = p₁' <;> by_cases hy : y = p₁' <;> simp only [hx, hy, ↓reduceIte] at hxy
    · exact hx.trans hy.symm
    · exact (hemb_ne_a1 y hxy.symm).elim
    · exact (hemb_ne_a1 x hxy).elim
    · exact embPos_injective n hxy
  let hom₂ : G →g G' :=
    { toFun := fun z ↦ if z = p₂' then a₂ else embPos n z
      map_rel' := fun {u v} huv ↦ by
        change (if u = p₂' then a₂ else embPos n u).1 ≠ (if v = p₂' then a₂ else embPos n v).1
        by_cases hu : u = p₂' <;> by_cases hv : v = p₂' <;> simp only [hu, hv, ↓reduceIte]
        · exact (huv (congrArg Sigma.fst (hu.trans hv.symm))).elim
        · exact (hp2_adj v (hu ▸ huv).symm).symm
        · exact hp2_adj u (hv ▸ huv)
        · exact huv }
  have hhom₂_inj : Function.Injective hom₂ := fun x y hxy ↦ by
    change (if x = p₂' then a₂ else embPos n x) = (if y = p₂' then a₂ else embPos n y) at hxy
    by_cases hx : x = p₂' <;> by_cases hy : y = p₂' <;> simp only [hx, hy, ↓reduceIte] at hxy
    · exact hx.trans hy.symm
    · exact (hemb_ne_a2 y hxy.symm).elim
    · exact (hemb_ne_a2 x hxy).elim
    · exact embPos_injective n hxy
  let hom₁₂ : G →g G' :=
    { toFun := fun z ↦ if z = p₁' then a₁ else if z = p₂' then a₂ else embPos n z
      map_rel' := fun {u v} huv ↦ by
        have hne : u ≠ v := fun h ↦ huv (congrArg Sigma.fst h)
        change (if u = p₁' then a₁ else if u = p₂' then a₂ else embPos n u).1 ≠
          (if v = p₁' then a₁ else if v = p₂' then a₂ else embPos n v).1
        by_cases hu1 : u = p₁'
        · have hv1 : v ≠ p₁' := fun h ↦ hne (hu1.trans h.symm)
          by_cases hv2 : v = p₂' <;> simp only [hu1, hv1, hv2, hp12_ne.symm, ↓reduceIte]
          · exact hi01
          · exact (hp1_adj v (hu1 ▸ huv).symm).symm
        · by_cases hu2 : u = p₂'
          · have hv2 : v ≠ p₂' := fun h ↦ hne (hu2.trans h.symm)
            by_cases hv1 : v = p₁' <;> simp only [hu2, hv1, hv2, hp12_ne.symm, ↓reduceIte]
            · exact hi01.symm
            · exact (hp2_adj v (hu2 ▸ huv).symm).symm
          · simp only [hu1, hu2, ↓reduceIte]
            by_cases hv1 : v = p₁'
            · simp only [hv1, ↓reduceIte]
              exact hp1_adj u (hv1 ▸ huv)
            · by_cases hv2 : v = p₂' <;> simp only [hv1, hv2, hp12_ne.symm, ↓reduceIte]
              · exact hp2_adj u (hv2 ▸ huv)
              · exact huv }
  have hhom₁₂_inj : Function.Injective hom₁₂ := fun x y hxy ↦ by
    change (if x = p₁' then a₁ else if x = p₂' then a₂ else embPos n x) =
      (if y = p₁' then a₁ else if y = p₂' then a₂ else embPos n y) at hxy
    by_cases hx1 : x = p₁'
    · by_cases hy1 : y = p₁'
      · exact hx1.trans hy1.symm
      · by_cases hy2 : y = p₂' <;> simp only [hx1, hy1, hy2, hp12_ne.symm, ↓reduceIte] at hxy
        · exact (ha1_a2 hxy).elim
        · exact (hemb_ne_a1 y hxy.symm).elim
    · by_cases hx2 : x = p₂'
      · by_cases hy1 : y = p₁'
        · simp only [hx2, hy1, hp12_ne.symm, ↓reduceIte] at hxy
          exact (ha1_a2 hxy.symm).elim
        · by_cases hy2 : y = p₂'
          · exact hx2.trans hy2.symm
          · simp only [hx2, hy1, hy2, hp12_ne.symm, ↓reduceIte] at hxy
            exact (hemb_ne_a2 y hxy.symm).elim
      · by_cases hy1 : y = p₁'
        · simp only [hx1, hx2, hy1, ↓reduceIte] at hxy
          exact (hemb_ne_a1 x hxy).elim
        · by_cases hy2 : y = p₂' <;> simp only [hx1, hx2, hy1, hy2, hp12_ne.symm, ↓reduceIte] at hxy
          · exact (hemb_ne_a2 x hxy).elim
          · exact embPos_injective n hxy
  have hhom₁₂_col : ∀ u v : PartVert n, G.Adj u v → c₀ s(hom₁₂ u, hom₁₂ v) = c₀' s(u, v) := by
    intro u v hadj
    have huv : u ≠ v := hadj.ne
    change c₀ s(if u = p₁' then a₁ else if u = p₂' then a₂ else embPos n u,
      if v = p₁' then a₁ else if v = p₂' then a₂ else embPos n v) = c₀' s(u, v)
    by_cases hu1 : u = p₁'
    · have hv1 : v ≠ p₁' := fun h ↦ huv (hu1.trans h.symm)
      by_cases hv2 : v = p₂' <;> simp only [hu1, hv1, hv2, hp12_ne.symm, ↓reduceIte]
      · exact hc_a1_a2
      · exact hc_a1_emb v hv2
    · by_cases hu2 : u = p₂'
      · have hv2 : v ≠ p₂' := fun h ↦ huv (hu2.trans h.symm)
        by_cases hv1 : v = p₁' <;> simp only [hu2, hv1, hv2, hp12_ne.symm, ↓reduceIte]
        · rw [Sym2.eq_swap, hc_a1_a2, Sym2.eq_swap]
        · exact hc_a2_emb v hv1
      · simp only [hu1, hu2, ↓reduceIte]
        by_cases hv1 : v = p₁'
        · simp only [hv1, ↓reduceIte]
          rw [Sym2.eq_swap, hc_a1_emb u hu2, Sym2.eq_swap]
        · by_cases hv2 : v = p₂' <;> simp only [hv1, hv2, hp12_ne.symm, ↓reduceIte]
          · rw [Sym2.eq_swap, hc_a2_emb u hu1, Sym2.eq_swap]
          · exact hc_emb u v
  let inv₁₂ : PartVert (addOneTwo n) → PartVert n :=
    fun z ↦ if z = a₁ then p₁' else if z = a₂ then p₂' else projPos n p₁' z
  have hhom₁₂_inv : ∀ {z : PartVert (addOneTwo n)}, z ≠ a₁' → z ≠ a₂' →
      hom₁₂ (inv₁₂ z) = z := by
    intro z hz1' hz2'
    by_cases hz1 : z = a₁
    · subst hz1
      have hinv : inv₁₂ a₁ = p₁' := by simp [inv₁₂]
      rw [hinv]
      exact ite_eq_left_iff.mpr fun h ↦ (h rfl).elim
    · by_cases hz2 : z = a₂
      · subst hz2
        have hinv : inv₁₂ a₂ = p₂' := by simp [inv₁₂, ha1_a2.symm]
        rw [hinv]
        change (if p₂' = p₁' then a₁ else if p₂' = p₂' then a₂ else embPos n p₂') = a₂
        simp [hp12_ne.symm]
      · have hinv : inv₁₂ z = projPos n p₁' z := by simp [inv₁₂, hz1, hz2]
        have hemb_z := embPos_projPos_of_ne ht n p₁' hz1 hz2
        have hp_ne1 : projPos n p₁' z ≠ p₁' := fun h ↦ hz1' (hemb_z.symm.trans (congrArg _ h))
        have hp_ne2 : projPos n p₁' z ≠ p₂' := fun h ↦ hz2' (hemb_z.symm.trans (congrArg _ h))
        rw [hinv]
        change (if projPos n p₁' z = p₁' then a₁
          else if projPos n p₁' z = p₂' then a₂ else embPos n (projPos n p₁' z)) = z
        simp [hp_ne1, hp_ne2, hemb_z]
  have hcase1 : ∀ {u v : PartVert (addOneTwo n)}, u ≠ a₁ → u ≠ a₂ → v ≠ a₁ → v ≠ a₂ → u ≠ v →
      ∃ P : Fin 2 → G'.Walk u v, Function.Injective P ∧ (∀ r, (P r).IsPath) ∧
        (∀ r, (P r).IsRainbow c) ∧ Pairwise fun r s ↦ (P r).InternallyDisjoint (P s) := by
    intro u v hu1 hu2 hv1 hv2 huv
    have hu_eq := embPos_projPos_of_ne ht n p₁' hu1 hu2
    have hv_eq := embPos_projPos_of_ne ht n p₁' hv1 hv2
    exact exists_hom_paths n hc'
      (fun h ↦ huv (hu_eq.symm.trans ((congrArg (embPos n) h).trans hv_eq)))
      (embPosHom n) (embPos_injective n) hu_eq hv_eq (fun x y _ _ ↦ hc_emb x y)
  have hcase2 : ∀ {u v : PartVert (addOneTwo n)}, u ≠ a₁' → u ≠ a₂' → v ≠ a₁' → v ≠ a₂' → u ≠ v →
      ∃ P : Fin 2 → G'.Walk u v, Function.Injective P ∧ (∀ r, (P r).IsPath) ∧
        (∀ r, (P r).IsRainbow c) ∧ Pairwise fun r s ↦ (P r).InternallyDisjoint (P s) := by
    intro u v hu1' hu2' hv1' hv2' huv
    have hu_eq := hhom₁₂_inv hu1' hu2'
    have hv_eq := hhom₁₂_inv hv1' hv2'
    exact exists_hom_paths n hc'
      (fun h ↦ huv (hu_eq.symm.trans ((congrArg hom₁₂ h).trans hv_eq)))
      hom₁₂ hhom₁₂_inj hu_eq hv_eq (fun x y hadj _ ↦ hhom₁₂_col x y hadj)
  have h_a1_a2' := exists_hom_paths (c₀ := c₀) n hc' hp12_ne hom₁ hhom₁_inj
    (ite_eq_left_iff.mpr fun h ↦ (h rfl).elim)
    (ite_eq_right_iff.mpr hp12_ne.symm.elim)
    (fun x y hadj hne ↦ by
      have hxy : x ≠ y := hadj.ne
      change c₀ s(if x = p₁' then a₁ else embPos n x,
        if y = p₁' then a₁ else embPos n y) = c₀' s(x, y)
      by_cases hx : x = p₁' <;> by_cases hy : y = p₁' <;> simp only [hx, hy, ↓reduceIte]
      · exact (hxy (hx.trans hy.symm)).elim
      · subst hx; exact hc_a1_emb y fun hy2 ↦ hne (by simp [hy2])
      · subst hy
        rw [Sym2.eq_swap, hc_a1_emb x fun hx2 ↦ hne (by simp [hx2, Sym2.eq_swap]), Sym2.eq_swap]
      · exact hc_emb x y)
  have h_a2_a1' := exists_hom_paths (c₀ := c₀) n hc' hp12_ne.symm hom₂ hhom₂_inj
    (ite_eq_left_iff.mpr fun h ↦ (h rfl).elim)
    (ite_eq_right_iff.mpr hp12_ne.elim)
    (fun x y hadj hne ↦ by
      have hxy : x ≠ y := hadj.ne
      change c₀ s(if x = p₂' then a₂ else embPos n x,
        if y = p₂' then a₂ else embPos n y) = c₀' s(x, y)
      by_cases hx : x = p₂' <;> by_cases hy : y = p₂' <;> simp only [hx, hy, ↓reduceIte]
      · exact (hxy (hx.trans hy.symm)).elim
      · subst hx; exact hc_a2_emb y fun hy1 ↦ hne (by simp [hy1])
      · subst hy
        rw [Sym2.eq_swap, hc_a2_emb x fun hx1 ↦ hne (by simp [hx1, Sym2.eq_swap]), Sym2.eq_swap]
      · exact hc_emb x y)
  have h_a1_a1' := twoStepPairWitness (c₀ := c₀) ha1_a1' ha2_a2'
    (cmpAdj hi01) (cmpAdj hp1_ne1.symm) (cmpAdj hp2_ne0.symm) (cmpAdj hp12.symm)
    (by rw [hc_a1_a2, Sym2.eq_swap, hc_a1'_a2]; exact hγ)
    (by rw [hc_a1_a2', Sym2.eq_swap, hc_emb p₁' p₂']; exact hγ.symm)
  have h_a2_a2' := twoStepPairWitness (c₀ := c₀) ha2_a2' ha1_a1'
    (cmpAdj hi01.symm) (cmpAdj hp2_ne0.symm) (cmpAdj hp1_ne1.symm) (cmpAdj hp12)
    (by rw [Sym2.eq_swap, hc_a1_a2, hc_a1_a2']; exact hγ)
    (by rw [Sym2.eq_swap, hc_a1'_a2, hc_emb p₁' p₂']; exact hγ.symm)
  refine ⟨c, fun u v huv ↦ ?_⟩
  by_cases hu1 : u = a₁
  · subst hu1
    by_cases hv1' : v = a₁'
    · subst hv1'; exact h_a1_a1'
    · by_cases hv2' : v = a₂'
      · subst hv2'; exact h_a1_a2'
      · exact hcase2 ha1_a1' ha1_a2' hv1' hv2' huv
  · by_cases hu2 : u = a₂
    · subst hu2
      by_cases hv1' : v = a₁'
      · subst hv1'; exact h_a2_a1'
      · by_cases hv2' : v = a₂'
        · subst hv2'; exact h_a2_a2'
        · exact hcase2 ha2_a1' ha2_a2' hv1' hv2' huv
    · by_cases hv1 : v = a₁
      · subst hv1
        by_cases hu1' : u = a₁'
        · subst hu1'; exact exists_injective_isPath_isRainbow_internallyDisjoint_symm h_a1_a1'
        · by_cases hu2' : u = a₂'
          · subst hu2'; exact exists_injective_isPath_isRainbow_internallyDisjoint_symm h_a1_a2'
          · exact hcase2 hu1' hu2' ha1_a1' ha1_a2' huv
      · by_cases hv2 : v = a₂
        · subst hv2
          by_cases hu1' : u = a₁'
          · subst hu1'; exact exists_injective_isPath_isRainbow_internallyDisjoint_symm h_a2_a1'
          · by_cases hu2' : u = a₂'
            · subst hu2'; exact exists_injective_isPath_isRainbow_internallyDisjoint_symm h_a2_a2'
            · exact hcase2 hu1' hu2' ha2_a1' ha2_a2' huv
        · exact hcase1 hu1 hu2 hv1 hv2 huv

/-- If `t ≥ 3` and the complete `t`-partite graph $K_{n_1, \dots, n_t}$ satisfies
$\mathrm{rc}_2(K_{n_1, \dots, n_t}) = 2$, then incrementing the first two part sizes yields
$\mathrm{rc}_2(K_{n_1 + 1, n_2 + 1, n_3, \dots, n_t}) = 2$. -/
theorem rainbowKConnectionNumber_completeMultipartiteGraph_add_one_add_one {t : ℕ} (ht : 3 ≤ t)
    (n : Fin t → ℕ)
    (hrc : (completeMultipartiteGraph (fun i : Fin t ↦ Fin (n i))).rainbowKConnectionNumber 2 =
      2) :
    (completeMultipartiteGraph
      (fun i : Fin t ↦
        Fin (n i + if i.val = 0 ∨ i.val = 1 then 1 else 0))).rainbowKConnectionNumber 2 =
      2 := by
  let G := completeMultipartiteGraph (fun i : Fin t ↦ Fin (n i))
  let G' := completeMultipartiteGraph (fun i : Fin t ↦ Fin (addOneTwo n i))
  have hnt' : Nontrivial (PartVert (addOneTwo n)) :=
    ⟨⟨posVert0 ht n, posVert1 ht n, fun h ↦ by
      have := congrArg (fun z ↦ z.1.val) h; simp [posVert0, posVert1] at this⟩⟩
  refine le_antisymm ?_ (two_le_rainbowKConnectionNumber (G := G') (by decide))
  have hhas : G.HasRainbowKConnectedColoring 2 2 := rainbowKConnectionNumber_le_iff.mp hrc.le
  obtain ⟨c₀', hc'⟩ := (hasRainbowKConnectedColoring_iff_exists_sym2 (by decide : 0 < 2)).mp hhas
  have hnt : Nontrivial (PartVert n) := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    have h0 := rainbowKConnectionNumber_of_subsingleton G 2
    rw [hrc] at h0
    exact absurd h0 (by decide)
  obtain ⟨x₀, y₀, hx₀y₀⟩ : ∃ x y : PartVert n, x.1 ≠ y.1 := by
    obtain ⟨u, v, huv⟩ := exists_pair_ne (PartVert n)
    obtain ⟨P, _, _, _, _⟩ := hc' huv
    cases hP : P 0 with
    | nil => exact (huv rfl).elim
    | @cons _ w _ hadj _ => exact ⟨u, w, hadj⟩
  let i₀ : Fin t := ⟨0, by omega⟩
  let i₁ : Fin t := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := fun h ↦ by have := congrArg Fin.val h; simp [i₀, i₁] at this
  have h_templates : ∃ p₁' p₂' : PartVert n, p₁'.1 ≠ p₂'.1 ∧ p₁'.1 ≠ i₁ ∧ p₂'.1 ≠ i₀ ∧
      (∀ z : PartVert n, z.1 ≠ p₁'.1 → z.1 ≠ i₀) ∧
      (∀ z : PartVert n, z.1 ≠ p₂'.1 → z.1 ≠ i₁) := by
    by_cases hn0 : 1 ≤ n i₀ <;> by_cases hn1 : 1 ≤ n i₁
    · exact ⟨⟨i₀, ⟨0, hn0⟩⟩, ⟨i₁, ⟨0, hn1⟩⟩, hi01, hi01, hi01.symm, fun _ h ↦ h, fun _ h ↦ h⟩
    · have hz1 : ∀ z : PartVert n, z.1 ≠ i₁ := fun ⟨iz, xz⟩ h ↦ by
        subst h; exact absurd xz.isLt (by omega)
      by_cases hx0 : x₀.1 = i₀
      · have hy0 : y₀.1 ≠ i₀ := fun h ↦ hx₀y₀ (hx0.trans h.symm)
        exact ⟨⟨i₀, ⟨0, hn0⟩⟩, y₀, hy0.symm, hi01, hy0, fun _ h ↦ h, fun z _ ↦ hz1 z⟩
      · exact ⟨⟨i₀, ⟨0, hn0⟩⟩, x₀, Ne.symm hx0, hi01, hx0, fun _ h ↦ h, fun z _ ↦ hz1 z⟩
    · have hz0 : ∀ z : PartVert n, z.1 ≠ i₀ := fun ⟨iz, xz⟩ h ↦ by
        subst h; exact absurd xz.isLt (by omega)
      by_cases hx1 : x₀.1 = i₁
      · have hy1 : y₀.1 ≠ i₁ := fun h ↦ hx₀y₀ (hx1.trans h.symm)
        exact ⟨y₀, ⟨i₁, ⟨0, hn1⟩⟩, hy1, hy1, hi01.symm, fun z _ ↦ hz0 z, fun _ h ↦ h⟩
      · exact ⟨x₀, ⟨i₁, ⟨0, hn1⟩⟩, hx1, hx1, hi01.symm, fun z _ ↦ hz0 z, fun _ h ↦ h⟩
    · have hz0 : ∀ z : PartVert n, z.1 ≠ i₀ := fun ⟨iz, xz⟩ h ↦ by
        subst h; exact absurd xz.isLt (by omega)
      have hz1 : ∀ z : PartVert n, z.1 ≠ i₁ := fun ⟨iz, xz⟩ h ↦ by
        subst h; exact absurd xz.isLt (by omega)
      exact ⟨x₀, y₀, hx₀y₀, hz1 x₀, hz0 y₀, fun z _ ↦ hz0 z, fun z _ ↦ hz1 z⟩
  obtain ⟨p₁', p₂', hp12, hp1_ne1, hp2_ne0, hp1_adj, hp2_adj⟩ := h_templates
  exact (hasRainbowKConnectedColoring_add_one_add_one_of_templates ht n hc' p₁' p₂'
    hp12 hp1_ne1 hp2_ne0 hp1_adj hp2_adj).rainbowKConnectionNumber_le

end Papers.arxiv_2210_12291
