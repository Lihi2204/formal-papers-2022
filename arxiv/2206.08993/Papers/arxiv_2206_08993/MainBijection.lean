module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianping Pan, Tianyi Yu, "A Bijection
   Between K-Kohnert Diagrams and Reverse Set-Valued Tableaux", arXiv:2206.08993,
   https://arxiv.org/abs/2206.08993, DOI: https://doi.org/10.37236/11434. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_08993.RecursiveDescription
public import Papers.arxiv_2206_08993.Maps

/-!
# Main Bijection Between $K$-Kohnert Diagrams and Reverse Set-Valued Tableaux

This module proves the main results of Jianping Pan and Tianyi Yu, *A bijection between $K$-Kohnert
diagrams and reverse set-valued tableaux* (`arXiv:2206.08993`,
`main.tex`).

## Main declarations

- `psiMapOpt_eq_some_of_mem_kKohnertDiagrams`, `psiMap_mem_image_rsvtOfComp`, `weight_psiMap`,
  `excess_psiMap`: Lemma `\label{L: Psi well-defined}` — for every $D \in \mathrm{KKD}(\alpha)$,
  $\Psi_\alpha(D)$ is defined, lies in $\mathrm{RSVT}(\alpha)$, and preserves weight and excess.
- `phiMapOpt_eq_some_of_mem_image_rsvtOfComp`, `phiMap_mem_kKohnertDiagrams`, `weight_phiMap`,
  `excess_phiMap`: Lemma `\label{L: Phi well-defined}` — for every $T \in \mathrm{RSVT}(\alpha)$,
  $\Phi_\alpha(T)$ is defined, lies in $\mathrm{KKD}(\alpha)$, and preserves weight and excess.
- `phiMap_psiMap`, `psiMap_phiMap`, `psiMap_ofDiagram_eq_self`, `phiMap_ofDiagram_eq_self`,
  `kKohnertDiagramsEquivRsvtOfComp`, `kKohnertDiagramsEquivRsvt`: Theorem `\label{T: Main}` —
  $\Psi_\alpha$ and $\Phi_\alpha$ are mutually inverse, weight- and excess-preserving bijections
  between $\mathrm{KKD}(\alpha)$ and $\mathrm{RSVT}(\alpha)$ restricting to the identity on
  $\mathrm{KD}(\alpha) = \mathrm{RSSYT}(\alpha)$.
- `kKohnertPolynomial_eq_lascouxPolynomial`: Ross–Yong conjecture (`\label{Main conjecture}`,
  Conjecture 1.1) — $\mathfrak{L}^{(\beta)}_\alpha = \sum_{D \in \mathrm{KKD}(\alpha)}
  \beta^{\ex(D)} x^{\wt(D)}$.
- `witness_zero_two_one_bijection`, `kKohnertDiagrams_ne_image_rsvtOfComp_zero_two_one`: concrete
  bijection and non-equality witnesses on $\alpha = (0, 2, 1)$ (`\label{eg_021k}`, Examples 2.12,
  3.2, and 3.5).

## Source correspondence

Complete coverage of Section 1 (`\label{Main conjecture}`, lines 120–209),
Section 3 worked examples (Examples 3.2 and 3.5, lines 825–955), and Subsections 7.1–7.3
(`\label{L: Psi well-defined}`, proof of `\label{T: Main}` and
Corollary, lines 3165–3606) of `main.tex` inside
`namespace Papers.arxiv_2206_08993`.

## Formalization Notes

None (minor variable typos in proof prose on lines 3558 and 3581 do not affect any theorem
statement).
-/

@[expose] public section

namespace Papers.arxiv_2206_08993

open KeyPolynomial

/-! ### Existence of Iterated $\sharp$ and $\flat$ Sequences -/

section IteratedExistence

variable {n : ℕ}

private lemma kohnert_mem_kohnertDiagrams_of_mem_kKohnertDiagrams_aux (M : ℕ) :
    ∀ (α : Fin n → ℕ), (∀ i : Fin n, α i ≤ M) →
      ∀ {D : DiagramPair n}, D ∈ kKohnertDiagrams α → D.kohnert ∈ kohnertDiagrams α := by
  induction M with
  | zero =>
    intro α hM D hD
    have hα0 : α = 0 := funext fun i ↦ Nat.eq_zero_of_le_zero (hM i)
    have hα_anti : Antitone α := by rw [hα0]; exact fun _ _ _ ↦ le_rfl
    rw [kKohnertDiagrams_of_antitone hα_anti, Finset.mem_singleton] at hD
    rw [hD, keyDiagramPair_kohnert, kohnertDiagrams_of_antitone hα_anti, Finset.mem_singleton]
  | succ m ih =>
    intro α hM D hD
    rw [mem_kKohnertDiagrams_iff_peel] at hD
    rw [mem_kohnertDiagrams_iff_peel]
    have hcol0 : diagramColSet D.kohnert 0 = D.colZeroKohnert := rfl
    rw [hcol0]
    refine ⟨hD.1, ih _ (peelComp_compMaxBelow_le_of_le_succ hM hD.1) hD.2.2⟩

private lemma kohnert_mem_kohnertDiagrams_of_mem_kKohnertDiagrams {α : Fin n → ℕ}
    {D : DiagramPair n} (hD : D ∈ kKohnertDiagrams α) : D.kohnert ∈ kohnertDiagrams α :=
  kohnert_mem_kohnertDiagrams_of_mem_kKohnertDiagrams_aux (Finset.univ.sup α) α
    (fun i ↦ Finset.le_sup (f := α) (Finset.mem_univ i)) hD

private lemma sharpList_exists_of_card_lt {α : Fin n → ℕ} :
    ∀ (gs : List (Fin n)) (K₀ : Diagram n),
      K₀ ∈ kohnertDiagrams α →
      gs.Pairwise (· < ·) →
      (∀ g ∈ gs, g ∉ diagramColSet K₀ 0) →
      (∀ g ∈ gs,
        ((diagramColSet K₀ 0).filter (g < ·)).card <
          (Finset.univ.filter fun r : Fin n ↦ g ≤ r ∧ 0 < α r).card) →
      ∃ Dm ks, sharpList α gs K₀ = some (Dm, ks)
  | [], K₀, hK₀, _, _, _ =>
    ⟨K₀, [], by simp [sharpList_nil, isSome_kohnertLabel_iff.mpr hK₀]⟩
  | g :: gs, K₀, hK₀, hpw, hdisj, hcard => by
    rcases List.pairwise_cons.mp hpw with ⟨hg_lt_gs, hpw'⟩
    have his : (sharpOp α g K₀).isSome :=
      (isSome_sharpOp_iff hK₀).mpr (hcard g List.mem_cons_self)
    rcases Option.isSome_iff_exists.mp his with ⟨⟨K₁, k⟩, hsh⟩
    rcases sharpOp_eq_some_iff.mp hsh with ⟨_, hkK₀, hkg, rfl, hK₁, _⟩
    have hdisj₁ : ∀ g' ∈ gs, g' ∉ diagramColSet (replaceColZero K₀ k g) 0 := by
      intro g' hg' hm
      have hgg' : g < g' := hg_lt_gs g' hg'
      rw [diagramColSet_replaceColZero_zero, Finset.mem_insert, Finset.mem_erase] at hm
      rcases hm with rfl | ⟨_, hm₀⟩
      · exact lt_irrefl _ hgg'
      · exact hdisj g' (List.mem_cons_of_mem g hg') hm₀
    have hcard₁ : ∀ g' ∈ gs,
        ((diagramColSet (replaceColZero K₀ k g) 0).filter (g' < ·)).card <
          (Finset.univ.filter fun r : Fin n ↦ g' ≤ r ∧ 0 < α r).card := by
      intro g' hg'
      have hgg' : g < g' := hg_lt_gs g' hg'
      have hfilt : (diagramColSet (replaceColZero K₀ k g) 0).filter (g' < ·) =
          (diagramColSet K₀ 0).filter (g' < ·) := by
        ext r
        simp only [diagramColSet_replaceColZero_zero, Finset.mem_filter, Finset.mem_insert,
          Finset.mem_erase]
        refine ⟨fun ⟨h, hg'r⟩ ↦ ⟨h.elim (fun hrg ↦ absurd (hrg ▸ hg'r) (not_lt_of_gt hgg'))
          And.right, hg'r⟩, fun ⟨hr₀, hg'r⟩ ↦
          ⟨Or.inr ⟨(lt_of_le_of_lt hkg (lt_trans hgg' hg'r)).ne', hr₀⟩, hg'r⟩⟩
      rw [hfilt]
      exact hcard g' (List.mem_cons_of_mem g hg')
    obtain ⟨Dm, ks, hrec⟩ := sharpList_exists_of_card_lt gs (replaceColZero K₀ k g) hK₁
      hpw' hdisj₁ hcard₁
    exact ⟨Dm, k :: ks, by simp [sharpList_cons, hsh, hrec]⟩

private lemma card_filter_gt_replaceColZero_eq {α : Fin n → ℕ} {e e' g' : Fin n}
    {D₀ : Diagram n} (hfl : flatOp α e' D₀ = some (replaceColZero D₀ g' e', g'))
    (hee' : e < e') :
    ((diagramColSet (replaceColZero D₀ g' e') 0).filter (e < ·)).card =
      ((diagramColSet D₀ 0).filter (e < ·)).card := by
  rcases flatOp_eq_some_iff.mp hfl with ⟨hD₀, hg'D₀, he'g', _, _, hbetween⟩
  have heg' : e < g' := lt_of_lt_of_le hee' he'g'
  by_cases hsame : g' = e'
  · subst hsame
    have hrep : replaceColZero D₀ g' g' = D₀ := by
      ext ⟨r, c⟩; cases c <;> simp [hg'D₀]
    rw [hrep]
  · have herase : (diagramColSet (replaceColZero D₀ g' e') 0).filter (e < ·) =
        insert e' (((diagramColSet D₀ 0).filter (e < ·)).erase g') := by
      ext r
      simp only [diagramColSet_replaceColZero_zero, Finset.mem_filter, Finset.mem_insert,
        Finset.mem_erase]
      exact ⟨fun ⟨h, her⟩ ↦ h.elim Or.inl fun ⟨h1, h2⟩ ↦ Or.inr ⟨h1, h2, her⟩,
        fun h ↦ h.elim (fun hre ↦ ⟨Or.inl hre, hre ▸ hee'⟩)
          fun ⟨h1, h2, her⟩ ↦ ⟨Or.inr ⟨h1, h2⟩, her⟩⟩
    by_cases he'D₀ : e' ∈ diagramColSet D₀ 0
    · exfalso
      have hbad := hbetween e' he'D₀ le_rfl (lt_of_le_of_ne he'g' (Ne.symm hsame))
      have hrep : replaceColZero D₀ e' e' = D₀ := by
        ext ⟨r, c⟩; cases c <;> simp [he'D₀]
      rw [hrep] at hbad
      exact hbad hD₀
    · have he'_not_er : e' ∉ ((diagramColSet D₀ 0).filter (e < ·)).erase g' := fun hm ↦
        he'D₀ (Finset.mem_filter.mp (Finset.mem_of_mem_erase hm)).1
      have hg'_in : g' ∈ (diagramColSet D₀ 0).filter (e < ·) :=
        Finset.mem_filter.mpr ⟨hg'D₀, heg'⟩
      rw [herase, Finset.card_insert_of_notMem he'_not_er, Finset.card_erase_of_mem hg'_in]
      have hpos : 0 < ((diagramColSet D₀ 0).filter (e < ·)).card :=
        Finset.card_pos.mpr ⟨g', hg'_in⟩
      omega

private lemma flatList_exists_of_card_lt {α : Fin n → ℕ} :
    ∀ (es : List (Fin n)) (L₀ : Diagram n),
      L₀ ∈ kohnertDiagrams α →
      es.Pairwise (· > ·) →
      (∀ e ∈ es, e ∉ diagramColSet L₀ 0) →
      (∀ e ∈ es,
        ((diagramColSet L₀ 1).filter (e < ·)).card <
          ((diagramColSet L₀ 0).filter (e < ·)).card) →
      ∃ Dm gs, flatList α es L₀ = some (Dm, gs)
  | [], L₀, hL₀, _, _, _ =>
    ⟨L₀, [], by simp [flatList_nil, isSome_kohnertLabel_iff.mpr hL₀]⟩
  | e :: es, L₀, hL₀, hpw, hdisj, hcard => by
    rcases List.pairwise_cons.mp hpw with ⟨he_gt_es, hpw'⟩
    have his : (flatOp α e L₀).isSome :=
      (isSome_flatOp_iff hL₀).mpr (Or.inr (hcard e List.mem_cons_self))
    rcases Option.isSome_iff_exists.mp his with ⟨⟨L₁, g⟩, hfl⟩
    rcases flatOp_eq_some_iff.mp hfl with ⟨_, _, _, rfl, hL₁, _⟩
    have hdisj₁ : ∀ e' ∈ es, e' ∉ diagramColSet (replaceColZero L₀ g e) 0 := by
      intro e' he' hm
      have hee' : e' < e := he_gt_es e' he'
      rw [diagramColSet_replaceColZero_zero, Finset.mem_insert, Finset.mem_erase] at hm
      rcases hm with rfl | ⟨_, hm₀⟩
      · exact lt_irrefl _ hee'
      · exact hdisj e' (List.mem_cons_of_mem e he') hm₀
    have hcard₁ : ∀ e' ∈ es,
        ((diagramColSet (replaceColZero L₀ g e) 1).filter (e' < ·)).card <
          ((diagramColSet (replaceColZero L₀ g e) 0).filter (e' < ·)).card := by
      intro e' he'
      have hcol1 : diagramColSet (replaceColZero L₀ g e) 1 = diagramColSet L₀ 1 := by
        ext r; simp [mem_diagramColSet_iff, replaceColZero_def]
      rw [hcol1, card_filter_gt_replaceColZero_eq hfl (he_gt_es e' he')]
      exact hcard e' (List.mem_cons_of_mem e he')
    obtain ⟨Dm, gs, hrec⟩ := flatList_exists_of_card_lt es (replaceColZero L₀ g e) hL₁
      hpw' hdisj₁ hcard₁
    exact ⟨Dm, g :: gs, by simp [flatList_cons, hfl, hrec]⟩

private lemma flatList_card_filter_gt_of_gt {α : Fin n → ℕ} {e : Fin n} :
    ∀ {es : List (Fin n)} {D₀ Dm : Diagram n} {gs : List (Fin n)},
      (∀ e' ∈ es, e < e') →
      flatList α es D₀ = some (Dm, gs) →
      ((diagramColSet Dm 0).filter (e < ·)).card = ((diagramColSet D₀ 0).filter (e < ·)).card
  | [], _, _, _, _, h => by
    rw [flatList_nil] at h; split_ifs at h
    rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, _⟩; rfl
  | e' :: es, D₀, Dm, gs, hgt, h => by
    rw [flatList_cons, Option.bind_eq_some_iff] at h
    rcases h with ⟨⟨D₁, g'⟩, hfl, hmap⟩
    rcases Option.map_eq_some_iff.mp hmap with ⟨⟨Dm', gs'⟩, hrec, heq⟩
    rcases Prod.mk.inj heq with ⟨rfl, _⟩
    rcases flatOp_eq_some_iff.mp hfl with ⟨_, _, _, rfl, _, _⟩
    rw [flatList_card_filter_gt_of_gt (fun x hx ↦ hgt x (List.mem_cons_of_mem e' hx)) hrec,
      card_filter_gt_replaceColZero_eq hfl (hgt e' List.mem_cons_self)]

private lemma sharpList_card_filter_ge_of_lt {α : Fin n → ℕ} {g : Fin n} :
    ∀ {gs : List (Fin n)} {D₀ Dm : Diagram n} {ks : List (Fin n)},
      (∀ g' ∈ gs, g' < g) →
      sharpList α gs D₀ = some (Dm, ks) →
      ((diagramColSet Dm 0).filter (g ≤ ·)).card = ((diagramColSet D₀ 0).filter (g ≤ ·)).card
  | [], _, _, _, _, h => by
    rw [sharpList_nil] at h; split_ifs at h
    rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, _⟩; rfl
  | g' :: gs, D₀, Dm, ks, hlt, h => by
    rw [sharpList_cons, Option.bind_eq_some_iff] at h
    rcases h with ⟨⟨D₁, k'⟩, hsh, hmap⟩
    rcases Option.map_eq_some_iff.mp hmap with ⟨⟨Dm', ks'⟩, hrec, heq⟩
    rcases Prod.mk.inj heq with ⟨rfl, _⟩
    rcases sharpOp_eq_some_iff.mp hsh with ⟨_, hk'D₀, hk'g', rfl, _, _⟩
    have hg'g : g' < g := hlt g' List.mem_cons_self
    have hk'g : k' < g := lt_of_le_of_lt hk'g' hg'g
    have hfilt : (diagramColSet (replaceColZero D₀ k' g') 0).filter (g ≤ ·) =
        (diagramColSet D₀ 0).filter (g ≤ ·) := by
      ext r
      simp only [diagramColSet_replaceColZero_zero, Finset.mem_filter, Finset.mem_insert,
        Finset.mem_erase]
      refine ⟨fun ⟨h, hgr⟩ ↦ ⟨h.elim (fun hrg ↦ absurd (hrg ▸ hgr) (not_le_of_gt hg'g))
        And.right, hgr⟩, fun ⟨hr₀, hgr⟩ ↦
        ⟨Or.inr ⟨(lt_of_lt_of_le hk'g hgr).ne', hr₀⟩, hgr⟩⟩
    rw [sharpList_card_filter_ge_of_lt (fun x hx ↦ hlt x (List.mem_cons_of_mem g' hx)) hrec, hfilt]

end IteratedExistence

/-! ### Well-Definedness of $\Psi_\alpha$ and $\Phi_\alpha$ -/

section WellDefinedness


variable {n : ℕ}

private irreducible_def inRsvtImg (α : Fin n → ℕ) (D : DiagramPair n) : Prop :=
  D ∈ (rsvtOfComp α).image (toDiagramPair n)

private lemma inRsvtImg_iff {α : Fin n → ℕ} {D : DiagramPair n} :
    inRsvtImg α D ↔ D ∈ (rsvtOfComp α).image (toDiagramPair n) := by
  rw [inRsvtImg_def]

private lemma card_filter_lt_of_sharpList {α : Fin n → ℕ} {gs ks : List (Fin n)}
    {D₀ Dm : Diagram n} (hpw_gs : gs.Pairwise (· < ·))
    (hdisj : ∀ g ∈ gs, g ∉ diagramColSet D₀ 0) (hsh : sharpList α gs D₀ = some (Dm, ks))
    {e : Fin n} (he : e ∈ ks.toFinset) :
    ((diagramColSet Dm 1).filter (e < ·)).card < ((diagramColSet Dm 0).filter (e < ·)).card := by
  obtain ⟨hDm_kd, _, hks_nodup, hks_not, _, _⟩ := sharpList_colZero_properties hpw_gs hdisj hsh
  let es := (List.finRange n).reverse.filter (· ∈ ks.toFinset)
  have hpw_fin : (List.finRange n).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]; intro i j hi hj hij; simp [hij]
  have hpw_es : es.Pairwise (· > ·) :=
    List.Pairwise.filter _ (List.pairwise_reverse.mpr hpw_fin)
  have hnodup_es : es.Nodup :=
    List.Nodup.filter _ (List.nodup_reverse.mpr (List.nodup_finRange n))
  have hperm_es : es.Perm ks :=
    (List.perm_ext_iff_of_nodup hnodup_es hks_nodup).mpr fun x ↦ by simp [es]
  obtain ⟨_, _, _, hfl⟩ := flatList_after_sharpList hpw_gs hdisj hsh hperm_es hpw_es
  have he_es : e ∈ es := by
    simp only [es, List.mem_filter, List.mem_reverse, List.mem_finRange, true_and,
      decide_eq_true_eq]
    exact he
  rcases List.append_of_mem he_es with ⟨es₁, es₂, hes_eq⟩
  rw [hes_eq] at hpw_es hfl
  rcases List.pairwise_append.mp hpw_es with ⟨hpw_es₁, _, hgt_e⟩
  rcases flatList_append.mp hfl with ⟨Dm', gs₁, gs₂, hfl₁, hfl₂, _⟩
  rw [flatList_cons, Option.bind_eq_some_iff] at hfl₂
  rcases hfl₂ with ⟨⟨Dm'', g⟩, hfl_e, _⟩
  have hdisj_es₁ : ∀ e' ∈ es₁, e' ∉ diagramColSet Dm 0 := fun e' he' ↦
    hks_not e' (hperm_es.mem_iff.mp (hes_eq ▸ List.mem_append_left _ he'))
  obtain ⟨hDm'_kd, _, _, _, hunion', hsh'⟩ :=
    flatList_colZero_properties hpw_es₁ hdisj_es₁ hfl₁
  have hgt_es₁ : ∀ e' ∈ es₁, e < e' := fun e' he' ↦ hgt_e e' he' e List.mem_cons_self
  have he_not_es₁ : e ∉ es₁ := fun hm ↦ lt_irrefl e (hgt_es₁ e hm)
  have he_not_Dm' : e ∉ diagramColSet Dm' 0 := by
    intro hm
    have hun : e ∈ diagramColSet Dm 0 ∪ es₁.toFinset :=
      hunion' ▸ Finset.mem_union_left _ hm
    rcases Finset.mem_union.mp hun with h1 | h2
    · exact hks_not e (List.mem_toFinset.mp he) h1
    · exact he_not_es₁ (List.mem_toFinset.mp h2)
  have his_e : (flatOp α e Dm').isSome := by rw [hfl_e]; rfl
  rcases (isSome_flatOp_iff hDm'_kd).mp his_e with hmem | hlt
  · exact absurd hmem he_not_Dm'
  · have hcol1 : diagramColSet Dm' 1 = diagramColSet Dm 1 := by
      ext r
      rw [mem_diagramColSet_iff, mem_diagramColSet_iff, ← mem_shiftDiagramLeft_iff,
        ← mem_shiftDiagramLeft_iff, hsh']
    rw [hcol1, flatList_card_filter_gt_of_gt hgt_es₁ hfl₁] at hlt
    exact hlt

private lemma card_filter_le_of_flatList {α : Fin n → ℕ} {es gs : List (Fin n)}
    {D₀ Dm : Diagram n} (hpw_es : es.Pairwise (· > ·))
    (hdisj : ∀ e ∈ es, e ∉ diagramColSet D₀ 0) (hfl : flatList α es D₀ = some (Dm, gs))
    {g : Fin n} (hg : g ∈ gs.toFinset) :
    ((diagramColSet Dm 0).filter (g ≤ ·)).card < ((compSupport α).filter (g ≤ ·)).card := by
  obtain ⟨hDm_kd, _, hgs_nodup, hgs_not, _, _⟩ := flatList_colZero_properties hpw_es hdisj hfl
  let gs_asc := (List.finRange n).filter (· ∈ gs.toFinset)
  have hpw_fin : (List.finRange n).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]; intro i j hi hj hij; simp [hij]
  have hpw_gs : gs_asc.Pairwise (· < ·) := List.Pairwise.filter _ hpw_fin
  have hnodup_gs : gs_asc.Nodup := List.Nodup.filter _ (List.nodup_finRange n)
  have hperm_gs : gs_asc.Perm gs :=
    (List.perm_ext_iff_of_nodup hnodup_gs hgs_nodup).mpr fun x ↦ by simp [gs_asc]
  obtain ⟨_, _, _, hsh⟩ := sharpList_after_flatList hpw_es hdisj hfl hperm_gs hpw_gs
  have hg_asc : g ∈ gs_asc := by simpa [gs_asc] using hg
  rcases List.append_of_mem hg_asc with ⟨gs₁, gs₂, hgs_eq⟩
  rw [hgs_eq] at hpw_gs hsh
  rcases List.pairwise_append.mp hpw_gs with ⟨hpw_gs₁, _, hlt_g⟩
  rcases sharpList_append.mp hsh with ⟨Dm', es₁, es₂, hsh₁, hsh₂, _⟩
  rw [sharpList_cons, Option.bind_eq_some_iff] at hsh₂
  rcases hsh₂ with ⟨⟨Dm'', k⟩, hsh_g, _⟩
  have hdisj_gs₁ : ∀ g' ∈ gs₁, g' ∉ diagramColSet Dm 0 := fun g' hg' ↦
    hgs_not g' (hperm_gs.mem_iff.mp (hgs_eq ▸ List.mem_append_left _ hg'))
  obtain ⟨hDm'_kd, _, _, _, hunion', _⟩ :=
    sharpList_colZero_properties hpw_gs₁ hdisj_gs₁ hsh₁
  have hlt_gs₁ : ∀ g' ∈ gs₁, g' < g := fun g' hg' ↦ hlt_g g' hg' g List.mem_cons_self
  have hg_not_gs₁ : g ∉ gs₁ := fun hm ↦ lt_irrefl g (hlt_gs₁ g hm)
  have hg_not_Dm' : g ∉ diagramColSet Dm' 0 := by
    intro hm
    have hun : g ∈ diagramColSet Dm 0 ∪ gs₁.toFinset :=
      hunion' ▸ Finset.mem_union_left _ hm
    rcases Finset.mem_union.mp hun with h1 | h2
    · exact hgs_not g (List.mem_toFinset.mp hg) h1
    · exact hg_not_gs₁ (List.mem_toFinset.mp h2)
  have his_g : (sharpOp α g Dm').isSome := by rw [hsh_g]; rfl
  have hlt := (isSome_sharpOp_iff hDm'_kd).mp his_g
  have hfilt_eq : (diagramColSet Dm' 0).filter (g ≤ ·) = (diagramColSet Dm' 0).filter (g < ·) := by
    ext r; simp only [Finset.mem_filter]
    exact ⟨fun ⟨hr, hgr⟩ ↦ ⟨hr, lt_of_le_of_ne hgr (fun h ↦ hg_not_Dm' (h ▸ hr))⟩,
      fun ⟨hr, hgr⟩ ↦ ⟨hr, hgr.le⟩⟩
  have hsupp_eq : (compSupport α).filter (g ≤ ·) =
      Finset.univ.filter fun r : Fin n ↦ g ≤ r ∧ 0 < α r := by
    ext r; simp [mem_compSupport_iff, and_comm]
  rw [← sharpList_card_filter_ge_of_lt hlt_gs₁ hsh₁, hfilt_eq, hsupp_eq]
  exact hlt

private theorem psiRecAux_wellDefined (fuel : ℕ) :
    ∀ (M : ℕ) (α : Fin n → ℕ) (D : DiagramPair n),
      (∀ i : Fin n, α i ≤ M) →
      (∀ p ∈ D.cells, p.2 < fuel) →
      D ∈ kKohnertDiagrams α →
      ∃ T : DiagramPair n,
        psiRecAux fuel α D = some T ∧
        inRsvtImg α T ∧
        T.kohnert ∈ kohnertDiagrams α ∧
        T.cells = D.cells ∧
        T.kohnert.card = D.kohnert.card := by
  induction fuel with
  | zero =>
    intro M α D _ hfuel hD
    have hK0 : D.kohnert = ∅ := by
      ext p; simp only [Finset.notMem_empty, iff_false]
      intro hp; have := hfuel p (D.kohnert_subset_cells hp); omega
    have hG0 : D.ghost = ∅ := by
      ext p; simp only [Finset.notMem_empty, iff_false]
      intro hp; have := hfuel p (D.ghost_subset_cells hp); omega
    have hK0_kd : (∅ : Diagram n) ∈ kohnertDiagrams α :=
      hK0 ▸ kohnert_mem_kohnertDiagrams_of_mem_kKohnertDiagrams hD
    have hD_of : D = DiagramPair.ofDiagram ∅ := DiagramPair.ext hK0 hG0
    have hD_rsvt : inRsvtImg α D := by
      have h0 : DiagramPair.ofDiagram (∅ : Diagram n) ∈
          (rssytOfComp α).image (fun S ↦ toDiagramPair n S.toSetValued) := by
        rw [image_toDiagramPair_rssytOfComp_eq_kohnertDiagrams]
        exact Finset.mem_image_of_mem _ hK0_kd
      rw [← filter_ghost_empty_image_rsvtOfComp, Finset.mem_filter] at h0
      exact inRsvtImg_iff.mpr (hD_of ▸ h0.1)
    exact ⟨D, by rw [psiRecAux_zero]; simp [hK0, hG0, isSome_kohnertLabel_iff.mpr hK0_kd],
      hD_rsvt, hK0 ▸ hK0_kd, rfl, rfl⟩
  | succ m ih =>
    intro M α D hM hfuel hD
    have hDK_kd : D.kohnert ∈ kohnertDiagrams α :=
      kohnert_mem_kohnertDiagrams_of_mem_kKohnertDiagrams hD
    have hk_lbl : (kohnertLabel α D.kohnert).isSome := isSome_kohnertLabel_iff.mpr hDK_kd
    rw [mem_kKohnertDiagrams_iff_peel] at hD
    rcases hD with ⟨hK₁, hG₁, hd_kkd⟩
    set γ := peelComp (compMaxBelow α D.colZeroKohnert)
    have hM1 : ∀ i : Fin n, α i ≤ M + 1 := fun i ↦ (hM i).trans (Nat.le_succ M)
    have hγ_le : ∀ i : Fin n, γ i ≤ M := peelComp_compMaxBelow_le_of_le_succ hM1 hK₁
    have hm_d : ∀ p ∈ D.shiftLeft.cells, p.2 < m := by
      intro ⟨r, c⟩ hp
      rw [cells_shiftLeft, mem_shiftDiagramLeft_iff] at hp
      have := hfuel (r, c + 1) hp; omega
    obtain ⟨t, ht_rec, ht_rsvt, ht_kd, ht_cells, ht_card⟩ :=
      ih M γ D.shiftLeft hγ_le hm_d hd_kkd
    let K_init := consDiagramColZero D.colZeroKohnert t.kohnert
    have hcol0_Kinit : diagramColSet K_init 0 = D.colZeroKohnert :=
      diagramColSet_consDiagramColZero_zero D.colZeroKohnert t.kohnert
    have hK_init_kd : K_init ∈ kohnertDiagrams α :=
      (mem_kohnertDiagrams_consColZero_iff D.colZeroKohnert t.kohnert).mpr ⟨hK₁, ht_kd⟩
    let gs := (List.finRange n).filter (· ∈ D.colZeroGhost)
    have hpw_fin : (List.finRange n).Pairwise (· < ·) := by
      rw [List.pairwise_iff_getElem]; intro i j hi hj hij; simp [hij]
    have hpw_gs : gs.Pairwise (· < ·) := List.Pairwise.filter _ hpw_fin
    have hdisj_gs : ∀ g ∈ gs, g ∉ diagramColSet K_init 0 := by
      intro g hg
      rw [hcol0_Kinit]
      simp only [gs, List.mem_filter, List.mem_finRange, true_and] at hg
      exact Finset.disjoint_left.mp D.disjoint_colZero.symm (of_decide_eq_true hg)
    have hcard_gs : ∀ g ∈ gs,
        ((diagramColSet K_init 0).filter (g < ·)).card <
          (Finset.univ.filter fun r : Fin n ↦ g ≤ r ∧ 0 < α r).card := by
      intro g hg
      rw [hcol0_Kinit]
      simp only [gs, List.mem_filter, List.mem_finRange, true_and] at hg
      have hgG : g ∈ D.colZeroGhost := of_decide_eq_true hg
      have hsub_le : ((D.colZeroKohnert).filter (g < ·)).card ≤
          ((D.colZeroKohnert).filter (g ≤ ·)).card :=
        Finset.card_le_card fun r hr ↦ let ⟨h1, h2⟩ := Finset.mem_filter.mp hr
          Finset.mem_filter.mpr ⟨h1, h2.le⟩
      have hsupp_eq : ((compSupport α).filter (g ≤ ·)) =
          Finset.univ.filter fun r : Fin n ↦ g ≤ r ∧ 0 < α r := by
        ext r; simp [mem_compSupport_iff, and_comm]
      rw [← hsupp_eq]
      exact lt_of_le_of_lt hsub_le (hG₁ g hgG)
    obtain ⟨Dm, ks, hsh⟩ :=
      sharpList_exists_of_card_lt gs K_init hK_init_kd hpw_gs hdisj_gs hcard_gs
    obtain ⟨hDm_kd, hks_len, hks_nodup, hks_not, hks_union, hDm_sh⟩ :=
      sharpList_colZero_properties hpw_gs hdisj_gs hsh
    rw [hcol0_Kinit] at hks_union
    have hsh_Kinit : shiftDiagramLeft K_init = t.kohnert :=
      shiftDiagramLeft_consDiagramColZero D.colZeroKohnert t.kohnert
    rw [hsh_Kinit] at hDm_sh
    have hgs_eq : gs.toFinset = D.colZeroGhost := by ext r; simp [gs]
    rw [hgs_eq] at hks_union
    have hdisj_T : Disjoint Dm (consDiagramColZero ks.toFinset t.ghost) := by
      rw [Finset.disjoint_left]
      intro ⟨r, c⟩ hDm hG
      cases c with
      | zero =>
        rw [mem_consDiagramColZero_zero, List.mem_toFinset] at hG
        exact hks_not r hG (mem_diagramColSet_iff.mpr hDm)
      | succ c =>
        rw [mem_consDiagramColZero_succ] at hG
        have htk : (r, c) ∈ t.kohnert := by
          rw [← hDm_sh, mem_shiftDiagramLeft_iff]; exact hDm
        exact Finset.disjoint_left.mp t.disjoint htk hG
    let T : DiagramPair n := ⟨Dm, consDiagramColZero ks.toFinset t.ghost, hdisj_T⟩
    have hpsi_eq : psiRecAux (m + 1) α D = some T := by
      rw [psiRecAux_succ, ite_eq_left hk_lbl]
      change (psiRecAux m γ D.shiftLeft).bind _ = some T
      rw [ht_rec, Option.bind_some]
      change (sharpList α gs K_init).bind _ = some T
      rw [hsh, Option.bind_some]
      dsimp only
      rw [dite_eq_left hdisj_T]
    have hdisj_col0 : Disjoint (diagramColSet Dm 0) ks.toFinset :=
      Finset.disjoint_left.mpr fun r hr hm ↦ hks_not r (List.mem_toFinset.mp hm) hr
    have hT_cons : T = DiagramPair.consColZero (diagramColSet Dm 0) ks.toFinset hdisj_col0 t := by
      refine DiagramPair.ext ?_ rfl
      change Dm = consDiagramColZero (diagramColSet Dm 0) t.kohnert
      rw [← hDm_sh, consDiagramColZero_diagramColSet_shiftDiagramLeft]
    have hDm_peel := mem_kohnertDiagrams_iff_peel.mp hDm_kd
    have ht_kd_new : t.kohnert ∈ kohnertDiagrams (peelComp (compMaxBelow α (diagramColSet Dm 0))) :=
      hDm_sh ▸ hDm_peel.2
    have hT_rsvt : inRsvtImg α T := by
      have ht_rsvt_new := mem_rsvtOfComp_of_kohnertDiagrams (inRsvtImg_iff.mp ht_rsvt) ht_kd_new
      have hres := (@mem_image_toDiagramPair_rsvtOfComp_consColZero_iff n α
        (diagramColSet Dm 0) ks.toFinset hdisj_col0 t).mpr
        ⟨hDm_peel.1, fun e he ↦ by
          have hlt_e := card_filter_lt_of_sharpList hpw_gs hdisj_gs hsh he
          have hcol1 : diagramColSet Dm 1 = t.colZeroKohnert := by
            ext r
            rw [mem_diagramColSet_iff, ← mem_shiftDiagramLeft_iff, hDm_sh, ← mem_colZeroKohnert_iff]
          rwa [hcol1] at hlt_e, ht_rsvt_new⟩
      exact inRsvtImg_iff.mpr (hT_cons ▸ hres)
    have hT_cells : T.cells = D.cells := by
      ext ⟨r, c⟩
      cases c with
      | zero =>
        simp only [T, DiagramPair.mem_cells_iff, mem_consDiagramColZero_zero, List.mem_toFinset,
          ← mem_colZeroKohnert_iff, ← mem_colZeroGhost_iff]
        have hun : r ∈ diagramColSet Dm 0 ∪ ks.toFinset ↔
            r ∈ D.colZeroKohnert ∪ D.colZeroGhost := by rw [hks_union]
        simpa only [Finset.mem_union, List.mem_toFinset, mem_diagramColSet_iff] using hun
      | succ c =>
        have hmem_c : (r, c) ∈ t.cells ↔ (r, c) ∈ D.shiftLeft.cells := by rw [ht_cells]
        simp only [T, DiagramPair.mem_cells_iff, mem_consDiagramColZero_succ, cells_shiftLeft,
          mem_shiftDiagramLeft_iff] at hmem_c ⊢
        have hDm_c : (r, c + 1) ∈ Dm ↔ (r, c) ∈ t.kohnert := by
          rw [← hDm_sh, mem_shiftDiagramLeft_iff]
        rw [hDm_c]
        exact hmem_c
    have hT_card : T.kohnert.card = D.kohnert.card := by
      have hDm_card : Dm.card = (diagramColSet Dm 0).card + t.kohnert.card := by
        have heq : Dm = consDiagramColZero (diagramColSet Dm 0) t.kohnert := by
          rw [← hDm_sh, consDiagramColZero_diagramColSet_shiftDiagramLeft]
        conv_lhs => rw [heq]
        exact card_consDiagramColZero (diagramColSet Dm 0) t.kohnert
      have hD_card : D.kohnert.card = D.colZeroKohnert.card + D.shiftLeft.kohnert.card := by
        conv_lhs => rw [← consDiagramColZero_diagramColSet_shiftDiagramLeft D.kohnert]
        exact card_consDiagramColZero D.colZeroKohnert D.shiftLeft.kohnert
      have hcol0_card : (diagramColSet Dm 0).card + ks.toFinset.card =
          D.colZeroKohnert.card + D.colZeroGhost.card := by
        rw [← Finset.card_union_of_disjoint hdisj_col0, hks_union,
          Finset.card_union_of_disjoint D.disjoint_colZero]
      have hks_card : ks.toFinset.card = D.colZeroGhost.card := by
        rw [List.toFinset_card_of_nodup hks_nodup, hks_len, ← hgs_eq,
          List.toFinset_card_of_nodup (List.Nodup.filter _ (List.nodup_finRange n))]
      change Dm.card = D.kohnert.card
      omega
    exact ⟨T, hpsi_eq, hT_rsvt, hDm_kd, hT_cells, hT_card⟩

/-- Well-definedness of `psiMapOpt α` on $K$-Kohnert diagrams: for every `D ∈ kKohnertDiagrams α`,
`psiMapOpt α D` evaluates to `some T` with `T ∈ (rsvtOfComp α).image (toDiagramPair n)`,
`T.kohnert ∈ kohnertDiagrams α`, `T.cells = D.cells`, and `T.kohnert.card = D.kohnert.card`. -/
theorem psiMapOpt_eq_some_of_mem_kKohnertDiagrams {α : Fin n → ℕ} {D : DiagramPair n}
    (hD : D ∈ kKohnertDiagrams α) :
    ∃ T : DiagramPair n,
      psiMapOpt α D = some T ∧
      T ∈ (rsvtOfComp α).image (toDiagramPair n) ∧
      T.kohnert ∈ kohnertDiagrams α ∧
      T.cells = D.cells ∧
      T.kohnert.card = D.kohnert.card := by
  let fuel := (D.cells.image Prod.snd).sup id + 1
  have hfuel : ∀ p ∈ D.cells, p.2 < fuel := fun p hp ↦ by
    have hle : p.2 ≤ (D.cells.image Prod.snd).sup id :=
      Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
    omega
  obtain ⟨T, hrec, hTrsvt, hTkd, hcells, hcard⟩ :=
    psiRecAux_wellDefined fuel (Finset.univ.sup α) α D
      (fun i ↦ Finset.le_sup (f := α) (Finset.mem_univ i)) hfuel hD
  rw [psiRecAux_eq_psiMapOpt fuel α D hfuel] at hrec
  exact ⟨T, hrec, inRsvtImg_iff.mp hTrsvt, hTkd, hcells, hcard⟩

/-- `psiMap α` maps `kKohnertDiagrams α` into `(rsvtOfComp α).image (toDiagramPair n)`. -/
theorem psiMap_mem_image_rsvtOfComp {α : Fin n → ℕ} {D : DiagramPair n}
    (hD : D ∈ kKohnertDiagrams α) :
    psiMap α D ∈ (rsvtOfComp α).image (toDiagramPair n) := by
  obtain ⟨T, hopt, hTrsvt, _, _, _⟩ := psiMapOpt_eq_some_of_mem_kKohnertDiagrams hD
  rw [psiMap_def, hopt, Option.getD_some]; exact hTrsvt

/-- Weight preservation of $\Psi_\alpha$ on `kKohnertDiagrams α`. -/
theorem weight_psiMap {α : Fin n → ℕ} {D : DiagramPair n} (hD : D ∈ kKohnertDiagrams α) :
    (psiMap α D).weight = D.weight := by
  obtain ⟨T, hopt, _, _, hcells, _⟩ := psiMapOpt_eq_some_of_mem_kKohnertDiagrams hD
  rw [psiMap_def, hopt, Option.getD_some, DiagramPair.weight_def, ← DiagramPair.cells_def, hcells,
    DiagramPair.cells_def, ← DiagramPair.weight_def]

/-- Excess preservation of $\Psi_\alpha$ on `kKohnertDiagrams α`. -/
theorem excess_psiMap {α : Fin n → ℕ} {D : DiagramPair n} (hD : D ∈ kKohnertDiagrams α) :
    (psiMap α D).excess = D.excess := by
  obtain ⟨T, hopt, _, _, hcells, hcard⟩ := psiMapOpt_eq_some_of_mem_kKohnertDiagrams hD
  rw [psiMap_def, hopt, Option.getD_some, DiagramPair.excess_def, DiagramPair.excess_def]
  have hT_tot : T.cells.card = T.kohnert.card + T.ghost.card := by
    rw [DiagramPair.cells_def, Finset.card_union_of_disjoint T.disjoint]
  have hD_tot : D.cells.card = D.kohnert.card + D.ghost.card := by
    rw [DiagramPair.cells_def, Finset.card_union_of_disjoint D.disjoint]
  rw [hcells] at hT_tot
  omega

private theorem phiRecAux_wellDefined (fuel : ℕ) :
    ∀ (M : ℕ) (α : Fin n → ℕ) (T : DiagramPair n),
      (∀ i : Fin n, α i ≤ M) →
      (∀ p ∈ T.cells, p.2 < fuel) →
      inRsvtImg α T →
      ∃ D : DiagramPair n,
        phiRecAux fuel α T = some D ∧
        D ∈ kKohnertDiagrams α ∧
        D.cells = T.cells ∧
        D.kohnert.card = T.kohnert.card := by
  induction fuel with
  | zero =>
    intro M α T _ hfuel hT
    have hK0 : T.kohnert = ∅ := by
      ext p; simp only [Finset.notMem_empty, iff_false]
      intro hp; have := hfuel p (T.kohnert_subset_cells hp); omega
    have hG0 : T.ghost = ∅ := by
      ext p; simp only [Finset.notMem_empty, iff_false]
      intro hp; have := hfuel p (T.ghost_subset_cells hp); omega
    have hK0_of : DiagramPair.ofDiagram T.kohnert ∈
        (rssytOfComp α).image (fun S ↦ toDiagramPair n S.toSetValued) :=
      ofDiagram_kohnert_mem_image_rssytOfComp (inRsvtImg_iff.mp hT)
    rw [image_toDiagramPair_rssytOfComp_eq_kohnertDiagrams] at hK0_of
    rcases Finset.mem_image.mp hK0_of with ⟨K', hK'_kd, hK'_eq⟩
    have hK0_kd : (∅ : Diagram n) ∈ kohnertDiagrams α := by
      have : K' = ∅ := (DiagramPair.ofDiagram_injective hK'_eq).trans hK0
      exact this ▸ hK'_kd
    have hT_of : T = DiagramPair.ofDiagram ∅ := DiagramPair.ext hK0 hG0
    have hT_kkd : T ∈ kKohnertDiagrams α := by
      rw [hT_of, ofDiagram_mem_kKohnertDiagrams_iff]; exact hK0_kd
    exact ⟨T, by rw [phiRecAux_zero]; simp [hK0, hG0, isSome_kohnertLabel_iff.mpr hK0_kd],
      hT_kkd, rfl, rfl⟩
  | succ m ih =>
    intro M α T hM hfuel hT
    have hTK_of := ofDiagram_kohnert_mem_image_rssytOfComp (inRsvtImg_iff.mp hT)
    rw [image_toDiagramPair_rssytOfComp_eq_kohnertDiagrams] at hTK_of
    rcases Finset.mem_image.mp hTK_of with ⟨K', hK'_kd, hK'_eq⟩
    have hTK_kd : T.kohnert ∈ kohnertDiagrams α :=
      (DiagramPair.ofDiagram_injective hK'_eq) ▸ hK'_kd
    have hk_lbl : (kohnertLabel α T.kohnert).isSome := isSome_kohnertLabel_iff.mpr hTK_kd
    obtain ⟨hL₁, hE₁, ht_rsvt⟩ :=
      mem_image_toDiagramPair_rsvtOfComp_iff_peel.mp (inRsvtImg_iff.mp hT)
    let es := (List.finRange n).reverse.filter (· ∈ T.colZeroGhost)
    have hpw_fin : (List.finRange n).Pairwise (· < ·) := by
      rw [List.pairwise_iff_getElem]; intro i j hi hj hij; simp [hij]
    have hpw_es : es.Pairwise (· > ·) :=
      List.Pairwise.filter _ (List.pairwise_reverse.mpr hpw_fin)
    have hcol0T : diagramColSet T.kohnert 0 = T.colZeroKohnert := by
      ext r; simp [mem_diagramColSet_iff, mem_colZeroKohnert_iff]
    have hcol1T : diagramColSet T.kohnert 1 = T.shiftLeft.colZeroKohnert := by
      ext r; simp [mem_diagramColSet_iff, mem_colZeroKohnert_iff]
    have hdisj_es : ∀ e ∈ es, e ∉ diagramColSet T.kohnert 0 := by
      intro e he
      rw [hcol0T]
      simp only [es, List.mem_filter, List.mem_reverse, List.mem_finRange, true_and] at he
      exact Finset.disjoint_left.mp T.disjoint_colZero.symm (of_decide_eq_true he)
    have hcard_es : ∀ e ∈ es,
        ((diagramColSet T.kohnert 1).filter (e < ·)).card <
          ((diagramColSet T.kohnert 0).filter (e < ·)).card := by
      intro e he
      simp only [es, List.mem_filter, List.mem_reverse, List.mem_finRange, true_and] at he
      rw [hcol1T, hcol0T]
      exact hE₁ e (of_decide_eq_true he)
    obtain ⟨Dm, gs, hfl⟩ := flatList_exists_of_card_lt es T.kohnert hTK_kd hpw_es hdisj_es hcard_es
    obtain ⟨hDm_kd, hgs_len, hgs_nodup, hgs_not, hgs_union, hDm_sh⟩ :=
      flatList_colZero_properties hpw_es hdisj_es hfl
    have hes_eq : es.toFinset = T.colZeroGhost := by ext r; simp [es]
    rw [hes_eq, hcol0T] at hgs_union
    let L₁' := diagramColSet Dm 0
    have hDm_peel := mem_kohnertDiagrams_iff_peel.mp hDm_kd
    have ht_kd_new : T.shiftLeft.kohnert ∈ kohnertDiagrams (peelComp (compMaxBelow α L₁')) := by
      change shiftDiagramLeft T.kohnert ∈ _
      rw [← hDm_sh]
      exact hDm_peel.2
    have ht_rsvt_new : inRsvtImg (peelComp (compMaxBelow α L₁')) T.shiftLeft :=
      inRsvtImg_iff.mpr (mem_rsvtOfComp_of_kohnertDiagrams ht_rsvt ht_kd_new)
    have hM1 : ∀ i : Fin n, α i ≤ M + 1 := fun i ↦ (hM i).trans (Nat.le_succ M)
    have hγ_le : ∀ i : Fin n, peelComp (compMaxBelow α L₁') i ≤ M :=
      peelComp_compMaxBelow_le_of_le_succ hM1 hDm_peel.1
    have hm_t : ∀ p ∈ T.shiftLeft.cells, p.2 < m := by
      intro ⟨r, c⟩ hp
      rw [cells_shiftLeft, mem_shiftDiagramLeft_iff] at hp
      have := hfuel (r, c + 1) hp; omega
    obtain ⟨d, hd_rec, hd_kkd, hd_cells, hd_card⟩ :=
      ih M (peelComp (compMaxBelow α L₁')) T.shiftLeft hγ_le hm_t ht_rsvt_new
    have hdisj_col0 : Disjoint L₁' gs.toFinset :=
      Finset.disjoint_left.mpr fun r hr hm ↦ hgs_not r (List.mem_toFinset.mp hm) hr
    have hdisj_D : Disjoint (consDiagramColZero L₁' d.kohnert)
        (consDiagramColZero gs.toFinset d.ghost) :=
      (DiagramPair.consColZero L₁' gs.toFinset hdisj_col0 d).disjoint
    let D : DiagramPair n :=
      ⟨consDiagramColZero L₁' d.kohnert, consDiagramColZero gs.toFinset d.ghost, hdisj_D⟩
    have hK_eq : consDiagramColZero T.colZeroKohnert T.shiftLeft.kohnert = T.kohnert := by
      rw [← hcol0T]
      exact consDiagramColZero_diagramColSet_shiftDiagramLeft T.kohnert
    have hphi_eq : phiRecAux (m + 1) α T = some D := by
      rw [phiRecAux_succ, ite_eq_left hk_lbl, hK_eq]
      change (flatList α es T.kohnert).bind _ = some D
      rw [hfl, Option.bind_some]
      dsimp only
      change (phiRecAux m (peelComp (compMaxBelow α L₁')) T.shiftLeft).bind _ = some D
      rw [hd_rec, Option.bind_some, dite_eq_left hdisj_D]
    have hD_kkd : D ∈ kKohnertDiagrams α := by
      have hcons_eq : DiagramPair.consColZero L₁' gs.toFinset hdisj_col0 d = D :=
        DiagramPair.ext rfl rfl
      rw [← hcons_eq]
      exact (mem_kKohnertDiagrams_consColZero_iff (α := α) hdisj_col0 d).mpr
        ⟨hDm_peel.1, fun g hg ↦ card_filter_le_of_flatList hpw_es hdisj_es hfl hg, hd_kkd⟩
    have hD_cells : D.cells = T.cells := by
      ext ⟨r, c⟩
      cases c with
      | zero =>
        simp only [D, DiagramPair.mem_cells_iff, mem_consDiagramColZero_zero, List.mem_toFinset,
          ← mem_colZeroKohnert_iff, ← mem_colZeroGhost_iff]
        have hun : r ∈ L₁' ∪ gs.toFinset ↔ r ∈ T.colZeroKohnert ∪ T.colZeroGhost := by
          rw [hgs_union]
        simpa only [Finset.mem_union, List.mem_toFinset] using hun
      | succ c =>
        have hmem_c : (r, c) ∈ d.cells ↔ (r, c) ∈ T.shiftLeft.cells := by rw [hd_cells]
        simp only [D, DiagramPair.mem_cells_iff, mem_consDiagramColZero_succ, cells_shiftLeft,
          mem_shiftDiagramLeft_iff] at hmem_c ⊢
        exact hmem_c
    have hD_card : D.kohnert.card = T.kohnert.card := by
      have hDK_card : D.kohnert.card = L₁'.card + d.kohnert.card :=
        card_consDiagramColZero L₁' d.kohnert
      have hTK_card : T.kohnert.card = T.colZeroKohnert.card + T.shiftLeft.kohnert.card := by
        conv_lhs => rw [← hK_eq]
        exact card_consDiagramColZero T.colZeroKohnert T.shiftLeft.kohnert
      have hcol0_card : L₁'.card + gs.toFinset.card =
          T.colZeroKohnert.card + T.colZeroGhost.card := by
        rw [← Finset.card_union_of_disjoint hdisj_col0, hgs_union,
          Finset.card_union_of_disjoint T.disjoint_colZero]
      have hgs_card : gs.toFinset.card = T.colZeroGhost.card := by
        rw [List.toFinset_card_of_nodup hgs_nodup, hgs_len, ← hes_eq,
          List.toFinset_card_of_nodup
            (List.Nodup.filter _ (List.nodup_reverse.mpr (List.nodup_finRange n)))]
      omega
    exact ⟨D, hphi_eq, hD_kkd, hD_cells, hD_card⟩

/-- Well-definedness of `phiMapOpt α` on diagram-pair images of reverse set-valued tableaux: for
every
`T ∈ (rsvtOfComp α).image (toDiagramPair n)`, `phiMapOpt α T` evaluates to `some D` with
`D ∈ kKohnertDiagrams α`, `D.cells = T.cells`, and `D.kohnert.card = T.kohnert.card`. -/
theorem phiMapOpt_eq_some_of_mem_image_rsvtOfComp {α : Fin n → ℕ} {T : DiagramPair n}
    (hT : T ∈ (rsvtOfComp α).image (toDiagramPair n)) :
    ∃ D : DiagramPair n,
      phiMapOpt α T = some D ∧
      D ∈ kKohnertDiagrams α ∧
      D.cells = T.cells ∧
      D.kohnert.card = T.kohnert.card := by
  let fuel := (T.cells.image Prod.snd).sup id + 1
  have hfuel : ∀ p ∈ T.cells, p.2 < fuel := fun p hp ↦ by
    have hle : p.2 ≤ (T.cells.image Prod.snd).sup id :=
      Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
    omega
  obtain ⟨D, hrec, hDkkd, hcells, hcard⟩ := phiRecAux_wellDefined fuel (Finset.univ.sup α) α T
    (fun i ↦ Finset.le_sup (f := α) (Finset.mem_univ i)) hfuel (inRsvtImg_iff.mpr hT)
  rw [phiRecAux_eq_phiMapOpt fuel α T hfuel] at hrec
  exact ⟨D, hrec, hDkkd, hcells, hcard⟩

/-- `phiMap α` maps `(rsvtOfComp α).image (toDiagramPair n)` into `kKohnertDiagrams α`. -/
theorem phiMap_mem_kKohnertDiagrams {α : Fin n → ℕ} {T : DiagramPair n}
    (hT : T ∈ (rsvtOfComp α).image (toDiagramPair n)) :
    phiMap α T ∈ kKohnertDiagrams α := by
  obtain ⟨D, hopt, hDkkd, _, _⟩ := phiMapOpt_eq_some_of_mem_image_rsvtOfComp hT
  rw [phiMap_def, hopt, Option.getD_some]; exact hDkkd

/-- Weight preservation of $\Phi_\alpha$ on `(rsvtOfComp α).image (toDiagramPair n)`. -/
theorem weight_phiMap {α : Fin n → ℕ} {T : DiagramPair n}
    (hT : T ∈ (rsvtOfComp α).image (toDiagramPair n)) :
    (phiMap α T).weight = T.weight := by
  obtain ⟨D, hopt, _, hcells, _⟩ := phiMapOpt_eq_some_of_mem_image_rsvtOfComp hT
  rw [phiMap_def, hopt, Option.getD_some, DiagramPair.weight_def, ← DiagramPair.cells_def, hcells,
    DiagramPair.cells_def, ← DiagramPair.weight_def]

/-- Excess preservation of $\Phi_\alpha$ on `(rsvtOfComp α).image (toDiagramPair n)`. -/
theorem excess_phiMap {α : Fin n → ℕ} {T : DiagramPair n}
    (hT : T ∈ (rsvtOfComp α).image (toDiagramPair n)) :
    (phiMap α T).excess = T.excess := by
  obtain ⟨D, hopt, _, hcells, hcard⟩ := phiMapOpt_eq_some_of_mem_image_rsvtOfComp hT
  rw [phiMap_def, hopt, Option.getD_some, DiagramPair.excess_def, DiagramPair.excess_def]
  have hD_tot : D.cells.card = D.kohnert.card + D.ghost.card := by
    rw [DiagramPair.cells_def, Finset.card_union_of_disjoint D.disjoint]
  have hT_tot : T.cells.card = T.kohnert.card + T.ghost.card := by
    rw [DiagramPair.cells_def, Finset.card_union_of_disjoint T.disjoint]
  rw [hcells] at hD_tot
  omega

end WellDefinedness

/-! ### Main Bijection, Identity Restriction, and Ross–Yong Theorem -/

section MainTheorem


variable {n : ℕ}

private theorem phiRecAux_psiRecAux (fuel : ℕ) :
    ∀ (M : ℕ) (α : Fin n → ℕ) (D T : DiagramPair n),
      (∀ i : Fin n, α i ≤ M) →
      (∀ p ∈ D.cells, p.2 < fuel) →
      D ∈ kKohnertDiagrams α →
      psiRecAux fuel α D = some T →
      phiRecAux fuel α T = some D := by
  induction fuel with
  | zero =>
    intro M α D T _ hfuel hD hpsi
    have hK0 : D.kohnert = ∅ := by
      ext p; simp only [Finset.notMem_empty, iff_false]
      intro hp; have := hfuel p (D.kohnert_subset_cells hp); omega
    have hG0 : D.ghost = ∅ := by
      ext p; simp only [Finset.notMem_empty, iff_false]
      intro hp; have := hfuel p (D.ghost_subset_cells hp); omega
    have hk : (kohnertLabel α ∅).isSome :=
      isSome_kohnertLabel_iff.mpr (hK0 ▸ kohnert_mem_kohnertDiagrams_of_mem_kKohnertDiagrams hD)
    rw [psiRecAux_zero] at hpsi
    simp only [hK0, hG0, hk, and_self, ↓reduceIte, Option.some.injEq] at hpsi
    subst hpsi
    rw [phiRecAux_zero]
    simp [hK0, hG0, hk]
  | succ m ih =>
    intro M α D T hM hfuel hD hpsi
    have hk_D : (kohnertLabel α D.kohnert).isSome :=
      isSome_kohnertLabel_iff.mpr (kohnert_mem_kohnertDiagrams_of_mem_kKohnertDiagrams hD)
    rw [mem_kKohnertDiagrams_iff_peel] at hD
    rcases hD with ⟨hK₁, _, hd_kkd⟩
    set γ := peelComp (compMaxBelow α D.colZeroKohnert)
    have hM1 : ∀ i : Fin n, α i ≤ M + 1 := fun i ↦ (hM i).trans (Nat.le_succ M)
    have hγ_le : ∀ i : Fin n, γ i ≤ M := peelComp_compMaxBelow_le_of_le_succ hM1 hK₁
    have hm_d : ∀ p ∈ D.shiftLeft.cells, p.2 < m := by
      intro ⟨r, c⟩ hp
      rw [cells_shiftLeft, mem_shiftDiagramLeft_iff] at hp
      have := hfuel (r, c + 1) hp; omega
    rw [psiRecAux_succ, ite_eq_left hk_D, Option.bind_eq_some_iff] at hpsi
    rcases hpsi with ⟨t, ht_rec, hsh_bind⟩
    rw [Option.bind_eq_some_iff] at hsh_bind
    rcases hsh_bind with ⟨⟨Dm, ks⟩, hsh, hdisj_step⟩
    dsimp only at hdisj_step
    split_ifs at hdisj_step with hdisj_T
    rcases Option.some.inj hdisj_step with rfl
    let gs := (List.finRange n).filter (· ∈ D.colZeroGhost)
    have hpw_fin : (List.finRange n).Pairwise (· < ·) := by
      rw [List.pairwise_iff_getElem]; intro i j hi hj hij; simp [hij]
    have hpw_gs : gs.Pairwise (· < ·) := List.Pairwise.filter _ hpw_fin
    have hdisj_gs :
        ∀ g ∈ gs, g ∉ diagramColSet (consDiagramColZero D.colZeroKohnert t.kohnert) 0 := by
      intro g hg
      simp only [gs, List.mem_filter, List.mem_finRange, true_and,
        diagramColSet_consDiagramColZero_zero] at hg ⊢
      exact Finset.disjoint_left.mp D.disjoint_colZero.symm (of_decide_eq_true hg)
    obtain ⟨hDm_kd, _, hks_nodup, hks_not, hks_union, hDm_sh⟩ :=
      sharpList_colZero_properties hpw_gs hdisj_gs hsh
    rw [diagramColSet_consDiagramColZero_zero] at hks_union
    rw [shiftDiagramLeft_consDiagramColZero] at hDm_sh
    have hgs_eq : gs.toFinset = D.colZeroGhost := by ext r; simp [gs]
    rw [hgs_eq] at hks_union
    let T : DiagramPair n := ⟨Dm, consDiagramColZero ks.toFinset t.ghost, hdisj_T⟩
    have hT_col0K : T.colZeroKohnert = diagramColSet Dm 0 := by
      ext r; simp [T, mem_colZeroKohnert_iff, mem_diagramColSet_iff]
    have hT_col0G : T.colZeroGhost = ks.toFinset := by
      ext r; simp [T, mem_colZeroGhost_iff]
    have hT_sh : T.shiftLeft = t := by
      refine DiagramPair.ext hDm_sh ?_
      ext ⟨r, c⟩; simp [T, shiftLeft_ghost]
    have hT_K_eq : consDiagramColZero T.colZeroKohnert T.shiftLeft.kohnert = Dm := by
      rw [hT_col0K, hT_sh, ← hDm_sh, consDiagramColZero_diagramColSet_shiftDiagramLeft]
    let es := (List.finRange n).reverse.filter (· ∈ T.colZeroGhost)
    have hpw_es : es.Pairwise (· > ·) :=
      List.Pairwise.filter _ (List.pairwise_reverse.mpr hpw_fin)
    have hnodup_es : es.Nodup :=
      List.Nodup.filter _ (List.nodup_reverse.mpr (List.nodup_finRange n))
    have hperm_es : es.Perm ks :=
      (List.perm_ext_iff_of_nodup hnodup_es hks_nodup).mpr fun x ↦ by simp [es, hT_col0G]
    obtain ⟨gs', hperm_gs', hfin_gs', hfl⟩ :=
      flatList_after_sharpList hpw_gs hdisj_gs hsh hperm_es hpw_es
    have hfl_T : flatList α es (consDiagramColZero T.colZeroKohnert T.shiftLeft.kohnert) =
        some (consDiagramColZero D.colZeroKohnert t.kohnert, gs') := by
      rw [hT_K_eq]; exact hfl
    have hL₁'_eq : diagramColSet (consDiagramColZero D.colZeroKohnert t.kohnert) 0 =
        D.colZeroKohnert := diagramColSet_consDiagramColZero_zero _ _
    have hphi_t : phiRecAux m γ t = some D.shiftLeft :=
      ih M γ D.shiftLeft t hγ_le hm_d hd_kkd ht_rec
    have hk_T : (kohnertLabel α T.kohnert).isSome := isSome_kohnertLabel_iff.mpr hDm_kd
    have hgs'_eq : gs'.toFinset = D.colZeroGhost := hfin_gs'.trans hgs_eq
    rw [phiRecAux_succ, ite_eq_left hk_T]
    change (flatList α es (consDiagramColZero T.colZeroKohnert T.shiftLeft.kohnert)).bind
      (fun ⟨Dm₀, gs₀⟩ ↦
        (phiRecAux m (peelComp (compMaxBelow α (diagramColSet Dm₀ 0))) T.shiftLeft).bind fun d₀ ↦
          if hdisj₀ : Disjoint (consDiagramColZero (diagramColSet Dm₀ 0) d₀.kohnert)
              (consDiagramColZero gs₀.toFinset d₀.ghost) then
            some ⟨consDiagramColZero (diagramColSet Dm₀ 0) d₀.kohnert,
              consDiagramColZero gs₀.toFinset d₀.ghost, hdisj₀⟩
          else none) = some D
    rw [hfl_T, Option.bind_some]
    dsimp only
    rw [hL₁'_eq, hT_sh, hphi_t, Option.bind_some]
    have hdisj_fin : Disjoint (consDiagramColZero D.colZeroKohnert D.shiftLeft.kohnert)
        (consDiagramColZero gs'.toFinset D.shiftLeft.ghost) := by
      have h1 : consDiagramColZero D.colZeroKohnert D.shiftLeft.kohnert = D.kohnert :=
        consDiagramColZero_diagramColSet_shiftDiagramLeft D.kohnert
      have h2 : consDiagramColZero gs'.toFinset D.shiftLeft.ghost = D.ghost := by
        rw [hgs'_eq]; exact consDiagramColZero_diagramColSet_shiftDiagramLeft D.ghost
      rw [h1, h2]; exact D.disjoint
    rw [dite_eq_left hdisj_fin]
    refine congrArg some
      (DiagramPair.ext (consDiagramColZero_diagramColSet_shiftDiagramLeft D.kohnert) ?_)
    dsimp only
    rw [hgs'_eq]
    exact consDiagramColZero_diagramColSet_shiftDiagramLeft D.ghost

private theorem psiRecAux_phiRecAux (fuel : ℕ) :
    ∀ (M : ℕ) (α : Fin n → ℕ) (T D : DiagramPair n),
      (∀ i : Fin n, α i ≤ M) →
      (∀ p ∈ T.cells, p.2 < fuel) →
      inRsvtImg α T →
      phiRecAux fuel α T = some D →
      psiRecAux fuel α D = some T := by
  induction fuel with
  | zero =>
    intro M α T D _ hfuel hT hphi
    have hK0 : T.kohnert = ∅ := by
      ext p; simp only [Finset.notMem_empty, iff_false]
      intro hp; have := hfuel p (T.kohnert_subset_cells hp); omega
    have hG0 : T.ghost = ∅ := by
      ext p; simp only [Finset.notMem_empty, iff_false]
      intro hp; have := hfuel p (T.ghost_subset_cells hp); omega
    have hK0_of := ofDiagram_kohnert_mem_image_rssytOfComp (inRsvtImg_iff.mp hT)
    rw [image_toDiagramPair_rssytOfComp_eq_kohnertDiagrams] at hK0_of
    rcases Finset.mem_image.mp hK0_of with ⟨K', hK'_kd, hK'_eq⟩
    have hk : (kohnertLabel α ∅).isSome := by
      have : K' = ∅ := (DiagramPair.ofDiagram_injective hK'_eq).trans hK0
      exact isSome_kohnertLabel_iff.mpr (this ▸ hK'_kd)
    rw [phiRecAux_zero] at hphi
    simp only [hK0, hG0, hk, and_self, ↓reduceIte, Option.some.injEq] at hphi
    subst hphi
    rw [psiRecAux_zero]
    simp [hK0, hG0, hk]
  | succ m ih =>
    intro M α T D hM hfuel hT hphi
    have hTK_of := ofDiagram_kohnert_mem_image_rssytOfComp (inRsvtImg_iff.mp hT)
    rw [image_toDiagramPair_rssytOfComp_eq_kohnertDiagrams] at hTK_of
    rcases Finset.mem_image.mp hTK_of with ⟨K', hK'_kd, hK'_eq⟩
    have hTK_kd : T.kohnert ∈ kohnertDiagrams α :=
      (DiagramPair.ofDiagram_injective hK'_eq) ▸ hK'_kd
    have hk_T : (kohnertLabel α T.kohnert).isSome := isSome_kohnertLabel_iff.mpr hTK_kd
    obtain ⟨_, _, ht_rsvt⟩ :=
      mem_image_toDiagramPair_rsvtOfComp_iff_peel.mp (inRsvtImg_iff.mp hT)
    have hcol0T : diagramColSet T.kohnert 0 = T.colZeroKohnert := by
      ext r; simp [mem_diagramColSet_iff, mem_colZeroKohnert_iff]
    have hK_eq : consDiagramColZero T.colZeroKohnert T.shiftLeft.kohnert = T.kohnert := by
      rw [← hcol0T]
      exact consDiagramColZero_diagramColSet_shiftDiagramLeft T.kohnert
    rw [phiRecAux_succ, ite_eq_left hk_T, hK_eq, Option.bind_eq_some_iff] at hphi
    rcases hphi with ⟨⟨Dm, gs⟩, hfl, hd_bind⟩
    rw [Option.bind_eq_some_iff] at hd_bind
    rcases hd_bind with ⟨d, hd_rec, hdisj_step⟩
    split_ifs at hdisj_step with hdisj_D
    rcases Option.some.inj hdisj_step with rfl
    let es := (List.finRange n).reverse.filter (· ∈ T.colZeroGhost)
    have hpw_fin : (List.finRange n).Pairwise (· < ·) := by
      rw [List.pairwise_iff_getElem]; intro i j hi hj hij; simp [hij]
    have hpw_es : es.Pairwise (· > ·) :=
      List.Pairwise.filter _ (List.pairwise_reverse.mpr hpw_fin)
    have hdisj_es : ∀ e ∈ es, e ∉ diagramColSet T.kohnert 0 := by
      intro e he
      rw [hcol0T]
      simp only [es, List.mem_filter, List.mem_reverse, List.mem_finRange, true_and] at he
      exact Finset.disjoint_left.mp T.disjoint_colZero.symm (of_decide_eq_true he)
    obtain ⟨hDm_kd, _, hgs_nodup, hgs_not, hgs_union, hDm_sh⟩ :=
      flatList_colZero_properties hpw_es hdisj_es hfl
    have hes_eq : es.toFinset = T.colZeroGhost := by ext r; simp [es]
    rw [hes_eq] at hgs_union
    let L₁' := diagramColSet Dm 0
    have hDm_peel := mem_kohnertDiagrams_iff_peel.mp hDm_kd
    have ht_kd_new : T.shiftLeft.kohnert ∈ kohnertDiagrams (peelComp (compMaxBelow α L₁')) := by
      change shiftDiagramLeft T.kohnert ∈ _
      rw [← hDm_sh]
      exact hDm_peel.2
    have ht_rsvt_new : inRsvtImg (peelComp (compMaxBelow α L₁')) T.shiftLeft :=
      inRsvtImg_iff.mpr (mem_rsvtOfComp_of_kohnertDiagrams ht_rsvt ht_kd_new)
    have hM1 : ∀ i : Fin n, α i ≤ M + 1 := fun i ↦ (hM i).trans (Nat.le_succ M)
    have hγ_le : ∀ i : Fin n, peelComp (compMaxBelow α L₁') i ≤ M :=
      peelComp_compMaxBelow_le_of_le_succ hM1 hDm_peel.1
    have hm_t : ∀ p ∈ T.shiftLeft.cells, p.2 < m := by
      intro ⟨r, c⟩ hp
      rw [cells_shiftLeft, mem_shiftDiagramLeft_iff] at hp
      have := hfuel (r, c + 1) hp; omega
    let D : DiagramPair n :=
      ⟨consDiagramColZero L₁' d.kohnert, consDiagramColZero gs.toFinset d.ghost, hdisj_D⟩
    have hD_col0K : D.colZeroKohnert = L₁' := by
      ext r; simp [D, mem_colZeroKohnert_iff]
    have hD_col0G : D.colZeroGhost = gs.toFinset := by
      ext r; simp [D, mem_colZeroGhost_iff]
    have hD_sh : D.shiftLeft = d :=
      DiagramPair.ext (shiftDiagramLeft_consDiagramColZero _ _)
        (shiftDiagramLeft_consDiagramColZero _ _)
    have hpsi_d : psiRecAux m (peelComp (compMaxBelow α L₁')) d = some T.shiftLeft :=
      ih M (peelComp (compMaxBelow α L₁')) T.shiftLeft d hγ_le hm_t ht_rsvt_new hd_rec
    let gs_asc := (List.finRange n).filter (· ∈ D.colZeroGhost)
    have hpw_gs : gs_asc.Pairwise (· < ·) := List.Pairwise.filter _ hpw_fin
    have hnodup_gs : gs_asc.Nodup := List.Nodup.filter _ (List.nodup_finRange n)
    have hperm_gs : gs_asc.Perm gs :=
      (List.perm_ext_iff_of_nodup hnodup_gs hgs_nodup).mpr fun x ↦ by simp [gs_asc, hD_col0G]
    obtain ⟨es', hperm_es', hfin_es', hsh⟩ :=
      sharpList_after_flatList hpw_es hdisj_es hfl hperm_gs hpw_gs
    have hcons_Dm : consDiagramColZero L₁' T.shiftLeft.kohnert = Dm := by
      change consDiagramColZero (diagramColSet Dm 0) (shiftDiagramLeft T.kohnert) = Dm
      rw [← hDm_sh, consDiagramColZero_diagramColSet_shiftDiagramLeft]
    have hsh_D : sharpList α gs_asc (consDiagramColZero L₁' T.shiftLeft.kohnert) =
        some (T.kohnert, es') := by
      rw [hcons_Dm]; exact hsh
    have hk_D : (kohnertLabel α D.kohnert).isSome := by
      rw [isSome_kohnertLabel_iff, mem_kohnertDiagrams_iff_peel]
      have hd_kkd : d ∈ kKohnertDiagrams (peelComp (compMaxBelow α L₁')) := by
        obtain ⟨D', hopt', hD'kkd, _, _⟩ :=
          phiMapOpt_eq_some_of_mem_image_rsvtOfComp (inRsvtImg_iff.mp ht_rsvt_new)
        rw [← phiRecAux_eq_phiMapOpt m _ T.shiftLeft hm_t, hd_rec, Option.some.injEq] at hopt'
        exact hopt' ▸ hD'kkd
      have hD_col0K' : diagramColSet D.kohnert 0 = L₁' := by
        ext r; rw [mem_diagramColSet_iff, ← mem_colZeroKohnert_iff, hD_col0K]
      have hD_shK' : shiftDiagramLeft D.kohnert = d.kohnert := congrArg DiagramPair.kohnert hD_sh
      refine ⟨hD_col0K'.symm ▸ hDm_peel.1, ?_⟩
      rw [hD_col0K', hD_shK']
      exact kohnert_mem_kohnertDiagrams_of_mem_kKohnertDiagrams hd_kkd
    have hes'_eq : es'.toFinset = T.colZeroGhost := hfin_es'.trans hes_eq
    have hdisj_fin : Disjoint T.kohnert (consDiagramColZero es'.toFinset T.shiftLeft.ghost) := by
      have h2 : consDiagramColZero es'.toFinset T.shiftLeft.ghost = T.ghost := by
        rw [hes'_eq]
        have hcol0G_T : diagramColSet T.ghost 0 = T.colZeroGhost := by
          ext r; simp [mem_diagramColSet_iff, mem_colZeroGhost_iff]
        rw [← hcol0G_T]
        exact consDiagramColZero_diagramColSet_shiftDiagramLeft T.ghost
      rw [h2]; exact T.disjoint
    have hcons_eq : (⟨T.kohnert, consDiagramColZero es'.toFinset T.shiftLeft.ghost,
        hdisj_fin⟩ : DiagramPair n) = T := by
      refine DiagramPair.ext rfl ?_
      dsimp only
      rw [hes'_eq]
      have hcol0G_T : diagramColSet T.ghost 0 = T.colZeroGhost := by
        ext r; simp [mem_diagramColSet_iff, mem_colZeroGhost_iff]
      rw [← hcol0G_T]
      exact consDiagramColZero_diagramColSet_shiftDiagramLeft T.ghost
    rw [psiRecAux_succ, ite_eq_left hk_D]
    change (psiRecAux m (peelComp (compMaxBelow α D.colZeroKohnert)) D.shiftLeft).bind
      (fun t₀ ↦
        (sharpList α ((List.finRange n).filter (· ∈ D.colZeroGhost))
          (consDiagramColZero D.colZeroKohnert t₀.kohnert)).bind fun ⟨Dm₀, ks₀⟩ ↦
          if hdisj₀ : Disjoint Dm₀ (consDiagramColZero ks₀.toFinset t₀.ghost) then
            some ⟨Dm₀, consDiagramColZero ks₀.toFinset t₀.ghost, hdisj₀⟩
          else none) = some T
    rw [hD_col0K, hD_sh, hpsi_d, Option.bind_some]
    change (sharpList α gs_asc (consDiagramColZero L₁' T.shiftLeft.kohnert)).bind
      (fun ⟨Dm₀, ks₀⟩ ↦
        if hdisj₀ : Disjoint Dm₀ (consDiagramColZero ks₀.toFinset T.shiftLeft.ghost) then
          some ⟨Dm₀, consDiagramColZero ks₀.toFinset T.shiftLeft.ghost, hdisj₀⟩
        else none) = some T
    rw [hsh_D, Option.bind_some]
    dsimp only
    rw [dite_eq_left hdisj_fin]
    exact congrArg some hcons_eq

/-- Left-inverse property: $\Phi_\alpha(\Psi_\alpha(D)) = D$ for every
$D \in \mathrm{KKD}(\alpha)$. -/
theorem phiMap_psiMap {α : Fin n → ℕ} {D : DiagramPair n} (hD : D ∈ kKohnertDiagrams α) :
    phiMap α (psiMap α D) = D := by
  let fuel := (D.cells.image Prod.snd).sup id + 1
  have hfuel : ∀ p ∈ D.cells, p.2 < fuel := fun p hp ↦ by
    have hle : p.2 ≤ (D.cells.image Prod.snd).sup id :=
      Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
    omega
  obtain ⟨T, hrec, _, _, hcells, _⟩ := psiRecAux_wellDefined fuel (Finset.univ.sup α) α D
    (fun i ↦ Finset.le_sup (f := α) (Finset.mem_univ i)) hfuel hD
  have hpsi_opt : psiMapOpt α D = some T := by
    rw [← psiRecAux_eq_psiMapOpt fuel α D hfuel]; exact hrec
  have hpsi_val : psiMap α D = T := by rw [psiMap_def, hpsi_opt, Option.getD_some]
  have hfuel_T : ∀ p ∈ T.cells, p.2 < fuel := fun p hp ↦ hfuel p (hcells ▸ hp)
  have hphi_rec := phiRecAux_psiRecAux fuel (Finset.univ.sup α) α D T
    (fun i ↦ Finset.le_sup (f := α) (Finset.mem_univ i)) hfuel hD hrec
  rw [hpsi_val, phiMap_def, ← phiRecAux_eq_phiMapOpt fuel α T hfuel_T, hphi_rec, Option.getD_some]

/-- Right-inverse property: $\Psi_\alpha(\Phi_\alpha(T)) = T$ for every
$T \in \mathrm{RSVT}(\alpha)$. -/
theorem psiMap_phiMap {α : Fin n → ℕ} {T : DiagramPair n}
    (hT : T ∈ (rsvtOfComp α).image (toDiagramPair n)) :
    psiMap α (phiMap α T) = T := by
  let fuel := (T.cells.image Prod.snd).sup id + 1
  have hfuel : ∀ p ∈ T.cells, p.2 < fuel := fun p hp ↦ by
    have hle : p.2 ≤ (T.cells.image Prod.snd).sup id :=
      Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
    omega
  obtain ⟨D, hrec, _, hcells, _⟩ := phiRecAux_wellDefined fuel (Finset.univ.sup α) α T
    (fun i ↦ Finset.le_sup (f := α) (Finset.mem_univ i)) hfuel (inRsvtImg_iff.mpr hT)
  have hphi_opt : phiMapOpt α T = some D := by
    rw [← phiRecAux_eq_phiMapOpt fuel α T hfuel]; exact hrec
  have hphi_val : phiMap α T = D := by rw [phiMap_def, hphi_opt, Option.getD_some]
  have hfuel_D : ∀ p ∈ D.cells, p.2 < fuel := fun p hp ↦ hfuel p (hcells ▸ hp)
  have hpsi_rec := psiRecAux_phiRecAux fuel (Finset.univ.sup α) α T D
    (fun i ↦ Finset.le_sup (f := α) (Finset.mem_univ i)) hfuel (inRsvtImg_iff.mpr hT) hrec
  rw [hphi_val, psiMap_def, ← psiRecAux_eq_psiMapOpt fuel α D hfuel_D, hpsi_rec, Option.getD_some]

/-- Identity restriction on $\mathrm{KD}(\alpha)$: when $K \in \mathrm{KD}(\alpha)$,
$\Psi_\alpha((K, \emptyset)) = (K, \emptyset)$. -/
theorem psiMap_ofDiagram_eq_self {α : Fin n → ℕ} {K : Diagram n} (hK : K ∈ kohnertDiagrams α) :
    psiMap α (DiagramPair.ofDiagram K) = DiagramPair.ofDiagram K := by
  have hopt : psiMapOpt α (DiagramPair.ofDiagram K) = some (DiagramPair.ofDiagram K) := by
    rw [psiMapOpt_def, ofDiagram_kohnert, ofDiagram_ghost, sharpDiagOp_def,
      ite_eq_left (isSome_kohnertLabel_iff.mpr hK), sharpCellsList_empty, List.foldlM_nil,
      Option.pure_def, Option.map_some]
    congr 1
    refine DiagramPair.ext rfl ?_
    ext ⟨r, c⟩; simp [DiagramPair.cells_def]
  rw [psiMap_def, hopt, Option.getD_some]

/-- Identity restriction on $\mathrm{KD}(\alpha) = \mathrm{RSSYT}(\alpha)$: when
$K \in \mathrm{KD}(\alpha)$, $\Phi_\alpha((K, \emptyset)) = (K, \emptyset)$. -/
theorem phiMap_ofDiagram_eq_self {α : Fin n → ℕ} {K : Diagram n} (hK : K ∈ kohnertDiagrams α) :
    phiMap α (DiagramPair.ofDiagram K) = DiagramPair.ofDiagram K := by
  have hopt : phiMapOpt α (DiagramPair.ofDiagram K) = some (DiagramPair.ofDiagram K) := by
    rw [phiMapOpt_def, ofDiagram_kohnert, ofDiagram_ghost, flatDiagOp_def,
      ite_eq_left (isSome_kohnertLabel_iff.mpr hK), flatCellsList_empty, List.foldlM_nil,
      Option.pure_def, Option.map_some]
    congr 1
    refine DiagramPair.ext rfl ?_
    ext ⟨r, c⟩; simp [DiagramPair.cells_def]
  rw [phiMap_def, hopt, Option.getD_some]

/-- Explicit equivalence between $K$-Kohnert diagrams $\mathrm{KKD}(\alpha)$ and the diagram-pair
image of $\mathrm{RSVT}(\alpha)$. -/
def kKohnertDiagramsEquivRsvtOfComp (α : Fin n → ℕ) :
    {D : DiagramPair n // D ∈ kKohnertDiagrams α} ≃
      {T : DiagramPair n // T ∈ (rsvtOfComp α).image (toDiagramPair n)} where
  toFun D := ⟨psiMap α D.1, psiMap_mem_image_rsvtOfComp D.2⟩
  invFun T := ⟨phiMap α T.1, phiMap_mem_kKohnertDiagrams T.2⟩
  left_inv D := Subtype.ext (phiMap_psiMap D.2)
  right_inv T := Subtype.ext (psiMap_phiMap T.2)

/-- Explicit bijection between $K$-Kohnert diagrams $\mathrm{KKD}(\alpha)$ and reverse set-valued
tableaux $\mathrm{RSVT}(\alpha)$. -/
def kKohnertDiagramsEquivRsvt (α : Fin n → ℕ) :
    {D : DiagramPair n // D ∈ kKohnertDiagrams α} ≃
      {T : ReverseSetValuedTableau // T ∈ rsvtOfComp α} :=
  (kKohnertDiagramsEquivRsvtOfComp α).trans
    { toFun := fun D ↦
        ⟨(rsvtEquivDiagramPair n |>.symm ⟨D.1,
          let ⟨T, hT, hTD⟩ := Finset.mem_image.mp D.2
          hTD ▸ isRsvtDiagramPair_toDiagramPair
            (fun _ _ _ hx ↦ entry_lt_of_leftKey_le (mem_rsvtOfComp_iff.mp hT) hx)⟩).1,
         by
          rcases Finset.mem_image.mp D.2 with ⟨T, hT, hTD⟩
          have hT_lt : ∀ i j x, x ∈ T.entry i j → x < n :=
            fun _ _ _ hx ↦ entry_lt_of_leftKey_le (mem_rsvtOfComp_iff.mp hT) hx
          have hR := isRsvtDiagramPair_toDiagramPair hT_lt
          have heq_sub : (⟨D.1, hTD ▸ hR⟩ : {P : DiagramPair n // IsRsvtDiagramPair P}) =
              ⟨toDiagramPair n T, hR⟩ := Subtype.ext hTD.symm
          rw [heq_sub, rsvtEquivDiagramPair_symm_apply ⟨toDiagramPair n T, hR⟩]
          have hopt := Option.some.inj
            ((rsvtOfDiagramPairOpt_eq_some_iff).mpr ⟨hR, rfl⟩
              |>.symm.trans (rsvtOfDiagramPairOpt_toDiagramPair hT_lt))
          rw [hopt]
          exact hT⟩
      invFun := fun T ↦ ⟨toDiagramPair n T.1, Finset.mem_image_of_mem _ T.2⟩
      left_inv := fun D ↦ by
        rcases Finset.mem_image.mp D.2 with ⟨T, hT, hTD⟩
        apply Subtype.ext
        dsimp only
        rw [rsvtEquivDiagramPair_symm_apply ⟨D.1, _⟩, toDiagramPair_rsvtOfDiagramPair]
      right_inv := fun T ↦ by
        apply Subtype.ext
        dsimp only
        have hT_lt : ∀ i j x, x ∈ T.1.entry i j → x < n :=
          fun _ _ _ hx ↦ entry_lt_of_leftKey_le (mem_rsvtOfComp_iff.mp T.2) hx
        have hR := isRsvtDiagramPair_toDiagramPair hT_lt
        have heq_sub : (⟨toDiagramPair n T.1, hR⟩ : {P : DiagramPair n // IsRsvtDiagramPair P}) =
            rsvtEquivDiagramPair n ⟨T.1, hT_lt⟩ := rfl
        rw [heq_sub, Equiv.symm_apply_apply] }

/-- Applying `toDiagramPair n` to `(kKohnertDiagramsEquivRsvt α D).1` evaluates to
`psiMap α D.1`. -/
@[simp] theorem toDiagramPair_kKohnertDiagramsEquivRsvt (α : Fin n → ℕ)
    (D : {D : DiagramPair n // D ∈ kKohnertDiagrams α}) :
    toDiagramPair n (kKohnertDiagramsEquivRsvt α D).1 = psiMap α D.1 := by
  dsimp only [kKohnertDiagramsEquivRsvt, Equiv.trans_apply, kKohnertDiagramsEquivRsvtOfComp,
    Equiv.coe_fn_mk]
  rw [rsvtEquivDiagramPair_symm_apply, toDiagramPair_rsvtOfDiagramPair]

/-- Applying `(kKohnertDiagramsEquivRsvt α).symm` to `T` evaluates to
`phiMap α (toDiagramPair n T.1)`. -/
theorem kKohnertDiagramsEquivRsvt_symm_coe (α : Fin n → ℕ)
    (T : {T : ReverseSetValuedTableau // T ∈ rsvtOfComp α}) :
    ((kKohnertDiagramsEquivRsvt α).symm T).1 = phiMap α (toDiagramPair n T.1) := rfl

/-- `kKohnertDiagramsEquivRsvt α` preserves composition weight. -/
@[simp] theorem compWeight_kKohnertDiagramsEquivRsvt (α : Fin n → ℕ)
    (D : {D : DiagramPair n // D ∈ kKohnertDiagrams α}) :
    (kKohnertDiagramsEquivRsvt α D).1.compWeight n = D.1.weight := by
  rw [← weight_toDiagramPair, toDiagramPair_kKohnertDiagramsEquivRsvt, weight_psiMap D.2]

/-- `kKohnertDiagramsEquivRsvt α` preserves excess. -/
@[simp] theorem excess_kKohnertDiagramsEquivRsvt (α : Fin n → ℕ)
    (D : {D : DiagramPair n // D ∈ kKohnertDiagrams α}) :
    (kKohnertDiagramsEquivRsvt α D).1.excess = D.1.excess := by
  have hT_lt : ∀ i j x, x ∈ (kKohnertDiagramsEquivRsvt α D).1.entry i j → x < n :=
    fun _ _ _ hx ↦ entry_lt_of_leftKey_le
      (mem_rsvtOfComp_iff.mp (kKohnertDiagramsEquivRsvt α D).2) hx
  rw [← excess_toDiagramPair hT_lt, toDiagramPair_kKohnertDiagramsEquivRsvt, excess_psiMap D.2]

/-- `(kKohnertDiagramsEquivRsvt α).symm` preserves composition weight. -/
@[simp] theorem weight_kKohnertDiagramsEquivRsvt_symm (α : Fin n → ℕ)
    (T : {T : ReverseSetValuedTableau // T ∈ rsvtOfComp α}) :
    ((kKohnertDiagramsEquivRsvt α).symm T).1.weight = T.1.compWeight n := by
  rw [kKohnertDiagramsEquivRsvt_symm_coe,
    weight_phiMap (Finset.mem_image_of_mem _ T.2), weight_toDiagramPair]

/-- `(kKohnertDiagramsEquivRsvt α).symm` preserves excess. -/
@[simp] theorem excess_kKohnertDiagramsEquivRsvt_symm (α : Fin n → ℕ)
    (T : {T : ReverseSetValuedTableau // T ∈ rsvtOfComp α}) :
    ((kKohnertDiagramsEquivRsvt α).symm T).1.excess = T.1.excess := by
  have hT_lt : ∀ i j x, x ∈ T.1.entry i j → x < n :=
    fun _ _ _ hx ↦ entry_lt_of_leftKey_le (mem_rsvtOfComp_iff.mp T.2) hx
  rw [kKohnertDiagramsEquivRsvt_symm_coe,
    excess_phiMap (Finset.mem_image_of_mem _ T.2), excess_toDiagramPair hT_lt]

/-- Equality of the $K$-Kohnert generating polynomial and the Lascoux polynomial: for every weak
composition $\alpha$ and every commutative semiring $R$, `kKohnertPolynomial R β α` equals
`lascouxPolynomial R β α`. -/
theorem kKohnertPolynomial_eq_lascouxPolynomial (R : Type*) [CommSemiring R] (β : R)
    (α : Fin n → ℕ) :
    kKohnertPolynomial R β α = lascouxPolynomial R β α := by
  rw [kKohnertPolynomial_def, lascouxPolynomial_eq_sum_image_toDiagramPair]
  refine Finset.sum_bij (fun D _ ↦ psiMap α D)
    (fun _ hD ↦ psiMap_mem_image_rsvtOfComp hD)
    (fun D₁ hD₁ D₂ hD₂ heq ↦ by
      rw [← phiMap_psiMap hD₁, ← phiMap_psiMap hD₂, heq])
    (fun T hT ↦ ⟨phiMap α T, phiMap_mem_kKohnertDiagrams hT, psiMap_phiMap hT⟩)
    (fun D hD ↦ by rw [excess_psiMap hD, weight_psiMap hD])

/-- Specialization at $\beta = 0$: $\mathfrak{L}^{(0)}_\alpha = \kappa_\alpha$ over any
commutative ring. -/
theorem lascouxPolynomial_zero_eq_keyPolynomial (R : Type*) [CommRing R] (α : Fin n → ℕ) :
    lascouxPolynomial R 0 α = keyPolynomial R α := by
  rw [lascouxPolynomial_zero, rssytKeyPolynomial_eq_keyPolynomial]

end MainTheorem

/-! ### Concrete Examples (`\label{eg_021k}`, Examples 2.12, 3.2, and 3.5) -/

section ConcreteExamples


/-- Concrete $K$-Kohnert diagram pair for $\alpha = (0, 2, 1)$ (`![0, 2, 1]`) with Kohnert cells
`{(0, 0), (1, 0), (0, 1)}` and ghost cells `{(2, 0), (1, 1)}`. -/
def witnessKkdZeroTwoOne : DiagramPair 3 :=
  ⟨{((0 : Fin 3), 0), ((1 : Fin 3), 0), ((0 : Fin 3), 1)},
    {((2 : Fin 3), 0), ((1 : Fin 3), 1)}, by decide⟩

/-- Defining equation for `witnessKkdZeroTwoOne`. -/
theorem witnessKkdZeroTwoOne_def :
    witnessKkdZeroTwoOne =
      ⟨{((0 : Fin 3), 0), ((1 : Fin 3), 0), ((0 : Fin 3), 1)},
        {((2 : Fin 3), 0), ((1 : Fin 3), 1)}, by decide⟩ := rfl

private lemma witness_flatStep1 :
    flatCellOp (![0, 2, 1] : Fin 3 → ℕ) ((0 : Fin 3), 0)
      {((1 : Fin 3), 0), ((1 : Fin 3), 1), ((2 : Fin 3), 0)} =
      some {((0 : Fin 3), 0), ((1 : Fin 3), 0), ((1 : Fin 3), 1)} := by
  rw [flatCellOp_zero, flatOp_line2534_second_component_ne.2.2.2.1]; rfl

private lemma witness_flatStep2 :
    flatCellOp (![0, 2, 1] : Fin 3 → ℕ) ((0 : Fin 3), 1)
      {((0 : Fin 3), 0), ((1 : Fin 3), 0), ((1 : Fin 3), 1)} =
      some {((0 : Fin 3), 0), ((1 : Fin 3), 0), ((0 : Fin 3), 1)} := by
  let K₀ : Diagram 3 := {((0 : Fin 3), 0), ((1 : Fin 3), 0), ((1 : Fin 3), 1)}
  have hk : (kohnertLabel (![0, 2, 1] : Fin 3 → ℕ) K₀).isSome = true := by
    rw [isSome_kohnertLabel_iff, kohnertDiagrams_finThree_zero_two_one]
    decide
  have hS : ((diagramColSet K₀ 1).filter fun r' ↦
      (0 : Fin 3) ≤ r' ∧
        (kohnertLabel (![0, 2, 1] : Fin 3 → ℕ) (replaceCellInCol K₀ 1 r' 0)).isSome) = {1} := by
    ext r'
    simp only [Finset.mem_filter, Finset.mem_singleton, isSome_kohnertLabel_iff,
      kohnertDiagrams_finThree_zero_two_one]
    fin_cases r' <;> decide
  have hne : ((diagramColSet K₀ 1).filter fun r' ↦
      (0 : Fin 3) ≤ r' ∧
        (kohnertLabel (![0, 2, 1] : Fin 3 → ℕ) (replaceCellInCol K₀ 1 r' 0)).isSome).Nonempty :=
    hS ▸ Finset.singleton_nonempty 1
  have hmin : ((diagramColSet K₀ 1).filter fun r' ↦
      (0 : Fin 3) ≤ r' ∧
        (kohnertLabel (![0, 2, 1] : Fin 3 → ℕ) (replaceCellInCol K₀ 1 r' 0)).isSome).min' hne =
      1 := by
    simp [hS]
  rw [flatCellOp_def]
  dsimp only
  rw [ite_eq_left hk, dite_eq_left hne, hmin]
  exact congrArg some (by decide)

private lemma witness_phiMap_eq :
    phiMap (![0, 2, 1] : Fin 3 → ℕ) (toDiagramPair 3 witnessRsvtZeroTwoOne) =
      witnessKkdZeroTwoOne := by
  rw [witnessRsvtZeroTwoOne_mem_rsvtOfComp.2.1, phiMap_def, phiMapOpt_def, flatDiagOp_def]
  have hk : (kohnertLabel (![0, 2, 1] : Fin 3 → ℕ)
      {((1 : Fin 3), 0), ((1 : Fin 3), 1), ((2 : Fin 3), 0)}).isSome = true := by
    rw [isSome_kohnertLabel_iff, kohnertDiagrams_finThree_zero_two_one]
    decide
  have hlist : flatCellsList ({((0 : Fin 3), 0), ((0 : Fin 3), 1)} : Diagram 3) =
      [((0 : Fin 3), 0), ((0 : Fin 3), 1)] := by
    decide
  have hfold : List.foldlM (fun D p ↦ flatCellOp (![0, 2, 1] : Fin 3 → ℕ) p D)
      {((1 : Fin 3), 0), ((1 : Fin 3), 1), ((2 : Fin 3), 0)}
      [((0 : Fin 3), 0), ((0 : Fin 3), 1)] =
      some {((0 : Fin 3), 0), ((1 : Fin 3), 0), ((0 : Fin 3), 1)} := by
    rw [List.foldlM_cons, witness_flatStep1]
    dsimp only [Bind.bind, Option.bind]
    rw [List.foldlM_cons, witness_flatStep2]
    rfl
  dsimp only
  rw [ite_eq_left hk, hlist, hfold, Option.map_some, Option.getD_some]
  exact DiagramPair.ext (by decide) (by decide)

attribute [local irreducible] phiMap psiMap

/-- Concrete bijection witness on $\alpha = (0, 2, 1)$ (`![0, 2, 1]`): `witnessKkdZeroTwoOne` in
`kKohnertDiagrams α` and `toDiagramPair 3 witnessRsvtZeroTwoOne` in
`(rsvtOfComp α).image (toDiagramPair 3)` correspond to each other under `psiMap α` and `phiMap α`
with equal weight and excess. -/
theorem witness_zero_two_one_bijection :
    witnessKkdZeroTwoOne ∈ kKohnertDiagrams (![0, 2, 1] : Fin 3 → ℕ) ∧
      toDiagramPair 3 witnessRsvtZeroTwoOne ∈
        (rsvtOfComp (![0, 2, 1] : Fin 3 → ℕ)).image (toDiagramPair 3) ∧
      psiMap (![0, 2, 1] : Fin 3 → ℕ) witnessKkdZeroTwoOne =
        toDiagramPair 3 witnessRsvtZeroTwoOne ∧
      phiMap (![0, 2, 1] : Fin 3 → ℕ) (toDiagramPair 3 witnessRsvtZeroTwoOne) =
        witnessKkdZeroTwoOne ∧
      (toDiagramPair 3 witnessRsvtZeroTwoOne).weight = witnessKkdZeroTwoOne.weight ∧
      (toDiagramPair 3 witnessRsvtZeroTwoOne).excess = witnessKkdZeroTwoOne.excess := by
  have hT : toDiagramPair 3 witnessRsvtZeroTwoOne ∈
      (rsvtOfComp (![0, 2, 1] : Fin 3 → ℕ)).image (toDiagramPair 3) :=
    toDiagramPair_witnessRsvtZeroTwoOne_notMem_kKohnertDiagrams.2.1
  have hphi := witness_phiMap_eq
  have hD : witnessKkdZeroTwoOne ∈ kKohnertDiagrams (![0, 2, 1] : Fin 3 → ℕ) := by
    rw [← hphi]
    exact phiMap_mem_kKohnertDiagrams (n := 3) (α := (![0, 2, 1] : Fin 3 → ℕ)) hT
  have hpsi : psiMap (![0, 2, 1] : Fin 3 → ℕ) witnessKkdZeroTwoOne =
      toDiagramPair 3 witnessRsvtZeroTwoOne := by
    rw [← hphi]
    exact psiMap_phiMap (n := 3) (α := (![0, 2, 1] : Fin 3 → ℕ)) hT
  have hwt : (toDiagramPair 3 witnessRsvtZeroTwoOne).weight = witnessKkdZeroTwoOne.weight := by
    rw [← hphi, weight_phiMap (n := 3) (α := (![0, 2, 1] : Fin 3 → ℕ)) hT]
  have hex : (toDiagramPair 3 witnessRsvtZeroTwoOne).excess = witnessKkdZeroTwoOne.excess := by
    rw [← hphi, excess_phiMap (n := 3) (α := (![0, 2, 1] : Fin 3 → ℕ)) hT]
  exact ⟨hD, hT, hpsi, hphi, hwt, hex⟩

/-- Concrete non-equality witness on $\alpha = (0, 2, 1)$ (`![0, 2, 1]`): both
`kKohnertDiagrams α` and `(rsvtOfComp α).image (toDiagramPair 3)` have cardinality `11`, yet they
differ as sets of diagram pairs. -/
theorem kKohnertDiagrams_ne_image_rsvtOfComp_zero_two_one :
    ((rsvtOfComp (![0, 2, 1] : Fin 3 → ℕ)).image (toDiagramPair 3)).card = 11 ∧
      kKohnertDiagrams (![0, 2, 1] : Fin 3 → ℕ) ≠
        (rsvtOfComp (![0, 2, 1] : Fin 3 → ℕ)).image (toDiagramPair 3) := by
  refine ⟨toDiagramPair_witnessRsvtZeroTwoOne_notMem_kKohnertDiagrams.1, fun heq ↦ ?_⟩
  have hmem := toDiagramPair_witnessRsvtZeroTwoOne_notMem_kKohnertDiagrams.2.1
  rw [← heq] at hmem
  exact toDiagramPair_witnessRsvtZeroTwoOne_notMem_kKohnertDiagrams.2.2 hmem

end ConcreteExamples

end Papers.arxiv_2206_08993
