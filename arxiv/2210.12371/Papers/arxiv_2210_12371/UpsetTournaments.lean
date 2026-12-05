module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matt Burnham, "Structure of singular and
   nonsingular tournament matrices", arXiv:2210.12371 (v1), https://arxiv.org/abs/2210.12371.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12371.ComponentDeterminant
public import Papers.arxiv_2210_12371.UpsetStructure
public import Papers.arxiv_2210_12371.TournamentBasics

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Burzio–Demaria's Theorem for Upset Tournaments (`arXiv:2210.12371v1`)

This module formalizes Burzio–Demaria's characterization of upset tournaments (`thm:upset`) from
Section 3 of Matt Burnham, *Structure of singular and nonsingular tournament matrices*
(`arXiv:2210.12371v1`, `main.tex`), building on
`Papers.arxiv_2210_12371.ComponentDeterminant`, `Papers.arxiv_2210_12371.UpsetStructure`, and
`Papers.arxiv_2210_12371.TournamentBasics`.

## Main declarations

- `threeCycleCount_ge_card_sub_two_of_isStronglyConnected`: every strongly connected tournament
  on `n ≥ 3` vertices contains at least `n - 2` directed `3`-cycles (`thm:upset`).
- `threeCycleCount_eq_card_sub_two_iff_isUpsetTournament`: a strongly connected tournament on
  `n ≥ 3` vertices has `n - 2` directed `3`-cycles iff it is an upset tournament (`thm:upset`).
- `threeCycleCount_ge_card_sub_two_of_isTournamentMatrix`,
  `threeCycleCount_eq_card_sub_two_iff_isUpsetTournament_of_isTournamentMatrix`: tournament-matrix
  corollaries of `thm:upset` over any commutative ring with `2 ≠ 0`.

## Source correspondence

- `main.tex`: Section 3 (`lines 336-339`).
-/

public section

namespace Papers.arxiv_2210_12371

open Matrix Finset

/-! ### 1. Burzio–Demaria's `3`-Cycle Characterization of Upset Tournaments -/

private lemma isUpsetTournament_fin_of_path {n : ℕ} {D : Digraph (Fin n)} (hD : D.IsTournament)
    (hn3 : 3 ≤ n) {P : List (Fin n)}
    (hP : (Digraph.ofLinearOrder (inferInstance : LinearOrder (Fin n))).IsDirectedPath P)
    (hhead : P.head? = some ⟨0, by omega⟩) (hlast : P.getLast? = some ⟨n - 1, by omega⟩)
    (hle : ∀ u v : Fin n,
      (reversePath (Digraph.ofLinearOrder (inferInstance : LinearOrder (Fin n))) P).Adj u v →
      D.Adj u v) :
    IsUpsetTournament D := by
  let L := Digraph.ofLinearOrder (inferInstance : LinearOrder (Fin n))
  have hL : L.IsTournament := Digraph.isTournament_ofLinearOrder _
  change D.IsUpsetTournament; rw [Digraph.isUpsetTournament_def]; exact ⟨by simpa using hn3, L, ⟨0,
    by omega⟩,
    ⟨n - 1, by omega⟩, P, hL, ⟨fun _ _ _ h1 h2 ↦ lt_trans h1 h2⟩,
    by simp [L, ofLinearOrder_fin_outDegree], by simp [L, ofLinearOrder_fin_outDegree],
    ⟨hP, hhead, hlast⟩,
    (isTournament_of_le_isTournament (hL.reversePath P) hD hle).symm⟩

private lemma upset_fin_of_equiv_path {n : ℕ} (hn3 : 3 ≤ n) {D : Digraph (Fin (n + 1))}
    (hD : D.IsTournament) (σ : Fin (n + 1) ≃ Fin (n + 1)) {P : List (Fin (n + 1))}
    (hPne : P ≠ []) (hPch : P.IsChain (· < ·)) (hPh : P.head? = some ⟨0, by omega⟩)
    (hPl : P.getLast? = some ⟨n, by omega⟩) (hxP : σ (Fin.last n) ∉ P)
    (hlast_b : ∀ b' : Fin n, σ (Fin.last n) < σ b'.castSucc → D.Adj (Fin.last n) b'.castSucc)
    (ha_last : ∀ a' : Fin n, σ a'.castSucc < σ (Fin.last n) → D.Adj a'.castSucc (Fin.last n))
    (hab_cast : ∀ a' b' : Fin n,
      (reversePath (Digraph.ofLinearOrder (inferInstance : LinearOrder (Fin (n + 1)))) P).Adj
        (σ a'.castSucc) (σ b'.castSucc) →
      D.Adj a'.castSucc b'.castSucc) : IsUpsetTournament D := by
  have hPdir := isDirectedPath_fin_of_isChain hPne hPch
  refine (iso_isUpsetTournament_iff (D.isoMapEquiv σ)).mpr
    (isUpsetTournament_fin_of_path ((D.isoMapEquiv σ).isTournament_iff.mp hD) (by omega)
      hPdir hPh hPl fun a b hab ↦ ?_)
  rw [Digraph.mapEquiv_adj]; set a₀ := σ.symm a; set b₀ := σ.symm b
  rw [show a = σ a₀ from (σ.apply_symm_apply a).symm,
    show b = σ b₀ from (σ.apply_symm_apply b).symm] at hab
  refine Fin.lastCases ?_ (fun a' ↦ Fin.lastCases ?_ (fun b' ↦ ?_) b₀) a₀ hab
  · refine Fin.lastCases (fun h ↦ absurd h ((Digraph.IsTournament.reversePath
      (Digraph.isTournament_ofLinearOrder _) P).isLoopless.not_adj_self _)) (fun b' h ↦ ?_) b₀
    rw [reversePath_fin_adj_iff hPdir] at h
    exact h.elim (fun h1 ↦ absurd h1.1 (not_mem_zip_of_notMem (.inl hxP)))
      fun h2 ↦ hlast_b b' h2.2
  · intro h; rw [reversePath_fin_adj_iff hPdir] at h
    exact h.elim (fun h1 ↦ absurd h1.1 (not_mem_zip_of_notMem (.inr hxP)))
      fun h2 ↦ ha_last a' h2.2
  · exact hab_cast a' b'

private lemma adj_of_not_adj_last_castSucc {n : ℕ} {D : Digraph (Fin (n + 1))}
    (hD : D.IsTournament) (a' : Fin n) (h : ¬ D.Adj (Fin.last n) a'.castSucc) :
    D.Adj a'.castSucc (Fin.last n) := (hD.adj_or_adj (Fin.castSucc_ne_last a')).resolve_right h

private lemma reversePath_adj_of_equiv {n₁ n₂ : ℕ} {P₁ : List (Fin n₁)} {P₂ : List (Fin n₂)}
    (hP₁ : (Digraph.ofLinearOrder (inferInstance : LinearOrder (Fin n₁))).IsDirectedPath P₁)
    (hP₂ : (Digraph.ofLinearOrder (inferInstance : LinearOrder (Fin n₂))).IsDirectedPath P₂)
    {a₁ b₁ : Fin n₁} {a₂ b₂ : Fin n₂} (hgt : b₁ < a₁ → b₂ < a₂) (hlt : a₁ < b₁ → a₂ < b₂)
    (hzip : (∃ p ∈ P₁.zip P₁.tail, (p.1 = a₁ ∧ p.2 = b₁) ∨ (p.1 = b₁ ∧ p.2 = a₁)) ↔
      ∃ q ∈ P₂.zip P₂.tail, (q.1 = a₂ ∧ q.2 = b₂) ∨ (q.1 = b₂ ∧ q.2 = a₂))
    (hab : (reversePath (Digraph.ofLinearOrder (inferInstance : LinearOrder (Fin n₁))) P₁).Adj
      a₁ b₁) :
    (reversePath (Digraph.ofLinearOrder (inferInstance : LinearOrder (Fin n₂))) P₂).Adj
      a₂ b₂ := by
  rw [reversePath_fin_adj_iff hP₁] at hab; rw [reversePath_fin_adj_iff hP₂]
  exact hab.elim (fun ⟨h1, h2⟩ ↦ .inl ⟨hzip.mp h1, hgt h2⟩)
    (fun ⟨h1, h2⟩ ↦ .inr ⟨fun h ↦ h1 (hzip.mpr h), hlt h2⟩)

private def finSuccEquivOfNat (n : ℕ) (f g : ℕ → ℕ) (hf : ∀ i < n + 1, f i < n + 1)
    (hg : ∀ i < n + 1, g i < n + 1) (hfg : ∀ i < n + 1, g (f i) = i)
    (hgf : ∀ i < n + 1, f (g i) = i) : Fin (n + 1) ≃ Fin (n + 1) :=
  ⟨fun i ↦ ⟨f i.1, hf i.1 i.2⟩, fun i ↦ ⟨g i.1, hg i.1 i.2⟩,
    fun i ↦ Fin.ext (hfg i.1 i.2), fun i ↦ Fin.ext (hgf i.1 i.2)⟩

private lemma upset_insert_last_fin {n : ℕ} (hn3 : 3 ≤ n) {D : Digraph (Fin (n + 1))}
    (hD : D.IsTournament) (P' : List (Fin n)) (hP'ne : P' ≠ []) (hP'ch : P'.IsChain (· < ·))
    (hP'h : P'.head? = some ⟨0, by omega⟩) (hP'l : P'.getLast? = some ⟨n - 1, by omega⟩)
    (hD' : ∀ a b : Fin n, D.Adj a.castSucc b.castSucc ↔
      (reversePath (Digraph.ofLinearOrder (inferInstance : LinearOrder (Fin n))) P').Adj a b)
    (hu₀ : D.Adj (Fin.last n) ⟨n - 1, by omega⟩)
    (hout1 : ∀ w : Fin n, D.Adj (Fin.last n) w.castSucc → w.1 = n - 1) :
    IsUpsetTournament D := by
  let P : List (Fin (n + 1)) := P'.map Fin.castSucc ++ [Fin.last n]
  have hP'dir := isDirectedPath_fin_of_isChain hP'ne hP'ch
  have hgl : (P'.map Fin.castSucc).getLast? = some ⟨n - 1, by omega⟩ := by
    rw [List.getLast?_map, hP'l]; rfl
  have hPch : P.IsChain (· < ·) := List.isChain_append.mpr
    ⟨(List.isChain_map Fin.castSucc).mpr (hP'ch.imp fun _ _ h ↦ h), List.isChain_singleton _,
     fun a ha b hb ↦ by
       obtain rfl : b = Fin.last n := by simpa using hb.symm
       rw [Option.some.inj (ha.symm.trans hgl), Fin.lt_def]; simp; omega⟩
  have hPdir := isDirectedPath_fin_of_isChain (by simp [P]) hPch
  have hzip := mem_zip_append_singleton (Fin.last n) ⟨n - 1, by omega⟩ (by simpa using hP'ne) hgl
  refine isUpsetTournament_fin_of_path hD (by omega) hPdir
    (by rw [List.head?_append_of_ne_nil _ (by simpa using hP'ne), List.head?_map, hP'h]; rfl)
    (by rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl) fun a b hab ↦ ?_
  rw [reversePath_fin_adj_iff hPdir] at hab
  refine Fin.lastCases ?_ (fun a' ↦ Fin.lastCases ?_ (fun b' ↦ ?_) b) a hab
  · rintro (⟨⟨p, hp, hpeq⟩, _⟩ | ⟨_, hlt⟩)
    · rcases (hzip p).mp hp with hp0 | rfl
      · rcases hpeq with ⟨h1, _⟩ | ⟨_, h2⟩
        · obtain ⟨_, _, hw⟩ := List.mem_map.mp (List.of_mem_zip hp0).1
          exact absurd (congrArg Fin.val (hw.trans h1)) (by simp; omega)
        · obtain ⟨_, _, hw⟩ := List.mem_map.mp (List.mem_of_mem_tail (List.of_mem_zip hp0).2)
          exact absurd (congrArg Fin.val (hw.trans h2)) (by simp; omega)
      · exact hpeq.elim (fun ⟨h1, _⟩ ↦ absurd (congrArg Fin.val h1) (by simp; omega)) (·.1 ▸ hu₀)
    · exfalso; rw [Fin.lt_def] at hlt; have := b.2; simp at hlt; omega
  · intro hab'; refine adj_of_not_adj_last_castSucc hD a' fun hxa ↦ ?_
    rw [show a'.castSucc = ⟨n - 1, by omega⟩ from Fin.ext (hout1 a' hxa)] at hab'
    rcases hab' with ⟨_, hlt⟩ | ⟨hnot, _⟩
    · rw [Fin.lt_def] at hlt; simp at hlt; omega
    · exact hnot ⟨(⟨n - 1, by omega⟩, Fin.last n), (hzip _).mpr (.inr rfl), .inl ⟨rfl, rfl⟩⟩
  · intro hab'; rw [hD' a' b']; refine reversePath_adj_of_equiv hPdir hP'dir
      Fin.castSucc_lt_castSucc_iff.mp Fin.castSucc_lt_castSucc_iff.mp ?_
      ((reversePath_fin_adj_iff hPdir _ _).mpr hab')
    dsimp [P]; rw [← exists_zip_map_iff (Fin.castSucc_injective (n := n)) P' a' b']
    exact ⟨fun ⟨p, hp, hpeq⟩ ↦ (hzip p).mp hp |>.elim (fun hp0 ↦ ⟨p, hp0, hpeq⟩) fun h ↦ by
        subst h; exact hpeq.elim (fun ⟨_, h2⟩ ↦ absurd h2.symm (Fin.castSucc_ne_last b'))
          fun ⟨_, h2⟩ ↦ absurd h2.symm (Fin.castSucc_ne_last a'),
      fun ⟨p, hp0, hpeq⟩ ↦ ⟨p, (hzip p).mpr (.inl hp0), hpeq⟩⟩

private lemma upset_insert_penult_mem_fin {n : ℕ} (hn4 : 4 ≤ n) {D : Digraph (Fin (n + 1))}
    (hD : D.IsTournament) (P' : List (Fin n)) (hP'ne : P' ≠ []) (hP'ch : P'.IsChain (· < ·))
    (hP'h : P'.head? = some ⟨0, by omega⟩) (hP'l : P'.getLast? = some ⟨n - 1, by omega⟩)
    (hD' : ∀ a b : Fin n, D.Adj a.castSucc b.castSucc ↔
      (reversePath (Digraph.ofLinearOrder (inferInstance : LinearOrder (Fin n))) P').Adj a b)
    (hu₁P' : (⟨n - 2, by omega⟩ : Fin n) ∈ P') (hu₀ : D.Adj (Fin.last n) ⟨n - 2, by omega⟩)
    (hout1 : ∀ w : Fin n, D.Adj (Fin.last n) w.castSucc → w.1 = n - 2) :
    IsUpsetTournament D := by
  let u₁ : Fin n := ⟨n - 2, by omega⟩; let t₁ : Fin n := ⟨n - 1, by omega⟩
  have hP'dir := isDirectedPath_fin_of_isChain hP'ne hP'ch
  obtain ⟨k, hk, hgetk⟩ := List.mem_iff_getElem.mp hu₁P'
  have hPlast_idx : P'[P'.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hP'ne) Nat.one_pos) =
      t₁ := by simpa [List.getLast_eq_getElem] using
    Option.some.inj ((List.getLast?_eq_some_getLast hP'ne).symm.trans hP'l)
  have hP'pw := List.pairwise_iff_getElem.mp (List.isChain_iff_pairwise.mp hP'ch)
  let Q := P'.dropLast
  have hP'_split : P' = Q ++ [t₁] := (Option.some.inj
    ((List.getLast?_eq_some_getLast hP'ne).symm.trans hP'l) : P'.getLast hP'ne = t₁) ▸
    (List.dropLast_append_getLast hP'ne).symm
  have hkt : k < P'.length - 1 := lt_of_le_of_ne (by omega) fun h ↦ by
    have := congrArg Fin.val (hgetk.symm.trans ((by simp only [h] :
      P'[k] = P'[P'.length - 1]).trans hPlast_idx)); dsimp [u₁, t₁] at *; omega
  have hql : Q.length = P'.length - 1 := List.length_dropLast
  have hQne : Q ≠ [] := fun hQ ↦ by simp [hQ] at hql; omega
  have hQlast : Q.getLast? = some u₁ := by
    have hk_eq : k + 1 = P'.length - 1 := by_contra fun hne ↦ by
      have h1 := hP'pw k (k + 1) hk (by omega) (Nat.lt_succ_self k)
      have h2 := hP'pw (k + 1) (P'.length - 1) (by omega) (by omega) (by omega)
      rw [hgetk, Fin.lt_def] at h1; rw [hPlast_idx, Fin.lt_def] at h2; simp [t₁] at h1 h2; omega
    rw [List.getLast?_eq_some_getLast hQne, List.getLast_eq_getElem]
    exact congrArg some (Eq.trans (by simp [Q, List.getElem_dropLast]; congr 1; omega) hgetk)
  have hQmem_le : ∀ w ∈ Q, w.1 ≤ n - 2 := fun w hw ↦ by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
    have hlt := hP'pw i (P'.length - 1) (by omega)
      (Nat.sub_lt (List.length_pos_iff.mpr hP'ne) Nat.one_pos) (by omega)
    rw [hPlast_idx, Fin.lt_def] at hlt; simp only [Q, List.getElem_dropLast, t₁] at hlt ⊢; omega
  let fσ : ℕ → ℕ := fun i ↦
    if i = n then n - 1 else if i = n - 2 then n else if i = n - 1 then n - 2 else i
  let gσ : ℕ → ℕ := fun i ↦
    if i = n - 1 then n else if i = n then n - 2 else if i = n - 2 then n - 1 else i
  let σ := finSuccEquivOfNat n fσ gσ (fun _ _ ↦ by dsimp [fσ]; split_ifs <;> omega)
    (fun _ _ ↦ by dsimp [gσ]; split_ifs <;> omega)
    (fun _ _ ↦ by dsimp [fσ, gσ]; split_ifs <;> omega)
    (fun _ _ ↦ by dsimp [fσ, gσ]; split_ifs <;> omega)
  let liftQ : Fin n → Fin (n + 1) := σ ∘ Fin.castSucc
  have hliftQ_val : ∀ j : Fin n, (liftQ j).1 =
      if j.1 = n - 2 then n else if j.1 = n - 1 then n - 2 else j.1 := fun j ↦ by
    have := j.2; dsimp [liftQ, σ, finSuccEquivOfNat, fσ]; split_ifs <;> omega
  let P := Q.map liftQ
  have hPch : P.IsChain (· < ·) := (List.isChain_map liftQ).mpr (List.isChain_iff_getElem.mpr
    fun i hi ↦ by
      have hch := List.isChain_iff_getElem.mp (List.isChain_append.mp (hP'_split ▸ hP'ch)).1 i hi
      have := hQmem_le Q[i + 1] (List.getElem_mem _)
      rw [Fin.lt_def, hliftQ_val, hliftQ_val]; rw [Fin.lt_def] at hch; split_ifs <;> omega)
  have hPdir := isDirectedPath_fin_of_isChain (by simpa [P] using hQne) hPch
  have hPh : P.head? = some ⟨0, by omega⟩ := by
    have hQh := congrArg List.head? hP'_split; rw [List.head?_append_of_ne_nil Q hQne] at hQh
    rw [List.head?_map, hQh.symm.trans hP'h]
    exact congrArg some (Fin.ext (by rw [hliftQ_val]; dsimp; split_ifs <;> omega))
  have hPl : P.getLast? = some ⟨n, by omega⟩ := by
    rw [List.getLast?_map, hQlast]; exact congrArg some (Fin.ext (by rw [hliftQ_val]; simp [u₁]))
  have hzip_P' := hP'_split ▸ mem_zip_append_singleton t₁ u₁ hQne hQlast
  have ht₁Q : t₁ ∉ Q := fun h ↦ by have := hQmem_le t₁ h; simp [t₁] at this; omega
  have ht₁P : liftQ t₁ ∉ P := fun h ↦ let ⟨q, hq, hqt⟩ := List.mem_map.mp h
    ht₁Q ((σ.injective.comp (Fin.castSucc_injective (n := n))) hqt ▸ hq)
  have hL : (σ (Fin.last n)).1 = n - 1 := by simp [σ, finSuccEquivOfNat, fσ]
  refine upset_fin_of_equiv_path (by omega) hD σ (by simpa [P] using hQne) hPch hPh hPl
    (fun h ↦ let ⟨q, _, hq⟩ := List.mem_map.mp h; Fin.castSucc_ne_last q (σ.injective hq))
    (fun b' h2 ↦
      have hsb : b'.castSucc = (⟨n - 2, by omega⟩ : Fin (n + 1)) := by
        apply σ.injective; apply Fin.ext
        rw [Fin.lt_def, hL] at h2; have := (σ b'.castSucc).2
        have h1 : (σ b'.castSucc).1 = n := by omega
        rw [h1]; dsimp [σ, finSuccEquivOfNat, fσ]
        simp [show n - 2 ≠ n by omega]
      hsb ▸ hu₀)
    (fun a' h2 ↦ adj_of_not_adj_last_castSucc hD a' fun hxa ↦ by
      rw [Fin.lt_def] at h2; change (liftQ a').1 < _ at h2
      rw [hliftQ_val, hout1 a' hxa] at h2; simp at h2; omega) fun a' b' hab' ↦ by
    rw [hD' a' b']; by_cases hat₁ : a' = t₁
    · rw [reversePath_fin_adj_iff hPdir] at hab'; rw [reversePath_fin_adj_iff hP'dir]
      rcases hab' with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact absurd h1 (not_mem_zip_of_notMem (.inl (hat₁ ▸ ht₁P)))
      · rw [Fin.lt_def, show (σ a'.castSucc).1 = (liftQ a').1 from rfl,
          show (σ b'.castSucc).1 = (liftQ b').1 from rfl, hliftQ_val, hliftQ_val, hat₁] at h2
        rw [hat₁, (Fin.ext (by simp [t₁, u₁] at h2 ⊢; split_ifs at h2 <;> omega) : b' = u₁)]
        exact .inl ⟨⟨(u₁, t₁), (hzip_P' _).mpr (.inr rfl), .inr ⟨rfl, rfl⟩⟩,
          Fin.lt_def.mpr (by simp [u₁, t₁]; omega)⟩
    · by_cases hbt₁ : b' = t₁
      · rw [reversePath_fin_adj_iff hPdir] at hab'; rw [reversePath_fin_adj_iff hP'dir]
        rcases hab' with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact absurd h1 (not_mem_zip_of_notMem (.inr (hbt₁ ▸ ht₁P)))
        · rw [Fin.lt_def, show (σ a'.castSucc).1 = (liftQ a').1 from rfl,
            show (σ b'.castSucc).1 = (liftQ b').1 from rfl, hliftQ_val, hliftQ_val, hbt₁] at h2
          have : a'.1 ≠ n - 1 := fun h ↦ hat₁ (Fin.ext h)
          have : a'.1 < n - 2 := by simp [t₁] at h2; split_ifs at h2 <;> omega
          refine .inr ⟨fun ⟨q, hq, hpeq⟩ ↦ ?_, Fin.lt_def.mpr (by simp [hbt₁, t₁]; omega)⟩
          rcases hpeq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases (hzip_P' q).mp hq with hqQ | rfl
          exacts [ht₁Q ((h2.trans hbt₁) ▸ List.mem_of_mem_tail (List.of_mem_zip hqQ).2),
            by have := congrArg Fin.val h1; simp [u₁] at this; omega,
            ht₁Q ((h1.trans hbt₁) ▸ (List.of_mem_zip hqQ).1), hat₁ h2.symm]
      · have hlt_iff : ∀ x y : Fin n, x ≠ t₁ → y ≠ t₁ → (liftQ x < liftQ y ↔ x < y) :=
          fun x y hx hy ↦ by
            have : x.1 ≠ n - 1 := fun h ↦ hx (Fin.ext h)
            have : y.1 ≠ n - 1 := fun h ↦ hy (Fin.ext h)
            rw [Fin.lt_def, Fin.lt_def, hliftQ_val, hliftQ_val]; split_ifs <;> omega
        refine reversePath_adj_of_equiv hPdir hP'dir
          (hlt_iff b' a' hbt₁ hat₁).mp (hlt_iff a' b' hat₁ hbt₁).mp ?_ hab'
        change (∃ p ∈ (Q.map liftQ).zip (Q.map liftQ).tail, _) ↔ _
        rw [exists_zip_map_iff (σ.injective.comp (Fin.castSucc_injective (n := n))) Q a' b']
        exact ⟨fun ⟨q, hqQ, hq⟩ ↦ ⟨q, (hzip_P' q).mpr (.inl hqQ), hq⟩,
          fun ⟨q, hq, hq'⟩ ↦ (hzip_P' q).mp hq |>.elim (fun hqQ ↦ ⟨q, hqQ, hq'⟩) fun h ↦ by
            subst h; rcases hq' with ⟨_, h2⟩ | ⟨_, h2⟩
            exacts [absurd h2.symm hbt₁, absurd h2.symm hat₁]⟩

private lemma upset_insert_penult_notMem_fin {n : ℕ} (hn4 : 4 ≤ n) {D : Digraph (Fin (n + 1))}
    (hD : D.IsTournament) (P' : List (Fin n)) (hP'ne : P' ≠ []) (hP'ch : P'.IsChain (· < ·))
    (hP'h : P'.head? = some ⟨0, by omega⟩) (hP'l : P'.getLast? = some ⟨n - 1, by omega⟩)
    (hD' : ∀ a b : Fin n, D.Adj a.castSucc b.castSucc ↔
      (reversePath (Digraph.ofLinearOrder (inferInstance : LinearOrder (Fin n))) P').Adj a b)
    (hu₁P' : (⟨n - 2, by omega⟩ : Fin n) ∉ P') (hu₀ : D.Adj (Fin.last n) ⟨n - 2, by omega⟩)
    (hout1 : ∀ w : Fin n, D.Adj (Fin.last n) w.castSucc → w.1 = n - 2) :
    IsUpsetTournament D := by
  let L := Digraph.ofLinearOrder (inferInstance : LinearOrder (Fin n))
  let u₁ : Fin n := ⟨n - 2, by omega⟩; let t₁ : Fin n := ⟨n - 1, by omega⟩
  let τ : Fin n ≃ Fin n := Equiv.swap u₁ t₁
  let σ : Fin (n + 1) ≃ Fin (n + 1) := Equiv.swap u₁.castSucc t₁.castSucc
  have hτ_val : ∀ j : Fin n, (τ j).1 =
      if j.1 = n - 2 then n - 1 else if j.1 = n - 1 then n - 2 else j.1 := fun j ↦ by
    dsimp [τ]; rw [Equiv.swap_apply_def]; split_ifs <;> simp_all [u₁, t₁, Fin.ext_iff]
  have hσ_cast : ∀ j : Fin n, σ.symm j.castSucc = (τ.symm j).castSucc := fun j ↦ by
    rw [Equiv.symm_swap, Equiv.symm_swap]; by_cases h2 : j = u₁ <;> by_cases h1 : j = t₁
    exacts [by subst h2; simp [u₁, t₁] at h1; omega, by subst h2; simp, by subst h1; simp,
      by rw [Equiv.swap_apply_of_ne_of_ne ((Fin.castSucc_injective (n := n)).ne_iff.mpr h2)
          ((Fin.castSucc_injective (n := n)).ne_iff.mpr h1), Equiv.swap_apply_of_ne_of_ne h2 h1]]
  have hσ_last : σ.symm (Fin.last n) = Fin.last n := by
    rw [Equiv.symm_swap]
    exact Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last u₁).symm
      (Fin.castSucc_ne_last t₁).symm
  let P₀ : List (Fin n) := P'.map τ ++ [t₁]
  have hneP' : ∀ w ∈ P', w.1 ≠ n - 2 := fun w hw h ↦
    hu₁P' ((show w = ⟨n - 2, by omega⟩ from Fin.ext h) ▸ hw)
  have hP₀ch : P₀.IsChain (· < ·) := List.isChain_append.mpr ⟨(List.isChain_map τ).mpr
    (List.isChain_iff_getElem.mpr fun i hi ↦ by
      have hch := List.isChain_iff_getElem.mp hP'ch i hi
      have := hneP' P'[i] (List.getElem_mem _); have := hneP' P'[i + 1] (List.getElem_mem _)
      rw [Fin.lt_def, hτ_val, hτ_val]; rw [Fin.lt_def] at hch; split_ifs <;> omega),
    List.isChain_singleton _, fun a ha b hb ↦ by
      obtain rfl : b = t₁ := by simpa using hb.symm
      rw [Option.some.inj (ha.symm.trans (by rw [List.getLast?_map, hP'l]; rfl)), Fin.lt_def,
        hτ_val]; simp [t₁, show n - 1 ≠ n - 2 by omega]; omega⟩
  have hP₀dir := isDirectedPath_fin_of_isChain (by simp [P₀]) hP₀ch
  have hP'dir := isDirectedPath_fin_of_isChain hP'ne hP'ch
  have hgl : (P'.map τ).getLast? = some (τ t₁) := by rw [List.getLast?_map, hP'l]; rfl
  have hzip0 := mem_zip_append_singleton (P := P'.map τ) t₁ (τ t₁) (by simpa using hP'ne) hgl
  have hτt₁ : τ t₁ = u₁ := Equiv.swap_apply_right u₁ t₁
  have hτu₁ : τ u₁ = t₁ := Equiv.swap_apply_left u₁ t₁
  have hD'0 : ∀ a b : Fin n, (D.mapEquiv σ).Adj a.castSucc b.castSucc ↔
      (reversePath L P₀).Adj a b := by
    have hEq := isTournament_of_le_isTournament
      (((reversePath L P').isoMapEquiv τ).isTournament_iff.mp
        (Digraph.IsTournament.reversePath (Digraph.isTournament_ofLinearOrder _) P'))
      (Digraph.IsTournament.reversePath (Digraph.isTournament_ofLinearOrder _) P₀) fun a b hab ↦ by
        rw [Digraph.mapEquiv_adj] at hab; by_cases hpair : (a = t₁ ∧ b = u₁) ∨ (a = u₁ ∧ b = t₁)
        · rw [reversePath_fin_adj_iff hP'dir] at hab; rw [reversePath_fin_adj_iff hP₀dir]
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact .inl ⟨⟨(u₁, t₁), hτt₁ ▸ (hzip0 _).mpr (.inr rfl), .inr ⟨rfl, rfl⟩⟩,
              Fin.lt_def.mpr (by simp [u₁, t₁]; omega)⟩
          · rw [(Equiv.symm_apply_eq _).mpr hτt₁.symm,
              (Equiv.symm_apply_eq _).mpr hτu₁.symm] at hab
            exact hab.elim (fun h1 ↦ absurd h1.1 (not_mem_zip_of_notMem (.inr hu₁P')))
              fun h2 ↦ by have := h2.2; rw [Fin.lt_def] at this; simp [u₁, t₁] at this; omega
        · have hlt : ∀ x y : Fin n, ¬ ((x = t₁ ∧ y = u₁) ∨ (x = u₁ ∧ y = t₁)) →
              (τ.symm x < τ.symm y → x < y) := fun x y hnp h ↦ by
            rw [Equiv.symm_swap, Fin.lt_def, hτ_val, hτ_val] at h
            have h1 : x.1 ≠ n - 2 ∨ y.1 ≠ n - 1 := by_contra fun hc ↦ by
              push Not at hc; exact hnp (.inr ⟨Fin.ext hc.1, Fin.ext hc.2⟩)
            have h2 : x.1 ≠ n - 1 ∨ y.1 ≠ n - 2 := by_contra fun hc ↦ by
              push Not at hc; exact hnp (.inl ⟨Fin.ext hc.1, Fin.ext hc.2⟩)
            rw [Fin.lt_def]; split_ifs at h <;> omega
          refine reversePath_adj_of_equiv hP'dir hP₀dir (hlt b a fun h ↦ hpair (by tauto))
            (hlt a b hpair) ?_ hab
          rw [← exists_zip_map_iff τ.injective P' (τ.symm a) (τ.symm b),
            τ.apply_symm_apply, τ.apply_symm_apply]
          refine ⟨fun ⟨p, hp, hpeq⟩ ↦ ⟨p, (hzip0 p).mpr (.inl hp), hpeq⟩,
            fun ⟨p, hp, hpeq⟩ ↦ (hzip0 p).mp hp |>.elim (fun hp' ↦ ⟨p, hp', hpeq⟩) fun h ↦ by
              subst h; rw [hτt₁] at hpeq; exact hpeq.elim
                (fun ⟨h1, h2⟩ ↦ absurd (.inr ⟨h1.symm, h2.symm⟩) hpair)
                (fun ⟨h1, h2⟩ ↦ absurd (.inl ⟨h2.symm, h1.symm⟩) hpair)⟩
    intro a b; rw [Digraph.mapEquiv_adj, hσ_cast, hσ_cast, hD', ← Digraph.mapEquiv_adj _ τ, hEq]
  refine (iso_isUpsetTournament_iff (D.isoMapEquiv σ)).mpr
    (upset_insert_last_fin (by omega) ((D.isoMapEquiv σ).isTournament_iff.mp hD) P₀
      (by simp [P₀]) hP₀ch ?_
      (by rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl) hD'0 ?_ ?_)
  · dsimp [P₀]; rw [List.head?_append_of_ne_nil _ (by simpa using hP'ne), List.head?_map, hP'h]
    exact congrArg some (Fin.ext (by rw [hτ_val]; dsimp; split_ifs <;> omega))
  · rw [Digraph.mapEquiv_adj, hσ_last,
      show (⟨n - 1, by omega⟩ : Fin (n + 1)) = t₁.castSucc from rfl,
      hσ_cast, Equiv.symm_swap, hτt₁]; exact hu₀
  · intro w hw; rw [Digraph.mapEquiv_adj, hσ_last, hσ_cast] at hw
    simp [((Equiv.symm_apply_eq τ).mp (Fin.ext (hout1 (τ.symm w) hw))).trans hτu₁, t₁]

private lemma upset_insert_two_le_fin {n : ℕ} (hn3 : 3 ≤ n) {D : Digraph (Fin (n + 1))}
    (hD : D.IsTournament) (P' : List (Fin n)) (hP'ne : P' ≠ []) (hP'ch : P'.IsChain (· < ·))
    (hP'h : P'.head? = some ⟨0, by omega⟩) (hP'l : P'.getLast? = some ⟨n - 1, by omega⟩)
    (hD' : ∀ a b : Fin n, D.Adj a.castSucc b.castSucc ↔
      (reversePath (Digraph.ofLinearOrder (inferInstance : LinearOrder (Fin n))) P').Adj a b)
    (k : ℕ) (hk2 : 2 ≤ k) (hkn : k + 2 ≤ n)
    (hO_iff : ∀ w : Fin n, D.Adj (Fin.last n) w.castSucc ↔ n - k ≤ w.1) :
    IsUpsetTournament D := by
  let fσ : ℕ → ℕ := fun i ↦ if i = n then n - k else if i < n - k then i else i + 1
  let gσ : ℕ → ℕ := fun i ↦ if i = n - k then n else if i < n - k then i else i - 1
  let σ := finSuccEquivOfNat n fσ gσ (fun _ _ ↦ by dsimp [fσ]; split_ifs <;> omega)
    (fun _ _ ↦ by dsimp [gσ]; split_ifs <;> omega)
    (fun _ _ ↦ by dsimp [fσ, gσ]; split_ifs <;> omega)
    (fun _ _ ↦ by dsimp [fσ, gσ]; split_ifs <;> omega)
  let liftI : Fin n → Fin (n + 1) := σ ∘ Fin.castSucc
  have hliftI_val : ∀ j : Fin n, (liftI j).1 = if j.1 < n - k then j.1 else j.1 + 1 := fun j ↦ by
    have := j.2; dsimp [liftI, σ, finSuccEquivOfNat, fσ]; split_ifs <;> omega
  have hliftI_lt : ∀ a b : Fin n, liftI a < liftI b ↔ a < b := fun a b ↦ by
    rw [Fin.lt_def, Fin.lt_def, hliftI_val, hliftI_val]; split_ifs <;> omega
  let P := P'.map liftI
  have hPch : P.IsChain (· < ·) :=
    (List.isChain_map liftI).mpr (hP'ch.imp fun _ _ ↦ (hliftI_lt _ _).mpr)
  have hPdir := isDirectedPath_fin_of_isChain (by simpa [P] using hP'ne) hPch
  have hP'dir := isDirectedPath_fin_of_isChain hP'ne hP'ch
  have hL : (σ (Fin.last n)).1 = n - k := by simp [σ, finSuccEquivOfNat, fσ]
  refine upset_fin_of_equiv_path hn3 hD σ (by simpa [P] using hP'ne) hPch
    (by rw [List.head?_map, hP'h]; exact congrArg some (Fin.ext (by
      rw [hliftI_val]; simp; omega)))
    (by rw [List.getLast?_map, hP'l]; exact congrArg some (Fin.ext (by
      rw [hliftI_val]; simp [show ¬ n - 1 < n - k by omega]; omega)))
    (fun h ↦ let ⟨q, _, hq⟩ := List.mem_map.mp h; Fin.castSucc_ne_last q (σ.injective hq))
    (fun b' h2 ↦ (hO_iff b').mpr (by
      rw [Fin.lt_def, show (σ b'.castSucc).1 = (liftI b').1 from rfl, hliftI_val] at h2
      have := b'.2; split_ifs at h2 <;> omega))
    (fun a' h2 ↦ adj_of_not_adj_last_castSucc hD a' fun hxa ↦ by
      rw [Fin.lt_def, show (σ a'.castSucc).1 = (liftI a').1 from rfl, hliftI_val] at h2
      have := (hO_iff a').mp hxa; have := a'.2; split_ifs at h2 <;> omega) fun a' b' hab' ↦ by
      rw [hD' a' b']; exact reversePath_adj_of_equiv hPdir hP'dir (hliftI_lt b' a').mp
        (hliftI_lt a' b').mp
        (exists_zip_map_iff (σ.injective.comp (Fin.castSucc_injective (n := n))) P' a' b') hab'

private lemma reversePath_fin3_02_adj_iff (u v : Fin 3) :
    (reversePath (Digraph.ofLinearOrder (inferInstance : LinearOrder (Fin 3))) [0, 2]).Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) := by
  have hP₀dir := isDirectedPath_fin_of_isChain (n := 3) (by simp)
    (by decide : ([0, 2] : List (Fin 3)).IsChain (· < ·))
  rw [reversePath_fin_adj_iff hP₀dir]; fin_cases u <;> fin_cases v <;> decide

private lemma burzio_demaria_insert_fin {n : ℕ} (hn3 : 3 ≤ n) {D : Digraph (Fin (n + 1))}
    [DecidableRel D.Adj] (hD : D.IsTournament) (P' : List (Fin n)) (hP'ne : P' ≠ [])
    (hP'ch : P'.IsChain (· < ·)) (hP'h : P'.head? = some ⟨0, by omega⟩)
    (hP'l : P'.getLast? = some ⟨n - 1, by omega⟩)
    (hD' : ∀ a b : Fin n, D.Adj a.castSucc b.castSucc ↔
      (reversePath (Digraph.ofLinearOrder (inferInstance : LinearOrder (Fin n))) P').Adj a b)
    (hD'out : ∀ v : Fin n,
      (reversePath (Digraph.ofLinearOrder (inferInstance : LinearOrder (Fin n))) P').outDegree v =
        if v.1 = 0 then n - 2 else if v.1 = n - 1 then 1 else n - 1 - v.1)
    (u₀ v₀ : Fin n) (hu₀ : D.Adj (Fin.last n) u₀.castSucc) (hv₀ : D.Adj v₀.castSucc (Fin.last n))
    (hu₀v₀ :
      (reversePath (Digraph.ofLinearOrder (inferInstance : LinearOrder (Fin n))) P').Adj u₀ v₀)
    (hunique : ∀ u v : Fin n, D.Adj (Fin.last n) u.castSucc → D.Adj v.castSucc (Fin.last n) →
      (reversePath (Digraph.ofLinearOrder (inferInstance : LinearOrder (Fin n))) P').Adj u v →
      u = u₀ ∧ v = v₀)
    (hO_ge2_or_eq1 : (∀ w : Fin n, D.Adj (Fin.last n) w.castSucc → w = u₀) ∨
      (2 ≤ #(univ.filter fun w : Fin n ↦ D.Adj (Fin.last n) w.castSucc) ∧
        2 ≤ #(univ.filter fun w : Fin n ↦ D.Adj w.castSucc (Fin.last n)))) :
    IsUpsetTournament D := by
  classical
  let L := Digraph.ofLinearOrder (inferInstance : LinearOrder (Fin n))
  let D' := reversePath L P'; have hP'dir := isDirectedPath_fin_of_isChain hP'ne hP'ch
  have hD'T : D'.IsTournament :=
    Digraph.IsTournament.reversePath (Digraph.isTournament_ofLinearOrder _) P'
  have hup' := isUpsetTournament_fin_of_path hD'T hn3 hP'dir hP'h hP'l (fun _ _ h ↦ h)
  rcases hO_ge2_or_eq1 with hout1 | ⟨hO2, hI2⟩
  · have hD'_out_u₀ : D'.outDegree u₀ = 1 :=
      Digraph.outDegree_eq_card_filter D' u₀ ▸ Finset.card_eq_one.mpr ⟨v₀,
        eq_singleton_iff_unique_mem.mpr ⟨mem_filter.mpr ⟨mem_univ _, hu₀v₀⟩, fun w hw ↦
          (hunique u₀ w hu₀ ((hD.adj_or_adj (Fin.castSucc_ne_last w)).resolve_right fun hxw ↦
            hD'T.isLoopless.not_adj_self u₀ ((hout1 w hxw) ▸ (mem_filter.mp hw).2))
          (mem_filter.mp hw).2).2⟩⟩
    by_cases hn3eq : n = 3
    · subst hn3eq; have hne_uv := hD'T.isLoopless.ne_of_adj hu₀v₀
      obtain ⟨y, hy⟩ := Finset.card_pos.mp (by
        have := card_sdiff_of_subset (subset_univ ({u₀, v₀} : Finset (Fin 3)))
        have : ({u₀, v₀} : Finset (Fin 3)).card ≤ 2 := card_le_two
        rw [card_univ, Fintype.card_fin] at *; omega :
        0 < (univ \ ({u₀, v₀} : Finset (Fin 3))).card)
      have hyu₀ : y ≠ u₀ := fun h ↦ by simp_all
      have hyv₀ : y ≠ v₀ := fun h ↦ by simp_all
      have hall : ∀ w : Fin 3, w = v₀ ∨ w = y ∨ w = u₀ := fun w ↦ by
        have huni := eq_univ_of_card ({v₀, y, u₀} : Finset (Fin 3)) (by
          rw [card_insert_of_notMem (by simp [hyv₀.symm, hne_uv.symm]),
            card_insert_of_notMem (by simp [hyu₀]), card_singleton]; rfl)
        simpa using (huni ▸ mem_univ w : w ∈ ({v₀, y, u₀} : Finset (Fin 3)))
      have hyu₀_adj : D'.Adj y u₀ := (hD'T.adj_or_adj hyu₀).resolve_right fun h ↦ hyv₀
        (hunique u₀ y hu₀ ((hD.adj_or_adj (Fin.castSucc_ne_last y)).resolve_right
          fun hxy ↦ hyu₀ (hout1 y hxy)) h).2
      have hv₀y_adj : D'.Adj v₀ y := (hD'T.adj_or_adj hyv₀.symm).resolve_right fun hyv ↦ by
        induction hup'.isStronglyConnected v₀ y with
        | refl => exact hyv₀ rfl
        | @tail b _ _ hby _ => rcases hall b with rfl | rfl | rfl; exacts
          [hD'T.isOriented.not_adj_symm hyv hby, hD'T.isLoopless.not_adj_self _ hby,
            hD'T.isOriented.not_adj_symm hyu₀_adj hby]
      let e : Fin 4 ≃ Fin 4 :=
        ⟨fun i ↦ if i.1 = 3 then Fin.last 3 else if i = v₀.castSucc then 0
            else if i = y.castSucc then 1 else 2,
          fun i ↦ if i = 0 then v₀.castSucc else if i = 1 then y.castSucc
            else if i = 2 then u₀.castSucc else Fin.last 3,
          Fin.lastCases rfl fun j ↦ by rcases hall j with rfl | rfl | rfl <;>
            simp [Nat.ne_of_lt j.2, hyv₀, hne_uv, hyu₀.symm],
          fun i ↦ by fin_cases i <;> simp [Nat.ne_of_lt v₀.2,
            Nat.ne_of_lt y.2, Nat.ne_of_lt u₀.2, hyv₀, hne_uv, hyu₀.symm]⟩
      refine (iso_isUpsetTournament_iff (D.isoMapEquiv e)).mpr
        (upset_insert_last_fin (by omega) ((D.isoMapEquiv e).isTournament_iff.mp hD) [0, 2]
          (by simp) (by decide) rfl rfl (fun a b ↦ by
            rw [Digraph.mapEquiv_adj, reversePath_fin3_02_adj_iff]
            have himg : ∀ k : Fin 3, e.symm k.castSucc =
                (if k = 0 then v₀ else if k = 1 then y else u₀).castSucc :=
              fun k ↦ by fin_cases k <;> rfl
            rw [himg a, himg b, hD']; fin_cases a <;> fin_cases b <;> simp [hv₀y_adj, hyu₀_adj,
              hu₀v₀, D', L, hD'T.isLoopless.not_adj_self, hD'T.isOriented.not_adj_symm hv₀y_adj,
              hD'T.isOriented.not_adj_symm hyu₀_adj, hD'T.isOriented.not_adj_symm hu₀v₀])
          (by rw [Digraph.mapEquiv_adj]; exact hu₀) fun w hw ↦ by
            rw [Digraph.mapEquiv_adj] at hw; fin_cases w
            exacts [absurd (hout1 v₀ hw) hne_uv.symm, absurd (hout1 y hw) hyu₀, rfl])
    · have hu₀_pos : u₀.1 = n - 1 ∨ u₀.1 = n - 2 := by
        have := hD'out u₀; rw [hD'_out_u₀] at this; split_ifs at this <;> omega
      rcases hu₀_pos with hu_last | hu_penult
      · exact upset_insert_last_fin hn3 hD P' hP'ne hP'ch hP'h hP'l hD'
          ((Fin.ext (by change n - 1 = u₀.1; omega) :
            (⟨n - 1, by omega⟩ : Fin (n + 1)) = u₀.castSucc) ▸ hu₀)
          fun w hw ↦ by rw [hout1 w hw, hu_last]
      · have hu_eq : (⟨n - 2, by omega⟩ : Fin (n + 1)) = u₀.castSucc :=
          Fin.ext (by change n - 2 = u₀.1; omega)
        by_cases hmem : (⟨n - 2, by omega⟩ : Fin n) ∈ P'
        · exact upset_insert_penult_mem_fin (by omega) hD P' hP'ne hP'ch hP'h hP'l hD' hmem
            (hu_eq ▸ hu₀) fun w hw ↦ by rw [hout1 w hw, hu_penult]
        · exact upset_insert_penult_notMem_fin (by omega) hD P' hP'ne hP'ch hP'h hP'l hD' hmem
            (hu_eq ▸ hu₀) fun w hw ↦ by rw [hout1 w hw, hu_penult]
  · let O := univ.filter fun w : Fin n ↦ D.Adj (Fin.last n) w.castSucc
    let I := univ.filter fun w : Fin n ↦ D.Adj w.castSucc (Fin.last n)
    set k := O.card; have hdisj : Disjoint O I := disjoint_left.mpr fun w h1 h2 ↦
      hD.isOriented.not_adj_symm (mem_filter.mp h1).2 (mem_filter.mp h2).2
    have hunion : O ∪ I = univ := by
      ext w
      simp only [O, I, mem_union, mem_filter, mem_univ, true_and]
      exact iff_true_intro (hD.adj_or_adj (Fin.castSucc_ne_last w).symm)
    have hOI_card : k + I.card = n := by
      have hcu := card_union_of_disjoint hdisj; rw [hunion, card_univ, Fintype.card_fin] at hcu
      omega
    have hu₀O : u₀ ∈ O := mem_filter.mpr ⟨mem_univ _, hu₀⟩
    have hv₀I : v₀ ∈ I := mem_filter.mpr ⟨mem_univ _, hv₀⟩
    have hno_OI : ∀ u ∈ O, ∀ v ∈ I, D'.Adj u v → u = u₀ ∧ v = v₀ := fun u hu v hv huv ↦
      hunique u v (mem_filter.mp hu).2 (mem_filter.mp hv).2 huv
    have hw_of_adj : ∀ u ∈ O, u ≠ u₀ → ∀ w, D'.Adj u w → w ∈ O.erase u := fun u hu hne w huw ↦
      mem_erase.mpr ⟨(hD'T.isLoopless.ne_of_adj huw).symm, by_contra fun hwO ↦ hne
        (hno_OI u hu w ((mem_union.mp (hunion ▸ mem_univ w)).resolve_left hwO) huw).1⟩
    have hout_le : ∀ u ∈ O, u ≠ u₀ → D'.outDegree u ≤ k - 1 := fun u hu hne ↦
      D'.outDegree_eq_card_filter u ▸ (Finset.card_le_card fun w hw ↦
        hw_of_adj u hu hne w (mem_filter.mp hw).2).trans (card_erase_of_mem hu).le
    have hout_u₀_le : D'.outDegree u₀ ≤ k - 1 := by_contra fun hgt ↦ by
      have heq : (univ.filter fun w ↦ D'.Adj u₀ w) = insert v₀ (O.erase u₀) :=
        eq_of_subset_of_card_le (fun w hw ↦ let huw := (mem_filter.mp hw).2; if hwO : w ∈ O then
          mem_insert_of_mem (mem_erase.mpr ⟨(hD'T.isLoopless.ne_of_adj huw).symm, hwO⟩) else
          mem_insert.mpr (.inl (hno_OI u₀ hu₀O w
            ((mem_union.mp (hunion ▸ mem_univ w)).resolve_left hwO) huw).2))
          (by rw [card_insert_of_notMem fun h ↦ disjoint_left.mp hdisj (mem_of_mem_erase h) hv₀I,
            card_erase_of_mem hu₀O, ← D'.outDegree_eq_card_filter]; omega)
      let O' := O.erase u₀; have hO'_card : O'.card = k - 1 := card_erase_of_mem hu₀O
      have hsum_ge := sum_outDegree_ge_of_isUpsetTournament hup' (S := O') (by omega)
        (by rw [Fintype.card_fin]; omega)
      have hall_in : ∀ u ∈ O', ∀ w : Fin n, D'.Adj u w → w ∈ O' := fun u hu w huw ↦
        mem_erase.mpr ⟨fun h ↦ hD'T.isOriented.not_adj_symm
          (mem_filter.mp (heq ▸ mem_insert_of_mem hu)).2 (h ▸ huw), (mem_erase.mp (hw_of_adj u
          (mem_of_mem_erase hu) (mem_erase.mp hu).1 w huw)).2⟩
      have hsum_eq : ∑ u ∈ O', D'.outDegree u = O'.card.choose 2 := by
        rw [← sum_coe_sort O', show ∑ u : O', D'.outDegree u.1 =
            ∑ u : (O' : Set (Fin n)), (D'.induce (O' : Set (Fin n))).outDegree u from
          sum_congr rfl fun u _ ↦ by
            rw [Digraph.outDegree_eq_card_filter, Digraph.outDegree_eq_card_filter]
            exact card_bij (fun w hw ↦ ⟨w, hall_in u.1 u.2 w (mem_filter.mp hw).2⟩)
              (fun w hw ↦ by simpa [Digraph.induce_adj] using (mem_filter.mp hw).2)
              (fun _ _ _ _ h ↦ congrArg Subtype.val h) fun w hw ↦ ⟨w.1,
                mem_filter.mpr ⟨mem_univ _, Digraph.induce_adj.mp (mem_filter.mp hw).2⟩, rfl⟩,
          Digraph.sum_outDegree_eq_arcCount, (hD'T.induce _).arcCount_eq_choose_two]; simp
      omega
    have hO_sub : O ⊆ univ.filter fun w : Fin n ↦ n - k ≤ w.1 := fun w hwO ↦ by
      have hw := if hwu : w = u₀ then hwu ▸ hout_u₀_le else hout_le w hwO hwu
      rw [hD'out w] at hw; have := w.2; have hIcard : 2 ≤ I.card := hI2
      exact mem_filter.mpr ⟨mem_univ _, by split_ifs at hw <;> omega⟩
    have hR_card : (univ.filter fun w : Fin n ↦ n - k ≤ w.1).card = k := by
      conv_rhs => rw [← card_fin k]
      symm; refine card_bij (fun (j : Fin k) _ ↦ (⟨n - k + j.1, by have := j.2; omega⟩ : Fin n))
        (fun j _ ↦ mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩)
        (fun _ _ _ _ h ↦ Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega))
        fun j hj ↦ ⟨⟨j.1 - (n - k), by have := (mem_filter.mp hj).2; have := j.2; omega⟩,
          mem_univ _, Fin.ext (by have := (mem_filter.mp hj).2; dsimp; omega)⟩
    exact upset_insert_two_le_fin hn3 hD P' hP'ne hP'ch hP'h hP'l hD' k hO2
      (by have hIcard : 2 ≤ I.card := hI2; omega) fun w ↦ by
        simpa [O] using congrArg (w ∈ ·) (eq_of_subset_of_card_le hO_sub (by rw [hR_card]))

private lemma burzio_demaria_transport {V : Type*} [Fintype V] {E₀ : Digraph V}
    (hE₀ : E₀.IsTournament) (x : V) [Fintype {w : V | w ≠ x}]
    [DecidablePred fun w : {w : V | w ≠ x} ↦ E₀.Adj x w.1]
    [DecidablePred fun w : {w : V | w ≠ x} ↦ E₀.Adj w.1 x]
    (hupE : IsUpsetTournament (E₀.induce {w : V | w ≠ x}))
    (a₀ b₀ : {w : V | w ≠ x}) (ha₀ : E₀.Adj x a₀.1) (hb₀ : E₀.Adj b₀.1 x)
    (hab₀ : (E₀.induce {w : V | w ≠ x}).Adj a₀ b₀)
    (huniq : ∀ u v : {w : V | w ≠ x}, E₀.Adj x u.1 → E₀.Adj v.1 x →
      (E₀.induce {w : V | w ≠ x}).Adj u v → u = a₀ ∧ v = b₀)
    (hcase : (∀ w : {w : V | w ≠ x}, E₀.Adj x w.1 → w = a₀) ∨
      (2 ≤ #(Finset.univ.filter fun w : {w : V | w ≠ x} ↦ E₀.Adj x w.1) ∧
        2 ≤ #(Finset.univ.filter fun w : {w : V | w ≠ x} ↦ E₀.Adj w.1 x))) :
    IsUpsetTournament E₀ := by
  classical
  let V' := {w : V | w ≠ x}
  obtain ⟨e', P', hP'ne, hP'ch, hP'h, hP'l, hE'eq, hE'out⟩ := upset_fin_spec hupE
  let e : V ≃ Fin (Fintype.card V' + 1) :=
    ⟨fun w ↦ if hw : w = x then Fin.last _ else (e' ⟨w, hw⟩).castSucc,
      Fin.lastCases x fun j ↦ (e'.symm j).1, fun w ↦ by by_cases hw : w = x <;> simp [hw],
      Fin.lastCases (by simp) fun j ↦ by
        simp only [Fin.lastCases_castSucc]
        split_ifs with hw
        exacts [absurd hw (e'.symm j).2, congrArg Fin.castSucc (e'.apply_symm_apply j)]⟩
  have heL : e.symm (Fin.last (Fintype.card V')) = x := by simp [e]
  have heC : ∀ j : Fin (Fintype.card V'), e.symm j.castSucc = (e'.symm j).1 := fun _ ↦ by simp [e]
  refine (iso_isUpsetTournament_iff (E₀.isoMapEquiv e)).mpr
    (burzio_demaria_insert_fin hupE.three_le_card ((E₀.isoMapEquiv e).isTournament_iff.mp hE₀)
      P' hP'ne hP'ch hP'h hP'l (fun a b ↦ by
        rw [Digraph.mapEquiv_adj, heC, heC, ← hE'eq, Digraph.mapEquiv_adj, Digraph.induce_adj])
      (fun v ↦ by simpa [← hE'eq] using hE'out v) (e' a₀) (e' b₀)
      (by rw [Digraph.mapEquiv_adj, heL, heC, e'.symm_apply_apply]; exact ha₀)
      (by rw [Digraph.mapEquiv_adj, heC, heL, e'.symm_apply_apply]; exact hb₀)
      (by rw [← hE'eq, Digraph.mapEquiv_adj, e'.symm_apply_apply, e'.symm_apply_apply]
          exact hab₀)
      (fun u v hu hv huv ↦ by
        rw [Digraph.mapEquiv_adj, heL, heC] at hu; rw [Digraph.mapEquiv_adj, heC, heL] at hv
        rw [← hE'eq, Digraph.mapEquiv_adj] at huv
        obtain ⟨h1, h2⟩ := huniq (e'.symm u) (e'.symm v) hu hv huv
        exact ⟨e'.symm.injective (h1.trans (e'.symm_apply_apply a₀).symm),
          e'.symm.injective (h2.trans (e'.symm_apply_apply b₀).symm)⟩) ?_)
  rcases hcase with h1 | ⟨h1, h2⟩
  · exact .inl fun w hw ↦ by
      rw [Digraph.mapEquiv_adj, heL, heC] at hw
      exact e'.symm.injective ((h1 (e'.symm w) hw).trans (e'.symm_apply_apply a₀).symm)
  · have hce : ∀ (p : V' → Prop) [DecidablePred p] (q : Fin (Fintype.card V') → Prop)
        [DecidablePred q], (∀ w, p (e'.symm w) ↔ q w) →
        #(Finset.univ.filter p) = #(Finset.univ.filter q) := fun p _ q _ hpq ↦
      Finset.card_equiv e' fun w ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (by simpa [e'.symm_apply_apply] using hpq (e' w) : p w ↔ q (e' w))
    have ha1 := hce (fun w ↦ E₀.Adj x w.1) (fun w ↦ (E₀.mapEquiv e).Adj (Fin.last _) w.castSucc)
      fun w ↦ by rw [Digraph.mapEquiv_adj, heL, heC]
    have ha2 := hce (fun w ↦ E₀.Adj w.1 x) (fun w ↦ (E₀.mapEquiv e).Adj w.castSucc (Fin.last _))
      fun w ↦ by rw [Digraph.mapEquiv_adj, heC, heL]
    exact .inr ⟨ha1 ▸ h1, ha2 ▸ h2⟩

private lemma burzio_demaria_aux :
    ∀ (m : ℕ) {V : Type*} [Fintype V] {D : Digraph V},
      Fintype.card V = m + 3 → D.IsTournament → D.IsStronglyConnected →
        m + 1 ≤ threeCycleCount D ∧ (threeCycleCount D = m + 1 → IsUpsetTournament D)
  | 0, V, _, D, hcard, hD, hstrong => by
    classical
    have hout_ge1 : ∀ v : V, 1 ≤ D.outDegree v := fun v ↦ by
      have hpos : 0 < (univ.erase v).card := by
        rw [card_erase_of_mem (mem_univ v), card_univ, hcard]; decide
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
      induction hstrong v w using Relation.ReflTransGen.head_induction_on with
      | refl => exact absurd rfl (mem_erase.mp hw).1
      | @head a b hab _ _ => exact Digraph.outDegree_pos_of_adj hab
    have hout1 : ∀ v : V, D.outDegree v = 1 := fun v ↦ by
      have h1 := Finset.sum_le_sum (s := univ.erase v) fun w _ ↦ hout_ge1 w
      have h2 := Finset.add_sum_erase univ D.outDegree (mem_univ v)
      have h3 : ∑ w : V, D.outDegree w = 3 := by
        rw [Digraph.sum_outDegree_eq_arcCount, hD.arcCount_eq_choose_two, hcard]; rfl
      rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem (mem_univ v), card_univ, hcard] at h1
      have := hout_ge1 v; omega
    obtain ⟨a⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
    obtain ⟨b, hab⟩ := Digraph.outDegree_pos_iff.mp (by rw [hout1 a]; omega : 0 < D.outDegree a)
    obtain ⟨c, hbc⟩ := Digraph.outDegree_pos_iff.mp (by rw [hout1 b]; omega : 0 < D.outDegree b)
    have hab_ne := hD.isLoopless.ne_of_adj hab; have hbc_ne := hD.isLoopless.ne_of_adj hbc
    have hca_ne : c ≠ a := fun h ↦ hD.isOriented.not_adj_symm hab (h ▸ hbc)
    have hca : D.Adj c a := (hD.adj_or_adj hca_ne).resolve_right fun hac ↦ by
      have h2 : 2 ≤ D.outDegree a := Digraph.outDegree_eq_card_filter (D := D) a ▸
        (card_pair hbc_ne).symm ▸ Finset.card_le_card fun w hw ↦ mem_filter.mpr
          ⟨mem_univ _, (mem_insert.mp hw).elim (· ▸ hab) fun h ↦ (mem_singleton.mp h) ▸ hac⟩
      have := hout1 a; omega
    have hall : ∀ w : V, w = a ∨ w = b ∨ w = c := fun w ↦ by
      have huni := Finset.eq_univ_of_card ({a, b, c} : Finset V) (by
        rw [card_insert_of_notMem (by simp [hab_ne, hca_ne.symm]),
          card_insert_of_notMem (by simp [hbc_ne]), card_singleton]; omega)
      simpa using (huni ▸ mem_univ w : w ∈ ({a, b, c} : Finset V))
    let e : V ≃ Fin 3 :=
      ⟨fun w ↦ if w = a then 0 else if w = b then 1 else 2,
        fun i ↦ if i = 0 then a else if i = 1 then b else c,
        fun w ↦ by rcases hall w with rfl | rfl | rfl <;> simp [hab_ne.symm, hca_ne, hbc_ne.symm],
        fun i ↦ by fin_cases i <;> simp [hab_ne.symm, hca_ne, hbc_ne.symm]⟩
    have hup : IsUpsetTournament D := (iso_isUpsetTournament_iff (D.isoMapEquiv e)).mpr
      (isUpsetTournament_fin_of_path ((D.isoMapEquiv e).isTournament_iff.mp hD) (by omega)
        (isDirectedPath_fin_of_isChain (n := 3) (P := [0, 2]) (by simp) (by decide))
        rfl rfl fun u v huv ↦ by
          rw [reversePath_fin3_02_adj_iff] at huv; rw [Digraph.mapEquiv_adj]
          rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [by simpa [e] using hab, by simpa [e] using hbc, by simpa [e] using hca])
    have := hup.threeCycleCount_eq; exact ⟨by omega, fun _ ↦ hup⟩
  | m + 1, V, _, D, hcard, hD, hstrong => by
    classical
    obtain ⟨x, hx_sc⟩ := exists_vertex_delete_isStronglyConnected hD hstrong (by omega)
    let V' := {w : V | w ≠ x}; let D' := D.induce V'
    have hcard' : Fintype.card V' = m + 3 := by
      have h1 : Fintype.card V' = (univ.erase x).card :=
        Fintype.card_of_subtype (univ.erase x) fun w ↦ by simp [V']
      rw [card_erase_of_mem (mem_univ x), card_univ] at h1; omega
    obtain ⟨ih_ge, ih_eq⟩ := burzio_demaria_aux m hcard' (hD.induce V') hx_sc
    let O := univ.filter fun w : V' ↦ D.Adj x w.1; let I := univ.filter fun w : V' ↦ D.Adj w.1 x
    obtain ⟨y, hy⟩ := Finset.card_pos.mp
      (by rw [card_erase_of_mem (mem_univ x), card_univ]; omega : 0 < (univ.erase x).card)
    have hyx : y ≠ x := (mem_erase.mp hy).1
    have hO_ne : O.Nonempty := by
      induction hstrong x y using Relation.ReflTransGen.head_induction_on with
      | refl => exact absurd rfl hyx.symm | @head _ b hxb _ _ => exact
        ⟨⟨b, (hD.isLoopless.ne_of_adj hxb).symm⟩, mem_filter.mpr ⟨mem_univ _, hxb⟩⟩
    have hI_ne : I.Nonempty := by
      induction hstrong y x with
      | refl => exact absurd rfl hyx | @tail b _ _ hbx _ => exact
        ⟨⟨b, hD.isLoopless.ne_of_adj hbx⟩, mem_filter.mpr ⟨mem_univ _, hbx⟩⟩
    have hO_nu : (O : Set V') ≠ Set.univ := fun h ↦ let ⟨v, hv⟩ := hI_ne
      hD.isOriented.not_adj_symm (mem_filter.mp (mem_coe.mp (h ▸ Set.mem_univ v :
        v ∈ (O : Set V')))).2 (mem_filter.mp hv).2
    obtain ⟨u₀, hu₀O, v₀, hv₀nO, hu₀v₀⟩ :=
      hx_sc.exists_adj_mem_notMem (coe_nonempty.mpr hO_ne) hO_nu
    have hu₀ : D.Adj x u₀.1 := (mem_filter.mp hu₀O).2
    have hv₀ : D.Adj v₀.1 x := (hD.adj_or_adj v₀.2).resolve_right fun h ↦
      hv₀nO (mem_filter.mpr ⟨mem_univ _, h⟩)
    let E := univ.filter fun p : V' × V' ↦
      D.Adj x p.1.1 ∧ D.Adj p.2.1 x ∧ (D.induce V').Adj p.1 p.2
    have hE_pos : 1 ≤ E.card :=
      Finset.card_pos.mpr ⟨(u₀, v₀), mem_filter.mpr ⟨mem_univ _, hu₀, hv₀, hu₀v₀⟩⟩
    have hsplit : threeCycleCount D = threeCycleCount (D.induce V') + E.card :=
      threeCycleCount_delete_vertex_eq hD x
    refine ⟨by omega, fun heq ↦ ?_⟩
    have hup' : IsUpsetTournament (D.induce V') := ih_eq (by omega)
    have hunique : ∀ u v : V', D.Adj x u.1 → D.Adj v.1 x → D'.Adj u v → u = u₀ ∧ v = v₀ := by
      intro u v hu hv huv; obtain ⟨p₀, hp₀⟩ := Finset.card_eq_one.mp (by omega : E.card = 1)
      have h1 : (u, v) = p₀ := mem_singleton.mp (hp₀ ▸ mem_filter.mpr ⟨mem_univ _, hu, hv, huv⟩)
      have h2 : (u₀, v₀) = p₀ :=
        mem_singleton.mp (hp₀ ▸ mem_filter.mpr ⟨mem_univ _, hu₀, hv₀, hu₀v₀⟩)
      exact Prod.mk.inj (h1.trans h2.symm)
    by_cases hO1 : O.card = 1
    · refine burzio_demaria_transport hD x hup' u₀ v₀ hu₀ hv₀ hu₀v₀ hunique (.inl fun w hw ↦ ?_)
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hO1
      exact (mem_singleton.mp (hz ▸ mem_filter.mpr ⟨mem_univ _, hw⟩)).trans
        (mem_singleton.mp (hz ▸ hu₀O)).symm
    · by_cases hI1 : I.card = 1
      · refine isUpsetTournament_reverse_iff.mp (burzio_demaria_transport
          (Digraph.isTournament_reverse_iff.mpr hD) x
          (Digraph.reverse_induce D V' ▸ isUpsetTournament_reverse_iff.mpr hup') v₀ u₀ hv₀ hu₀
          (Digraph.induce_adj.mpr ((Digraph.reverse_adj D v₀.1 u₀.1).mpr
            (Digraph.induce_adj.mp hu₀v₀)))
          (fun u v hu hv huv ↦ let ⟨h1, h2⟩ := hunique v u hv hu (Digraph.induce_adj.mpr
            ((Digraph.reverse_adj D u.1 v.1).mp (Digraph.induce_adj.mp huv))); ⟨h2, h1⟩)
          (.inl fun w hw ↦ ?_))
        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hI1
        have hwI : w ∈ I := mem_filter.mpr ⟨mem_univ _, (Digraph.reverse_adj D x w.1).mp hw⟩
        exact (mem_singleton.mp (hz ▸ hwI)).trans (mem_singleton.mp (hz ▸ mem_filter.mpr
          ⟨mem_univ _, hv₀⟩)).symm
      · have := Finset.card_pos.mpr hO_ne; have := Finset.card_pos.mpr hI_ne
        exact burzio_demaria_transport hD x hup' u₀ v₀ hu₀ hv₀ hu₀v₀ hunique
          (.inr ⟨by change 2 ≤ O.card; omega, by change 2 ≤ I.card; omega⟩)

/-- **Burzio–Demaria theorem, lower bound (`thm:upset`, `main.tex:336-338`)**: every strongly
connected tournament `D` on `n ≥ 3` vertices contains at least `n - 2` directed `3`-cycles. -/
theorem threeCycleCount_ge_card_sub_two_of_isStronglyConnected {V : Type*} [Fintype V]
    {D : Digraph V} (hD : D.IsTournament) (hstrong : D.IsStronglyConnected)
    (hcard : 3 ≤ Fintype.card V) : Fintype.card V - 2 ≤ threeCycleCount D := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hcard
  have h := (burzio_demaria_aux m (by omega : Fintype.card V = m + 3) hD hstrong).1; omega

/-- **Burzio–Demaria theorem, characterization (`thm:upset`, `main.tex:336-338`)**: a strongly
connected tournament `D` on `n ≥ 3` vertices has exactly `n - 2` directed `3`-cycles iff
`D` is an upset tournament. -/
theorem threeCycleCount_eq_card_sub_two_iff_isUpsetTournament {V : Type*} [Fintype V]
    {D : Digraph V} (hD : D.IsTournament) (hstrong : D.IsStronglyConnected)
    (hcard : 3 ≤ Fintype.card V) :
    threeCycleCount D = Fintype.card V - 2 ↔ IsUpsetTournament D := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hcard
  exact ⟨fun heq ↦ (burzio_demaria_aux m (by omega : Fintype.card V = m + 3) hD hstrong).2
      (by omega), fun hup ↦ hup.threeCycleCount_eq⟩

/-- Tournament-matrix lower-bound corollary of `thm:upset`. -/
theorem threeCycleCount_ge_card_sub_two_of_isTournamentMatrix {V R : Type*} [Fintype V]
    [DecidableEq V] [CommRing R] (h2 : (2 : R) ≠ 0) {M : Matrix V V R} (hM : IsTournamentMatrix M)
    (hstrong : (matrixToDigraph M).IsStronglyConnected) (hcard : 3 ≤ Fintype.card V) :
    Fintype.card V - 2 ≤ threeCycleCount (matrixToDigraph M) :=
  threeCycleCount_ge_card_sub_two_of_isStronglyConnected
    (hM.isTournament_toDigraph h2) hstrong hcard

/-- Tournament-matrix characterization corollary of `thm:upset`. -/
theorem threeCycleCount_eq_card_sub_two_iff_isUpsetTournament_of_isTournamentMatrix
    {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R] (h2 : (2 : R) ≠ 0) {M : Matrix V V R}
    (hM : IsTournamentMatrix M) (hstrong : (matrixToDigraph M).IsStronglyConnected)
    (hcard : 3 ≤ Fintype.card V) : threeCycleCount (matrixToDigraph M) = Fintype.card V - 2 ↔
      IsUpsetTournament (matrixToDigraph M) :=
  threeCycleCount_eq_card_sub_two_iff_isUpsetTournament
    (hM.isTournament_toDigraph h2) hstrong hcard

end Papers.arxiv_2210_12371
