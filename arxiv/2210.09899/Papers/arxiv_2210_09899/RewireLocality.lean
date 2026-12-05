module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Lampis, "First Order Logic on
   Pathwidth Revisited Again", arXiv:2210.09899, https://arxiv.org/abs/2210.09899, DOI:
   https://doi.org/10.46298/lmcs-22(2:26)2026. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_09899.Rewiring

/-!
# First-Order Locality Preservation Under Path-Decomposition Rewiring

This module proves Lemma  (`fopathwidth.tex:1216–1356`) of Michael Lampis,
*First Order Logic on Pathwidth Revisited Again* (`arXiv:2210.09899`), in both its buffered
section-local ball-similarity form (`isRSimilar_rewireGraph_section`) and its whole-graph
first-order preservation form (`models_rewireGraph_iff`).
-/

public section

namespace Papers.arxiv_2210_09899

open PaperLib FirstOrder Language Cslib.Logic.FO

section RewireLocality

variable {V : Type*}

private lemma walk_eq_nil_or_concat {H : _root_.SimpleGraph V} {a z : V} (q : H.Walk a z) :
    q.length = 0 ∨ ∃ (y : V) (q₀ : H.Walk a y) (ha : H.Adj y z), q = q₀.concat ha := by
  induction q with
  | nil => exact Or.inl rfl
  | @cons a _ _ hab q ih =>
    exact ih.elim (fun h0 ↦ by cases q with
      | nil => exact Or.inr ⟨a, .nil, hab, rfl⟩ | cons _ _ => simp at h0)
      fun ⟨y, q₀, hyc, hq⟩ ↦ Or.inr ⟨y, .cons hab q₀, hyc, hq ▸ rfl⟩

private abbrev wingL {k ℓ : ℕ} (T : Fin k → V) (X : Fin ℓ → Set V) (s L : ℕ) (hs : s < ℓ) : Set V :=
  {u | u ∈ nonterminalSet T ∧ u ∉ X ⟨s, hs⟩ ∧ ∃ j : Fin ℓ, s - L ≤ j.val ∧ j.val < s ∧ u ∈ X j}
private abbrev wingR {k ℓ : ℕ} (T : Fin k → V) (X : Fin ℓ → Set V) (s L : ℕ) (hs : s < ℓ) : Set V :=
  {u | u ∈ nonterminalSet T ∧ u ∉ X ⟨s, hs⟩ ∧ ∃ j : Fin ℓ, s < j.val ∧ j.val ≤ s + L ∧ u ∈ X j}
private lemma rewireLocality_rightCases {G : _root_.SimpleGraph V} {k ℓ p : ℕ}
    {T : Fin k → V} {X : Fin ℓ → Set V} {ρ : V → Fin p} (hR : IsRankedPathDecomp G X ρ)
    {a₃ a₄ Δ r s₁ s₂ : ℕ} (_ : a₄ < ℓ) (hs₁ : s₁ < ℓ) (hs₂ : s₂ < ℓ) (hs₁_lo : a₃ + Δ * r ≤ s₁)
    (hs₂_hi : s₂ + Δ * r ≤ a₄) (hgap : s₁ + 6 * (Δ * r) < s₂) (hr_pos : 0 < r) (hΔ_pos : 0 < Δ)
    (hs_lt : (⟨s₁, hs₁⟩ : Fin ℓ) < ⟨s₂, hs₂⟩) (hrnt : RankPreservesNonterminal T X ρ ⟨s₁,
      by
      omega⟩ ⟨s₂, hs₂⟩)
    (hdisj_s12 : Disjoint (X ⟨s₁, hs₁⟩ \ terminalSet T) (X ⟨s₂, hs₂⟩ \ terminalSet T))
    (hsec_only : ∀ {u : V}, u ∈ nonterminalSet T → ∀ {j j' : Fin ℓ},
      a₃ ≤ j.val ∧ j.val ≤ a₄ → u ∈ X j → u ∈ X j' → j.val < j'.val + Δ ∧ j'.val < j.val + Δ)
    (c₃ c₄ : ℕ) (hc₃_s1 : c₃ ≤ s₁ - Δ * r) (hc₄_s2 : s₂ + Δ * r ≤ c₄)
    {v : V} (hvT : v ∈ nonterminalSet T)
    (hv_sec : ∃ j₀ : Fin ℓ, c₃ ≤ j₀.val ∧ j₀.val ≤ c₄ ∧ v ∈ X j₀)
    (hball_step : ∀ {m : ℕ}, m ≤ r → ∀ {j₀ : Fin ℓ}, c₃ ≤ j₀.val ∧ j₀.val ≤ c₄ → v ∈ X j₀ →
      ∀ {u : V}, u ∈ nonterminalSet T → u ∈ nonterminalBallSet G T m v →
      ∃ j' : Fin ℓ, a₃ ≤ j'.val ∧ j'.val ≤ a₄ ∧
        j₀.val ≤ j'.val + m * Δ ∧ j'.val ≤ j₀.val + m * Δ ∧ u ∈ X j')
    (fStar gStar : V → V) (hTfix : ∀ i : Fin k, fStar (T i) = T i)
    (hf_bag : ∀ {u : V} {d : ℕ} (_ : d ≤
      2 * (Δ * r)) (h1 : s₁ - Δ * r + d < ℓ) (h2 : s₂ - Δ * r + d < ℓ),
      u ∈ X ⟨s₁ - Δ * r + d, h1⟩ → fStar u ∈ X ⟨s₂ - Δ * r + d, h2⟩ ∧
        ρ (fStar u) = ρ u ∧ gStar (fStar u) = u ∧ (u ∈ terminalSet T ↔ fStar u ∈ terminalSet T))
    (hg_bag : ∀ {w : V} {d : ℕ} (_ : d ≤
      2 * (Δ * r)) (h2 : s₂ - Δ * r + d < ℓ) (h1 : s₁ - Δ * r + d < ℓ),
      w ∈ X ⟨s₂ - Δ * r + d, h2⟩ → gStar w ∈ X ⟨s₁ - Δ * r + d, h1⟩ ∧
        ρ (gStar w) = ρ w ∧ fStar (gStar w) = w ∧ (w ∈ terminalSet T ↔ gStar w ∈ terminalSet T))
    (hf_adj : ∀ {a b : V}, a ∈ blockSubgraphSet T X (s₁ - Δ * r) (s₁ + Δ * r) →
      b ∈ blockSubgraphSet T X (s₁ - Δ * r) (s₁ + Δ * r) → (G.Adj (fStar a) (fStar b) ↔ G.Adj a b))
    (hX₁_left : wingL T X s₁ (Δ * r) hs₁ ⊆ rewireLeftSet T X ⟨s₁, hs₁⟩)
    (hY₁_mid : wingR T X s₁ (Δ * r) hs₁ ⊆ rewireMidSet T X ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩)
    (hY₂_mid : wingL T X s₂ (Δ * r) hs₂ ⊆ rewireMidSet T X ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩)
    (hZ₁_right : wingR T X s₂ (Δ * r) hs₂ ⊆ rewireRightSet T X ⟨s₂, hs₂⟩)
    (hf_Y₁ : ∀ {u : V}, u ∈ wingR T X s₁ (Δ * r) hs₁ →
      fStar u ∈ wingR T X s₂ (Δ * r) hs₂ ∧
      gStar (fStar u) = u ∧ u ∈ blockVertexSet X (s₁ - Δ * r) (s₁ + Δ * r))
    (hg_Z₁ : ∀ {w : V}, w ∈ wingR T X s₂ (Δ * r) hs₂ →
      gStar w ∈ wingR T X s₁ (Δ * r) hs₁ ∧ fStar (gStar w) = w)
    (hf_X₁s₁ : ∀ {u : V}, u ∈ wingL T X s₁ (Δ * r) hs₁ ∪ (X ⟨s₁, hs₁⟩ \ terminalSet T) →
      fStar u ∈ wingL T X s₂ (Δ * r) hs₂ ∪ (X ⟨s₂, hs₂⟩ \ terminalSet T) ∧
      gStar (fStar u) = u ∧ (u ∈ X ⟨s₁, hs₁⟩ \ terminalSet T ↔ fStar u ∈ X ⟨s₂, hs₂⟩
        \ terminalSet T) ∧ u ∈ blockVertexSet X (s₁ - Δ * r) (s₁ + Δ * r))
    (hg_Y₂s₂ : ∀ {w : V}, w ∈ wingL T X s₂ (Δ * r) hs₂ ∪ (X ⟨s₂, hs₂⟩ \ terminalSet T) →
      gStar w ∈ wingL T X s₁ (Δ * r) hs₁ ∪ (X ⟨s₁, hs₁⟩ \ terminalSet T) ∧
      fStar (gStar w) = w) (hadj_s2_Y₁ : ∀ {b y : V}, b ∈ X ⟨s₁, hs₁⟩ \ terminalSet T →
      y ∈ wingR T X s₁ (Δ * r) hs₁ →
      ((rewireGraph G T X ρ ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩).Adj (fStar b) y ↔ G.Adj b y))
    (hadj_s1_Y₁ : ∀ {b y : V}, b ∈ X ⟨s₁, hs₁⟩ \ terminalSet T →
      y ∈ wingR T X s₁ (Δ * r) hs₁ →
      ((rewireGraph G T X ρ ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩).Adj b (fStar y) ↔ G.Adj b y))
    (hcase : ((v ∈ rewireMidSet T X ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ ∨ v ∈ X ⟨s₂, hs₂⟩ \
      terminalSet T) ∧ ∃ j₀ : Fin ℓ, s₂ ≤ j₀.val + 2 * (Δ * r) ∧ j₀.val ≤ s₂ ∧ v ∈ X j₀) ∨
      v ∈ rewireRightSet T X ⟨s₂, hs₂⟩) :
    IsRSimilar G T (rewireGraph G T X ρ ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩) T r v v := by
  classical
  let L := Δ * r; let fs₁ : Fin ℓ := ⟨s₁, hs₁⟩; let fs₂ : Fin ℓ := ⟨s₂, hs₂⟩
  have hfs₁ : fs₁.val = s₁ := rfl; have hfs₂ : fs₂.val = s₂ := rfl
  let G' := rewireGraph G T X ρ fs₁ fs₂; have hPD := hR.isPathDecomp
  have hΔ_le_L : Δ ≤ L := Nat.le_mul_of_pos_right Δ hr_pos
  have hL_pos : 0 < L := Nat.mul_pos hΔ_pos hr_pos; have hrΔ : r * Δ = L := Nat.mul_comm r Δ
  let X₁ := wingL T X s₁ L hs₁; let Y₁ := wingR T X s₁ L hs₁
  let Y₂ := wingL T X s₂ L hs₂; let Z₁ := wingR T X s₂ L hs₂
  rcases hcase with hCase4 | hCase5
  · -- Case 4: `j₀ ∈ [s₂ - 2L, s₂]`; `f₁` swaps `Z₁ → Y₁`.
    have ⟨hvMR, j₀, hj₀1, hj₀2, hvj₀⟩ := hCase4
    let MidR : Set V := {u | (u ∈ rewireMidSet T X fs₁ fs₂ ∨ u ∈ X fs₂ \ terminalSet T) ∧
      ∃ j : Fin ℓ, s₂ ≤ j.val + 3 * L ∧ j.val ≤ s₂ ∧ u ∈ X j}
    let U₁ : Set V := terminalSet T ∪ MidR ∪ Z₁; let U₂ : Set V := terminalSet T ∪ MidR ∪ Y₁
    have hMidR_lo {u : V} (hu : u ∈ MidR) {j : Fin ℓ} (huj : u ∈ X j) :
        s₂ < j.val + 3 * L + Δ := by
      have ⟨huMR, j₁, h1, h2, huj₁⟩ := hu
      have huT : u ∈ nonterminalSet T := huMR.elim (fun h ↦ h.1) (fun h ↦ h.2)
      have := (hsec_only huT ⟨by omega, by omega⟩ huj₁ huj).1; omega
    have hY₁_hi {y : V} (hy : y ∈ Y₁) {j : Fin ℓ} (hyj : y ∈ X j) : j.val < s₁ + L + Δ := by
      have ⟨hyT, _, j₁, h1, h2, hyj₁⟩ := hy
      have := (hsec_only hyT ⟨by omega, by omega⟩ hyj₁ hyj).2; omega
    have hdisj_MRZ₁ : Disjoint MidR Z₁ := Set.disjoint_left.mpr fun u huMR huZ ↦
      let ⟨_, j, _, hj2, huj⟩ := huMR
      rewireRightSet_notMem_le hPD (by rw [Fin.le_def]; omega) (hZ₁_right huZ) huj
    have hdisj_MRY₁ : Disjoint MidR Y₁ := Set.disjoint_left.mpr fun u huMR huY ↦ by
      have ⟨_, j, _, _, huj⟩ := huMR; have := hMidR_lo huMR huj; have := hY₁_hi huY huj; omega
    have hadj_MR_Z₁ {m z : V} (hm : m ∈ MidR) (hz : z ∈ Z₁) :
        G'.Adj m (gStar z) ↔ G.Adj m z := by
      have hgz : gStar z ∈ Y₁ := (hg_Z₁ hz).1; rcases hm.1 with hmM | hm2
      · rw [rewireGraph_adj_eq_of_not_active (fun h ↦ (hY₁_mid hgz).2.1 h.2)
          (fun h ↦ hmM.2.1 h.2) (fun h ↦ (hY₁_mid hgz).2.1 h.2) (fun h ↦ hmM.2.1 h.2)]
        have hno' : ¬ G.Adj m (gStar z) := fun hadj ↦ by
          have ⟨c, hmc, hgc⟩ := hPD.exists_bag_of_adj hadj
          have := hMidR_lo hm hmc; have := hY₁_hi hgz hgc; omega
        have hno : ¬ G.Adj m z := by
          have ⟨_, jm, _, hjm2, hjm⟩ := hm; have ⟨_, _, jz, hjz2, _, hjz⟩ := hz
          exact not_adj_of_separated_by_bag hPD (rewireMidSet_bounds hPD hmM hjm).2
            (Fin.lt_def.mpr (by omega)) hjm (fun h ↦ hmM.2.1 (Or.inr h)) hjz hz.2.1
        exact iff_of_false hno' hno
      · have hgm := (hg_Y₂s₂ (Or.inr hm2)).1.resolve_left fun hx ↦
          hx.2.1 (by
            have := (hg_bag (d :=
              L) (by omega) (by omega) (by omega)
                (by convert hm2.1 using 2; ext; dsimp only; omega)).1
            convert this using 2; ext; dsimp only; omega)
        have hfm : fStar (gStar m) = m := (hg_Y₂s₂ (Or.inr hm2)).2
        have hfz : fStar (gStar z) = z := (hg_Z₁ hz).2; rw [← hfm, hadj_s2_Y₁ hgm hgz,
          ← hf_adj (Or.inr (hf_X₁s₁ (Or.inr hgm)).2.2.2) (Or.inr (hf_Y₁ hgz).2.2), hfm, hfz]
    let toF (x : U₁) : U₂ := if hx : x.val ∈ Z₁ then ⟨gStar x.val, Or.inr (hg_Z₁ hx).1⟩
      else ⟨x.val, Or.inl (x.2.resolve_right hx)⟩
    let invF (y : U₂) : U₁ := if hy : y.val ∈ Y₁ then ⟨fStar y.val, Or.inr (hf_Y₁ hy).1⟩
      else ⟨y.val, Or.inl (y.2.resolve_right hy)⟩
    let iso : G.induce U₁ ≃g G'.induce U₂ :=
      { toFun := toF, invFun := invF
        left_inv := fun x ↦ by
          by_cases hx : x.val ∈ Z₁
          · apply Subtype.ext; dsimp only [toF, invF]; rw [dite_eq_left hx]; dsimp only
            rw [dite_eq_left (hg_Z₁ hx).1]; exact (hg_Z₁ hx).2
          · have hnot : x.val ∉ Y₁ := fun hy ↦ (x.2.resolve_right hx).elim hy.1
              (fun hm ↦ Set.disjoint_left.mp hdisj_MRY₁ hm hy)
            apply Subtype.ext; dsimp only [toF,
              invF]; rw [dite_eq_right hx]; dsimp only; rw [dite_eq_right hnot]
        right_inv := fun y ↦ by
          by_cases hy : y.val ∈ Y₁
          · apply Subtype.ext; dsimp only [toF, invF]; rw [dite_eq_left hy]; dsimp only
            rw [dite_eq_left (hf_Y₁ hy).1]; exact (hf_Y₁ hy).2.1
          · have hnot : y.val ∉ Z₁ := fun hz ↦ (y.2.resolve_right hy).elim hz.1
              (fun hm ↦ Set.disjoint_left.mp hdisj_MRZ₁ hm hz)
            apply Subtype.ext; dsimp only [toF,
              invF]; rw [dite_eq_right hy]; dsimp only; rw [dite_eq_right hnot]
        map_rel_iff' := fun {a b} ↦ by
          change G'.Adj (toF a).val (toF b).val ↔ G.Adj a.val b.val
          by_cases haZ : a.val ∈ Z₁ <;> by_cases hbZ : b.val ∈ Z₁
          · dsimp only [toF]; rw [dite_eq_left haZ, dite_eq_left hbZ]
            have hga := hg_Z₁ haZ; have hgb := hg_Z₁ hbZ
            rw [rewireGraph_adj_eq_of_not_active (fun h ↦ (hY₁_mid hgb.1).2.1 h.2)
              (fun h ↦ (hY₁_mid hga.1).2.1 h.2) (fun h ↦ (hY₁_mid hgb.1).2.1 h.2)
              (fun h ↦ (hY₁_mid hga.1).2.1 h.2),
              ← hf_adj (Or.inr (hf_Y₁ hga.1).2.2) (Or.inr (hf_Y₁ hgb.1).2.2), hga.2, hgb.2]
          · dsimp only [toF]; rw [dite_eq_left haZ, dite_eq_right hbZ]
            rcases b.2.resolve_right hbZ with ⟨i, hbi⟩ | hbMR
            · have hga := hg_Z₁ haZ
              rw [G'.adj_comm, ← hbi, rewireGraph_adj_of_mem_terminalSet hrnt ⟨i, rfl⟩,
                ← hf_adj (Or.inl ⟨i, rfl⟩) (Or.inr (hf_Y₁ hga.1).2.2), hTfix i, hga.2, G.adj_comm]
            · rw [G'.adj_comm, hadj_MR_Z₁ hbMR haZ, G.adj_comm]
          · dsimp only [toF]; rw [dite_eq_right haZ, dite_eq_left hbZ]
            rcases a.2.resolve_right haZ with ⟨i, hai⟩ | haMR
            · have hgb := hg_Z₁ hbZ
              rw [← hai, rewireGraph_adj_of_mem_terminalSet hrnt ⟨i, rfl⟩,
                ← hf_adj (Or.inl ⟨i, rfl⟩) (Or.inr (hf_Y₁ hgb.1).2.2), hTfix i, hgb.2]
            · exact hadj_MR_Z₁ haMR hbZ
          · dsimp only [toF]; rw [dite_eq_right haZ, dite_eq_right hbZ]
            rcases a.2.resolve_right haZ with haT | haMR
            · exact rewireGraph_adj_of_mem_terminalSet hrnt haT
            rcases b.2.resolve_right hbZ with hbT | hbMR
            · rw [G'.adj_comm, G.adj_comm]; exact rewireGraph_adj_of_mem_terminalSet hrnt hbT
            rcases haMR.1 with haM | ha2 <;> rcases hbMR.1 with hbM | hb2
            · exact rewireGraph_adj_eq_of_not_active (fun h ↦ hbM.2.1 h.2) (fun h ↦ haM.2.1 h.2)
                (fun h ↦ hbM.2.1 h.2) (fun h ↦ haM.2.1 h.2)
            · rw [rewireGraph_adj_mid_s2 hPD hs_lt hdisj_s12 haM hb2]
              refine ⟨fun h ↦ h.elim id fun ⟨w, hw1, _, haw⟩ ↦ ?_, Or.inl⟩
              have ⟨c, hac, hwc⟩ := hPD.exists_bag_of_adj haw; have := hMidR_lo haMR hac
              have := (hsec_only hw1.2 ⟨by omega, by omega⟩ hw1.1 hwc).2; omega
            · rw [G'.adj_comm, rewireGraph_adj_mid_s2 hPD hs_lt hdisj_s12 hbM ha2, G.adj_comm]
              refine ⟨fun h ↦ h.elim id fun ⟨w, hw1, _, hbw⟩ ↦ ?_, Or.inl⟩
              have ⟨c, hbc, hwc⟩ := hPD.exists_bag_of_adj hbw; have := hMidR_lo hbMR hbc
              have := (hsec_only hw1.2 ⟨by omega, by omega⟩ hw1.1 hwc).2; omega
            · have ha' : a.val ∉ rewireMidSet T X fs₁ fs₂ ∧ a.val ∉ rewireRightSet T X fs₂ :=
                ⟨fun h ↦ h.2.1 (Or.inr ha2.1), fun h ↦ h.2.1 ha2.1⟩
              have hb' : b.val ∉ rewireMidSet T X fs₁ fs₂ ∧ b.val ∉ rewireRightSet T X fs₂ :=
                ⟨fun h ↦ h.2.1 (Or.inr hb2.1), fun h ↦ h.2.1 hb2.1⟩
              exact rewireGraph_adj_eq_of_not_active (fun h ↦ ha'.1 h.1) (fun h ↦ hb'.1 h.1)
                (fun h ↦ ha'.2 h.1) (fun h ↦ hb'.2 h.1) }
    have hvMidR : v ∈ MidR := ⟨hvMR, j₀, by omega, hj₀2, hvj₀⟩
    have hball₁ : nonterminalBallSet G T r v ⊆ U₁ := by
      intro u hu; by_cases huT : u ∈ terminalSet T
      · exact Or.inl (Or.inl huT)
      obtain ⟨j', _, _, hj'lo, hj'hi, huj'⟩ := hball_step le_rfl ⟨by omega, by omega⟩ hvj₀ huT hu
      by_cases hus2 : u ∈ X fs₂
      · exact Or.inl (Or.inr ⟨Or.inr ⟨hus2, huT⟩, fs₂, by omega, le_rfl, hus2⟩)
      rcases lt_or_gt_of_ne (fun h : j'.val =
        s₂ ↦ hus2 (by convert huj' using 2; ext; exact h.symm)) with hlt | hgt
      · have hus1 : u ∉ X fs₁ := fun h ↦ by
          have := (hsec_only huT ⟨by omega, by omega⟩ huj' h).1; omega
        exact Or.inl (Or.inr ⟨Or.inl ⟨huT, fun h ↦ h.elim hus1 hus2, j',
          Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega), huj'⟩, j', by omega, hlt.le, huj'⟩)
      · exact Or.inr ⟨huT, hus2, j', hgt, by omega, huj'⟩
    refine isRSimilar_of_local_iso hvT (Or.inl (Or.inr hvMidR))
      (fun x hx ↦ Or.inl (Or.inl hx)) (fun x hx ↦ Or.inl (Or.inl hx)) iso
      (fun i ↦ by
        change (if h : T i ∈ Z₁ then _ else _ : U₂).val = T i
        rw [dite_eq_right fun h ↦ h.1 ⟨i, rfl⟩])
      (by
        change (if h : v ∈ Z₁ then _ else _ : U₂).val = v
        rw [dite_eq_right fun h ↦ Set.disjoint_left.mp hdisj_MRZ₁ hvMidR h])
      hball₁ fun m hmr y z hy hyT hzT ⟨w₀, hw₀l, hw₀s⟩ hadj ↦ ?_
    have hmL : m * Δ + Δ ≤ L := by
      have : (m + 1) * Δ ≤ r * Δ := Nat.mul_le_mul_right Δ (Nat.succ_le_of_lt hmr); linarith
    rcases hy with (hyT' | hyMR) | hyY₁
    · exact absurd hyT' hyT
    · have hnotY₁ : y ∉ Y₁ := fun h ↦ Set.disjoint_left.mp hdisj_MRY₁ hyMR h
      have hsymm_y : (iso.symm ⟨y, Or.inl (Or.inr hyMR)⟩).val = y := by
        change (invF _).val = _; dsimp only [invF]; rw [dite_eq_right hnotY₁]
      obtain ⟨j', _, _, hj'lo, _, hyj'⟩ := hball_step hmr.le ⟨by omega, by omega⟩ hvj₀ hyT
          (Or.inr ⟨w₀.copy rfl hsymm_y, by rwa [_root_.SimpleGraph.Walk.length_copy],
            (isNonterminalInternalWalk_iff_forall_support hvT hyT _).mpr
              fun x hx ↦ hw₀s x (by rwa [_root_.SimpleGraph.Walk.support_copy] at hx)⟩)
      rcases hyMR.1 with hyM | hy2
      · rcases nonterminal_mem_regions hPD hs_lt hzT with hzL | hz1 | hzM | hz2 | hzR
        · have hG := (rewireGraph_adj_eq_of_not_active
            (fun h ↦ h.2.elim hzL.2.1 (rewireLeftSet_notMem_ge hPD hs_lt.le hzL))
            (fun h ↦ hyM.2.1 h.2)
            (fun h ↦ h.2.elim hzL.2.1 (rewireLeftSet_notMem_ge hPD hs_lt.le hzL))
            (fun h ↦ hyM.2.1 h.2)).mp hadj
          have ⟨_, _, jz, hjz1, hjz⟩ := hzL
          exact absurd hG.symm (not_adj_of_separated_by_bag hPD hjz1
            (rewireMidSet_bounds hPD hyM hyj').1 hjz hzL.2.1 hyj' fun h ↦ hyM.2.1 (Or.inl h))
        · exact absurd hadj (rewireGraph_adj_mid_s1 hPD hdisj_s12 hyM hz1)
        · have hG := (rewireGraph_adj_eq_of_not_active (fun h ↦ hzM.2.1 h.2) (fun h ↦ hyM.2.1 h.2)
            (fun h ↦ hzM.2.1 h.2) (fun h ↦ hyM.2.1 h.2)).mp hadj
          have ⟨c, hyc, hzc⟩ := hPD.exists_bag_of_adj hG
          have hc_lo := (hsec_only hyT ⟨by omega, by omega⟩ hyj' hyc).1
          exact Or.inl (Or.inr ⟨Or.inl hzM, c, by omega,
            (rewireMidSet_bounds hPD hzM hzc).2.le, hzc⟩)
        · exact Or.inl (Or.inr ⟨Or.inr hz2, fs₂, by omega, le_rfl, hz2.1⟩)
        · have hG := (rewireGraph_adj_eq_of_not_active
            (fun h ↦ h.2.elim (rewireRightSet_notMem_le hPD hs_lt.le hzR) hzR.2.1)
            (fun h ↦ hyM.2.1 h.2)
            (fun h ↦ h.2.elim (rewireRightSet_notMem_le hPD hs_lt.le hzR) hzR.2.1)
            (fun h ↦ hyM.2.1 h.2)).mp hadj
          have ⟨_, _, jz, hjz2, hjz⟩ := hzR
          exact absurd hG (not_adj_of_separated_by_bag hPD (rewireMidSet_bounds hPD hyM hyj').2
            hjz2 hyj' (fun h ↦ hyM.2.1 (Or.inr h)) hjz hzR.2.1)
      · rcases nonterminal_mem_regions hPD hs_lt hzT with hzL | hz1 | hzM | hz2 | hzR
        · have hy' : y ∉ rewireMidSet T X fs₁ fs₂ ∧ y ∉ rewireRightSet T X fs₂ :=
            ⟨fun h ↦ h.2.1 (Or.inr hy2.1), fun h ↦ h.2.1 hy2.1⟩
          have hzMR : z ∉ rewireMidSet T X fs₁ fs₂ ∧ z ∉ rewireRightSet T X fs₂ :=
            ⟨fun ⟨_, _, j, hj1, _, hj⟩ ↦ rewireLeftSet_notMem_ge hPD hj1.le hzL hj,
             fun ⟨_, _, j, hj2, hj⟩ ↦ rewireLeftSet_notMem_ge hPD (hs_lt.trans hj2).le hzL hj⟩
          have hG := (rewireGraph_adj_eq_of_not_active (fun h ↦ hy'.1 h.1) (fun h ↦ hzMR.1 h.1)
            (fun h ↦ hy'.2 h.1) (fun h ↦ hzMR.2 h.1)).mp hadj
          have ⟨_, _, jz, hjz1, hjz⟩ := hzL
          exact absurd hG.symm (not_adj_of_separated_by_bag hPD hjz1 hs_lt hjz hzL.2.1 hy2.1
            fun h ↦ Set.disjoint_left.mp hdisj_s12 ⟨h, hy2.2⟩ hy2)
        · have hy' : y ∉ rewireMidSet T X fs₁ fs₂ ∧ y ∉ rewireRightSet T X fs₂ :=
            ⟨fun h ↦ h.2.1 (Or.inr hy2.1), fun h ↦ h.2.1 hy2.1⟩
          have hz' : z ∉ rewireMidSet T X fs₁ fs₂ ∧ z ∉ rewireRightSet T X fs₂ :=
            ⟨fun h ↦ h.2.1 (Or.inl hz1.1), fun h ↦ rewireRightSet_notMem_le hPD hs_lt.le h hz1.1⟩
          have hG := (rewireGraph_adj_eq_of_not_active (fun h ↦ hy'.1 h.1) (fun h ↦ hz'.1 h.1)
            (fun h ↦ hy'.2 h.1) (fun h ↦ hz'.2 h.1)).mp hadj
          have ⟨c, hyc, hzc⟩ := hPD.exists_bag_of_adj hG
          have := (hsec_only hy2.2 ⟨by omega, by omega⟩ hy2.1 hyc).1
          have := (hsec_only hz1.2 ⟨by omega, by omega⟩ hz1.1 hzc).2; omega
        · rcases (rewireGraph_adj_mid_s2 hPD hs_lt hdisj_s12 hzM hy2).mp hadj.symm with
            hGzy | ⟨w, hw1, _, hGzw⟩
          · have ⟨c, hzc, hyc⟩ := hPD.exists_bag_of_adj hGzy
            have := (hsec_only hy2.2 ⟨by omega, by omega⟩ hy2.1 hyc).1
            exact Or.inl (Or.inr ⟨Or.inl hzM, c, by omega,
              (rewireMidSet_bounds hPD hzM hzc).2.le, hzc⟩)
          · have ⟨c, hzc, hwc⟩ := hPD.exists_bag_of_adj hGzw
            have := (hsec_only hw1.2 ⟨by omega, by omega⟩ hw1.1 hwc).2
            exact Or.inr ⟨hzT, fun h ↦ hzM.2.1 (Or.inl h), c,
              (rewireMidSet_bounds hPD hzM hzc).1, by omega, hzc⟩
        · exact Or.inl (Or.inr ⟨Or.inr hz2, fs₂, by omega, le_rfl, hz2.1⟩)
        · exact absurd hadj.symm (rewireGraph_adj_right_s2 hPD hs_lt hdisj_s12 hzR hy2)
    · have hfy : fStar y ∈ Z₁ := (hf_Y₁ hyY₁).1
      have hsymm_y : (iso.symm ⟨y, Or.inr hyY₁⟩).val = fStar y := by
        change (invF _).val = _; dsimp only [invF]; rw [dite_eq_left hyY₁]
      obtain ⟨j', _, _, _, hj'hi, hfyj'⟩ := hball_step hmr.le ⟨by omega, by omega⟩ hvj₀ hfy.1
          (Or.inr ⟨w₀.copy rfl hsymm_y, by rwa [_root_.SimpleGraph.Walk.length_copy],
            (isNonterminalInternalWalk_iff_forall_support hvT hfy.1 _).mpr
              fun x hx ↦ hw₀s x (by rwa [_root_.SimpleGraph.Walk.support_copy] at hx)⟩)
      have hj'_gt : s₂ < j'.val := lt_of_not_ge fun hle ↦
        rewireRightSet_notMem_le hPD (by rw [Fin.le_def]; omega) (hZ₁_right hfy) hfyj'
      let d := j'.val - (s₂ - L)
      have hy_d : y ∈ X ⟨s₁ - L + d, by omega⟩ := by
        have hm := (hg_bag (w := fStar y) (d := d) (by omega) (by omega) (by omega)
          (by convert hfyj' using 2; ext; dsimp [d]; omega)).1
        exact Set.mem_of_eq_of_mem (hf_Y₁ hyY₁).2.1.symm hm
      have hyM : y ∈ rewireMidSet T X fs₁ fs₂ := hY₁_mid hyY₁
      rcases nonterminal_mem_regions hPD hs_lt hzT with hzL | hz1 | hzM | hz2 | hzR
      · have hG := (rewireGraph_adj_eq_of_not_active
          (fun h ↦ h.2.elim hzL.2.1 (rewireLeftSet_notMem_ge hPD hs_lt.le hzL))
          (fun h ↦ hyM.2.1 h.2)
          (fun h ↦ h.2.elim hzL.2.1 (rewireLeftSet_notMem_ge hPD hs_lt.le hzL))
          (fun h ↦ hyM.2.1 h.2)).mp hadj
        have ⟨_, _, jz, hjz1, hjz⟩ := hzL
        exact absurd hG.symm (not_adj_of_separated_by_bag hPD hjz1
          (rewireMidSet_bounds hPD hyM hy_d).1 hjz hzL.2.1 hy_d fun h ↦ hyM.2.1 (Or.inl h))
      · exact absurd hadj (rewireGraph_adj_mid_s1 hPD hdisj_s12 hyM hz1)
      · have hG := (rewireGraph_adj_eq_of_not_active (fun h ↦ hzM.2.1 h.2) (fun h ↦ hyM.2.1 h.2)
          (fun h ↦ hzM.2.1 h.2) (fun h ↦ hyM.2.1 h.2)).mp hadj
        have ⟨c, hyc, hzc⟩ := hPD.exists_bag_of_adj hG
        have hc_hi := (hsec_only hyT ⟨by dsimp; omega, by dsimp; omega⟩ hy_d hyc).2
        dsimp only [d] at hc_hi
        exact Or.inr ⟨hzT, fun h ↦ hzM.2.1 (Or.inl h), c,
          (rewireMidSet_bounds hPD hzM hzc).1, by omega, hzc⟩
      · exact Or.inl (Or.inr ⟨Or.inr hz2, fs₂, by omega, le_rfl, hz2.1⟩)
      · have hG := (rewireGraph_adj_eq_of_not_active
          (fun h ↦ h.2.elim (rewireRightSet_notMem_le hPD hs_lt.le hzR) hzR.2.1)
          (fun h ↦ hyM.2.1 h.2)
          (fun h ↦ h.2.elim (rewireRightSet_notMem_le hPD hs_lt.le hzR) hzR.2.1)
          (fun h ↦ hyM.2.1 h.2)).mp hadj
        have ⟨_, _, jz, hjz2, hjz⟩ := hzR
        exact absurd hG (not_adj_of_separated_by_bag hPD (rewireMidSet_bounds hPD hyM hy_d).2
          hjz2 hy_d (fun h ↦ hyM.2.1 (Or.inr h)) hjz hzR.2.1)
  · -- Case 5: `v ∈ Right`; `f₂` swaps `Y₂ ∪ (X s₂ \ T) → X₁ ∪ (X s₁ \ T)`.
    let Swap₁ : Set V := X₁ ∪ (X fs₁ \ terminalSet T)
    let Swap₂ : Set V := Y₂ ∪ (X fs₂ \ terminalSet T)
    let U₁ : Set V := terminalSet T ∪ rewireRightSet T X fs₂ ∪ Swap₂
    let U₂ : Set V := terminalSet T ∪ rewireRightSet T X fs₂ ∪ Swap₁
    have hdisj_RS₂ : Disjoint (rewireRightSet T X fs₂) Swap₂ :=
      Set.disjoint_left.mpr fun u huR huS ↦ huS.elim (fun hy ↦ let ⟨_, _, j, _, hj2, huj⟩ := hy
          rewireRightSet_notMem_le hPD (Fin.le_def.mpr (show j.val ≤ s₂ by omega)) huR huj)
        (fun hb ↦ huR.2.1 hb.1)
    have hdisj_RS₁ : Disjoint (rewireRightSet T X fs₂) Swap₁ :=
      Set.disjoint_left.mpr fun u huR huS ↦ huS.elim (fun hx ↦ let ⟨_, _, j, _, hj1, huj⟩ := hx
          rewireRightSet_notMem_le hPD (by rw [Fin.le_def]; omega) huR huj)
        (fun hb ↦ rewireRightSet_notMem_le hPD hs_lt.le huR hb.1)
    have hadj_R_S₂ {z w : V} (hz : z ∈ rewireRightSet T X fs₂) (hw : w ∈ Swap₂) :
        G'.Adj z (gStar w) ↔ G.Adj z w := by
      rcases hw with hwY | hw2
      · have hgwX : gStar w ∈ X₁ := (hg_Y₂s₂ (Or.inl hwY)).1.resolve_right fun hb ↦
          hwY.2.1 ((hg_Y₂s₂ (Or.inl hwY)).2 ▸ (hf_X₁s₁ (Or.inr hb)).2.2.1.mp hb).1
        have hnz : z ∉ X fs₁ ∪ X fs₂ := fun h ↦
          h.elim (rewireRightSet_notMem_le hPD hs_lt.le hz) hz.2.1
        have hng : gStar w ∉ X fs₁ ∪ X fs₂ := fun h ↦
          h.elim hgwX.2.1 (rewireLeftSet_notMem_ge hPD hs_lt.le (hX₁_left hgwX))
        rw [rewireGraph_adj_eq_of_not_active (fun h ↦ hng h.2) (fun h ↦ hnz h.2)
          (fun h ↦ hng h.2) (fun h ↦ hnz h.2)]
        have ⟨_, _, jz, hjz2, hjz⟩ := hz; have ⟨_, _, jg, _, hjg1, hjg⟩ := hgwX
        have ⟨_, _, jw, _, hjw2, hjw⟩ := hwY; exact iff_of_false
          (fun h ↦ not_adj_of_separated_by_bag hPD (Fin.lt_def.mpr hjg1) (hs_lt.trans hjz2)
            hjg hgwX.2.1 hjz (rewireRightSet_notMem_le hPD hs_lt.le hz) h.symm)
          (fun h ↦ not_adj_of_separated_by_bag hPD (Fin.lt_def.mpr hjw2) hjz2 hjw hwY.2.1
            hjz hz.2.1 h.symm)
      · have hgw1 : gStar w ∈ X fs₁ \ terminalSet T :=
          (hg_Y₂s₂ (Or.inr hw2)).1.resolve_left fun hx ↦ hx.2.1 (by
            have := (hg_bag (d :=
              L) (by omega) (by omega) (by omega)
                (by convert hw2.1 using 2; ext; dsimp only; omega)).1
            convert this using 2; ext; dsimp only; omega)
        have hρw : ρ (gStar w) = ρ w :=
          (hg_bag (d := L) (by omega) (by omega) (by omega)
            (by convert hw2.1 using 2; ext; dsimp only; omega)).2.1
        rw [rewireGraph_adj_right_s1 hPD hs_lt hdisj_s12 hz hgw1]
        exact ⟨fun ⟨w', hw', hρ', ha⟩ ↦
            by rwa [hR.bag_injOn fs₂ hw2.1 hw'.1 (hρw.symm.trans hρ'.symm)],
          fun ha ↦ ⟨w, hw2, hρw.symm, ha⟩⟩
    let toF (x : U₁) : U₂ := if hx : x.val ∈ Swap₂ then ⟨gStar x.val, Or.inr (hg_Y₂s₂ hx).1⟩
      else ⟨x.val, Or.inl (x.2.resolve_right hx)⟩
    let invF (y : U₂) : U₁ := if hy : y.val ∈ Swap₁ then ⟨fStar y.val, Or.inr (hf_X₁s₁ hy).1⟩
      else ⟨y.val, Or.inl (y.2.resolve_right hy)⟩
    let iso : G.induce U₁ ≃g G'.induce U₂ :=
      { toFun := toF, invFun := invF
        left_inv := fun x ↦ by
          by_cases hx : x.val ∈ Swap₂
          · apply Subtype.ext; have h1 := (hg_Y₂s₂ hx).1
            dsimp only [toF,
              invF]; rw [dite_eq_left hx]; dsimp only; rw [dite_eq_left h1]; exact (hg_Y₂s₂ hx).2
          · have hnot : x.val ∉ Swap₁ := fun hs ↦ (x.2.resolve_right hx).elim
              (fun hT ↦ hs.elim (fun h ↦ h.1 hT) (fun h ↦ h.2 hT))
              (fun hr ↦ Set.disjoint_left.mp hdisj_RS₁ hr hs)
            apply Subtype.ext; dsimp only [toF,
              invF]; rw [dite_eq_right hx]; dsimp only; rw [dite_eq_right hnot]
        right_inv := fun y ↦ by
          by_cases hy : y.val ∈ Swap₁
          · apply Subtype.ext; have h1 := (hf_X₁s₁ hy).1
            dsimp only [toF,
              invF]; rw [dite_eq_left hy]; dsimp only; rw [dite_eq_left h1]; exact (hf_X₁s₁ hy).2.1
          · have hnot : y.val ∉ Swap₂ := fun hs ↦ (y.2.resolve_right hy).elim
              (fun hT ↦ hs.elim (fun h ↦ h.1 hT) (fun h ↦ h.2 hT))
              (fun hr ↦ Set.disjoint_left.mp hdisj_RS₂ hr hs)
            apply Subtype.ext; dsimp only [toF,
              invF]; rw [dite_eq_right hy]; dsimp only; rw [dite_eq_right hnot]
        map_rel_iff' := fun {a b} ↦ by
          change G'.Adj (toF a).val (toF b).val ↔ G.Adj a.val b.val
          by_cases haS : a.val ∈ Swap₂ <;> by_cases hbS : b.val ∈ Swap₂
          · dsimp only [toF]; rw [dite_eq_left haS, dite_eq_left hbS]
            have hga := hg_Y₂s₂ haS; have hgb := hg_Y₂s₂ hbS
            have hnotMR {x : V} (hx : x ∈ Swap₁) :
                x ∉ rewireMidSet T X fs₁ fs₂ ∧ x ∉ rewireRightSet T X fs₂ := by
              rcases hx with hxX | hx1
              · exact ⟨fun ⟨_, _, j, h1, _, hxj⟩ ↦
                    rewireLeftSet_notMem_ge hPD h1.le (hX₁_left hxX) hxj,
                  fun ⟨_, _, j, h2, hxj⟩ ↦
                    rewireLeftSet_notMem_ge hPD (hs_lt.trans h2).le (hX₁_left hxX) hxj⟩
              · exact ⟨fun h ↦ h.2.1 (Or.inl hx1.1),
                  fun h ↦ rewireRightSet_notMem_le hPD hs_lt.le h hx1.1⟩
            rw [rewireGraph_adj_eq_of_not_active
              (fun h ↦ (hnotMR hga.1).1 h.1) (fun h ↦ (hnotMR hgb.1).1 h.1)
              (fun h ↦ (hnotMR hga.1).2 h.1) (fun h ↦ (hnotMR hgb.1).2 h.1),
              ← hf_adj (Or.inr (hf_X₁s₁ hga.1).2.2.2) (Or.inr (hf_X₁s₁ hgb.1).2.2.2),
              hga.2, hgb.2]
          · dsimp only [toF]; rw [dite_eq_left haS, dite_eq_right hbS]
            rcases b.2.resolve_right hbS with ⟨i, hbi⟩ | hbR
            · have hga := hg_Y₂s₂ haS
              rw [G'.adj_comm, ← hbi, rewireGraph_adj_of_mem_terminalSet hrnt ⟨i, rfl⟩,
                ← hf_adj (Or.inl ⟨i, rfl⟩) (Or.inr (hf_X₁s₁ hga.1).2.2.2), hTfix i, hga.2,
                G.adj_comm]
            · rw [G'.adj_comm, hadj_R_S₂ hbR haS, G.adj_comm]
          · dsimp only [toF]; rw [dite_eq_right haS, dite_eq_left hbS]
            rcases a.2.resolve_right haS with ⟨i, hai⟩ | haR
            · have hgb := hg_Y₂s₂ hbS
              rw [← hai, rewireGraph_adj_of_mem_terminalSet hrnt ⟨i, rfl⟩,
                ← hf_adj (Or.inl ⟨i, rfl⟩) (Or.inr (hf_X₁s₁ hgb.1).2.2.2), hTfix i, hgb.2]
            · exact hadj_R_S₂ haR hbS
          · dsimp only [toF]; rw [dite_eq_right haS, dite_eq_right hbS]
            rcases a.2.resolve_right haS with haT | haR
            · exact rewireGraph_adj_of_mem_terminalSet hrnt haT
            rcases b.2.resolve_right hbS with hbT | hbR
            · rw [G'.adj_comm, G.adj_comm]; exact rewireGraph_adj_of_mem_terminalSet hrnt hbT
            have hna : a.val ∉ X fs₁ ∪ X fs₂ := fun h ↦
              h.elim (rewireRightSet_notMem_le hPD hs_lt.le haR) haR.2.1
            have hnb : b.val ∉ X fs₁ ∪ X fs₂ := fun h ↦
              h.elim (rewireRightSet_notMem_le hPD hs_lt.le hbR) hbR.2.1
            exact rewireGraph_adj_eq_of_not_active (fun h ↦ hnb h.2) (fun h ↦ hna h.2)
              (fun h ↦ hnb h.2) (fun h ↦ hna h.2) }
    have ⟨j₀, hj₀a3, hj₀a4, hvj₀⟩ := hv_sec
    have hj₀_gt : s₂ < j₀.val := lt_of_not_ge fun hle ↦
      rewireRightSet_notMem_le hPD (by rw [Fin.le_def]; omega) hCase5 hvj₀
    have hball₁ : nonterminalBallSet G T r v ⊆ U₁ := by
      intro u hu; by_cases huT : u ∈ terminalSet T
      · exact Or.inl (Or.inl huT)
      obtain ⟨j', _, _, hj'lo, _, huj'⟩ := hball_step le_rfl ⟨by omega, by omega⟩ hvj₀ huT hu
      by_cases hus2 : u ∈ X fs₂
      · exact Or.inr (Or.inr ⟨hus2, huT⟩)
      rcases lt_or_gt_of_ne (fun h : j'.val =
        s₂ ↦ hus2 (by convert huj' using 2; ext; exact h.symm)) with hlt | hgt
      · exact Or.inr (Or.inl ⟨huT, hus2, j', by omega, hlt, huj'⟩)
      · exact Or.inl (Or.inr ⟨huT, hus2, j', Fin.lt_def.mpr (by omega), huj'⟩)
    refine isRSimilar_of_local_iso hvT (Or.inl (Or.inr hCase5))
      (fun x hx ↦ Or.inl (Or.inl hx)) (fun x hx ↦ Or.inl (Or.inl hx)) iso
      (fun i ↦ by
        change (if h : T i ∈ Swap₂ then _ else _ : U₂).val = T i
        rw [dite_eq_right fun h ↦ h.elim (fun hy ↦ hy.1 ⟨i, rfl⟩) (fun hb ↦ hb.2 ⟨i, rfl⟩)])
      (by
        change (if h : v ∈ Swap₂ then _ else _ : U₂).val = v
        rw [dite_eq_right fun h ↦ Set.disjoint_left.mp hdisj_RS₂ hCase5 h])
      hball₁ fun m hmr y z hy hyT hzT ⟨w₀, hw₀l, hw₀s⟩ hadj ↦ ?_
    have hmL : m * Δ + Δ ≤ L := by
      have : (m + 1) * Δ ≤ r * Δ := Nat.mul_le_mul_right Δ (Nat.succ_le_of_lt hmr); linarith
    rcases hy with (hyT' | hyR) | hyS₁
    · exact absurd hyT' hyT
    · rcases nonterminal_mem_regions hPD hs_lt hzT with hzL | hz1 | hzM | hz2 | hzR
      · have hny : y ∉ X fs₁ ∪ X fs₂ := fun h ↦
          h.elim (rewireRightSet_notMem_le hPD hs_lt.le hyR) hyR.2.1
        have hnz : z ∉ X fs₁ ∪ X fs₂ := fun h ↦
          h.elim hzL.2.1 (rewireLeftSet_notMem_ge hPD hs_lt.le hzL)
        have hG := (rewireGraph_adj_eq_of_not_active (fun h ↦ hnz h.2) (fun h ↦ hny h.2)
          (fun h ↦ hnz h.2) (fun h ↦ hny h.2)).mp hadj
        have ⟨_, _, jz, hjz1, hjz⟩ := hzL; have ⟨_, _, jy, hjy2, hjy⟩ := hyR
        exact absurd hG.symm (not_adj_of_separated_by_bag hPD hjz1 (hs_lt.trans hjy2)
          hjz hzL.2.1 hjy (rewireRightSet_notMem_le hPD hs_lt.le hyR))
      · exact Or.inr (Or.inr hz1)
      · have hny : y ∉ X fs₁ ∪ X fs₂ := fun h ↦
          h.elim (rewireRightSet_notMem_le hPD hs_lt.le hyR) hyR.2.1
        have hG := (rewireGraph_adj_eq_of_not_active (fun h ↦ hzM.2.1 h.2) (fun h ↦ hny h.2)
          (fun h ↦ hzM.2.1 h.2) (fun h ↦ hny h.2)).mp hadj
        have ⟨_, _, jz, _, hjz2, hjz⟩ := hzM; have ⟨_, _, jy, hjy2, hjy⟩ := hyR
        exact absurd hG.symm (not_adj_of_separated_by_bag hPD hjz2 hjy2 hjz
          (fun h ↦ hzM.2.1 (Or.inr h)) hjy hyR.2.1)
      · exact absurd hadj (rewireGraph_adj_right_s2 hPD hs_lt hdisj_s12 hyR hz2)
      · exact Or.inl (Or.inr hzR)
    · have hfy : fStar y ∈ Swap₂ := (hf_X₁s₁ hyS₁).1
      have hsymm_y : (iso.symm ⟨y, Or.inr hyS₁⟩).val = fStar y := by
        change (invF _).val = _; dsimp only [invF]; rw [dite_eq_left hyS₁]
      obtain ⟨j', _, _, hj'lo, _, hfyj'⟩ :=
        hball_step hmr.le ⟨by omega, by omega⟩ hvj₀ (hfy.elim (fun h ↦ h.1) (fun h ↦ h.2))
          (Or.inr ⟨w₀.copy rfl hsymm_y, by rwa [_root_.SimpleGraph.Walk.length_copy],
            (isNonterminalInternalWalk_iff_forall_support hvT (hfy.elim (fun h ↦ h.1) (fun h ↦
              h.2)) _).mpr fun x hx ↦ hw₀s x (by rwa [_root_.SimpleGraph.Walk.support_copy] at hx)⟩)
      rcases hyS₁ with hyX₁ | hy1
      · have hfyY : fStar y ∈ Y₂ := hfy.resolve_right fun h ↦
          hyX₁.2.1 ((hf_X₁s₁ (Or.inl hyX₁)).2.2.1.mpr h).1
        have hj'_lt : j'.val < s₂ := (rewireMidSet_bounds hPD (hY₂_mid hfyY) hfyj').2
        let d := j'.val - (s₂ - L)
        have hy_d : y ∈ X ⟨s₁ - L + d, by omega⟩ := by
          have hm := (hg_bag (w := fStar y) (d := d) (by omega) (by omega) (by omega)
            (by convert hfyj' using 2; ext; dsimp [d]; omega)).1
          exact Set.mem_of_eq_of_mem (hf_X₁s₁ (Or.inl hyX₁)).2.1.symm hm
        have hyL : y ∈ rewireLeftSet T X fs₁ := hX₁_left hyX₁
        rcases nonterminal_mem_regions hPD hs_lt hzT with hzL | hz1 | hzM | hz2 | hzR
        · have hny : y ∉ X fs₁ ∪ X fs₂ := fun h ↦
            h.elim hyL.2.1 (rewireLeftSet_notMem_ge hPD hs_lt.le hyL)
          have hnz : z ∉ X fs₁ ∪ X fs₂ := fun h ↦
            h.elim hzL.2.1 (rewireLeftSet_notMem_ge hPD hs_lt.le hzL)
          have hG := (rewireGraph_adj_eq_of_not_active (fun h ↦ hnz h.2) (fun h ↦ hny h.2)
            (fun h ↦ hnz h.2) (fun h ↦ hny h.2)).mp hadj
          have ⟨c, hyc, hzc⟩ := hPD.exists_bag_of_adj hG
          have hc_lo := (hsec_only hyT ⟨by dsimp; omega, by dsimp; omega⟩ hy_d hyc).1
          dsimp only [d] at hc_lo
          have hc_lt : c.val < s₁ := lt_of_not_ge fun hle ↦
            rewireLeftSet_notMem_ge hPD (by rw [Fin.le_def]; omega) hzL hzc
          exact Or.inr (Or.inl ⟨hzT, hzL.2.1, c, by omega, hc_lt, hzc⟩)
        · exact Or.inr (Or.inr hz1)
        · have hny : y ∉ X fs₁ ∪ X fs₂ := fun h ↦
            h.elim hyL.2.1 (rewireLeftSet_notMem_ge hPD hs_lt.le hyL)
          have hG := (rewireGraph_adj_eq_of_not_active (fun h ↦ hzM.2.1 h.2) (fun h ↦ hny h.2)
            (fun h ↦ hzM.2.1 h.2) (fun h ↦ hny h.2)).mp hadj
          have ⟨_, _, jz, hjz1, _, hjz⟩ := hzM
          exact absurd hG (not_adj_of_separated_by_bag hPD (Fin.lt_def.mpr (by dsimp [d]; omega))
            hjz1 hy_d hyL.2.1 hjz fun h ↦ hzM.2.1 (Or.inl h))
        · have hny : y ∉ X fs₁ ∪ X fs₂ := fun h ↦
            h.elim hyL.2.1 (rewireLeftSet_notMem_ge hPD hs_lt.le hyL)
          have hz' : z ∉ rewireMidSet T X fs₁ fs₂ ∧ z ∉ rewireRightSet T X fs₂ :=
            ⟨fun h ↦ h.2.1 (Or.inr hz2.1), fun h ↦ h.2.1 hz2.1⟩
          have hyMR : y ∉ rewireMidSet T X fs₁ fs₂ ∧ y ∉ rewireRightSet T X fs₂ :=
            ⟨fun ⟨_, _, j, hj1, _, hj⟩ ↦ rewireLeftSet_notMem_ge hPD hj1.le hyL hj,
             fun ⟨_, _, j, hj2, hj⟩ ↦ rewireLeftSet_notMem_ge hPD (hs_lt.trans hj2).le hyL hj⟩
          have hG := (rewireGraph_adj_eq_of_not_active (fun h ↦ hyMR.1 h.1) (fun h ↦ hz'.1 h.1)
            (fun h ↦ hyMR.2 h.1) (fun h ↦ hz'.2 h.1)).mp hadj
          exact absurd hG (not_adj_of_separated_by_bag hPD (Fin.lt_def.mpr (by dsimp [d]; omega))
            hs_lt hy_d hyL.2.1 hz2.1 fun h ↦ Set.disjoint_left.mp hdisj_s12 ⟨h, hz2.2⟩ hz2)
        · exact Or.inl (Or.inr hzR)
      · rcases nonterminal_mem_regions hPD hs_lt hzT with hzL | hz1 | hzM | hz2 | hzR
        · have hy' : y ∉ rewireMidSet T X fs₁ fs₂ ∧ y ∉ rewireRightSet T X fs₂ :=
            ⟨fun h ↦ h.2.1 (Or.inl hy1.1), fun h ↦ rewireRightSet_notMem_le hPD hs_lt.le h hy1.1⟩
          have hzMR : z ∉ rewireMidSet T X fs₁ fs₂ ∧ z ∉ rewireRightSet T X fs₂ :=
            ⟨fun ⟨_, _, j, hj1, _, hj⟩ ↦ rewireLeftSet_notMem_ge hPD hj1.le hzL hj,
             fun ⟨_, _, j, hj2, hj⟩ ↦ rewireLeftSet_notMem_ge hPD (hs_lt.trans hj2).le hzL hj⟩
          have hG := (rewireGraph_adj_eq_of_not_active (fun h ↦ hy'.1 h.1) (fun h ↦ hzMR.1 h.1)
            (fun h ↦ hy'.2 h.1) (fun h ↦ hzMR.2 h.1)).mp hadj
          have ⟨c, hyc, hzc⟩ := hPD.exists_bag_of_adj hG
          have hc_lo := (hsec_only hy1.2 ⟨by omega, by omega⟩ hy1.1 hyc).1
          have hc_lt : c.val < s₁ := lt_of_not_ge fun hle ↦
            rewireLeftSet_notMem_ge hPD (by rw [Fin.le_def]; omega) hzL hzc
          exact Or.inr (Or.inl ⟨hzT, hzL.2.1, c, by omega, hc_lt, hzc⟩)
        · exact Or.inr (Or.inr hz1)
        · exact absurd hadj.symm (rewireGraph_adj_mid_s1 hPD hdisj_s12 hzM hy1)
        · have hy' : y ∉ rewireMidSet T X fs₁ fs₂ ∧ y ∉ rewireRightSet T X fs₂ :=
            ⟨fun h ↦ h.2.1 (Or.inl hy1.1), fun h ↦ rewireRightSet_notMem_le hPD hs_lt.le h hy1.1⟩
          have hz' : z ∉ rewireMidSet T X fs₁ fs₂ ∧ z ∉ rewireRightSet T X fs₂ :=
            ⟨fun h ↦ h.2.1 (Or.inr hz2.1), fun h ↦ h.2.1 hz2.1⟩
          have hG := (rewireGraph_adj_eq_of_not_active (fun h ↦ hy'.1 h.1) (fun h ↦ hz'.1 h.1)
            (fun h ↦ hy'.2 h.1) (fun h ↦ hz'.2 h.1)).mp hadj
          have ⟨c, hyc, hzc⟩ := hPD.exists_bag_of_adj hG
          have := (hsec_only hy1.2 ⟨by omega, by omega⟩ hy1.1 hyc).2
          have := (hsec_only hz2.2 ⟨by omega, by omega⟩ hz2.1 hzc).1; omega
        · exact Or.inl (Or.inr hzR)
/-- Core ball-similarity theorem of  (`fopathwidth.tex:1229–1356`): inside any
section `[a₃, a₄]` (including the entire decomposition `[0, ℓ - 1]`) where every non-terminal
appears in at most `Δ` bags, rewiring at `(s₁, s₂)` with sufficient buffer inside `[a₃, a₄]`,
`s₁ + 6 * L < s₂` (`L = Δ * r`), and `ℬ(s₁ - L, s₁ + L) ≅ ℬ(s₂ - L, s₂ + L)` leaves every
non-terminal `v` `r`-similar to itself and preserves terminal adjacencies. -/
theorem isRSimilar_rewireGraph_section {G : _root_.SimpleGraph V} {k ℓ p : ℕ} {T : Fin k → V}
    {X : Fin ℓ → Set V} {ρ : V → Fin p} (hR : IsRankedPathDecomp G X ρ)
    {a₃ a₄ Δ r s₁ s₂ : ℕ} (ha₄ : a₄ < ℓ)
    (hleft : a₃ = 0 ∨ a₃ + 3 * (Δ * r) + 4 * Δ ≤ s₁)
    (hright : a₄ + 1 = ℓ ∨ s₂ + 3 * (Δ * r) + 4 * Δ ≤ a₄)
    (hΔ : ∀ w ∈ nonterminalSet T, (∃ j : Fin ℓ, a₃ ≤ j.val ∧ j.val ≤ a₄ ∧ w ∈ X j) →
      bagCount X w ≤ Δ)
    (hs₁_lo : a₃ + Δ * r ≤ s₁) (hs₂_hi : s₂ + Δ * r ≤ a₄) (hgap : s₁ + 6 * (Δ * r) < s₂)
    (hiso : IsBlockIsomorphic G T X ρ (s₁ - Δ * r) (s₁ + Δ * r) (s₂ - Δ * r) (s₂ + Δ * r)) :
    let fs₁ : Fin ℓ := ⟨s₁, by omega⟩; let fs₂ : Fin ℓ := ⟨s₂, by omega⟩
    let G' := rewireGraph G T X ρ fs₁ fs₂
    (∀ i j : Fin k, G.Adj (T i) (T j) ↔ G'.Adj (T i) (T j)) ∧
    ∀ v ∈ nonterminalSet T, IsRSimilar G T G' T r v v := by
  classical
  set L := Δ * r
  let fs₁ : Fin ℓ := ⟨s₁, by omega⟩; let fs₂ : Fin ℓ := ⟨s₂, by omega⟩
  have hfs₁ : fs₁.val = s₁ := rfl; have hfs₂ : fs₂.val = s₂ := rfl
  set G' := rewireGraph G T X ρ fs₁ fs₂; have hPD := hR.isPathDecomp
  have hs_lt : fs₁ < fs₂ := Fin.lt_def.mpr (by omega)
  have hrnt : RankPreservesNonterminal T X ρ fs₁ fs₂ := by
    convert hiso.rankPreservesNonterminal hR (d := L) (by omega) using 1 <;> (ext; simp; omega)
  have hterm_adj : ∀ i j : Fin k, G.Adj (T i) (T j) ↔ G'.Adj (T i) (T j) :=
    fun i j ↦ (rewireGraph_adj_of_mem_terminalSet hrnt (terminal_mem_terminalSet T i)).symm
  refine ⟨hterm_adj, fun v hvT ↦ ?_⟩; rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · have hset : nonterminalBallSet G' T 0 v = nonterminalBallSet G T 0 v := by
      rw [nonterminalBallSet_zero, nonterminalBallSet_zero]
    refine ⟨{
      toFun := fun x ↦ ⟨x.val, hset.symm ▸ x.2⟩, invFun := fun y ↦ ⟨y.val, hset ▸ y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := fun {a b} ↦ by
        change G'.Adj a.val b.val ↔ G.Adj a.val b.val
        have ha0 : a.val ∈ terminalSet T ∪ {v} := by simpa only [nonterminalBallSet_zero] using a.2
        rcases ha0 with haT | ha_eq
        · exact rewireGraph_adj_of_mem_terminalSet hrnt haT
        · have hb0 : b.val ∈ terminalSet T ∪ {v} := by
            simpa only [nonterminalBallSet_zero] using b.2
          rcases hb0 with hbT | hb_eq
          · rw [G'.adj_comm, G.adj_comm]; exact rewireGraph_adj_of_mem_terminalSet hrnt hbT
          · have ha' : a.val = v := Set.mem_singleton_iff.mp ha_eq
            have hb' : b.val = v := Set.mem_singleton_iff.mp hb_eq; rw [ha', hb']; simp },
      fun i ↦ Subtype.ext (by simp), Subtype.ext (by simp)⟩
  rcases Nat.eq_zero_or_pos Δ with rfl | hΔ_pos
  · have hno_sec (w : V) (hwT : w ∈ nonterminalSet T) (j : Fin ℓ)
        (hj : a₃ ≤ j.val ∧ j.val ≤ a₄) : w ∉ X j := fun hwj ↦ by
      have h1 := span_le_bagCount hPD (le_refl j) hwj hwj; have h0 := hΔ w hwT ⟨j, hj.1, hj.2, hwj⟩
      omega
    have hG'_eq : G' = G := by
      ext a b; by_cases haT : a ∈ terminalSet T
      · exact rewireGraph_adj_of_mem_terminalSet hrnt haT
      by_cases hbT : b ∈ terminalSet T
      · rw [G'.adj_comm, G.adj_comm]; exact rewireGraph_adj_of_mem_terminalSet hrnt hbT
      have han1 : a ∉ X fs₁ := hno_sec a haT fs₁ ⟨by omega, by omega⟩
      have han2 : a ∉ X fs₂ := hno_sec a haT fs₂ ⟨by omega, by omega⟩
      have hbn1 : b ∉ X fs₁ := hno_sec b hbT fs₁ ⟨by omega, by omega⟩
      have hbn2 : b ∉ X fs₂ := hno_sec b hbT fs₂ ⟨by omega, by omega⟩
      exact rewireGraph_adj_eq_of_not_active
        (fun h ↦ h.2.elim hbn1 hbn2) (fun h ↦ h.2.elim han1 han2)
        (fun h ↦ h.2.elim hbn1 hbn2) (fun h ↦ h.2.elim han1 han2)
    change IsRSimilar G T G' T r v v; rw [hG'_eq]; exact IsRSimilar.refl G T r v
  have hΔ_le_L : Δ ≤ L := Nat.le_mul_of_pos_right Δ hr_pos
  have hL_pos : 0 < L := Nat.mul_pos hΔ_pos hr_pos
  have hsec_only {u : V} (huT : u ∈ nonterminalSet T) {j j' : Fin ℓ}
      (hj : a₃ ≤ j.val ∧ j.val ≤ a₄) (huj : u ∈ X j) (huj' : u ∈ X j') :
      j.val < j'.val + Δ ∧ j'.val < j.val + Δ := by
    have hbc : bagCount X u ≤ Δ := hΔ u huT ⟨j, hj.1, hj.2, huj⟩; refine ⟨?_, ?_⟩
    · rcases le_or_gt j' j with hle | hgt
      · have := span_le_bagCount hPD hle huj' huj; omega
      · have : j.val < j'.val := hgt; omega
    · rcases le_or_gt j j' with hle | hgt
      · have := span_le_bagCount hPD hle huj huj'; omega
      · have : j'.val < j.val := hgt; omega
  have hrΔ : r * Δ = L := Nat.mul_comm r Δ
  have hdisj_s12 : Disjoint (X fs₁ \ terminalSet T) (X fs₂ \ terminalSet T) := by
    rw [Set.disjoint_left]; rintro u ⟨hu1, huT⟩ ⟨hu2, _⟩
    have := (hsec_only huT ⟨by omega, by omega⟩ hu1 hu2).2; omega
  let c₃ : ℕ := if a₃ = 0 then 0 else a₃ + L + Δ
  let c₄ : ℕ := if a₄ + 1 = ℓ then a₄ else a₄ - (L + Δ)
  have hc₃_lo : a₃ = 0 ∨ a₃ + r * Δ ≤ c₃ := by
    by_cases h0 : a₃ = 0
    · exact Or.inl h0
    · exact Or.inr (by simp [c₃, h0, hrΔ])
  have hc₄_hi : a₄ + 1 = ℓ ∨ c₄ + r * Δ ≤ a₄ := by
    by_cases h0 : a₄ + 1 = ℓ
    · exact Or.inl h0
    · have := hright.resolve_left h0; exact Or.inr (by simp [c₄, h0, hrΔ]; omega)
  have hc₃_s1 : c₃ ≤ s₁ - L := by
    by_cases h0 : a₃ = 0
    · simp [c₃, h0]
    · have := hleft.resolve_left h0; simp [c₃, h0]; omega
  have hc₄_s2 : s₂ + L ≤ c₄ := by
    by_cases h0 : a₄ + 1 = ℓ
    · simp [c₄, h0]; omega
    · have := hright.resolve_left h0; simp [c₄, h0]; omega
  have hball_step {m : ℕ} (hmr : m ≤ r) {j₀ : Fin ℓ} (hj₀ : c₃ ≤ j₀.val ∧ j₀.val ≤ c₄)
      (hvj₀ : v ∈ X j₀) {u : V} (huT : u ∈ nonterminalSet T)
      (hub : u ∈ nonterminalBallSet G T m v) :
      ∃ j' : Fin ℓ, a₃ ≤ j'.val ∧ j'.val ≤ a₄ ∧
        j₀.val ≤ j'.val + m * Δ ∧ j'.val ≤ j₀.val + m * Δ ∧ u ∈ X j' := by
    have hmL : m * Δ ≤ r * Δ := Nat.mul_le_mul_right Δ hmr
    exact section_ball_subset_block hPD ha₄ hΔ m hvT
      (hc₃_lo.imp id fun h ↦ by omega) (hc₄_hi.imp id fun h ↦ by omega) hvj₀ huT hub
  by_cases hv_sec : ∃ j₀ : Fin ℓ, c₃ ≤ j₀.val ∧ j₀.val ≤ c₄ ∧ v ∈ X j₀
  swap
  · let Out : Set V := terminalSet T ∪
      {u : V | u ∈ nonterminalSet T ∧ ∀ j : Fin ℓ, u ∈ X j →
        j.val + 2 * Δ ≤ s₁ ∨ s₂ + 2 * Δ ≤ j.val}
    have hadj_Out_any {a b : V} (ha : a ∈ Out) : G'.Adj a b ↔ G.Adj a b := by
      rcases ha with haT | ⟨haT, ha_out⟩
      · exact rewireGraph_adj_of_mem_terminalSet hrnt haT
      have han1 : a ∉ X fs₁ := fun h ↦ by have := ha_out fs₁ h; omega
      have han2 : a ∉ X fs₂ := fun h ↦ by have := ha_out fs₂ h; omega
      have hno_cut {w : V} {sc : Fin ℓ} (hsc : sc = fs₁ ∨ sc = fs₂)
          (hw : w ∈ X sc \ terminalSet T) : ¬ G.Adj a w := fun haw ↦ by
        have ⟨c, hac, hwc⟩ := hPD.exists_bag_of_adj haw; have h1 := ha_out c hac
        rcases hsc with rfl | rfl
        · have h2 := hsec_only hw.2 ⟨by omega, by omega⟩ hw.1 hwc; omega
        · have h2 := hsec_only hw.2 ⟨by omega, by omega⟩ hw.1 hwc; omega
      have hnd1 : ¬ rewireDelDir G T X fs₁ fs₂ a b := by
        rintro (⟨_, h, ha'⟩ | ⟨_, h, ha'⟩)
        · exact hno_cut (Or.inl rfl) h ha'
        · exact hno_cut (Or.inr rfl) h ha'
      have hnd2 : ¬ rewireDelDir G T X fs₁ fs₂ b a :=
        fun h ↦ h.elim (fun h1 ↦ han1 h1.2.1.1) (fun h2 ↦ han2 h2.2.1.1)
      have hna1 : ¬ rewireAddDir G T X ρ fs₁ fs₂ a b := by
        rintro (⟨_, _, w, hw, _, ha'⟩ | ⟨_, _, w, hw, _, ha'⟩)
        · exact hno_cut (Or.inl rfl) hw ha'
        · exact hno_cut (Or.inr rfl) hw ha'
      have hna2 : ¬ rewireAddDir G T X ρ fs₁ fs₂ b a :=
        fun h ↦ h.elim (fun h1 ↦ han2 h1.2.1) (fun h2 ↦ han1 h2.2.1)
      simp only [G', rewireGraph_adj, hnd1, hnd2, hna1, hna2, not_false_eq_true, and_true,
        or_false]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne, h⟩⟩
    have hreach_out : ∀ (t : ℕ), t ≤ r → ∀ {u : V} (p : G.Walk v u),
        p.length = t → (∀ z ∈ p.support, z ∉ terminalSet T) →
        ∀ j : Fin ℓ, u ∈ X j →
          (a₃ ≠ 0 ∧ j.val < c₃ + t * Δ) ∨ (a₄ + 1 ≠ ℓ ∧ c₄ < j.val + t * Δ) := by
      intro t; induction t with
      | zero =>
        intro _ u p hpl _ j huj
        cases p with
        | nil =>
          by_cases hlo : j.val < c₃
          · exact Or.inl ⟨fun h0 ↦ by simp [c₃, h0] at hlo, by simpa using hlo⟩
          · have hhi : c₄ < j.val := lt_of_not_ge fun hle ↦ hv_sec ⟨j, by omega, hle, huj⟩
            exact Or.inr ⟨fun h0 ↦ by simp [c₄, h0] at hhi; omega, by simpa using hhi⟩
        | cons _ _ => simp at hpl
      | succ t iht =>
        intro htr u p hpl hps ju huju; rcases walk_eq_nil_or_concat p with h0 | ⟨y, p₀, hyu, rfl⟩
        · cases p with | nil => simp at hpl | cons _ _ => simp at h0
        simp only [_root_.SimpleGraph.Walk.length_concat] at hpl
        have hp₀s : ∀ z ∈ p₀.support, z ∉ terminalSet T := fun z hz ↦
          hps z (by rw [_root_.SimpleGraph.Walk.support_concat]; exact List.mem_append_left _ hz)
        have ⟨c, hyc, huc⟩ := hPD.exists_bag_of_adj hyu
        have huT := hps u (by simp [_root_.SimpleGraph.Walk.support_concat])
        have htL : (t + 1) * Δ ≤ L := by rw [← hrΔ]; exact Nat.mul_le_mul_right Δ htr
        have ht_step : t * Δ + Δ = (t + 1) * Δ := by ring
        rcases iht (by omega) p₀ (by omega) hp₀s c hyc with ⟨ha3_ne, hclo⟩ | ⟨ha4_ne, hchi⟩
        · have hc3_eq : c₃ = a₃ + L + Δ := ite_eq_right ha3_ne
          have hs1_buf := hleft.resolve_left ha3_ne; refine Or.inl ⟨ha3_ne, ?_⟩
          by_cases hju_a3 : a₃ ≤ ju.val
          · by_cases hju_a4 : ju.val ≤ a₄
            · have := (hsec_only huT ⟨hju_a3, hju_a4⟩ huju huc).1; omega
            · have hu_a4 : u ∈ X ⟨a₄, ha₄⟩ := hPD.inter_subset_of_le (i := c) (l := ju)
                (Fin.le_def.mpr (show c.val ≤ a₄ by omega))
                (Fin.le_def.mpr (show a₄ ≤ ju.val by omega)) ⟨huc, huju⟩
              have h1 := (hsec_only huT ⟨by dsimp; omega, le_rfl⟩ hu_a4 huc).1; dsimp at h1; omega
          · omega
        · have hc4_eq : c₄ = a₄ - (L + Δ) := ite_eq_right ha4_ne
          have hs2_buf := hright.resolve_left ha4_ne; refine Or.inr ⟨ha4_ne, ?_⟩
          by_cases hju_a4 : ju.val ≤ a₄
          · by_cases hju_a3 : a₃ ≤ ju.val
            · have := (hsec_only huT ⟨hju_a3, hju_a4⟩ huju huc).2; omega
            · have hu_a3 : u ∈ X ⟨a₃, by omega⟩ := hPD.inter_subset_of_le (i := ju) (l := c)
                (Fin.le_def.mpr (show ju.val ≤ a₃ by omega))
                (Fin.le_def.mpr (show a₃ ≤ c.val by omega)) ⟨huju, huc⟩
              have h1 := (hsec_only huT ⟨le_rfl, by dsimp; omega⟩ hu_a3 huc).2; dsimp at h1; omega
          · omega
    have hu_Out {t : ℕ} (htr : t ≤ r) {u : V} (huT : u ∉ terminalSet T)
        (p : G.Walk v u) (hpl : p.length = t) (hps : ∀ z ∈ p.support, z ∉ terminalSet T) :
        u ∈ Out := by
      refine Or.inr ⟨huT, fun j huj ↦ ?_⟩
      have htL : t * Δ ≤ L := by rw [← hrΔ]; exact Nat.mul_le_mul_right Δ htr
      rcases hreach_out t htr p hpl hps j huj with ⟨ha3_ne, hlo⟩ | ⟨ha4_ne, hhi⟩
      · have := hleft.resolve_left ha3_ne; simp [c₃, ha3_ne] at hlo; exact Or.inl (by omega)
      · have := hright.resolve_left ha4_ne; simp [c₄, ha4_ne] at hhi; exact Or.inr (by omega)
    have hv_Out : v ∈ Out := hu_Out (Nat.zero_le r) hvT .nil rfl fun z hz ↦ by
      rw [_root_.SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ hvT
    let isoOut : G.induce Out ≃g G'.induce Out :=
      { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_rel_iff' := fun {a b} ↦ hadj_Out_any a.2 }
    have hball_out : nonterminalBallSet G T r v ⊆ Out := fun u hu ↦
      ((mem_nonterminalBallSet_of_notMem hvT).mp hu).elim Or.inl
        fun ⟨w, hwl, hws⟩ ↦ hu_Out hwl (hws u w.end_mem_support) w rfl hws
    refine isRSimilar_of_local_iso hvT hv_Out Set.subset_union_left Set.subset_union_left
      isoOut (fun _ ↦ rfl) rfl hball_out ?_
    intro m hmr y z hy _ hzT hw hadj; rcases hw with ⟨w₀, hw₀l, hw₀s⟩
    have hsymm_out : (isoOut.symm ⟨y, hy⟩).val = y := rfl
    let w₁ : G.Walk v z := (w₀.copy rfl hsymm_out).concat ((hadj_Out_any hy).mp hadj)
    exact hu_Out (t := w₁.length) (by simp only [w₁, _root_.SimpleGraph.Walk.length_concat,
        _root_.SimpleGraph.Walk.length_copy]; omega)
      hzT w₁ rfl fun c hc ↦ by
        simp only [w₁, _root_.SimpleGraph.Walk.support_concat,
          _root_.SimpleGraph.Walk.support_copy, List.mem_append, List.mem_singleton] at hc
        exact hc.elim (hw₀s c) fun h ↦ h ▸ hzT
  have ⟨hp, fIso, hfIso, hfT⟩ := hiso; let fStar : V → V := canonicalBlockMap X ρ hp
  let gStar : V → V := canonicalBlockMap X ρ hp.symm
  have hTfix (i : Fin k) : fStar (T i) = T i :=
    (hfIso (blockTerminals T X (s₁ - L) (s₁ + L) i)).symm.trans (congrArg Subtype.val (hfT i))
  have hf_bag {u : V} {d : ℕ} (hd : d ≤ 2 * L)
      (hud : u ∈ X ⟨s₁ - L + d, by omega⟩) :
      fStar u ∈ X ⟨s₂ - L + d, by omega⟩ ∧ ρ (fStar u) = ρ u ∧ gStar (fStar u) = u ∧
        (u ∈ terminalSet T ↔ fStar u ∈ terminalSet T) := by
    have hd' : d ≤ s₁ + L - (s₁ - L) := by omega
    have hu_blk : u ∈ blockVertexSet X (s₁ - L) (s₁ + L) :=
      ⟨⟨s₁ - L + d, by omega⟩, by dsimp; omega, by dsimp; omega, hud⟩
    obtain ⟨hm, hρ⟩ := canonicalBlockMap_mem_and_rank hR hp hd' hud
    obtain ⟨_, hback⟩ := canonicalBlockMap_symm_apply hR hp hu_blk
    refine ⟨hm, hρ, hback, fun ⟨i, hi⟩ ↦ ⟨i, hi ▸ (hTfix i).symm⟩, fun ⟨i, hi⟩ ↦ ?_⟩
    have heq : fIso ⟨u, Or.inr hu_blk⟩ = fIso (blockTerminals T X (s₁ - L) (s₁ + L) i) :=
      Subtype.ext ((hfIso ⟨u, Or.inr hu_blk⟩).trans (hi.symm.trans
        (congrArg Subtype.val (hfT i)).symm))
    exact ⟨i, (congrArg Subtype.val (fIso.injective heq)).symm⟩
  have hg_bag {w : V} {d : ℕ} (hd : d ≤ 2 * L)
      (hwd : w ∈ X ⟨s₂ - L + d, by omega⟩) :
      gStar w ∈ X ⟨s₁ - L + d, by omega⟩ ∧ ρ (gStar w) = ρ w ∧ fStar (gStar w) = w ∧
        (w ∈ terminalSet T ↔ gStar w ∈ terminalSet T) := by
    have hd' : d ≤ s₂ + L - (s₂ - L) := by omega
    have hw_blk : w ∈ blockVertexSet X (s₂ - L) (s₂ + L) :=
      ⟨⟨s₂ - L + d, by omega⟩, by dsimp; omega, by dsimp; omega, hwd⟩
    obtain ⟨hm, hρ⟩ := canonicalBlockMap_mem_and_rank hR hp.symm hd' hwd
    obtain ⟨_, hback⟩ := canonicalBlockMap_symm_apply hR hp.symm hw_blk
    have hback' : fStar (gStar w) = w := hback
    have hiff : gStar w ∈ terminalSet T ↔ fStar (gStar w) ∈ terminalSet T := (hf_bag hd hm).2.2.2
    refine ⟨hm, hρ, hback', fun hT ↦ hiff.mpr (hback'.symm ▸ hT), fun hT ↦ hback' ▸ hiff.mp hT⟩
  have hf_adj {a b : V} (ha : a ∈ blockSubgraphSet T X (s₁ - L) (s₁ + L))
      (hb : b ∈ blockSubgraphSet T X (s₁ - L) (s₁ + L)) :
      G.Adj (fStar a) (fStar b) ↔ G.Adj a b := by
    have hm := @_root_.SimpleGraph.Iso.map_adj_iff _ _ _ _ fIso ⟨a, ha⟩ ⟨b, hb⟩
    change G.Adj (fIso ⟨a, ha⟩).val (fIso ⟨b, hb⟩).val ↔ G.Adj a b at hm; rwa [hfIso, hfIso] at hm
  let X₁ : Set V := {u | u ∈ nonterminalSet T ∧ u ∉ X fs₁ ∧
    ∃ j : Fin ℓ, s₁ - L ≤ j.val ∧ j.val < s₁ ∧ u ∈ X j}
  let Y₁ : Set V := {u | u ∈ nonterminalSet T ∧ u ∉ X fs₁ ∧
    ∃ j : Fin ℓ, s₁ < j.val ∧ j.val ≤ s₁ + L ∧ u ∈ X j}
  let Y₂ : Set V := {u | u ∈ nonterminalSet T ∧ u ∉ X fs₂ ∧
    ∃ j : Fin ℓ, s₂ - L ≤ j.val ∧ j.val < s₂ ∧ u ∈ X j}
  let Z₁ : Set V := {u | u ∈ nonterminalSet T ∧ u ∉ X fs₂ ∧
    ∃ j : Fin ℓ, s₂ < j.val ∧ j.val ≤ s₂ + L ∧ u ∈ X j}
  have hY₁_mid : Y₁ ⊆ rewireMidSet T X fs₁ fs₂ := fun u ⟨huT, hus1, j, h1, h2, huj⟩ ↦ by
    have hus2 : u ∉ X fs₂ := fun h ↦ by
      have := (hsec_only huT ⟨by omega, by omega⟩ huj h).2; omega
    exact ⟨huT, fun h ↦ h.elim hus1 hus2, j, Fin.lt_def.mpr h1, Fin.lt_def.mpr (by omega), huj⟩
  have hY₂_mid : Y₂ ⊆ rewireMidSet T X fs₁ fs₂ := fun u ⟨huT, hus2, j, h1, h2, huj⟩ ↦ by
    have hus1 : u ∉ X fs₁ := fun h ↦ by
      have := (hsec_only huT ⟨by omega, by omega⟩ huj h).1; omega
    exact ⟨huT, fun h ↦ h.elim hus1 hus2, j, Fin.lt_def.mpr (by omega), Fin.lt_def.mpr h2, huj⟩
  have hZ₁_right : Z₁ ⊆ rewireRightSet T X fs₂ := fun u ⟨huT, hus2, j, h1, _, huj⟩ ↦
    ⟨huT, hus2, j, Fin.lt_def.mpr h1, huj⟩
  have hX₁_left : X₁ ⊆ rewireLeftSet T X fs₁ := fun u ⟨huT, hus1, j, _, h2, huj⟩ ↦
    ⟨huT, hus1, j, Fin.lt_def.mpr h2, huj⟩
  have hf_Y₁ {u : V} (hu : u ∈ Y₁) : fStar u ∈ Z₁ ∧ gStar (fStar u) = u ∧
      u ∈ blockVertexSet X (s₁ - L) (s₁ + L) := by
    have ⟨huT, hus1, j, h1, h2, huj⟩ := hu; let d := j.val - (s₁ - L)
    have hjd : u ∈ X ⟨s₁ - L + d, by omega⟩ := by convert huj using 2; ext; simp [d]; omega
    have ⟨hfm, _, hback, hTiff⟩ := hf_bag (d := d) (by omega) hjd
    have hu_blk : u ∈ blockVertexSet X (s₁ - L) (s₁ + L) := ⟨j, by omega, h2, huj⟩
    have hfs2 : fStar u ∉ X fs₂ := fun h ↦ hus1 <| by
      have h' : fStar u ∈ X ⟨s₂ - L + L, by omega⟩ := by convert h using 2; ext; simp; omega
      have h1' := (canonicalBlockMap_mem_bag_iff hR hp hu_blk (d := L) (by omega)).mp h'
      convert h1' using 2; ext; simp; omega
    exact ⟨⟨fun h ↦ huT (hTiff.mpr h), hfs2, ⟨s₂ - L + d, by omega⟩,
      by dsimp; omega, by dsimp; omega, hfm⟩, hback, hu_blk⟩
  have hg_Z₁ {w : V} (hw : w ∈ Z₁) : gStar w ∈ Y₁ ∧ fStar (gStar w) = w := by
    have ⟨hwT, hws2, j, h1, h2, hwj⟩ := hw; let d := j.val - (s₂ - L)
    have hjd : w ∈ X ⟨s₂ - L + d, by omega⟩ := by convert hwj using 2; ext; simp [d]; omega
    have ⟨hgm, _, hback, hTiff⟩ := hg_bag (d := d) (by omega) hjd
    have hgs1 : gStar w ∉ X fs₁ := fun h ↦ hws2 <| by
      have h' : gStar w ∈ X ⟨s₁ - L + L, by omega⟩ := by convert h using 2; ext; simp; omega
      have := (hf_bag (d := L) (by omega) h').1; rw [hback] at this
      convert this using 2; ext; simp; omega
    exact ⟨⟨fun h ↦ hwT (hTiff.mpr h), hgs1, ⟨s₁ - L + d, by omega⟩,
      by dsimp; omega, by dsimp; omega, hgm⟩, hback⟩
  have hf_X₁s₁ {u : V} (hu : u ∈ X₁ ∪ (X fs₁ \ terminalSet T)) :
      fStar u ∈ Y₂ ∪ (X fs₂ \ terminalSet T) ∧ gStar (fStar u) = u ∧
      (u ∈ X fs₁ \ terminalSet T ↔ fStar u ∈ X fs₂ \ terminalSet T) ∧
      u ∈ blockVertexSet X (s₁ - L) (s₁ + L) := by
    rcases hu with ⟨huT, hus1, j, h1, h2, huj⟩ | ⟨hus1, huT⟩
    · let d := j.val - (s₁ - L)
      have hjd : u ∈ X ⟨s₁ - L + d, by omega⟩ := by convert huj using 2; ext; simp [d]; omega
      have ⟨hfm, _, hback, hTiff⟩ := hf_bag (d := d) (by omega) hjd
      have hu_blk : u ∈ blockVertexSet X (s₁ - L) (s₁ + L) := ⟨j, h1, by omega, huj⟩
      have hfs2 : fStar u ∉ X fs₂ := fun h ↦ hus1 <| by
        have h' : fStar u ∈ X ⟨s₂ - L + L, by omega⟩ := by convert h using 2; ext; simp; omega
        have := (canonicalBlockMap_mem_bag_iff hR hp hu_blk (d := L) (by omega)).mp h'
        convert this using 2; ext; simp; omega
      refine ⟨Or.inl ⟨fun h ↦ huT (hTiff.mpr h), hfs2,
        ⟨s₂ - L + d, by omega⟩, by dsimp; omega, by dsimp; omega, hfm⟩,
        hback, ⟨fun h ↦ absurd h.1 hus1, fun h ↦ absurd h.1 hfs2⟩, hu_blk⟩
    · have hjd : u ∈ X ⟨s₁ - L + L, by omega⟩ := by convert hus1 using 2; ext; simp; omega
      have ⟨hfm, _, hback, hTiff⟩ := hf_bag (d := L) (by omega) hjd
      have hfs2 : fStar u ∈ X fs₂ := by convert hfm using 2; ext; simp; omega
      have hfs2T : fStar u ∉ terminalSet T := fun h ↦ huT (hTiff.mpr h)
      refine ⟨Or.inr ⟨hfs2, hfs2T⟩, hback, iff_of_true ⟨hus1, huT⟩ ⟨hfs2, hfs2T⟩,
        ⟨fs₁, by omega, by omega, hus1⟩⟩
  have hg_Y₂s₂ {w : V} (hw : w ∈ Y₂ ∪ (X fs₂ \ terminalSet T)) :
      gStar w ∈ X₁ ∪ (X fs₁ \ terminalSet T) ∧ fStar (gStar w) = w := by
    rcases hw with ⟨hwT, hws2, j, h1, h2, hwj⟩ | ⟨hws2, hwT⟩
    · let d := j.val - (s₂ - L)
      have hjd : w ∈ X ⟨s₂ - L + d, by omega⟩ := by convert hwj using 2; ext; simp [d]; omega
      have ⟨hgm, _, hback, hTiff⟩ := hg_bag (d := d) (by omega) hjd
      have hgs1 : gStar w ∉ X fs₁ := fun h ↦ hws2 <| by
        have h' : gStar w ∈ X ⟨s₁ - L + L, by omega⟩ := by convert h using 2; ext; simp; omega
        have := (hf_bag (d := L) (by omega) h').1; rw [hback] at this
        convert this using 2; ext; simp; omega
      exact ⟨Or.inl ⟨fun h ↦ hwT (hTiff.mpr h), hgs1,
        ⟨s₁ - L + d, by omega⟩, by dsimp; omega, by dsimp; omega, hgm⟩, hback⟩
    · have hjd : w ∈ X ⟨s₂ - L + L, by omega⟩ := by convert hws2 using 2; ext; simp; omega
      have ⟨hgm, _, hback, hTiff⟩ := hg_bag (d := L) (by omega) hjd
      have hgs1 : gStar w ∈ X fs₁ := by convert hgm using 2; ext; simp; omega
      exact ⟨Or.inr ⟨hgs1, fun h ↦ hwT (hTiff.mpr h)⟩, hback⟩
  have hadj_s1_Y₁ {b y : V} (hb : b ∈ X fs₁ \ terminalSet T) (hy : y ∈ Y₁) :
      G'.Adj b (fStar y) ↔ G.Adj b y := by
    have hfy : fStar y ∈ Z₁ := (hf_Y₁ hy).1
    rw [G'.adj_comm, rewireGraph_adj_right_s1 hPD hs_lt hdisj_s12 (hZ₁_right hfy) hb]
    have hfb := hf_X₁s₁ (Or.inr hb)
    have hfb_s2 : fStar b ∈ X fs₂ \ terminalSet T := hfb.2.2.1.mp hb
    have hρb : ρ (fStar b) = ρ b :=
      (hf_bag (d := L) (by omega) (by convert hb.1 using 2; ext; simp; omega)).2.1
    constructor
    · rintro ⟨w, hw, hρw, hadj⟩
      have hweq : w = fStar b := hR.bag_injOn fs₂ hw.1 hfb_s2.1 (hρw.trans hρb.symm); subst hweq
      exact (hf_adj (Or.inr hfb.2.2.2) (Or.inr (hf_Y₁ hy).2.2)).mp hadj.symm
    · intro hadj
      exact ⟨fStar b, hfb_s2, hρb,
        ((hf_adj (Or.inr hfb.2.2.2) (Or.inr (hf_Y₁ hy).2.2)).mpr hadj).symm⟩
  have hadj_s2_Y₁ {b y : V} (hb : b ∈ X fs₁ \ terminalSet T) (hy : y ∈ Y₁) :
      G'.Adj (fStar b) y ↔ G.Adj b y := by
    have hfb := hf_X₁s₁ (Or.inr hb)
    have hfb_s2 : fStar b ∈ X fs₂ \ terminalSet T := hfb.2.2.1.mp hb
    have hρb : ρ (fStar b) = ρ b :=
      (hf_bag (d := L) (by omega) (by convert hb.1 using 2; ext; simp; omega)).2.1
    rw [G'.adj_comm, rewireGraph_adj_mid_s2 hPD hs_lt hdisj_s12 (hY₁_mid hy) hfb_s2]
    have hno_direct : ¬ G.Adj y (fStar b) := fun hadj ↦ by
      have ⟨c, hyc, hbc⟩ := hPD.exists_bag_of_adj hadj; have ⟨hyT, _, j, h1, h2, hyj⟩ := hy
      have hy_span := (hsec_only hyT ⟨by omega, by omega⟩ hyj hyc).2
      have hb_span := (hsec_only hfb_s2.2 ⟨by omega, by omega⟩ hfb_s2.1 hbc).1; omega
    simp only [hno_direct, false_or]; constructor
    · rintro ⟨w, hw, hρw, hadj⟩
      rwa [hR.bag_injOn fs₁ hb.1 hw.1 (hρb.symm.trans hρw.symm), G.adj_comm]
    · intro hadj; exact ⟨b, hb, hρb.symm, hadj.symm⟩
  have hj₀_choice :
      (v ∈ rewireLeftSet T X fs₁ ∪ (X fs₁ \ terminalSet T)) ∨
      (v ∈ rewireMidSet T X fs₁ fs₂ ∧ ∃ j₀ : Fin ℓ, s₁ < j₀.val ∧ j₀.val ≤ s₁ + 2 * L ∧ v ∈ X j₀) ∨
      (v ∈ rewireMidSet T X fs₁ fs₂ ∧
        ∃ j₀ : Fin ℓ, s₁ + 2 * L < j₀.val ∧ j₀.val + 2 * L < s₂ ∧ v ∈ X j₀) ∨
      ((v ∈ rewireMidSet T X fs₁ fs₂ ∨ v ∈ X fs₂ \ terminalSet T) ∧
        ∃ j₀ : Fin ℓ, s₂ ≤ j₀.val + 2 * L ∧ j₀.val ≤ s₂ ∧ v ∈ X j₀) ∨
      (v ∈ rewireRightSet T X fs₂) := by
    have ⟨j₀, hj₀a3, hj₀a4, hvj₀⟩ := hv_sec
    rcases nonterminal_mem_regions hPD hs_lt hvT with hL | hB1 | hM | hB2 | hR'
    · exact Or.inl (Or.inl hL)
    · exact Or.inl (Or.inr hB1)
    · have ⟨h1, h2⟩ := rewireMidSet_bounds hPD hM hvj₀
      by_cases hc1 : j₀.val ≤ s₁ + 2 * L
      · exact Or.inr (Or.inl ⟨hM, j₀, h1, hc1, hvj₀⟩)
      · by_cases hc2 : j₀.val + 2 * L < s₂
        · exact Or.inr (Or.inr (Or.inl ⟨hM, j₀, by omega, hc2, hvj₀⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inl hM, j₀, by omega, h2.le, hvj₀⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inr hB2, fs₂, by omega, le_rfl, hB2.1⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr hR')))
  rcases hj₀_choice with hCase1 | hCase2 | hCase3 | hCase4 | hCase5
  · -- Case 1: `v ∈ Left ∪ (X s₁ \ T)`; `f₁` swaps `Y₁ → Z₁`.
    let Base : Set V := rewireLeftSet T X fs₁ ∪ (X fs₁ \ terminalSet T)
    let U₁ : Set V := terminalSet T ∪ Base ∪ Y₁; let U₂ : Set V := terminalSet T ∪ Base ∪ Z₁
    have hdisj_BY₁ : Disjoint Base Y₁ := Set.disjoint_left.mpr fun u huB huY ↦
      huB.elim (fun hl ↦ let ⟨_, _, j, h1, _, huj⟩ := huY
        rewireLeftSet_notMem_ge hPD (Fin.le_def.mpr h1.le) hl huj) (fun hb ↦ huY.2.1 hb.1)
    have hdisj_BZ₁ : Disjoint Base Z₁ := Set.disjoint_left.mpr fun u huB huZ ↦
      huB.elim (fun hl ↦ let ⟨_, _, j, h1, _, huj⟩ := huZ
        rewireLeftSet_notMem_ge hPD (by rw [Fin.le_def]; omega) hl huj)
        (fun hb ↦ rewireRightSet_notMem_le hPD hs_lt.le (hZ₁_right huZ) hb.1)
    let toF (x : U₁) : U₂ := if hx : x.val ∈ Y₁ then ⟨fStar x.val, Or.inr (hf_Y₁ hx).1⟩
      else ⟨x.val, Or.inl (x.2.resolve_right hx)⟩
    let invF (y : U₂) : U₁ := if hy : y.val ∈ Z₁ then ⟨gStar y.val, Or.inr (hg_Z₁ hy).1⟩
      else ⟨y.val, Or.inl (y.2.resolve_right hy)⟩
    let iso : G.induce U₁ ≃g G'.induce U₂ :=
      { toFun := toF, invFun := invF
        left_inv := fun x ↦ by
          by_cases hx : x.val ∈ Y₁
          · apply Subtype.ext; simp [toF, invF, hx, (hf_Y₁ hx).1, (hf_Y₁ hx).2.1]
          · have hnotZ : x.val ∉ Z₁ := fun hz ↦ (x.2.resolve_right hx).elim hz.1
              (fun hb ↦ Set.disjoint_left.mp hdisj_BZ₁ hb hz)
            apply Subtype.ext; simp [toF, invF, hx, hnotZ]
        right_inv := fun y ↦ by
          by_cases hy : y.val ∈ Z₁
          · apply Subtype.ext; simp [toF, invF, hy, (hg_Z₁ hy).1, (hg_Z₁ hy).2]
          · have hnotY : y.val ∉ Y₁ := fun hy' ↦ (y.2.resolve_right hy).elim hy'.1
              (fun hb ↦ Set.disjoint_left.mp hdisj_BY₁ hb hy')
            apply Subtype.ext; simp [toF, invF, hy, hnotY]
        map_rel_iff' := fun {a b} ↦ by
          change G'.Adj (toF a).val (toF b).val ↔ G.Adj a.val b.val
          by_cases haY : a.val ∈ Y₁ <;> by_cases hbY : b.val ∈ Y₁
          · simp only [toF, dite_eq_left haY, dite_eq_left hbY]
            have hfa := hZ₁_right (hf_Y₁ haY).1; have hfb := hZ₁_right (hf_Y₁ hbY).1
            have hna : fStar a.val ∉ X fs₁ ∪ X fs₂ := fun h ↦
              h.elim (rewireRightSet_notMem_le hPD hs_lt.le hfa) hfa.2.1
            have hnb : fStar b.val ∉ X fs₁ ∪ X fs₂ := fun h ↦
              h.elim (rewireRightSet_notMem_le hPD hs_lt.le hfb) hfb.2.1
            rw [rewireGraph_adj_eq_of_not_active (fun h ↦ hnb h.2) (fun h ↦ hna h.2)
              (fun h ↦ hnb h.2) (fun h ↦ hna h.2)]
            exact hf_adj (Or.inr (hf_Y₁ haY).2.2) (Or.inr (hf_Y₁ hbY).2.2)
          · simp only [toF, dite_eq_left haY, dite_eq_right hbY]
            rcases b.2.resolve_right hbY with ⟨i, hbi⟩ | hbL | hb1
            · have ht := hf_adj (Or.inl ⟨i, rfl⟩) (Or.inr (hf_Y₁ haY).2.2); rw [hTfix i] at ht
              rw [G'.adj_comm, ← hbi, rewireGraph_adj_of_mem_terminalSet hrnt ⟨i, rfl⟩, ht,
                G.adj_comm]
            · have hfa := hZ₁_right (hf_Y₁ haY).1
              have hnb : b.val ∉ X fs₁ ∪ X fs₂ := fun h ↦
                h.elim hbL.2.1 (rewireLeftSet_notMem_ge hPD hs_lt.le hbL)
              have hna : fStar a.val ∉ X fs₁ ∪ X fs₂ := fun h ↦
                h.elim (rewireRightSet_notMem_le hPD hs_lt.le hfa) hfa.2.1
              rw [rewireGraph_adj_eq_of_not_active (fun h ↦ hnb h.2) (fun h ↦ hna h.2)
                (fun h ↦ hnb h.2) (fun h ↦ hna h.2)]
              have ⟨_, _, ja, hja1, _, hja⟩ := haY; have ⟨_, _, jb, hjb1, hjb⟩ := hbL
              have ⟨_, _, jz, hjz2, hjz⟩ := hfa; exact iff_of_false
                (fun h ↦ not_adj_of_separated_by_bag hPD hjb1 (hs_lt.trans hjz2) hjb hbL.2.1
                  hjz (rewireRightSet_notMem_le hPD hs_lt.le hfa) h.symm)
                (fun h ↦ not_adj_of_separated_by_bag hPD hjb1 (Fin.lt_def.mpr hja1) hjb hbL.2.1
                  hja haY.2.1 h.symm)
            · rw [G'.adj_comm, hadj_s1_Y₁ hb1 haY, G.adj_comm]
          · simp only [toF, dite_eq_right haY, dite_eq_left hbY]
            rcases a.2.resolve_right haY with ⟨i, hai⟩ | haL | ha1
            · have ht := hf_adj (Or.inl ⟨i, rfl⟩) (Or.inr (hf_Y₁ hbY).2.2)
              rw [hTfix i] at ht; rw [← hai, rewireGraph_adj_of_mem_terminalSet hrnt ⟨i, rfl⟩, ht]
            · have hfb := hZ₁_right (hf_Y₁ hbY).1
              have hna : a.val ∉ X fs₁ ∪ X fs₂ := fun h ↦
                h.elim haL.2.1 (rewireLeftSet_notMem_ge hPD hs_lt.le haL)
              have hnb : fStar b.val ∉ X fs₁ ∪ X fs₂ := fun h ↦
                h.elim (rewireRightSet_notMem_le hPD hs_lt.le hfb) hfb.2.1
              rw [rewireGraph_adj_eq_of_not_active (fun h ↦ hnb h.2) (fun h ↦ hna h.2)
                (fun h ↦ hnb h.2) (fun h ↦ hna h.2)]
              have ⟨_, _, jb, hjb1, _, hjb⟩ := hbY; have ⟨_, _, ja, hja1, hja⟩ := haL
              have ⟨_, _, jz, hjz2, hjz⟩ := hfb; exact iff_of_false
                (not_adj_of_separated_by_bag hPD hja1 (hs_lt.trans hjz2) hja haL.2.1
                  hjz (rewireRightSet_notMem_le hPD hs_lt.le hfb))
                (not_adj_of_separated_by_bag hPD hja1 (Fin.lt_def.mpr hjb1) hja haL.2.1 hjb hbY.2.1)
            · exact hadj_s1_Y₁ ha1 hbY
          · simp only [toF, dite_eq_right haY, dite_eq_right hbY]
            by_cases haT : a.val ∈ terminalSet T
            · exact rewireGraph_adj_of_mem_terminalSet hrnt haT
            by_cases hbT : b.val ∈ terminalSet T
            · rw [G'.adj_comm, G.adj_comm]; exact rewireGraph_adj_of_mem_terminalSet hrnt hbT
            have hnotMR {x : V} (hx : x ∈ Base) :
                x ∉ rewireMidSet T X fs₁ fs₂ ∧ x ∉ rewireRightSet T X fs₂ := by
              rcases hx with hxL | hx1
              · exact ⟨fun ⟨_, _, j, h1, _, hxj⟩ ↦ rewireLeftSet_notMem_ge hPD h1.le hxL hxj,
                  fun ⟨_, _, j, h2, hxj⟩ ↦ rewireLeftSet_notMem_ge hPD (hs_lt.trans h2).le hxL hxj⟩
              · exact ⟨fun hm ↦ hm.2.1 (Or.inl hx1.1),
                  fun hr ↦ rewireRightSet_notMem_le hPD hs_lt.le hr hx1.1⟩
            have haMR := hnotMR ((a.2.resolve_right haY).resolve_left haT)
            have hbMR := hnotMR ((b.2.resolve_right hbY).resolve_left hbT)
            exact rewireGraph_adj_eq_of_not_active (fun h ↦ haMR.1 h.1) (fun h ↦ hbMR.1 h.1)
              (fun h ↦ haMR.2 h.1) (fun h ↦ hbMR.2 h.1) }
    obtain ⟨j₀, hj₀a3, hj₀s1, hvj₀⟩ : ∃ j₀ : Fin ℓ, c₃ ≤ j₀.val ∧ j₀.val ≤ s₁ ∧ v ∈ X j₀ := by
      rcases hCase1 with hvL | hv1
      · have ⟨j, hj1, hj2, hvj⟩ := hv_sec
        exact ⟨j, hj1, le_of_not_gt fun hgt ↦
          rewireLeftSet_notMem_ge hPD (Fin.le_def.mpr hgt.le) hvL hvj, hvj⟩
      · exact ⟨fs₁, by omega, le_rfl, hv1.1⟩
    have hball₁ : nonterminalBallSet G T r v ⊆ U₁ := by
      intro u hu; by_cases huT : u ∈ terminalSet T
      · exact Or.inl (Or.inl huT)
      obtain ⟨j', _, _, _, hj'hi, huj'⟩ := hball_step le_rfl ⟨by omega, by omega⟩ hvj₀ huT hu
      by_cases hus1 : u ∈ X fs₁
      · exact Or.inl (Or.inr (Or.inr ⟨hus1, huT⟩))
      rcases lt_or_gt_of_ne (fun h : j'.val =
        s₁ ↦ hus1 (by convert huj' using 2; ext; exact h.symm)) with hlt | hgt
      · exact Or.inl (Or.inr (Or.inl ⟨huT, hus1, j', Fin.lt_def.mpr (by omega), huj'⟩))
      · exact Or.inr ⟨huT, hus1, j', hgt, by have : r * Δ = L := Nat.mul_comm r Δ; omega, huj'⟩
    refine isRSimilar_of_local_iso hvT (Or.inl (Or.inr hCase1))
      (fun x hx ↦ Or.inl (Or.inl hx)) (fun x hx ↦ Or.inl (Or.inl hx)) iso
      (fun i ↦ by
        change (if h : T i ∈ Y₁ then _ else _ : U₂).val = T i
        rw [dite_eq_right fun h ↦ h.1 ⟨i, rfl⟩])
      (by
        change (if h : v ∈ Y₁ then _ else _ : U₂).val = v
        rw [dite_eq_right fun h ↦ Set.disjoint_left.mp hdisj_BY₁ hCase1 h])
      hball₁ fun m hmr y z hy hyT hzT ⟨w₀, hw₀l, hw₀s⟩ hadj ↦ ?_
    rcases hy with (hyT' | hyL | hy1) | hyZ
    · exact absurd hyT' hyT
    · rcases nonterminal_mem_regions hPD hs_lt hzT with hzL | hz1 | hzM | hz2 | hzR
      · exact Or.inl (Or.inr (Or.inl hzL))
      · exact Or.inl (Or.inr (Or.inr hz1))
      · have hny : y ∉ X fs₁ ∪ X fs₂ := fun h ↦
          h.elim hyL.2.1 (rewireLeftSet_notMem_ge hPD hs_lt.le hyL)
        have hnz : z ∉ X fs₁ ∪ X fs₂ := hzM.2.1
        have hG := (rewireGraph_adj_eq_of_not_active (fun h ↦ hnz h.2) (fun h ↦ hny h.2)
          (fun h ↦ hnz h.2) (fun h ↦ hny h.2)).mp hadj
        have ⟨_, _, jy, hjy1, hjy⟩ := hyL; have ⟨_, _, jz, hjz1, _, hjz⟩ := hzM
        exact absurd hG (not_adj_of_separated_by_bag hPD hjy1 hjz1 hjy hyL.2.1 hjz
          (fun h ↦ hzM.2.1 (Or.inl h)))
      · have hny : y ∉ X fs₁ ∪ X fs₂ := fun h ↦
          h.elim hyL.2.1 (rewireLeftSet_notMem_ge hPD hs_lt.le hyL)
        have hyMR : y ∉ rewireMidSet T X fs₁ fs₂ ∧ y ∉ rewireRightSet T X fs₂ :=
          ⟨fun ⟨_, _, j, h1, _, hyj⟩ ↦ rewireLeftSet_notMem_ge hPD h1.le hyL hyj,
           fun ⟨_, _, j, h2, hyj⟩ ↦ rewireLeftSet_notMem_ge hPD (hs_lt.trans h2).le hyL hyj⟩
        have hG := (rewireGraph_adj_eq_of_not_active (fun h ↦ hyMR.1 h.1) (fun h ↦ hny h.2)
          (fun h ↦ hyMR.2 h.1) (fun h ↦ hny h.2)).mp hadj
        have ⟨_, _, jy, hjy1, hjy⟩ := hyL
        exact absurd hG (not_adj_of_separated_by_bag hPD hjy1 hs_lt hjy hyL.2.1 hz2.1
          fun h ↦ Set.disjoint_left.mp hdisj_s12 ⟨h, hzT⟩ hz2)
      · have hny : y ∉ X fs₁ ∪ X fs₂ := fun h ↦
          h.elim hyL.2.1 (rewireLeftSet_notMem_ge hPD hs_lt.le hyL)
        have hnz : z ∉ X fs₁ ∪ X fs₂ := fun h ↦
          h.elim (rewireRightSet_notMem_le hPD hs_lt.le hzR) hzR.2.1
        have hG := (rewireGraph_adj_eq_of_not_active (fun h ↦ hnz h.2) (fun h ↦ hny h.2)
          (fun h ↦ hnz h.2) (fun h ↦ hny h.2)).mp hadj
        have ⟨_, _, jy, hjy1, hjy⟩ := hyL; have ⟨_, _, jz, hjz2, hjz⟩ := hzR
        exact absurd hG (not_adj_of_separated_by_bag hPD hjy1 (hs_lt.trans hjz2) hjy hyL.2.1 hjz
          (rewireRightSet_notMem_le hPD hs_lt.le hzR))
    · rcases nonterminal_mem_regions hPD hs_lt hzT with hzL | hz1 | hzM | hz2 | hzR
      · exact Or.inl (Or.inr (Or.inl hzL))
      · exact Or.inl (Or.inr (Or.inr hz1))
      · exact absurd hadj.symm (rewireGraph_adj_mid_s1 hPD hdisj_s12 hzM hy1)
      · have hyMR : y ∉ rewireMidSet T X fs₁ fs₂ ∧ y ∉ rewireRightSet T X fs₂ :=
          ⟨fun hm ↦ hm.2.1 (Or.inl hy1.1), fun hr ↦ rewireRightSet_notMem_le hPD hs_lt.le hr hy1.1⟩
        have hzMR : z ∉ rewireMidSet T X fs₁ fs₂ ∧ z ∉ rewireRightSet T X fs₂ :=
          ⟨fun hm ↦ hm.2.1 (Or.inr hz2.1), fun hr ↦ hr.2.1 hz2.1⟩
        have hG := (rewireGraph_adj_eq_of_not_active (fun h ↦ hyMR.1 h.1) (fun h ↦ hzMR.1 h.1)
          (fun h ↦ hyMR.2 h.1) (fun h ↦ hzMR.2 h.1)).mp hadj
        have ⟨c, hyc, hzc⟩ := hPD.exists_bag_of_adj hG
        have h1 := (hsec_only hy1.2 ⟨by omega, by omega⟩ hy1.1 hyc).2
        have h2 := (hsec_only hz2.2 ⟨by omega, by omega⟩ hz2.1 hzc).1; omega
      · obtain ⟨w, hw2, _, hGzw⟩ :=
          (rewireGraph_adj_right_s1 hPD hs_lt hdisj_s12 hzR hy1).mp hadj.symm
        have ⟨c, hzc, hwc⟩ := hPD.exists_bag_of_adj hGzw
        have hc_hi := (hsec_only hw2.2 ⟨by omega, by omega⟩ hw2.1 hwc).2
        have hc_gt : s₂ < c.val := lt_of_not_ge fun hle ↦
          rewireRightSet_notMem_le hPD (by rw [Fin.le_def]; omega) hzR hzc
        exact Or.inr ⟨hzT, hzR.2.1, c, hc_gt, by omega, hzc⟩
    · -- `y ∈ Z₁`, so `gStar y ∈ Y₁` is at distance `≤ m < r` from `v`.
      have hgy : gStar y ∈ Y₁ := (hg_Z₁ hyZ).1
      have hsymm_eq : (iso.symm ⟨y, Or.inr hyZ⟩).val = gStar y := by
        change (invF _).val = _; simp only [invF, hyZ, ↓reduceDIte]
      obtain ⟨j', _, _, _, hj'hi, hgy_j'⟩ := hball_step hmr.le ⟨by omega, by omega⟩ hvj₀ hgy.1
          (Or.inr ⟨w₀.copy rfl hsymm_eq, by simpa using hw₀l,
            (isNonterminalInternalWalk_iff_forall_support hvT hgy.1 _).mpr
              fun x hx ↦ hw₀s x (by simpa using hx)⟩)
      have hj'_gt : s₁ < j'.val := (rewireMidSet_bounds hPD (hY₁_mid hgy) hgy_j').1
      have hmL : m * Δ + Δ ≤ L := by
        have : (m + 1) * Δ ≤ r * Δ := Nat.mul_le_mul_right Δ (Nat.succ_le_of_lt hmr); linarith
      let d := j'.val - (s₁ - L)
      have hy_d : y ∈ X ⟨s₂ - L + d, by omega⟩ := by
        have hm := (hf_bag (u := gStar y) (d := d) (by omega)
          (by convert hgy_j' using 2; ext; dsimp [d]; omega)).1
        exact Set.mem_of_eq_of_mem (hg_Z₁ hyZ).2.symm hm
      have hyR : y ∈ rewireRightSet T X fs₂ := hZ₁_right hyZ
      rcases nonterminal_mem_regions hPD hs_lt hzT with hzL | hz1 | hzM | hz2 | hzR
      · exact Or.inl (Or.inr (Or.inl hzL))
      · exact Or.inl (Or.inr (Or.inr hz1))
      · have hny : y ∉ X fs₁ ∪ X fs₂ := fun h ↦
          h.elim (rewireRightSet_notMem_le hPD hs_lt.le hyR) hyR.2.1
        have hnz : z ∉ X fs₁ ∪ X fs₂ := hzM.2.1
        have hG := (rewireGraph_adj_eq_of_not_active (fun h ↦ hnz h.2) (fun h ↦ hny h.2)
          (fun h ↦ hnz h.2) (fun h ↦ hny h.2)).mp hadj
        have ⟨_, _, jz, _, hjz2, hjz⟩ := hzM; have ⟨_, _, jy, hjy2, hjy⟩ := hyR
        exact absurd hG.symm (not_adj_of_separated_by_bag hPD hjz2 hjy2 hjz
          (fun h ↦ hzM.2.1 (Or.inr h)) hjy hyR.2.1)
      · exact absurd hadj (rewireGraph_adj_right_s2 hPD hs_lt hdisj_s12 hyR hz2)
      · have hny : y ∉ X fs₁ ∪ X fs₂ := fun h ↦
          h.elim (rewireRightSet_notMem_le hPD hs_lt.le hyR) hyR.2.1
        have hnz : z ∉ X fs₁ ∪ X fs₂ := fun h ↦
          h.elim (rewireRightSet_notMem_le hPD hs_lt.le hzR) hzR.2.1
        have hG := (rewireGraph_adj_eq_of_not_active (fun h ↦ hnz h.2) (fun h ↦ hny h.2)
          (fun h ↦ hnz h.2) (fun h ↦ hny h.2)).mp hadj
        have ⟨c, hyc, hzc⟩ := hPD.exists_bag_of_adj hG
        have hc_hi := (hsec_only hyT ⟨by dsimp; omega, by dsimp; omega⟩ hy_d hyc).2
        dsimp only [d] at hc_hi
        have hc_gt : s₂ < c.val := lt_of_not_ge fun hle ↦
          rewireRightSet_notMem_le hPD (by rw [Fin.le_def]; omega) hzR hzc
        exact Or.inr ⟨hzT, hzR.2.1, c, hc_gt, by omega, hzc⟩
  · -- Case 2: `v ∈ Mid` with `j₀ ∈ [s₁ + 1, s₁ + 2L]`; `f₂` swaps `X₁ ∪ (X s₁ \ T) → Y₂ ∪
    have ⟨hvM, j₀, hj₀1, hj₀2, hvj₀⟩ := hCase2
    let MidL : Set V := {u | u ∈ rewireMidSet T X fs₁ fs₂ ∧
      ∃ j : Fin ℓ, s₁ < j.val ∧ j.val ≤ s₁ + 3 * L ∧ u ∈ X j}
    let Swap₁ : Set V := X₁ ∪ (X fs₁ \ terminalSet T)
    let Swap₂ : Set V := Y₂ ∪ (X fs₂ \ terminalSet T)
    let U₁ : Set V := terminalSet T ∪ MidL ∪ Swap₁; let U₂ : Set V := terminalSet T ∪ MidL ∪ Swap₂
    have hMidL_hi {u : V} (hu : u ∈ MidL) {j : Fin ℓ} (huj : u ∈ X j) :
        s₁ < j.val ∧ j.val < s₁ + 3 * L + Δ := by
      have ⟨huM, j₁, h1, h2, huj₁⟩ := hu
      have hsp := (hsec_only huM.1 ⟨by omega, by omega⟩ huj₁ huj).2
      exact ⟨(rewireMidSet_bounds hPD huM huj).1, by omega⟩
    have hSwap₂_lo {w : V} (hw : w ∈ Swap₂) {j : Fin ℓ} (hwj : w ∈ X j) :
        s₂ < j.val + L + Δ := by
      rcases hw with ⟨hwT, _, j₁, h1, h2, hwj₁⟩ | ⟨hws2, hwT⟩
      · have := (hsec_only hwT ⟨by omega, by omega⟩ hwj₁ hwj).1; omega
      · have := (hsec_only hwT ⟨by omega, by omega⟩ hws2 hwj).1; omega
    have hdisj_MS₁ : Disjoint MidL Swap₁ := Set.disjoint_left.mpr fun u huM huS ↦
      huS.elim (fun hx ↦ let ⟨_, j, h1, _, huj⟩ := huM
        rewireLeftSet_notMem_ge hPD (Fin.le_def.mpr h1.le) (hX₁_left hx) huj)
        (fun hb ↦ huM.1.2.1 (Or.inl hb.1))
    have hdisj_MS₂ : Disjoint MidL Swap₂ := Set.disjoint_left.mpr fun u huM huS ↦ by
      have ⟨_, j, _, _, huj⟩ := huM; have h1 := (hMidL_hi huM huj).2
      have h2 := hSwap₂_lo huS huj; omega
    let toF (x : U₁) : U₂ := if hx : x.val ∈ Swap₁ then ⟨fStar x.val, Or.inr (hf_X₁s₁ hx).1⟩
      else ⟨x.val, Or.inl (x.2.resolve_right hx)⟩
    let invF (y : U₂) : U₁ := if hy : y.val ∈ Swap₂ then ⟨gStar y.val, Or.inr (hg_Y₂s₂ hy).1⟩
      else ⟨y.val, Or.inl (y.2.resolve_right hy)⟩
    have hMidL_adj_s1_iff {m : V} (hm : m ∈ MidL) {b : V} (hb : b ∈ Swap₁) :
        G'.Adj m (fStar b) ↔ G.Adj m b := by
      rcases hb with hbX | hb1
      · have hfbY : fStar b ∈ Y₂ := (hf_X₁s₁ (Or.inl hbX)).1.resolve_right fun h ↦
            hbX.2.1 ((hf_X₁s₁ (Or.inl hbX)).2.2.1.mpr h).1
        have hnm : m ∉ X fs₁ ∪ X fs₂ := hm.1.2.1
        have hnfb : fStar b ∉ X fs₁ ∪ X fs₂ := (hY₂_mid hfbY).2.1
        rw [rewireGraph_adj_eq_of_not_active (fun h ↦ hnfb h.2) (fun h ↦ hnm h.2)
          (fun h ↦ hnfb h.2) (fun h ↦ hnm h.2)]
        have hno2 : ¬ G.Adj m (fStar b) := fun hadj ↦ by
          have ⟨c, hmc, hbc⟩ := hPD.exists_bag_of_adj hadj
          have := (hMidL_hi hm hmc).2; have := hSwap₂_lo (Or.inl hfbY) hbc; omega
        have hno1 : ¬ G.Adj m b := fun hadj ↦ by
          have ⟨_, _, jb, _, hjb1, hjb⟩ := hbX; have ⟨_, jm, hjm1, _, hjm⟩ := hm
          exact not_adj_of_separated_by_bag hPD (Fin.lt_def.mpr hjb1) (Fin.lt_def.mpr hjm1)
            hjb hbX.2.1 hjm (fun h ↦ hm.1.2.1 (Or.inl h)) hadj.symm
        exact iff_of_false hno2 hno1
      · by_cases hmY : m ∈ Y₁
        · rw [G'.adj_comm, hadj_s2_Y₁ hb1 hmY, G.adj_comm]
        · have hfb2 : fStar b ∈ X fs₂ \ terminalSet T := (hf_X₁s₁ (Or.inr hb1)).2.2.1.mp hb1
          have hρb : ρ (fStar b) = ρ b :=
            (hf_bag (d := L) (by omega) (by convert hb1.1 using 2; ext; simp; omega)).2.1
          have hno_s1 : ∀ w ∈ X fs₁ \ terminalSet T, ¬ G.Adj m w := fun w hw hadj ↦ by
            have ⟨c, hmc, hwc⟩ := hPD.exists_bag_of_adj hadj
            have hc_gt : s₁ < c.val := (hMidL_hi hm hmc).1
            have hc_hi := (hsec_only hw.2 ⟨by omega, by omega⟩ hw.1 hwc).2
            exact hmY ⟨hm.1.1, fun h ↦ hm.1.2.1 (Or.inl h), c, hc_gt, by omega, hmc⟩
          have hno_s2 : ¬ G.Adj m (fStar b) := fun hadj ↦ by
            have ⟨c, hmc, hbc⟩ := hPD.exists_bag_of_adj hadj
            have := (hMidL_hi hm hmc).2; have := hSwap₂_lo (Or.inr hfb2) hbc; omega
          rw [rewireGraph_adj_mid_s2 hPD hs_lt hdisj_s12 hm.1 hfb2]
          exact iff_of_false (fun h ↦ h.elim hno_s2 fun ⟨w, hw, _, ha⟩ ↦ hno_s1 w hw ha)
            (hno_s1 b hb1)
    let iso : G.induce U₁ ≃g G'.induce U₂ :=
      { toFun := toF, invFun := invF
        left_inv := fun x ↦ by
          by_cases hx : x.val ∈ Swap₁
          · apply Subtype.ext; have h1 := (hf_X₁s₁ hx).1
            dsimp only [toF, invF]; rw [dite_eq_left hx, dite_eq_left h1]; exact (hf_X₁s₁ hx).2.1
          · have hnot : x.val ∉ Swap₂ := fun hs ↦ (x.2.resolve_right hx).elim
              (fun hT ↦ hs.elim (fun h ↦ h.1 hT) (fun h ↦ h.2 hT))
              (fun hm ↦ Set.disjoint_left.mp hdisj_MS₂ hm hs)
            apply Subtype.ext; simp [toF, invF, hx, hnot]
        right_inv := fun y ↦ by
          by_cases hy : y.val ∈ Swap₂
          · apply Subtype.ext; have h1 := (hg_Y₂s₂ hy).1
            dsimp only [toF, invF]; rw [dite_eq_left hy, dite_eq_left h1]; exact (hg_Y₂s₂ hy).2
          · have hnot : y.val ∉ Swap₁ := fun hs ↦ (y.2.resolve_right hy).elim
              (fun hT ↦ hs.elim (fun h ↦ h.1 hT) (fun h ↦ h.2 hT))
              (fun hm ↦ Set.disjoint_left.mp hdisj_MS₁ hm hs)
            apply Subtype.ext; simp [toF, invF, hy, hnot]
        map_rel_iff' := fun {a b} ↦ by
          change G'.Adj (toF a).val (toF b).val ↔ G.Adj a.val b.val
          by_cases haS : a.val ∈ Swap₁ <;> by_cases hbS : b.val ∈ Swap₁
          · simp only [toF, dite_eq_left haS, dite_eq_left hbS]
            have hfa := (hf_X₁s₁ haS).1; have hfb := (hf_X₁s₁ hbS).1
            have hsame : G'.Adj (fStar a.val) (fStar b.val) ↔
              G.Adj (fStar a.val) (fStar b.val) := by
              rcases hfa with hfaY | hfa2 <;> rcases hfb with hfbY | hfb2
              · exact rewireGraph_adj_eq_of_not_active
                  (fun h ↦ (hY₂_mid hfbY).2.1 h.2) (fun h ↦ (hY₂_mid hfaY).2.1 h.2)
                  (fun h ↦ (hY₂_mid hfbY).2.1 h.2) (fun h ↦ (hY₂_mid hfaY).2.1 h.2)
              · rw [rewireGraph_adj_mid_s2 hPD hs_lt hdisj_s12 (hY₂_mid hfaY) hfb2]
                refine ⟨fun h ↦ h.elim id fun ⟨w, hw, _, haw⟩ ↦ ?_, Or.inl⟩
                have ⟨c, hac, hwc⟩ := hPD.exists_bag_of_adj haw; have := hSwap₂_lo (Or.inl hfaY) hac
                have := (hsec_only hw.2 ⟨by omega, by omega⟩ hw.1 hwc).2; omega
              · rw [G'.adj_comm, rewireGraph_adj_mid_s2 hPD hs_lt hdisj_s12 (hY₂_mid hfbY) hfa2,
                  G.adj_comm]
                refine ⟨fun h ↦ h.elim id fun ⟨w, hw, _, hbw⟩ ↦ ?_, Or.inl⟩
                have ⟨c, hbc, hwc⟩ := hPD.exists_bag_of_adj hbw; have := hSwap₂_lo (Or.inl hfbY) hbc
                have := (hsec_only hw.2 ⟨by omega, by omega⟩ hw.1 hwc).2; omega
              · have haMR : fStar a.val ∉ rewireMidSet T X fs₁ fs₂ ∧
                    fStar a.val ∉ rewireRightSet T X fs₂ :=
                  ⟨fun h ↦ h.2.1 (Or.inr hfa2.1), fun h ↦ h.2.1 hfa2.1⟩
                have hbMR : fStar b.val ∉ rewireMidSet T X fs₁ fs₂ ∧
                    fStar b.val ∉ rewireRightSet T X fs₂ :=
                  ⟨fun h ↦ h.2.1 (Or.inr hfb2.1), fun h ↦ h.2.1 hfb2.1⟩
                exact rewireGraph_adj_eq_of_not_active (fun h ↦ haMR.1 h.1) (fun h ↦ hbMR.1 h.1)
                  (fun h ↦ haMR.2 h.1) (fun h ↦ hbMR.2 h.1)
            rw [hsame]; exact hf_adj (Or.inr (hf_X₁s₁ haS).2.2.2) (Or.inr (hf_X₁s₁ hbS).2.2.2)
          · simp only [toF, dite_eq_left haS, dite_eq_right hbS]
            rcases b.2.resolve_right hbS with ⟨i, hbi⟩ | hbM
            · have ht := hf_adj (Or.inl ⟨i, rfl⟩) (Or.inr (hf_X₁s₁ haS).2.2.2); rw [hTfix i] at ht
              rw [G'.adj_comm, ← hbi, rewireGraph_adj_of_mem_terminalSet hrnt ⟨i, rfl⟩, ht,
                G.adj_comm]
            · rw [G'.adj_comm, hMidL_adj_s1_iff hbM haS, G.adj_comm]
          · simp only [toF, dite_eq_right haS, dite_eq_left hbS]
            rcases a.2.resolve_right haS with ⟨i, hai⟩ | haM
            · have ht := hf_adj (Or.inl ⟨i, rfl⟩) (Or.inr (hf_X₁s₁ hbS).2.2.2)
              rw [hTfix i] at ht; rw [← hai, rewireGraph_adj_of_mem_terminalSet hrnt ⟨i, rfl⟩, ht]
            · exact hMidL_adj_s1_iff haM hbS
          · simp only [toF, dite_eq_right haS, dite_eq_right hbS]
            rcases a.2.resolve_right haS with haT | haM
            · exact rewireGraph_adj_of_mem_terminalSet hrnt haT
            rcases b.2.resolve_right hbS with hbT | hbM
            · rw [G'.adj_comm, G.adj_comm]; exact rewireGraph_adj_of_mem_terminalSet hrnt hbT
            exact rewireGraph_adj_eq_of_not_active (fun h ↦ hbM.1.2.1 h.2) (fun h ↦ haM.1.2.1 h.2)
              (fun h ↦ hbM.1.2.1 h.2) (fun h ↦ haM.1.2.1 h.2) }
    have hvMidL : v ∈ MidL := ⟨hvM, j₀, hj₀1, by omega, hvj₀⟩
    have hball₁ : nonterminalBallSet G T r v ⊆ U₁ := by
      intro u hu; by_cases huT : u ∈ terminalSet T
      · exact Or.inl (Or.inl huT)
      obtain ⟨j', _, _, hj'lo, hj'hi, huj'⟩ := hball_step le_rfl ⟨by omega, by omega⟩ hvj₀ huT hu
      by_cases hus1 : u ∈ X fs₁
      · exact Or.inr (Or.inr ⟨hus1, huT⟩)
      rcases lt_or_gt_of_ne (fun h : j'.val =
        s₁ ↦ hus1 (by convert huj' using 2; ext; exact h.symm)) with hlt | hgt
      · exact Or.inr (Or.inl ⟨huT, hus1, j', by omega, hlt, huj'⟩)
      · have hus2 : u ∉ X fs₂ := fun h ↦ by
          have := (hsec_only huT ⟨by omega, by omega⟩ huj' h).2; omega
        exact Or.inl (Or.inr ⟨⟨huT, fun h ↦ h.elim hus1 hus2, j', Fin.lt_def.mpr (by omega),
          Fin.lt_def.mpr (by omega), huj'⟩, j', hgt, by omega, huj'⟩)
    refine isRSimilar_of_local_iso hvT (Or.inl (Or.inr hvMidL))
      (fun x hx ↦ Or.inl (Or.inl hx)) (fun x hx ↦ Or.inl (Or.inl hx)) iso
      (fun i ↦ by
        change (if h : T i ∈ Swap₁ then _ else _ : U₂).val = T i
        rw [dite_eq_right fun h ↦ h.elim (fun hx ↦ hx.1 ⟨i, rfl⟩) (fun hb ↦ hb.2 ⟨i, rfl⟩)])
      (by
        change (if h : v ∈ Swap₁ then _ else _ : U₂).val = v
        rw [dite_eq_right fun h ↦ Set.disjoint_left.mp hdisj_MS₁ hvMidL h])
      hball₁ fun m hmr y z hy hyT hzT ⟨w₀, hw₀l, hw₀s⟩ hadj ↦ ?_
    have hmL : m * Δ + Δ ≤ L := by
      have : (m + 1) * Δ ≤ r * Δ := Nat.mul_le_mul_right Δ (Nat.succ_le_of_lt hmr); linarith
    rcases hy with (hyT' | hyML) | hyS₂
    · exact absurd hyT' hyT
    · have hnotS₂ : y ∉ Swap₂ := fun h ↦ Set.disjoint_left.mp hdisj_MS₂ hyML h
      have hsymm_y : (iso.symm ⟨y, Or.inl (Or.inr hyML)⟩).val = y := by
        change (invF _).val = _; simp only [invF, hnotS₂, ↓reduceDIte]
      obtain ⟨j', _, _, _, hj'hi, hyj'⟩ := hball_step hmr.le ⟨by omega, by omega⟩ hvj₀ hyT
          (Or.inr ⟨w₀.copy rfl hsymm_y, by simpa using hw₀l,
            (isNonterminalInternalWalk_iff_forall_support hvT hyT _).mpr
              fun x hx ↦ hw₀s x (by simpa using hx)⟩)
      rcases nonterminal_mem_regions hPD hs_lt hzT with hzL | hz1 | hzM | hz2 | hzR
      · have hG := (rewireGraph_adj_eq_of_not_active
          (fun h ↦ h.2.elim hzL.2.1 (rewireLeftSet_notMem_ge hPD hs_lt.le hzL))
          (fun h ↦ hyML.1.2.1 h.2)
          (fun h ↦ h.2.elim hzL.2.1 (rewireLeftSet_notMem_ge hPD hs_lt.le hzL))
          (fun h ↦ hyML.1.2.1 h.2)).mp hadj
        have ⟨_, _, jz, hjz1, hjz⟩ := hzL
        exact absurd hG.symm (not_adj_of_separated_by_bag hPD hjz1
          (rewireMidSet_bounds hPD hyML.1 hyj').1 hjz hzL.2.1 hyj' fun h ↦ hyML.1.2.1 (Or.inl h))
      · exact absurd hadj (rewireGraph_adj_mid_s1 hPD hdisj_s12 hyML.1 hz1)
      · have hG := (rewireGraph_adj_eq_of_not_active (fun h ↦ hzM.2.1 h.2)
          (fun h ↦ hyML.1.2.1 h.2) (fun h ↦ hzM.2.1 h.2) (fun h ↦ hyML.1.2.1 h.2)).mp hadj
        have ⟨c, hyc, hzc⟩ := hPD.exists_bag_of_adj hG
        have hc_hi := (hsec_only hyT ⟨by omega, by omega⟩ hyj' hyc).2
        have hc_gt := (rewireMidSet_bounds hPD hzM hzc).1
        exact Or.inl (Or.inr ⟨hzM, c, hc_gt, by omega, hzc⟩)
      · exact Or.inr (Or.inr hz2)
      · have hG := (rewireGraph_adj_eq_of_not_active
          (fun h ↦ h.2.elim (rewireRightSet_notMem_le hPD hs_lt.le hzR) hzR.2.1)
          (fun h ↦ hyML.1.2.1 h.2)
          (fun h ↦ h.2.elim (rewireRightSet_notMem_le hPD hs_lt.le hzR) hzR.2.1)
          (fun h ↦ hyML.1.2.1 h.2)).mp hadj
        have ⟨_, _, jz, hjz2, hjz⟩ := hzR; exact absurd hG (not_adj_of_separated_by_bag hPD
          (rewireMidSet_bounds hPD hyML.1 hyj').2 hjz2 hyj'
          (fun h ↦ hyML.1.2.1 (Or.inr h)) hjz hzR.2.1)
    · have hgy : gStar y ∈ Swap₁ := (hg_Y₂s₂ hyS₂).1
      have hsymm_y : (iso.symm ⟨y, Or.inr hyS₂⟩).val = gStar y := by
        change (invF _).val = _; simp only [invF, hyS₂, ↓reduceDIte]
      obtain ⟨j', _, _, hj'lo, _, hgyj'⟩ := hball_step hmr.le ⟨by omega, by omega⟩ hvj₀
          (hgy.elim (fun h ↦ h.1) (fun h ↦ h.2))
          (Or.inr ⟨w₀.copy rfl hsymm_y, by simpa using hw₀l,
            (isNonterminalInternalWalk_iff_forall_support hvT (hgy.elim (fun h ↦ h.1) (fun h ↦
              h.2)) _).mpr fun x hx ↦ hw₀s x (by simpa using hx)⟩)
      rcases hyS₂ with hyY₂ | hy2
      · have hj'_lt : j'.val < s₁ := by
          have hgx : gStar y ∈ X₁ := hgy.resolve_right fun hb ↦
            hyY₂.2.1 ((hg_Y₂s₂ (Or.inl hyY₂)).2 ▸ (hf_X₁s₁ (Or.inr hb)).2.2.1.mp hb).1
          exact lt_of_not_ge fun hle ↦
            rewireLeftSet_notMem_ge hPD (by rw [Fin.le_def]; omega) (hX₁_left hgx) hgyj'
        let d := j'.val - (s₁ - L)
        have hy_d : y ∈ X ⟨s₂ - L + d, by omega⟩ := by
          have hm := (hf_bag (u := gStar y) (d := d) (by omega)
            (by convert hgyj' using 2; ext; dsimp [d]; omega)).1
          exact Set.mem_of_eq_of_mem (hg_Y₂s₂ (Or.inl hyY₂)).2.symm hm
        have hyM : y ∈ rewireMidSet T X fs₁ fs₂ := hY₂_mid hyY₂
        rcases nonterminal_mem_regions hPD hs_lt hzT with hzL | hz1 | hzM | hz2 | hzR
        · have hG := (rewireGraph_adj_eq_of_not_active
            (fun h ↦ h.2.elim hzL.2.1 (rewireLeftSet_notMem_ge hPD hs_lt.le hzL))
            (fun h ↦ hyM.2.1 h.2)
            (fun h ↦ h.2.elim hzL.2.1 (rewireLeftSet_notMem_ge hPD hs_lt.le hzL))
            (fun h ↦ hyM.2.1 h.2)).mp hadj
          have ⟨_, _, jz, hjz1, hjz⟩ := hzL
          exact absurd hG.symm (not_adj_of_separated_by_bag hPD hjz1
            (rewireMidSet_bounds hPD hyM hy_d).1 hjz hzL.2.1 hy_d fun h ↦ hyM.2.1 (Or.inl h))
        · exact absurd hadj (rewireGraph_adj_mid_s1 hPD hdisj_s12 hyM hz1)
        · have hG := (rewireGraph_adj_eq_of_not_active (fun h ↦ hzM.2.1 h.2) (fun h ↦ hyM.2.1 h.2)
            (fun h ↦ hzM.2.1 h.2) (fun h ↦ hyM.2.1 h.2)).mp hadj
          have ⟨c, hyc, hzc⟩ := hPD.exists_bag_of_adj hG
          have hc_lo := (hsec_only hyT ⟨by dsimp; omega, by dsimp; omega⟩ hy_d hyc).1
          dsimp only [d] at hc_lo; have hc_lt := (rewireMidSet_bounds hPD hzM hzc).2
          exact Or.inr (Or.inl ⟨hzT, fun h ↦ hzM.2.1 (Or.inr h), c, by omega, hc_lt, hzc⟩)
        · exact Or.inr (Or.inr hz2)
        · have hG := (rewireGraph_adj_eq_of_not_active
            (fun h ↦ h.2.elim (rewireRightSet_notMem_le hPD hs_lt.le hzR) hzR.2.1)
            (fun h ↦ hyM.2.1 h.2)
            (fun h ↦ h.2.elim (rewireRightSet_notMem_le hPD hs_lt.le hzR) hzR.2.1)
            (fun h ↦ hyM.2.1 h.2)).mp hadj
          have ⟨_, _, jz, hjz2, hjz⟩ := hzR
          exact absurd hG (not_adj_of_separated_by_bag hPD (rewireMidSet_bounds hPD hyM hy_d).2
            hjz2 hy_d (fun h ↦ hyM.2.1 (Or.inr h)) hjz hzR.2.1)
      · rcases nonterminal_mem_regions hPD hs_lt hzT with hzL | hz1 | hzM | hz2 | hzR
        · have hyMR : y ∉ rewireMidSet T X fs₁ fs₂ ∧ y ∉ rewireRightSet T X fs₂ :=
            ⟨fun h ↦ h.2.1 (Or.inr hy2.1), fun h ↦ h.2.1 hy2.1⟩
          have hzMR : z ∉ rewireMidSet T X fs₁ fs₂ ∧ z ∉ rewireRightSet T X fs₂ :=
            ⟨fun ⟨_, _, j, hj1, _, hj⟩ ↦ rewireLeftSet_notMem_ge hPD hj1.le hzL hj,
             fun ⟨_, _, j, hj2, hj⟩ ↦ rewireLeftSet_notMem_ge hPD (hs_lt.trans hj2).le hzL hj⟩
          have hG := (rewireGraph_adj_eq_of_not_active (fun h ↦ hyMR.1 h.1) (fun h ↦ hzMR.1 h.1)
            (fun h ↦ hyMR.2 h.1) (fun h ↦ hzMR.2 h.1)).mp hadj
          have ⟨_, _, jz, hjz1, hjz⟩ := hzL
          exact absurd hG.symm (not_adj_of_separated_by_bag hPD hjz1 hs_lt hjz hzL.2.1 hy2.1
            fun h ↦ Set.disjoint_left.mp hdisj_s12 ⟨h, hy2.2⟩ hy2)
        · have hyMR : y ∉ rewireMidSet T X fs₁ fs₂ ∧ y ∉ rewireRightSet T X fs₂ :=
            ⟨fun h ↦ h.2.1 (Or.inr hy2.1), fun h ↦ h.2.1 hy2.1⟩
          have hzMR : z ∉ rewireMidSet T X fs₁ fs₂ ∧ z ∉ rewireRightSet T X fs₂ :=
            ⟨fun h ↦ h.2.1 (Or.inl hz1.1), fun h ↦ rewireRightSet_notMem_le hPD hs_lt.le h hz1.1⟩
          have hG := (rewireGraph_adj_eq_of_not_active (fun h ↦ hyMR.1 h.1) (fun h ↦ hzMR.1 h.1)
            (fun h ↦ hyMR.2 h.1) (fun h ↦ hzMR.2 h.1)).mp hadj
          have ⟨c, hyc, hzc⟩ := hPD.exists_bag_of_adj hG
          have := (hsec_only hy2.2 ⟨by omega, by omega⟩ hy2.1 hyc).1
          have := (hsec_only hz1.2 ⟨by omega, by omega⟩ hz1.1 hzc).2; omega
        · rcases (rewireGraph_adj_mid_s2 hPD hs_lt hdisj_s12 hzM hy2).mp hadj.symm with
            hGzy | ⟨w, hw1, _, hGzw⟩
          · have ⟨c, hzc, hyc⟩ := hPD.exists_bag_of_adj hGzy
            have hc_lo := (hsec_only hy2.2 ⟨by omega, by omega⟩ hy2.1 hyc).1
            exact Or.inr (Or.inl ⟨hzT, fun h ↦ hzM.2.1 (Or.inr h), c, by omega,
              (rewireMidSet_bounds hPD hzM hzc).2, hzc⟩)
          · have ⟨c, hzc, hwc⟩ := hPD.exists_bag_of_adj hGzw
            have hc_hi := (hsec_only hw1.2 ⟨by omega, by omega⟩ hw1.1 hwc).2
            exact Or.inl (Or.inr ⟨hzM, c, (rewireMidSet_bounds hPD hzM hzc).1, by omega, hzc⟩)
        · exact Or.inr (Or.inr hz2)
        · exact absurd hadj.symm (rewireGraph_adj_right_s2 hPD hs_lt hdisj_s12 hzR hy2)
  · -- Case 3: Deep middle `j₀ ∈ [s₁ + 2L + 1, s₂ - 2L - 1]`; `B_r^G(v) = B_r^{G'}(v)` via `id`.
    have ⟨hvM, j₀, hj₀1, hj₀2, hvj₀⟩ := hCase3
    let Deep : Set V := terminalSet T ∪ {u | u ∈ rewireMidSet T X fs₁ fs₂ ∧
      ∃ j : Fin ℓ, s₁ + L < j.val ∧ j.val + L < s₂ ∧ u ∈ X j}
    let iso : G.induce Deep ≃g G'.induce Deep :=
      { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
        map_rel_iff' := fun {a b} ↦ by
          rcases a.2 with haT | haD
          · exact rewireGraph_adj_of_mem_terminalSet hrnt haT
          rcases b.2 with hbT | hbD
          · change G'.Adj a.val b.val ↔ G.Adj a.val b.val
            rw [G'.adj_comm, G.adj_comm]; exact rewireGraph_adj_of_mem_terminalSet hrnt hbT
          exact rewireGraph_adj_eq_of_not_active (fun h ↦ hbD.1.2.1 h.2) (fun h ↦ haD.1.2.1 h.2)
            (fun h ↦ hbD.1.2.1 h.2) (fun h ↦ haD.1.2.1 h.2) }
    have hvD : v ∈ Deep := Or.inr ⟨hvM, j₀, by omega, by omega, hvj₀⟩
    have hball₁ : nonterminalBallSet G T r v ⊆ Deep := by
      intro u hu; by_cases huT : u ∈ terminalSet T
      · exact Or.inl huT
      obtain ⟨j', _, _, hj'lo, hj'hi, huj'⟩ := hball_step le_rfl ⟨by omega, by omega⟩ hvj₀ huT hu
      have hus1 : u ∉ X fs₁ := fun h ↦ by
        have := (hsec_only huT ⟨by omega, by omega⟩ huj' h).1; omega
      have hus2 : u ∉ X fs₂ := fun h ↦ by
        have := (hsec_only huT ⟨by omega, by omega⟩ huj' h).2; omega
      exact Or.inr ⟨⟨huT, fun h ↦ h.elim hus1 hus2, j', Fin.lt_def.mpr (by omega),
        Fin.lt_def.mpr (by omega), huj'⟩, j', by omega, by omega, huj'⟩
    refine isRSimilar_of_local_iso hvT hvD Set.subset_union_left Set.subset_union_left
      iso (fun _ ↦ rfl) rfl hball₁ fun m hmr y z hy hyT hzT ⟨w₀, hw₀l, hw₀s⟩ hadj ↦ ?_
    have hyM := (hy.resolve_left hyT).1
    have hmL : m * Δ + Δ ≤ L := by
      have : (m + 1) * Δ ≤ r * Δ := Nat.mul_le_mul_right Δ (Nat.succ_le_of_lt hmr); linarith
    obtain ⟨j', _, _, hj'lo, hj'hi, hyj'⟩ := hball_step hmr.le ⟨by omega, by omega⟩ hvj₀ hyT
        ((mem_nonterminalBallSet_of_notMem hvT).mpr (Or.inr ⟨w₀, hw₀l, hw₀s⟩))
    rcases nonterminal_mem_regions hPD hs_lt hzT with hzL | hz1 | hzM | hz2 | hzR
    · have hG := (rewireGraph_adj_eq_of_not_active
        (fun h ↦ h.2.elim hzL.2.1 (rewireLeftSet_notMem_ge hPD hs_lt.le hzL)) (fun h ↦ hyM.2.1 h.2)
        (fun h ↦ h.2.elim hzL.2.1 (rewireLeftSet_notMem_ge hPD hs_lt.le hzL))
        (fun h ↦ hyM.2.1 h.2)).mp hadj
      have ⟨_, _, jz, hjz1, hjz⟩ := hzL; exact absurd hG.symm (not_adj_of_separated_by_bag hPD hjz1
        (rewireMidSet_bounds hPD hyM hyj').1 hjz hzL.2.1 hyj' fun h ↦ hyM.2.1 (Or.inl h))
    · exact absurd hadj (rewireGraph_adj_mid_s1 hPD hdisj_s12 hyM hz1)
    · have hG := (rewireGraph_adj_eq_of_not_active (fun h ↦ hzM.2.1 h.2) (fun h ↦ hyM.2.1 h.2)
        (fun h ↦ hzM.2.1 h.2) (fun h ↦ hyM.2.1 h.2)).mp hadj
      have ⟨c, hyc, hzc⟩ := hPD.exists_bag_of_adj hG
      have hsp := hsec_only hyT ⟨by omega, by omega⟩ hyj' hyc
      exact Or.inr ⟨hzM, c, by omega, by omega, hzc⟩
    · rcases (rewireGraph_adj_mid_s2 hPD hs_lt hdisj_s12 hyM hz2).mp hadj with
        hGyz | ⟨w, hw1, _, hGyw⟩
      · have ⟨c, hyc, hzc⟩ := hPD.exists_bag_of_adj hGyz
        have := (hsec_only hyT ⟨by omega, by omega⟩ hyj' hyc).2
        have := (hsec_only hz2.2 ⟨by omega, by omega⟩ hz2.1 hzc).1; omega
      · have ⟨c, hyc, hwc⟩ := hPD.exists_bag_of_adj hGyw
        have := (hsec_only hyT ⟨by omega, by omega⟩ hyj' hyc).1
        have := (hsec_only hw1.2 ⟨by omega, by omega⟩ hw1.1 hwc).2; omega
    · have hG := (rewireGraph_adj_eq_of_not_active
        (fun h ↦ h.2.elim (rewireRightSet_notMem_le hPD hs_lt.le hzR) hzR.2.1)
        (fun h ↦ hyM.2.1 h.2)
        (fun h ↦ h.2.elim (rewireRightSet_notMem_le hPD hs_lt.le hzR) hzR.2.1)
        (fun h ↦ hyM.2.1 h.2)).mp hadj
      have ⟨_, _, jz, hjz2, hjz⟩ := hzR
      exact absurd hG (not_adj_of_separated_by_bag hPD (rewireMidSet_bounds hPD hyM hyj').2
        hjz2 hyj' (fun h ↦ hyM.2.1 (Or.inr h)) hjz hzR.2.1)
  · exact rewireLocality_rightCases hR ha₄ fs₁.isLt fs₂.isLt hs₁_lo hs₂_hi hgap hr_pos hΔ_pos
      hs_lt hrnt hdisj_s12 hsec_only c₃ c₄ hc₃_s1 hc₄_s2 hvT hv_sec hball_step fStar gStar hTfix
      (fun hd _ _ ↦ hf_bag hd) (fun hd _ _ ↦ hg_bag hd) hf_adj hX₁_left hY₁_mid hY₂_mid hZ₁_right
      hf_Y₁ hg_Z₁ hf_X₁s₁ hg_Y₂s₂ hadj_s2_Y₁ hadj_s1_Y₁ (Or.inl hCase4)
  · exact rewireLocality_rightCases hR ha₄ fs₁.isLt fs₂.isLt hs₁_lo hs₂_hi hgap hr_pos hΔ_pos
      hs_lt hrnt hdisj_s12 hsec_only c₃ c₄ hc₃_s1 hc₄_s2 hvT hv_sec hball_step fStar gStar hTfix
      (fun hd _ _ ↦ hf_bag hd) (fun hd _ _ ↦ hg_bag hd) hf_adj hX₁_left hY₁_mid hY₂_mid hZ₁_right
      hf_Y₁ hg_Z₁ hf_X₁s₁ hg_Y₂s₂ hadj_s2_Y₁ hadj_s1_Y₁ (Or.inr hCase5)
end RewireLocality
end Papers.arxiv_2210_09899
