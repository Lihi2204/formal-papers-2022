module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Agata Ciabattoni, Timo Lang, Revantha
   Ramanayake, "A theory of cut-restriction: first steps", arXiv:2203.01600,
   https://arxiv.org/abs/2203.01600. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_01600.S5Box

import Mathlib.Data.Finset.Basic

/-!
# Cut-Restriction and the Analytic Cut Property for `S5` (Section 4.1)

This module formalizes the cut-restriction proof of the analytic cut property for the
Ohnishi–Matsumoto sequent calculus `S5` from Section 4.1 (`sec-SF`, lines 1172–1283) of
Ciabattoni, Lang, and Ramanayake (`arXiv:2203.01600`), giving a self-contained cut-restriction
proof of Takano's analytic cut theorem for `S5`:

* `Papers.arxiv_2203_01600.S5.principalCutNeg`, `principalCutAnd`, `principalCutOr`,
  `principalCutImp`, `principalCutBox`: principal cut reductions for all connectives of `S5`.
* `Papers.arxiv_2203_01600.S5.single_nonanalytic_cut_elim` and
  `Papers.arxiv_2203_01600.S5.cut_restriction`: elimination of a single non-analytic cut at the
  root of an `S5` derivation.
* `Papers.arxiv_2203_01600.S5.analytic_cut_property` and
  `Papers.arxiv_2203_01600.S5.hasAnalyticCutProperty`: every provable `S5` sequent admits a
  locally analytic derivation.
* `Papers.arxiv_2203_01600.S5.subformula_property`: every provable `S5` sequent admits a
  derivation with the subformula property.
-/

public section

namespace Papers.arxiv_2203_01600

namespace S5

universe u

variable {α : Type u}

/-! ### Principal cut reductions for `S5` (Section 4.1, line 1197) -/

/-- Principal cut reduction for `¬` in `S5`. -/
def principalCutNeg {Γ Δ : Multiset (Formula α)} {A : Formula α}
    (d₁ : Proof (A ::ₘ Γ) Δ) (d₂ : Proof Γ (A ::ₘ Δ)) : Proof Γ Δ :=
  Proof.cut A d₂ d₁

/-- Principal cut reduction for `∧` in `S5`. -/
def principalCutAnd {Γ Δ : Multiset (Formula α)} {A B : Formula α}
    (d₁ : Proof Γ (A ::ₘ Δ)) (d₂ : Proof Γ (B ::ₘ Δ)) (d₃ : Proof (A ::ₘ B ::ₘ Γ) Δ) :
    Proof Γ Δ :=
  Proof.cut B d₂ (Proof.cut A (d₁.wConsLeft B) d₃)

/-- Principal cut reduction for `∨` in `S5`. -/
def principalCutOr {Γ Δ : Multiset (Formula α)} {A B : Formula α}
    (d₁ : Proof Γ (A ::ₘ B ::ₘ Δ)) (d₂ : Proof (A ::ₘ Γ) Δ) (d₃ : Proof (B ::ₘ Γ) Δ) :
    Proof Γ Δ :=
  Proof.cut B (Proof.cut A d₁ (d₂.wConsRight B)) d₃

/-- Principal cut reduction for classical `⊃` in `S5`. -/
def principalCutImp {Γ Δ : Multiset (Formula α)} {A B : Formula α}
    (d₁ : Proof (A ::ₘ Γ) (B ::ₘ Δ)) (d₂ : Proof Γ (A ::ₘ Δ)) (d₃ : Proof (B ::ₘ Γ) Δ) :
    Proof Γ Δ :=
  Proof.cut B (Proof.cut A ((d₂.wConsRight B).cast rfl (Multiset.cons_swap B A Δ)) d₁) d₃

/-- Principal cut reduction for `□` (`5` against `T`) in `S5`. -/
def principalCutBox {Γ Θ : Multiset (Formula α)} {A : Formula α}
    (d₁ : Proof (Γ.map Formula.box) (A ::ₘ Θ.map Formula.box))
    (d₂ : Proof (A ::ₘ Γ.map Formula.box) (Θ.map Formula.box)) :
    Proof (Γ.map Formula.box) (Θ.map Formula.box) :=
  Proof.cut A d₁ d₂

/-! ### Multiset repetition helper and cut-rank induction -/

private theorem elim_nonanalytic_lt {n : ℕ}
    (ih : ∀ m < n, ∀ {Γ Δ : Multiset (Formula α)} (C : Formula α), C.size = m →
      ∀ (d₁ : Proof Γ (C ::ₘ Δ)) (d₂ : Proof (C ::ₘ Γ) Δ),
        d₁.IsLocallyAnalytic → d₂.IsLocallyAnalytic →
        ∃ d : Proof Γ Δ, d.IsLocallyAnalytic)
    {Γ Δ : Multiset (Formula α)} (d : Proof Γ Δ) (hd : d.AllNonAnalyticLt n) :
    ∃ d' : Proof Γ Δ, d'.IsLocallyAnalytic := by
  induction d with
  | init p => exact ⟨.init p, Proof.isLocallyAnalytic_init p⟩
  | topR => exact ⟨.topR, Proof.isLocallyAnalytic_topR⟩
  | botL => exact ⟨.botL, Proof.isLocallyAnalytic_botL⟩
  | cut A _ _ ih₁ ih₂ =>
    rw [Proof.allNonAnalyticLt_cut_iff] at hd
    obtain ⟨q₁, hq₁⟩ := ih₁ hd.2.1
    obtain ⟨q₂, hq₂⟩ := ih₂ hd.2.2
    rcases hd.1 with hanal | hlt
    · exact ⟨.cut A q₁ q₂,
        (Proof.isLocallyAnalytic_cut_iff A q₁ q₂).mpr ⟨hanal, hq₁, hq₂⟩⟩
    · exact ih A.size hlt A rfl q₁ q₂ hq₁ hq₂
  | w Φ Ψ _ ih₀ =>
    rw [Proof.allNonAnalyticLt_w] at hd
    obtain ⟨q, hq⟩ := ih₀ hd
    exact ⟨.w Φ Ψ q, (Proof.isLocallyAnalytic_w Φ Ψ q).mpr hq⟩
  | contr _ ih₀ =>
    rw [Proof.allNonAnalyticLt_contr] at hd
    obtain ⟨q, hq⟩ := ih₀ hd
    exact ⟨.contr q, (Proof.isLocallyAnalytic_contr q).mpr hq⟩
  | negL _ ih₀ =>
    rw [Proof.allNonAnalyticLt_negL] at hd
    obtain ⟨q, hq⟩ := ih₀ hd
    exact ⟨.negL q, (Proof.isLocallyAnalytic_negL q).mpr hq⟩
  | negR _ ih₀ =>
    rw [Proof.allNonAnalyticLt_negR] at hd
    obtain ⟨q, hq⟩ := ih₀ hd
    exact ⟨.negR q, (Proof.isLocallyAnalytic_negR q).mpr hq⟩
  | andL _ ih₀ =>
    rw [Proof.allNonAnalyticLt_andL] at hd
    obtain ⟨q, hq⟩ := ih₀ hd
    exact ⟨.andL q, (Proof.isLocallyAnalytic_andL q).mpr hq⟩
  | andR _ _ ih₁ ih₂ =>
    rw [Proof.allNonAnalyticLt_andR] at hd
    obtain ⟨q₁, hq₁⟩ := ih₁ hd.1
    obtain ⟨q₂, hq₂⟩ := ih₂ hd.2
    exact ⟨.andR q₁ q₂, (Proof.isLocallyAnalytic_andR q₁ q₂).mpr ⟨hq₁, hq₂⟩⟩
  | orL _ _ ih₁ ih₂ =>
    rw [Proof.allNonAnalyticLt_orL] at hd
    obtain ⟨q₁, hq₁⟩ := ih₁ hd.1
    obtain ⟨q₂, hq₂⟩ := ih₂ hd.2
    exact ⟨.orL q₁ q₂, (Proof.isLocallyAnalytic_orL q₁ q₂).mpr ⟨hq₁, hq₂⟩⟩
  | orR _ ih₀ =>
    rw [Proof.allNonAnalyticLt_orR] at hd
    obtain ⟨q, hq⟩ := ih₀ hd
    exact ⟨.orR q, (Proof.isLocallyAnalytic_orR q).mpr hq⟩
  | impL _ _ ih₁ ih₂ =>
    rw [Proof.allNonAnalyticLt_impL] at hd
    obtain ⟨q₁, hq₁⟩ := ih₁ hd.1
    obtain ⟨q₂, hq₂⟩ := ih₂ hd.2
    exact ⟨.impL q₁ q₂, (Proof.isLocallyAnalytic_impL q₁ q₂).mpr ⟨hq₁, hq₂⟩⟩
  | impR _ ih₀ =>
    rw [Proof.allNonAnalyticLt_impR] at hd
    obtain ⟨q, hq⟩ := ih₀ hd
    exact ⟨.impR q, (Proof.isLocallyAnalytic_impR q).mpr hq⟩
  | boxL _ ih₀ =>
    rw [Proof.allNonAnalyticLt_boxL] at hd
    obtain ⟨q, hq⟩ := ih₀ hd
    exact ⟨.boxL q, (Proof.isLocallyAnalytic_boxL q).mpr hq⟩
  | boxR _ ih₀ =>
    rw [Proof.allNonAnalyticLt_boxR] at hd
    obtain ⟨q, hq⟩ := ih₀ hd
    exact ⟨.boxR q, (Proof.isLocallyAnalytic_boxR q).mpr hq⟩


private theorem exists_subformulaFinset (M : Multiset (Formula α)) :
    ∃ T : Finset (Formula α), ∀ F, F ∈ T ↔ ∃ B ∈ M, F.IsSubformula B := by
  classical
  induction M using Multiset.induction_on with
  | empty =>
    refine ⟨∅, fun F ↦ ?_⟩
    simp only [Finset.notMem_empty, Multiset.notMem_zero, false_and, exists_false]
  | cons B M ih =>
    obtain ⟨T, hT⟩ := ih
    refine ⟨B.subformulas ∪ T, fun F ↦ ?_⟩
    simp only [Finset.mem_union, Formula.mem_subformulas_iff, hT, Multiset.mem_cons]
    constructor
    · rintro (h | ⟨C, hC, hFC⟩)
      · exact ⟨B, Or.inl rfl, h⟩
      · exact ⟨C, Or.inr hC, hFC⟩
    · rintro ⟨C, rfl | hC, hFC⟩
      · exact Or.inl hFC
      · exact Or.inr ⟨C, hC, hFC⟩

private theorem cutFinset {A : Formula α}
    (ih : ∀ m < (Formula.box A).size, ∀ {Γ Δ : Multiset (Formula α)} (C : Formula α),
      C.size = m → ∀ (d₁ : Proof Γ (C ::ₘ Δ)) (d₂ : Proof (C ::ₘ Γ) Δ),
        d₁.IsLocallyAnalytic → d₂.IsLocallyAnalytic →
        ∃ d : Proof Γ Δ, d.IsLocallyAnalytic)
    {Γ Δ : Multiset (Formula α)} (T : Finset (Formula α))
    (hT : ∀ F ∈ T, F.IsBox ∧ F ≠ .box A ∧
      ((Sequent.mk Γ Δ).HasSubformula F ∨ F.IsSubformula (.box A)))
    (hbase : ∀ L R : Multiset (Formula α), Formula.AllBox L → Formula.AllBox R →
      (∀ F ∈ T, F ∈ L ∨ F ∈ R) →
      ∃ q : Proof (Γ + L) (Δ + R), q.IsLocallyAnalytic) :
    ∃ q : Proof Γ Δ, q.IsLocallyAnalytic := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    obtain ⟨q, hq⟩ := hbase 0 0
      (Formula.allBox_iff.mpr fun _ h ↦ (Multiset.notMem_zero _ h).elim)
      (Formula.allBox_iff.mpr fun _ h ↦ (Multiset.notMem_zero _ h).elim)
      (fun _ h ↦ (Finset.notMem_empty _ h).elim)
    refine ⟨q.cast (Multiset.add_zero Γ) (Multiset.add_zero Δ), ?_⟩
    rw [Proof.isLocallyAnalytic_cast]; exact hq
  | @insert F T' hFT' ihT =>
    apply ihT (fun G hG ↦ hT G (Finset.mem_insert_of_mem hG))
    intro L R hL hR hcov
    rcases hT F (Finset.mem_insert_self F T') with ⟨hFbox, hFne, hFsub⟩
    have hL' : Formula.AllBox (F ::ₘ L) := Formula.allBox_iff.mpr fun G hG ↦ by
      rcases Multiset.mem_cons.mp hG with rfl | hG'
      · exact hFbox
      · exact Formula.allBox_iff.mp hL G hG'
    have hR' : Formula.AllBox (F ::ₘ R) := Formula.allBox_iff.mpr fun G hG ↦ by
      rcases Multiset.mem_cons.mp hG with rfl | hG'
      · exact hFbox
      · exact Formula.allBox_iff.mp hR G hG'
    obtain ⟨q₁, hq₁⟩ := hbase L (F ::ₘ R) hL hR' (fun G hG ↦ by
      rcases Finset.mem_insert.mp hG with rfl | hG'
      · exact Or.inr (Multiset.mem_cons_self _ R)
      · rcases hcov G hG' with hGL | hGR
        · exact Or.inl hGL
        · exact Or.inr (Multiset.mem_cons_of_mem hGR))
    obtain ⟨q₂, hq₂⟩ := hbase (F ::ₘ L) R hL' hR (fun G hG ↦ by
      rcases Finset.mem_insert.mp hG with rfl | hG'
      · exact Or.inl (Multiset.mem_cons_self _ L)
      · rcases hcov G hG' with hGL | hGR
        · exact Or.inl (Multiset.mem_cons_of_mem hGL)
        · exact Or.inr hGR)
    let q₁' : Proof (Γ + L) (F ::ₘ (Δ + R)) := q₁.cast rfl (Multiset.add_cons F Δ R)
    let q₂' : Proof (F ::ₘ (Γ + L)) (Δ + R) := q₂.cast (Multiset.add_cons F Γ L) rfl
    have hq₁' : q₁'.IsLocallyAnalytic := by
      dsimp only [q₁']; rw [Proof.isLocallyAnalytic_cast]; exact hq₁
    have hq₂' : q₂'.IsLocallyAnalytic := by
      dsimp only [q₂']; rw [Proof.isLocallyAnalytic_cast]; exact hq₂
    rcases hFsub with hsF | hFA
    · refine ⟨Proof.cut F q₁' q₂', ?_⟩
      rw [Proof.isLocallyAnalytic_cut_iff]
      exact ⟨isAnalyticCut_iff.mpr (Sequent.HasSubformula.mono (Multiset.le_add_right Γ L)
        (Multiset.le_add_right Δ R) hsF), hq₁', hq₂'⟩
    · exact ih F.size (Formula.IsProperSubformula.size_lt
        (Formula.isProperSubformula_iff.mpr ⟨hFA, hFne⟩)) F rfl q₁' q₂' hq₁' hq₂'

private theorem cut_elim_box {A : Formula α}
    (ih : ∀ m < (Formula.box A).size, ∀ {Γ Δ : Multiset (Formula α)} (C : Formula α),
      C.size = m → ∀ (d₁ : Proof Γ (C ::ₘ Δ)) (d₂ : Proof (C ::ₘ Γ) Δ),
        d₁.IsLocallyAnalytic → d₂.IsLocallyAnalytic →
        ∃ d : Proof Γ Δ, d.IsLocallyAnalytic)
    {Γ Δ : Multiset (Formula α)}
    (d₁ : Proof Γ (Formula.box A ::ₘ Δ)) (d₂ : Proof (Formula.box A ::ₘ Γ) Δ)
    (hla₁ : d₁.IsLocallyAnalytic) (hla₂ : d₂.IsLocallyAnalytic)
    (hno : ¬ IsAnalyticCut (.box A) Γ Δ) :
    ∃ d : Proof Γ Δ, d.IsLocallyAnalytic := by
  classical
  obtain ⟨TΓ, hTΓ⟩ := exists_subformulaFinset Γ
  obtain ⟨TΔ, hTΔ⟩ := exists_subformulaFinset Δ
  let T : Finset (Formula α) :=
    (TΓ ∪ TΔ ∪ (Formula.box A).subformulas).filter (fun F ↦ F.IsBox ∧ F ≠ .box A)
  have hTmem : ∀ F, F ∈ T ↔ F.IsBox ∧ F ≠ .box A ∧
      ((Sequent.mk Γ Δ).HasSubformula F ∨ F.IsSubformula (.box A)) := by
    intro F
    simp only [T, Finset.mem_filter, Finset.mem_union, hTΓ, hTΔ, Formula.mem_subformulas_iff,
      Sequent.hasSubformula_iff]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h3, h1⟩, fun ⟨h2, h3, h1⟩ ↦ ⟨h1, h2, h3⟩⟩
  have hnoΓ : ∀ F ∈ Γ, ¬ (Formula.box A).IsSubformula F := fun F hF hsub ↦
    hno (isAnalyticCut_iff.mpr (Sequent.hasSubformula_iff.mpr (Or.inl ⟨F, hF, hsub⟩)))
  have hnoΔ : ∀ F ∈ Δ, ¬ (Formula.box A).IsSubformula F := fun F hF hsub ↦
    hno (isAnalyticCut_iff.mpr (Sequent.hasSubformula_iff.mpr (Or.inr ⟨F, hF, hsub⟩)))
  refine cutFinset ih T (fun F hF ↦ (hTmem F).mp hF) ?_
  intro L R hL hR hcov
  have hcov' : ∀ F : Formula α, F.IsBox → F ≠ .box A →
      ((Sequent.mk Γ Δ).HasSubformula F ∨ F.IsSubformula (.box A)) → F ∈ L ∨ F ∈ R :=
    fun F h1 h2 h3 ↦ hcov F ((hTmem F).mpr ⟨h1, h2, h3⟩)
  have hΩ₁ : Formula.box A ::ₘ Δ = Δ + Multiset.replicate 1 (.box A) := by
    rw [Multiset.replicate_one, Multiset.add_comm, Multiset.singleton_add]
  have hΛ₂ : Formula.box A ::ₘ Γ = Γ + Multiset.replicate 1 (.box A) := by
    rw [Multiset.replicate_one, Multiset.add_comm, Multiset.singleton_add]
  rcases transformLeftBox hL hR hcov' d₁ hla₁ hΩ₁
      (fun F hF ↦ Or.inl (Sequent.hasSubformula_of_mem_lhs hF))
      (fun F hF ↦ Or.inl (Sequent.hasSubformula_of_mem_rhs hF))
      (fun _ ↦ ⟨hnoΓ, hnoΔ⟩) with ⟨q, hq⟩ | ⟨pA, hpA⟩
  · exact elim_nonanalytic_lt ih q hq
  · obtain ⟨q, hq⟩ := transformRightBox hL hR pA hpA d₂ hla₂ hΛ₂ (fun _ ↦ ⟨hnoΓ, hnoΔ⟩)
    exact elim_nonanalytic_lt ih q hq

/-! ### Main cut-restriction and analytic cut theorems for `S5` -/

private theorem single_nonanalytic_cut_elim_aux :
    ∀ n : ℕ, ∀ {Γ Δ : Multiset (Formula α)} (C : Formula α), C.size = n →
      ∀ (d₁ : Proof Γ (C ::ₘ Δ)) (d₂ : Proof (C ::ₘ Γ) Δ),
        d₁.IsLocallyAnalytic → d₂.IsLocallyAnalytic →
        ∃ d : Proof Γ Δ, d.IsLocallyAnalytic := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Γ Δ C hCsize d₁ d₂ hla₁ hla₂
    by_cases hanal : IsAnalyticCut C Γ Δ
    · exact ⟨Proof.cut C d₁ d₂,
        (Proof.isLocallyAnalytic_cut_iff C d₁ d₂).mpr ⟨hanal, hla₁, hla₂⟩⟩
    · have hnoΓ : ∀ F ∈ Γ, ¬ C.IsSubformula F := fun F hF hsub ↦
        hanal (isAnalyticCut_iff.mpr (Sequent.hasSubformula_iff.mpr (Or.inl ⟨F, hF, hsub⟩)))
      have hnoΔ : ∀ F ∈ Δ, ¬ C.IsSubformula F := fun F hF hsub ↦
        hanal (isAnalyticCut_iff.mpr (Sequent.hasSubformula_iff.mpr (Or.inr ⟨F, hF, hsub⟩)))
      subst hCsize
      cases C with
      | atom p =>
        classical
        have hne := nonempty_of_proof (Proof.cut (.atom p) d₁ d₂)
        have hx : ∃ x : Formula α, x ∈ Γ ∨ x ∈ Δ := by
          rcases hne with hΓne | hΔne
          · obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hΓne
            exact ⟨x, Or.inl hx⟩
          · obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hΔne
            exact ⟨x, Or.inr hx⟩
        rcases hx with ⟨x, hxmem⟩
        have hΓmap : Γ.map (fun F : Formula α ↦ F.substAtom p x) = Γ := by
          conv_rhs => rw [← Multiset.map_id Γ]
          exact Multiset.map_congr rfl (fun F hF ↦ Formula.substAtom_eq_self (hnoΓ F hF))
        have hΔmap : Δ.map (fun F : Formula α ↦ F.substAtom p x) = Δ := by
          conv_rhs => rw [← Multiset.map_id Δ]
          exact Multiset.map_congr rfl (fun F hF ↦ Formula.substAtom_eq_self (hnoΔ F hF))
        let d₁' : Proof Γ (x ::ₘ Δ) :=
          (d₁.substAtom p x).cast hΓmap
            (show (Formula.atom p ::ₘ Δ).map (fun F : Formula α ↦ F.substAtom p x) = x ::ₘ Δ by
              rw [Multiset.map_cons, Formula.substAtom_atom_self, hΔmap])
        let d₂' : Proof (x ::ₘ Γ) Δ :=
          (d₂.substAtom p x).cast
            (show (Formula.atom p ::ₘ Γ).map (fun F : Formula α ↦ F.substAtom p x) = x ::ₘ Γ by
              rw [Multiset.map_cons, Formula.substAtom_atom_self, hΓmap])
            hΔmap
        have hd₁' : d₁'.IsLocallyAnalytic := by
          dsimp only [d₁']
          rw [Proof.isLocallyAnalytic_cast]; exact Proof.isLocallyAnalytic_substAtom p x hla₁
        have hd₂' : d₂'.IsLocallyAnalytic := by
          dsimp only [d₂']
          rw [Proof.isLocallyAnalytic_cast]; exact Proof.isLocallyAnalytic_substAtom p x hla₂
        have hxanal : IsAnalyticCut x Γ Δ := by
          rw [isAnalyticCut_iff]
          rcases hxmem with hxΓ | hxΔ
          · exact Sequent.hasSubformula_of_mem_lhs hxΓ
          · exact Sequent.hasSubformula_of_mem_rhs hxΔ
        exact ⟨Proof.cut x d₁' d₂',
          (Proof.isLocallyAnalytic_cut_iff x d₁' d₂').mpr ⟨hxanal, hd₁', hd₂'⟩⟩
      | top =>
        have hΛ₂ : Formula.top ::ₘ Γ = Γ + Multiset.replicate 1 .top := by
          rw [Multiset.replicate_one, Multiset.add_comm, Multiset.singleton_add]
        obtain ⟨q, hq⟩ := substAntNonBox NonBoxAntMode.top d₂ hla₂ hΛ₂ (fun _ ↦ ⟨hnoΓ, hnoΔ⟩)
        let q' : Proof Γ Δ :=
          q.cast (by rw [repM_zero_right, Multiset.add_zero])
            (by rw [repM_zero_right, Multiset.add_zero])
        have hq' : q'.AllNonAnalyticLt (Formula.top (α := α)).size := by
          dsimp only [q']; rw [Proof.allNonAnalyticLt_cast]; exact hq
        exact elim_nonanalytic_lt ih q' hq'
      | bot =>
        have hΩ₁ : Formula.bot ::ₘ Δ = Δ + Multiset.replicate 1 .bot := by
          rw [Multiset.replicate_one, Multiset.add_comm, Multiset.singleton_add]
        obtain ⟨q, hq⟩ := substSucNonBox NonBoxSucMode.bot d₁ hla₁ hΩ₁ (fun _ ↦ ⟨hnoΓ, hnoΔ⟩)
        let q' : Proof Γ Δ :=
          q.cast (by rw [repM_zero_right, Multiset.add_zero])
            (by rw [repM_zero_right, Multiset.add_zero])
        have hq' : q'.AllNonAnalyticLt (Formula.bot (α := α)).size := by
          dsimp only [q']; rw [Proof.allNonAnalyticLt_cast]; exact hq
        exact elim_nonanalytic_lt ih q' hq'
      | neg A =>
        have hΩ₁ : Formula.neg A ::ₘ Δ = Δ + Multiset.replicate 1 (.neg A) := by
          rw [Multiset.replicate_one, Multiset.add_comm, Multiset.singleton_add]
        have hΛ₂ : Formula.neg A ::ₘ Γ = Γ + Multiset.replicate 1 (.neg A) := by
          rw [Multiset.replicate_one, Multiset.add_comm, Multiset.singleton_add]
        obtain ⟨q₁, hq₁⟩ := substSucNonBox (NonBoxSucMode.neg A) d₁ hla₁ hΩ₁ (fun _ ↦ ⟨hnoΓ, hnoΔ⟩)
        obtain ⟨q₂, hq₂⟩ := substAntNonBox (NonBoxAntMode.neg A) d₂ hla₂ hΛ₂ (fun _ ↦ ⟨hnoΓ, hnoΔ⟩)
        let p₁ : Proof (A ::ₘ Γ) Δ :=
          q₁.cast (by rw [repM_succ, repM_zero, Multiset.zero_add, Multiset.add_comm,
              Multiset.singleton_add])
            (by rw [repM_zero_right, Multiset.add_zero])
        let p₂ : Proof Γ (A ::ₘ Δ) :=
          q₂.cast (by rw [repM_zero_right, Multiset.add_zero])
            (by rw [repM_succ, repM_zero, Multiset.zero_add, Multiset.add_comm,
              Multiset.singleton_add])
        have hp₁ : p₁.AllNonAnalyticLt (Formula.neg A).size := by
          dsimp only [p₁]; rw [Proof.allNonAnalyticLt_cast]; exact hq₁
        have hp₂ : p₂.AllNonAnalyticLt (Formula.neg A).size := by
          dsimp only [p₂]; rw [Proof.allNonAnalyticLt_cast]; exact hq₂
        exact elim_nonanalytic_lt ih (Proof.cut A p₂ p₁)
          ((Proof.allNonAnalyticLt_cut_iff A p₂ p₁).mpr
            ⟨Or.inr (by simp only [Formula.size_neg]; omega), hp₂, hp₁⟩)
      | and A B =>
        have hΩ₁ : Formula.and A B ::ₘ Δ = Δ + Multiset.replicate 1 (.and A B) := by
          rw [Multiset.replicate_one, Multiset.add_comm, Multiset.singleton_add]
        have hΛ₂ : Formula.and A B ::ₘ Γ = Γ + Multiset.replicate 1 (.and A B) := by
          rw [Multiset.replicate_one, Multiset.add_comm, Multiset.singleton_add]
        obtain ⟨qA, hqA⟩ :=
          substSucNonBox (NonBoxSucMode.andLeft A B) d₁ hla₁ hΩ₁ (fun _ ↦ ⟨hnoΓ, hnoΔ⟩)
        obtain ⟨qB, hqB⟩ :=
          substSucNonBox (NonBoxSucMode.andRight A B) d₁ hla₁ hΩ₁ (fun _ ↦ ⟨hnoΓ, hnoΔ⟩)
        obtain ⟨qAB, hqAB⟩ :=
          substAntNonBox (NonBoxAntMode.and A B) d₂ hla₂ hΛ₂ (fun _ ↦ ⟨hnoΓ, hnoΔ⟩)
        let pA : Proof Γ (A ::ₘ Δ) :=
          qA.cast (by rw [repM_zero_right, Multiset.add_zero])
            (by rw [repM_succ, repM_zero, Multiset.zero_add, Multiset.add_comm,
              Multiset.singleton_add])
        let pB : Proof Γ (B ::ₘ Δ) :=
          qB.cast (by rw [repM_zero_right, Multiset.add_zero])
            (by rw [repM_succ, repM_zero, Multiset.zero_add, Multiset.add_comm,
              Multiset.singleton_add])
        let pAB : Proof (A ::ₘ B ::ₘ Γ) Δ :=
          qAB.cast (by rw [repM_succ, repM_zero, Multiset.zero_add, Multiset.add_comm,
              Multiset.cons_add, Multiset.singleton_add])
            (by rw [repM_zero_right, Multiset.add_zero])
        have hpA : pA.AllNonAnalyticLt (Formula.and A B).size := by
          dsimp only [pA]; rw [Proof.allNonAnalyticLt_cast]; exact hqA
        have hpB : pB.AllNonAnalyticLt (Formula.and A B).size := by
          dsimp only [pB]; rw [Proof.allNonAnalyticLt_cast]; exact hqB
        have hpAB : pAB.AllNonAnalyticLt (Formula.and A B).size := by
          dsimp only [pAB]; rw [Proof.allNonAnalyticLt_cast]; exact hqAB
        have hpAw : (pA.wConsLeft B).AllNonAnalyticLt (Formula.and A B).size :=
          Proof.allNonAnalyticLt_wConsLeft B hpA
        let comb : Proof Γ Δ := principalCutAnd pA pB pAB
        have hcomb : comb.AllNonAnalyticLt (Formula.and A B).size := by
          dsimp only [comb, principalCutAnd]
          rw [Proof.allNonAnalyticLt_cut_iff, Proof.allNonAnalyticLt_cut_iff]
          exact ⟨Or.inr (by simp only [Formula.size_and]; omega), hpB,
            Or.inr (by simp only [Formula.size_and]; omega), hpAw, hpAB⟩
        exact elim_nonanalytic_lt ih comb hcomb
      | or A B =>
        have hΩ₁ : Formula.or A B ::ₘ Δ = Δ + Multiset.replicate 1 (.or A B) := by
          rw [Multiset.replicate_one, Multiset.add_comm, Multiset.singleton_add]
        have hΛ₂ : Formula.or A B ::ₘ Γ = Γ + Multiset.replicate 1 (.or A B) := by
          rw [Multiset.replicate_one, Multiset.add_comm, Multiset.singleton_add]
        obtain ⟨qAB, hqAB⟩ :=
          substSucNonBox (NonBoxSucMode.or A B) d₁ hla₁ hΩ₁ (fun _ ↦ ⟨hnoΓ, hnoΔ⟩)
        obtain ⟨qA, hqA⟩ :=
          substAntNonBox (NonBoxAntMode.orLeft A B) d₂ hla₂ hΛ₂ (fun _ ↦ ⟨hnoΓ, hnoΔ⟩)
        obtain ⟨qB, hqB⟩ :=
          substAntNonBox (NonBoxAntMode.orRight A B) d₂ hla₂ hΛ₂ (fun _ ↦ ⟨hnoΓ, hnoΔ⟩)
        let pAB : Proof Γ (A ::ₘ B ::ₘ Δ) :=
          qAB.cast (by rw [repM_zero_right, Multiset.add_zero])
            (by rw [repM_succ, repM_zero, Multiset.zero_add, Multiset.add_comm,
              Multiset.cons_add, Multiset.singleton_add])
        let pA : Proof (A ::ₘ Γ) Δ :=
          qA.cast (by rw [repM_succ, repM_zero, Multiset.zero_add, Multiset.add_comm,
              Multiset.singleton_add])
            (by rw [repM_zero_right, Multiset.add_zero])
        let pB : Proof (B ::ₘ Γ) Δ :=
          qB.cast (by rw [repM_succ, repM_zero, Multiset.zero_add, Multiset.add_comm,
              Multiset.singleton_add])
            (by rw [repM_zero_right, Multiset.add_zero])
        have hpAB : pAB.AllNonAnalyticLt (Formula.or A B).size := by
          dsimp only [pAB]; rw [Proof.allNonAnalyticLt_cast]; exact hqAB
        have hpA : pA.AllNonAnalyticLt (Formula.or A B).size := by
          dsimp only [pA]; rw [Proof.allNonAnalyticLt_cast]; exact hqA
        have hpB : pB.AllNonAnalyticLt (Formula.or A B).size := by
          dsimp only [pB]; rw [Proof.allNonAnalyticLt_cast]; exact hqB
        have hpAw : (pA.wConsRight B).AllNonAnalyticLt (Formula.or A B).size :=
          Proof.allNonAnalyticLt_wConsRight B hpA
        let comb : Proof Γ Δ := principalCutOr pAB pA pB
        have hcomb : comb.AllNonAnalyticLt (Formula.or A B).size := by
          dsimp only [comb, principalCutOr]
          rw [Proof.allNonAnalyticLt_cut_iff, Proof.allNonAnalyticLt_cut_iff]
          exact ⟨Or.inr (by simp only [Formula.size_or]; omega),
            ⟨Or.inr (by simp only [Formula.size_or]; omega), hpAB, hpAw⟩, hpB⟩
        exact elim_nonanalytic_lt ih comb hcomb
      | imp A B =>
        have hΩ₁ : Formula.imp A B ::ₘ Δ = Δ + Multiset.replicate 1 (.imp A B) := by
          rw [Multiset.replicate_one, Multiset.add_comm, Multiset.singleton_add]
        have hΛ₂ : Formula.imp A B ::ₘ Γ = Γ + Multiset.replicate 1 (.imp A B) := by
          rw [Multiset.replicate_one, Multiset.add_comm, Multiset.singleton_add]
        obtain ⟨qAB, hqAB⟩ :=
          substSucNonBox (NonBoxSucMode.imp A B) d₁ hla₁ hΩ₁ (fun _ ↦ ⟨hnoΓ, hnoΔ⟩)
        obtain ⟨qA, hqA⟩ :=
          substAntNonBox (NonBoxAntMode.impLeft A B) d₂ hla₂ hΛ₂ (fun _ ↦ ⟨hnoΓ, hnoΔ⟩)
        obtain ⟨qB, hqB⟩ :=
          substAntNonBox (NonBoxAntMode.impRight A B) d₂ hla₂ hΛ₂ (fun _ ↦ ⟨hnoΓ, hnoΔ⟩)
        let pAB : Proof (A ::ₘ Γ) (B ::ₘ Δ) :=
          qAB.cast (by rw [repM_succ, repM_zero, Multiset.zero_add, Multiset.add_comm,
              Multiset.singleton_add])
            (by rw [repM_succ, repM_zero, Multiset.zero_add, Multiset.add_comm,
              Multiset.singleton_add])
        let pA : Proof Γ (A ::ₘ Δ) :=
          qA.cast (by rw [repM_zero_right, Multiset.add_zero])
            (by rw [repM_succ, repM_zero, Multiset.zero_add, Multiset.add_comm,
              Multiset.singleton_add])
        let pB : Proof (B ::ₘ Γ) Δ :=
          qB.cast (by rw [repM_succ, repM_zero, Multiset.zero_add, Multiset.add_comm,
              Multiset.singleton_add])
            (by rw [repM_zero_right, Multiset.add_zero])
        have hpAB : pAB.AllNonAnalyticLt (Formula.imp A B).size := by
          dsimp only [pAB]; rw [Proof.allNonAnalyticLt_cast]; exact hqAB
        have hpA : pA.AllNonAnalyticLt (Formula.imp A B).size := by
          dsimp only [pA]; rw [Proof.allNonAnalyticLt_cast]; exact hqA
        have hpB : pB.AllNonAnalyticLt (Formula.imp A B).size := by
          dsimp only [pB]; rw [Proof.allNonAnalyticLt_cast]; exact hqB
        have hpAw : (pA.wConsRight B).AllNonAnalyticLt (Formula.imp A B).size :=
          Proof.allNonAnalyticLt_wConsRight B hpA
        let comb : Proof Γ Δ := principalCutImp pAB pA pB
        have hcomb : comb.AllNonAnalyticLt (Formula.imp A B).size := by
          dsimp only [comb, principalCutImp]
          rw [Proof.allNonAnalyticLt_cut_iff, Proof.allNonAnalyticLt_cut_iff,
            Proof.allNonAnalyticLt_cast]
          exact ⟨Or.inr (by simp only [Formula.size_imp]; omega),
            ⟨Or.inr (by simp only [Formula.size_imp]; omega), hpAw, hpAB⟩, hpB⟩
        exact elim_nonanalytic_lt ih comb hcomb
      | box A =>
        exact cut_elim_box ih d₁ d₂ hla₁ hla₂ hanal

namespace Proof

/-- Predicate asserting that an `S5` proof `d` ends in a single non-analytic cut whose two
immediate subderivations are both locally analytic. -/
def IsSingleNonAnalyticCut {Γ Δ : Multiset (Formula α)} : Proof Γ Δ → Prop
  | .cut (Γ := Γ) (Δ := Δ) A d₁ d₂ =>
      ¬ IsAnalyticCut A Γ Δ ∧ d₁.IsLocallyAnalytic ∧ d₂.IsLocallyAnalytic
  | _ => False

/-- Characterization of `S5.Proof.IsSingleNonAnalyticCut` on a `cut` proof. -/
theorem isSingleNonAnalyticCut_cut_iff {Γ Δ : Multiset (Formula α)} (A : Formula α)
    (d₁ : Proof Γ (A ::ₘ Δ)) (d₂ : Proof (A ::ₘ Γ) Δ) :
    (Proof.cut A d₁ d₂).IsSingleNonAnalyticCut ↔
      ¬ IsAnalyticCut A Γ Δ ∧ d₁.IsLocallyAnalytic ∧ d₂.IsLocallyAnalytic :=
  Iff.rfl

end Proof

/-- **Cut-restriction for `S5` (Section 4.1, lines 1186–1206)**:
given two locally analytic `S5`-proofs of `Γ ⇒ C, Δ` and `Γ, C ⇒ Δ`, there exists a locally
analytic `S5`-proof of `Γ ⇒ Δ`. -/
theorem single_nonanalytic_cut_elim {Γ Δ : Multiset (Formula α)} {C : Formula α}
    (d₁ : Proof Γ (C ::ₘ Δ)) (d₂ : Proof (C ::ₘ Γ) Δ)
    (hla₁ : d₁.IsLocallyAnalytic) (hla₂ : d₂.IsLocallyAnalytic) :
    ∃ d : Proof Γ Δ, d.IsLocallyAnalytic :=
  single_nonanalytic_cut_elim_aux C.size C rfl d₁ d₂ hla₁ hla₂

/-- **Literal single-cut form of cut-restriction for `S5`**:
if an `S5`-proof `d` ends in a single non-analytic cut whose immediate subderivations are locally
analytic, then its endsequent admits a locally analytic `S5`-proof. -/
theorem cut_restriction {Γ Δ : Multiset (Formula α)} (d : Proof Γ Δ)
    (h : d.IsSingleNonAnalyticCut) :
    ∃ d' : Proof Γ Δ, d'.IsLocallyAnalytic := by
  cases d with
  | cut C d₁ d₂ => exact single_nonanalytic_cut_elim d₁ d₂ h.2.1 h.2.2
  | _ => exact h.elim

/-- **Analytic Cut Property for `S5` (Section 4.1, lines 1186–1206; Takano 1992)**:
every `S5`-proof of `Γ ⇒ Δ` can be transformed into a locally analytic `S5`-proof of `Γ ⇒ Δ`. -/
theorem analytic_cut_property {Γ Δ : Multiset (Formula α)} (d : Proof Γ Δ) :
    ∃ d' : Proof Γ Δ, d'.IsLocallyAnalytic := by
  induction d with
  | init p => exact ⟨.init p, Proof.isLocallyAnalytic_init p⟩
  | topR => exact ⟨.topR, Proof.isLocallyAnalytic_topR⟩
  | botL => exact ⟨.botL, Proof.isLocallyAnalytic_botL⟩
  | cut A _ _ ih₁ ih₂ =>
    obtain ⟨q₁, hq₁⟩ := ih₁
    obtain ⟨q₂, hq₂⟩ := ih₂
    exact single_nonanalytic_cut_elim q₁ q₂ hq₁ hq₂
  | w Φ Ψ _ ih =>
    obtain ⟨q, hq⟩ := ih
    exact ⟨.w Φ Ψ q, (Proof.isLocallyAnalytic_w Φ Ψ q).mpr hq⟩
  | contr _ ih =>
    obtain ⟨q, hq⟩ := ih
    exact ⟨.contr q, (Proof.isLocallyAnalytic_contr q).mpr hq⟩
  | negL _ ih =>
    obtain ⟨q, hq⟩ := ih
    exact ⟨.negL q, (Proof.isLocallyAnalytic_negL q).mpr hq⟩
  | negR _ ih =>
    obtain ⟨q, hq⟩ := ih
    exact ⟨.negR q, (Proof.isLocallyAnalytic_negR q).mpr hq⟩
  | andL _ ih =>
    obtain ⟨q, hq⟩ := ih
    exact ⟨.andL q, (Proof.isLocallyAnalytic_andL q).mpr hq⟩
  | andR _ _ ih₁ ih₂ =>
    obtain ⟨q₁, hq₁⟩ := ih₁
    obtain ⟨q₂, hq₂⟩ := ih₂
    exact ⟨.andR q₁ q₂, (Proof.isLocallyAnalytic_andR q₁ q₂).mpr ⟨hq₁, hq₂⟩⟩
  | orL _ _ ih₁ ih₂ =>
    obtain ⟨q₁, hq₁⟩ := ih₁
    obtain ⟨q₂, hq₂⟩ := ih₂
    exact ⟨.orL q₁ q₂, (Proof.isLocallyAnalytic_orL q₁ q₂).mpr ⟨hq₁, hq₂⟩⟩
  | orR _ ih =>
    obtain ⟨q, hq⟩ := ih
    exact ⟨.orR q, (Proof.isLocallyAnalytic_orR q).mpr hq⟩
  | impL _ _ ih₁ ih₂ =>
    obtain ⟨q₁, hq₁⟩ := ih₁
    obtain ⟨q₂, hq₂⟩ := ih₂
    exact ⟨.impL q₁ q₂, (Proof.isLocallyAnalytic_impL q₁ q₂).mpr ⟨hq₁, hq₂⟩⟩
  | impR _ ih =>
    obtain ⟨q, hq⟩ := ih
    exact ⟨.impR q, (Proof.isLocallyAnalytic_impR q).mpr hq⟩
  | boxL _ ih =>
    obtain ⟨q, hq⟩ := ih
    exact ⟨.boxL q, (Proof.isLocallyAnalytic_boxL q).mpr hq⟩
  | boxR _ ih =>
    obtain ⟨q, hq⟩ := ih
    exact ⟨.boxR q, (Proof.isLocallyAnalytic_boxR q).mpr hq⟩

/-- **Section 4.1 Theorem**: `S5` has the analytic cut property. -/
theorem hasAnalyticCutProperty : HasAnalyticCutProperty α := by
  rw [hasAnalyticCutProperty_iff]
  rintro ⟨Γ, Δ⟩ hprov
  rw [provable_iff] at hprov
  rcases hprov with ⟨d⟩
  exact analytic_cut_property d

/-- **Subformula Property for `S5`**: every provable `S5`-sequent has a derivation with the
subformula property. -/
theorem subformula_property {Γ Δ : Multiset (Formula α)} (d : Proof Γ Δ) :
    ∃ d' : Proof Γ Δ, d'.HasSubformulaProperty := by
  obtain ⟨d', hd'⟩ := analytic_cut_property d
  exact ⟨d', d'.hasSubformulaProperty_of_isLocallyAnalytic hd'⟩

/-! ### Invertibility of `∧` and `∨` rules in `S5` (Section 4.1, line 1197) -/

/-- Invertibility of `∧_L` in `S5`. -/
theorem invert_andL {Γ Δ : Multiset (Formula α)} {A B : Formula α}
    (d : Proof (.and A B ::ₘ Γ) Δ) :
    ∃ d' : Proof (A ::ₘ B ::ₘ Γ) Δ, d'.IsLocallyAnalytic := by
  have hL : Proof (A ::ₘ B ::ₘ Γ) (.and A B ::ₘ Δ) :=
    Proof.andR
      ((Proof.genAxiom A).wConsLeft B |>.cast (Multiset.cons_swap B A 0) rfl
        |> fun p ↦ (Proof.w Γ Δ p).cast
          (by rw [Multiset.cons_add, Multiset.cons_add, Multiset.zero_add])
          (by rw [Multiset.singleton_add]))
      ((Proof.genAxiom B).wConsLeft A
        |> fun p ↦ (Proof.w Γ Δ p).cast
          (by rw [Multiset.cons_add, Multiset.singleton_add])
          (by rw [Multiset.singleton_add]))
  have hR : Proof (.and A B ::ₘ (A ::ₘ B ::ₘ Γ)) Δ :=
    (Proof.w (A ::ₘ {B}) 0 d).cast
      (by
        rw [Multiset.cons_add, Multiset.add_comm Γ (A ::ₘ {B}),
          Multiset.cons_add, Multiset.singleton_add])
      (Multiset.add_zero Δ)
  exact analytic_cut_property (Proof.cut (.and A B) hL hR)

/-- Left invertibility of `∧_R` in `S5`. -/
theorem invert_andR_left {Γ Δ : Multiset (Formula α)} {A B : Formula α}
    (d : Proof Γ (.and A B ::ₘ Δ)) :
    ∃ d' : Proof Γ (A ::ₘ Δ), d'.IsLocallyAnalytic := by
  have hR : Proof (.and A B ::ₘ Γ) (A ::ₘ Δ) :=
    Proof.andL ((Proof.w (B ::ₘ Γ) Δ (Proof.genAxiom A)).cast
      (by rw [Multiset.singleton_add, Multiset.cons_swap A B])
      (Multiset.singleton_add A Δ))
  have hL : Proof Γ (.and A B ::ₘ A ::ₘ Δ) :=
    (Proof.w 0 {A} d).cast (Multiset.add_zero Γ)
      (by rw [Multiset.cons_add, Multiset.add_comm Δ {A}, Multiset.singleton_add])
  exact analytic_cut_property (Proof.cut (.and A B) hL hR)

/-- Right invertibility of `∧_R` in `S5`. -/
theorem invert_andR_right {Γ Δ : Multiset (Formula α)} {A B : Formula α}
    (d : Proof Γ (.and A B ::ₘ Δ)) :
    ∃ d' : Proof Γ (B ::ₘ Δ), d'.IsLocallyAnalytic := by
  have hR : Proof (.and A B ::ₘ Γ) (B ::ₘ Δ) :=
    Proof.andL ((Proof.w (A ::ₘ Γ) Δ (Proof.genAxiom B)).cast
      (by rw [Multiset.singleton_add, Multiset.cons_swap B A])
      (Multiset.singleton_add B Δ))
  have hL : Proof Γ (.and A B ::ₘ B ::ₘ Δ) :=
    (Proof.w 0 {B} d).cast (Multiset.add_zero Γ)
      (by rw [Multiset.cons_add, Multiset.add_comm Δ {B}, Multiset.singleton_add])
  exact analytic_cut_property (Proof.cut (.and A B) hL hR)

/-- Invertibility of `∨_R` in `S5`. -/
theorem invert_orR {Γ Δ : Multiset (Formula α)} {A B : Formula α}
    (d : Proof Γ (.or A B ::ₘ Δ)) :
    ∃ d' : Proof Γ (A ::ₘ B ::ₘ Δ), d'.IsLocallyAnalytic := by
  have hR : Proof (.or A B ::ₘ Γ) (A ::ₘ B ::ₘ Δ) :=
    Proof.orL
      ((Proof.w Γ (B ::ₘ Δ) (Proof.genAxiom A)).cast
        (Multiset.singleton_add A Γ) (Multiset.singleton_add A (B ::ₘ Δ)))
      ((Proof.w Γ (A ::ₘ Δ) (Proof.genAxiom B)).cast
        (Multiset.singleton_add B Γ)
        (by rw [Multiset.singleton_add, Multiset.cons_swap B A]))
  have hL : Proof Γ (.or A B ::ₘ A ::ₘ B ::ₘ Δ) :=
    (Proof.w 0 (A ::ₘ {B}) d).cast (Multiset.add_zero Γ)
      (by
        rw [Multiset.cons_add, Multiset.add_comm Δ (A ::ₘ {B}),
          Multiset.cons_add, Multiset.singleton_add])
  exact analytic_cut_property (Proof.cut (.or A B) hL hR)

/-- Left invertibility of `∨_L` in `S5`. -/
theorem invert_orL_left {Γ Δ : Multiset (Formula α)} {A B : Formula α}
    (d : Proof (.or A B ::ₘ Γ) Δ) :
    ∃ d' : Proof (A ::ₘ Γ) Δ, d'.IsLocallyAnalytic := by
  have hL : Proof (A ::ₘ Γ) (.or A B ::ₘ Δ) :=
    Proof.orR ((Proof.w Γ (B ::ₘ Δ) (Proof.genAxiom A)).cast
      (Multiset.singleton_add A Γ) (Multiset.singleton_add A (B ::ₘ Δ)))
  have hR : Proof (.or A B ::ₘ A ::ₘ Γ) Δ :=
    (Proof.w {A} 0 d).cast
      (by rw [Multiset.cons_add, Multiset.add_comm Γ {A}, Multiset.singleton_add])
      (Multiset.add_zero Δ)
  exact analytic_cut_property (Proof.cut (.or A B) hL hR)

/-- Right invertibility of `∨_L` in `S5`. -/
theorem invert_orL_right {Γ Δ : Multiset (Formula α)} {A B : Formula α}
    (d : Proof (.or A B ::ₘ Γ) Δ) :
    ∃ d' : Proof (B ::ₘ Γ) Δ, d'.IsLocallyAnalytic := by
  have hL : Proof (B ::ₘ Γ) (.or A B ::ₘ Δ) :=
    Proof.orR ((Proof.w Γ (A ::ₘ Δ) (Proof.genAxiom B)).cast
      (Multiset.singleton_add B Γ)
      (by rw [Multiset.singleton_add, Multiset.cons_swap B A]))
  have hR : Proof (.or A B ::ₘ B ::ₘ Γ) Δ :=
    (Proof.w {B} 0 d).cast
      (by rw [Multiset.cons_add, Multiset.add_comm Γ {B}, Multiset.singleton_add])
      (Multiset.add_zero Δ)
  exact analytic_cut_property (Proof.cut (.or A B) hL hR)

end S5

end Papers.arxiv_2203_01600
