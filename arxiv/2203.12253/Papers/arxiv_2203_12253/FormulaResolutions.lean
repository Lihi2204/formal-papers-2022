module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haoyu Wang, Yanjing Wang, and Yunsong Wang, "Inquisitive Logic as an Epistemic Logic of Knowing
How", arXiv:2203.12253 (https://arxiv.org/abs/2203.12253; DOI: 10.1016/j.apal.2022.103145).
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2203_12253.EpistemicConcepts

/-!
# Formula-Based Resolutions and the Translation to $\mathbf{S5}$ (`arXiv:2203.12253`, Section 6.1)

Connection between the formula-based realizations $\mathcal{R}(\alpha)$ of Ciardelli (2011, 2018)
— carried by the canonical upstream `IntFormula.dnfResolutions` — and BHK-style resolution
semantics: explicit indexed conjunction characterization of `IntFormula.impResolutions`,
realization-subset characterization of inquisitive support, the
alternative realization-based epistemic semantics `AltSatisfiesKh` ($\VDash \mathsf{Kh}\alpha$),
and the four-way equivalence proved via structural induction on
`α : IntFormula P`.

## Main declarations

- `Papers.arxiv_2203_12253.conjListImp`,
  `Papers.arxiv_2203_12253.mem_impResolutions_iff_exists_conjListImp`,
  `Papers.arxiv_2203_12253.satisfies_conjListImp_iff`,
  `Papers.arxiv_2203_12253.validInModel_k_conjListImp_iff`.
- `Papers.arxiv_2203_12253.InfoModel.supports_iff_exists_mem_dnfResolutions_subset`.
- `Papers.arxiv_2203_12253.AltSatisfiesKh`,
  `Papers.arxiv_2203_12253.altSatisfiesKh_def`,
  `Papers.arxiv_2203_12253.altSatisfiesKh_iff`,
  `Papers.arxiv_2203_12253.altSatisfiesKh_iff_validInModel_listOr_k`.
- `Papers.arxiv_2203_12253.validInModel_kh_iff_validInModel_listOr_k_dnfResolutions`,
  `Papers.arxiv_2203_12253.supports_kh_disj_dnf_equiv`,
  `Papers.arxiv_2203_12253.valid_kh_biimp_listOr_k_dnfResolutions`.

## Source correspondence

Corresponds to the first half of Section 6.1 (, L1782–1894) of
`main.tex`:
- Formula resolutions $\mathcal{R}(\alpha)$ (L1782–1792): `IntFormula.dnfResolutions` and
  `mem_impResolutions_iff_exists_conjListImp`.
- Realization-set support characterization (, L1798–1802):
  `InfoModel.supports_iff_exists_mem_dnfResolutions_subset`.
- Alternative semantics $\VDash \mathsf{Kh}\alpha$ (L1809–1814): `AltSatisfiesKh`.
- Four-way S5 translation theorem (, L1826–1894):
  `validInModel_kh_iff_validInModel_listOr_k_dnfResolutions`, `supports_kh_disj_dnf_equiv`,
  `valid_kh_biimp_listOr_k_dnfResolutions`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2203_12253

universe u w

/-! ### Indexed-Function Characterization of `IntFormula.impResolutions` -/

section FormulaResolutionsAPI

variable {P : Type u} {W : Type w}

/-- Right-associated conjunction `⋀_{i < l.length} (l[i] → f i)` corresponding to an assignment
`f : Fin l.length → IntFormula P` (matching the `R(α → β)` clause in Section 6.1, L1789). -/
def conjListImp : (l : List (IntFormula P)) → (Fin l.length → IntFormula P) → IntFormula P
  | [], _ => .top
  | [a], f => a.imp (f 0)
  | a :: b :: bs, f => (a.imp (f 0)).and (conjListImp (b :: bs) fun i ↦ f i.succ)

@[simp]
lemma conjListImp_nil (f : Fin ([] : List (IntFormula P)).length → IntFormula P) :
    conjListImp [] f = .top := rfl

@[simp]
lemma conjListImp_singleton (a : IntFormula P) (f : Fin [a].length → IntFormula P) :
    conjListImp [a] f = a.imp (f 0) := rfl

@[simp]
lemma conjListImp_cons_cons (a b : IntFormula P) (bs : List (IntFormula P))
    (f : Fin (a :: b :: bs).length → IntFormula P) :
    conjListImp (a :: b :: bs) f =
      (a.imp (f 0)).and (conjListImp (b :: bs) fun i ↦ f i.succ) := rfl

private lemma impResolutions_singleton (a : IntFormula P) (l₂ : List (IntFormula P)) :
    IntFormula.impResolutions [a] l₂ = l₂.map fun σ ↦ a.imp σ := rfl

private lemma andResolutions_def (l₁ l₂ : List (IntFormula P)) :
    IntFormula.andResolutions l₁ l₂ = l₁.flatMap fun α ↦ l₂.map fun β ↦ α.and β := rfl

/-- For nonempty `l₁`, `γ ∈ IntFormula.impResolutions l₁ l₂` if and only if
`γ = conjListImp l₁ f` for some `f : Fin l₁.length → IntFormula P` landing in `l₂`. -/
theorem mem_impResolutions_iff_exists_conjListImp {l₁ l₂ : List (IntFormula P)}
    (hl₁ : l₁ ≠ []) (γ : IntFormula P) :
    γ ∈ IntFormula.impResolutions l₁ l₂ ↔
      ∃ f : Fin l₁.length → IntFormula P, (∀ i, f i ∈ l₂) ∧ γ = conjListImp l₁ f := by
  induction l₁ generalizing γ with
  | nil => exact absurd rfl hl₁
  | cons a as ih =>
    cases as with
    | nil =>
      simp only [impResolutions_singleton, List.mem_map, conjListImp_singleton, List.length_cons,
        List.length_nil]
      refine ⟨fun ⟨σ, hσ, hEq⟩ ↦ ⟨fun _ ↦ σ, fun _ ↦ hσ, hEq.symm⟩, ?_⟩
      rintro ⟨f, hf, rfl⟩
      exact ⟨f 0, hf 0, rfl⟩
    | cons b bs =>
      have hne : b :: bs ≠ [] := List.cons_ne_nil b bs
      change γ ∈ IntFormula.andResolutions (l₂.map fun σ ↦ a.imp σ)
          (IntFormula.impResolutions (b :: bs) l₂) ↔ _
      simp only [andResolutions_def, List.mem_flatMap, List.mem_map, ih hne]
      refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨σ, hσ, rfl⟩, δ, ⟨f', hf', rfl⟩, rfl⟩
        let f : Fin (a :: b :: bs).length → IntFormula P := fun i ↦ Fin.cases σ f' i
        refine ⟨f, fun i ↦ Fin.cases hσ hf' i, rfl⟩
      · rintro ⟨f, hf, rfl⟩
        exact ⟨a.imp (f 0), ⟨f 0, hf 0, rfl⟩, conjListImp (b :: bs) (fun i ↦ f i.succ),
          ⟨fun i ↦ f i.succ, fun i ↦ hf i.succ, rfl⟩, rfl⟩

/-- World-level satisfaction of `conjListImp l f` coincides with satisfying `l[i] → f i` for all
`i : Fin l.length`. -/
theorem satisfies_conjListImp_iff (M : InfoModel P W) (w : W) {l : List (IntFormula P)}
    (hl : l ≠ []) (f : Fin l.length → IntFormula P) :
    (DELKhFormula.ofIntFormula (conjListImp l f)).Satisfies M w ↔
      ∀ i : Fin l.length,
        ((DELKhFormula.ofIntFormula l[i]).imp (.ofIntFormula (f i))).Satisfies M w := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a as ih =>
    cases as with
    | nil =>
      simp only [conjListImp_singleton]
      exact ⟨fun h i ↦ (Fin.eq_zero i) ▸ h, fun h ↦ h 0⟩
    | cons b bs =>
      rw [conjListImp_cons_cons, DELKhFormula.ofIntFormula_and, DELKhFormula.satisfies_and,
        ih (List.cons_ne_nil b bs)]
      refine ⟨fun ⟨h0, hs⟩ i ↦ ?_, fun h ↦ ⟨h 0, fun i ↦ h i.succ⟩⟩
      cases i using Fin.cases with
      | zero => exact h0
      | succ j => exact hs j

/-- Epistemic model validity of `K (conjListImp l f)` coincides with `M ⊨ K (l[i] → f i)` for
every `i : Fin l.length`. -/
theorem validInModel_k_conjListImp_iff (M : InfoModel P W) {l : List (IntFormula P)}
    (hl : l ≠ []) (f : Fin l.length → IntFormula P) :
    (DELKhFormula.k (.ofIntFormula (conjListImp l f))).ValidInModel M ↔
      ∀ i : Fin l.length,
        (DELKhFormula.k ((DELKhFormula.ofIntFormula l[i]).imp
          (.ofIntFormula (f i)))).ValidInModel M := by
  simp only [InfoModel.validInModel_k_iff_forall_satisfies]
  constructor
  · intro h i v hv
    exact (satisfies_conjListImp_iff M v hl f).mp (h v hv) i
  · intro h v hv
    exact (satisfies_conjListImp_iff M v hl f).mpr fun i ↦ h i v hv

/-- Function-space characterization of `∃ γ ∈ impResolutions l₁ l₂, M ⊨ K γ` in terms of
functions `g : {ρ // ρ ∈ l₁} → {σ // σ ∈ l₂}`. -/
theorem exists_mem_impResolutions_validInModel_k_iff (M : InfoModel P W)
    {l₁ l₂ : List (IntFormula P)} (hl₁ : l₁ ≠ []) :
    (∃ γ ∈ IntFormula.impResolutions l₁ l₂,
        (DELKhFormula.k (.ofIntFormula γ)).ValidInModel M) ↔
      ∃ g : {ρ : IntFormula P // ρ ∈ l₁} → {σ : IntFormula P // σ ∈ l₂},
        ∀ ρ : {ρ : IntFormula P // ρ ∈ l₁},
          (DELKhFormula.k ((DELKhFormula.ofIntFormula ρ.1).imp
            (.ofIntFormula (g ρ).1))).ValidInModel M := by
  classical
  constructor
  · rintro ⟨γ, hγ, hvalid⟩
    obtain ⟨f, hf, rfl⟩ := (mem_impResolutions_iff_exists_conjListImp hl₁ γ).mp hγ
    have hvalid_i := (validInModel_k_conjListImp_iff M hl₁ f).mp hvalid
    let idx (ρ : {x : IntFormula P // x ∈ l₁}) : Fin l₁.length :=
      ⟨l₁.idxOf ρ.1, List.idxOf_lt_length_iff.mpr ρ.2⟩
    refine ⟨fun ρ ↦ ⟨f (idx ρ), hf (idx ρ)⟩, fun ρ ↦ ?_⟩
    have hget : l₁[(idx ρ).1] = ρ.1 := List.getElem_idxOf _
    simpa [hget] using hvalid_i (idx ρ)
  · rintro ⟨g, hg⟩
    let f : Fin l₁.length → IntFormula P := fun i ↦ (g ⟨l₁[i], List.getElem_mem _⟩).1
    refine ⟨conjListImp l₁ f, (mem_impResolutions_iff_exists_conjListImp hl₁ _).mpr
        ⟨f, fun i ↦ (g ⟨l₁[i], List.getElem_mem _⟩).2, rfl⟩,
      (validInModel_k_conjListImp_iff M hl₁ f).mpr fun i ↦ hg ⟨l₁[i], List.getElem_mem _⟩⟩

end FormulaResolutionsAPI

/-! ### Support via Realizations and `⊫ Kh α` -/

namespace InfoModel

variable {P : Type u} {W : Type w}

/-- **Proposition**: For any model `M`, state `s ⊆ M.worlds`, and
formula `α : IntFormula P`, `M, s ⊩ α` if and only if `s ⊆ |ρ|_M` for some realization
`ρ ∈ α.dnfResolutions`. -/
theorem supports_iff_exists_mem_dnfResolutions_subset (M : InfoModel P W) {s : Set W}
    (hs : s ⊆ M.worlds) (α : IntFormula P) :
    M.Supports s α ↔
      ∃ ρ ∈ α.dnfResolutions, s ⊆ {w ∈ M.worlds | (DELKhFormula.ofIntFormula ρ).Satisfies M w} := by
  rw [supports_iff_teamModels hs, IntFormula.teamModels_iff_exists_mem_dnfResolutions]
  refine exists_congr fun ρ ↦ and_congr_right fun hρ ↦ ?_
  have hstd := IntFormula.isStandard_of_mem_dnfResolutions hρ
  rw [hstd.teamModels_iff_forall_eval]
  refine ⟨fun h w hws ↦ ⟨hs hws, ?_⟩, fun h v hv ↦ ?_⟩
  · rw [DELKhFormula.satisfies_ofIntFormula_iff_eval]
    exact h (M.toAssignment w) ((mem_toPropTeam_iff).mpr ⟨w, hws, hs hws, rfl⟩)
  · obtain ⟨w, hws, _, rfl⟩ := (mem_toPropTeam_iff).mp hv
    exact (DELKhFormula.satisfies_ofIntFormula_iff_eval M w ρ).mp (h hws).2

end InfoModel

section AlternativeSemantics

variable {P : Type u} {W : Type w}

/-- Alternative realization-based epistemic semantics `M, w ⊫ Kh α` (Section 6.1, L1811):
`∃ ρ ∈ α.dnfResolutions, M, w ⊨ K ρ`. -/
def AltSatisfiesKh (M : InfoModel P W) (w : W) (α : IntFormula P) : Prop :=
  ∃ ρ ∈ α.dnfResolutions, (DELKhFormula.k (.ofIntFormula ρ)).Satisfies M w

lemma altSatisfiesKh_def (M : InfoModel P W) (w : W) (α : IntFormula P) :
    AltSatisfiesKh M w α =
      ∃ ρ ∈ α.dnfResolutions, (DELKhFormula.k (.ofIntFormula ρ)).Satisfies M w := rfl

@[simp, grind =]
lemma altSatisfiesKh_iff {M : InfoModel P W} {w : W} {α : IntFormula P} :
    AltSatisfiesKh M w α ↔
      ∃ ρ ∈ α.dnfResolutions, (DELKhFormula.k (.ofIntFormula ρ)).Satisfies M w := Iff.rfl

/-- Equivalence between `AltSatisfiesKh M w α` and model validity of the epistemic disjunction
`⋁_{ρ ∈ α.dnfResolutions} K ρ`. -/
theorem altSatisfiesKh_iff_validInModel_listOr_k (M : InfoModel P W) {w : W} (hw : w ∈ M.worlds)
    (α : IntFormula P) :
    AltSatisfiesKh M w α ↔
      (DELKhFormula.listOr (α.dnfResolutions.map fun ρ ↦ .k (.ofIntFormula ρ))).ValidInModel
        M := by
  rw [altSatisfiesKh_iff, DELKhFormula.validInModel_iff]
  refine ⟨fun ⟨ρ, hρ, hk⟩ v hv ↦ ?_, fun h ↦ ?_⟩
  · rw [DELKhFormula.satisfies_listOr]
    refine ⟨.k (.ofIntFormula ρ), List.mem_map.mpr ⟨ρ, hρ, rfl⟩, ?_⟩
    exact (satisfies_k_iff_validInModel hw _).mp hk v hv
  · obtain ⟨_, hmem, hsat⟩ := (DELKhFormula.satisfies_listOr _ _ _).mp (h w hw)
    obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hmem
    exact ⟨ρ, hρ, hsat⟩

end AlternativeSemantics

/-! ### Four-Way S5 Translation Theorem -/

section TransS5

variable {P : Type u} {W : Type w}

private lemma validInModel_k_imp_of_restrict_max (M : InfoModel P W) (ρ σ : IntFormula P)
    (h : (∃ w ∈ M.worlds, (DELKhFormula.ofIntFormula ρ).Satisfies M w) →
      ∀ hs : {w ∈ M.worlds | (DELKhFormula.ofIntFormula ρ).Satisfies M w}.Nonempty,
        (DELKhFormula.k (.ofIntFormula σ)).ValidInModel
          (M.restrict {w ∈ M.worlds | (DELKhFormula.ofIntFormula ρ).Satisfies M w} hs)) :
    (DELKhFormula.k ((DELKhFormula.ofIntFormula ρ).imp (.ofIntFormula σ))).ValidInModel M := by
  rw [InfoModel.validInModel_k_iff_forall_satisfies]
  intro w hw
  rw [DELKhFormula.satisfies_imp]
  intro hρw
  let s : Set W := {v ∈ M.worlds | (DELKhFormula.ofIntFormula ρ).Satisfies M v}
  have hs : s.Nonempty := ⟨w, hw, hρw⟩
  have hvalid := (InfoModel.validInModel_k_iff_forall_satisfies (M.restrict s hs) _).mp
    (h ⟨w, hw, hρw⟩ hs) w ⟨hw, hρw⟩
  have heq : (M.restrict s hs).val w = M.val w := rfl
  rw [satisfies_ofIntFormula_iff_nonempty_actualRes] at hvalid ⊢
  rwa [actualRes_eq_of_val_eq heq σ] at hvalid

private lemma dnfResolutions_var (p : P) :
    IntFormula.dnfResolutions (.var p) = [.var p] := rfl

private lemma dnfResolutions_bot :
    IntFormula.dnfResolutions (.bot : IntFormula P) = [.bot] := rfl

private lemma dnfResolutions_or (α β : IntFormula P) :
    IntFormula.dnfResolutions (α.or β) = α.dnfResolutions ++ β.dnfResolutions := rfl

private lemma dnfResolutions_and (α β : IntFormula P) :
    IntFormula.dnfResolutions (α.and β) =
      IntFormula.andResolutions α.dnfResolutions β.dnfResolutions := rfl

private lemma dnfResolutions_imp (α β : IntFormula P) :
    IntFormula.dnfResolutions (α.imp β) =
      IntFormula.impResolutions α.dnfResolutions β.dnfResolutions := rfl

private lemma validInModel_kh_iff_exists_mem_dnfResolutions (M : InfoModel P W)
    (α : IntFormula P) :
    (DELKhFormula.kh α).ValidInModel M ↔
      ∃ ρ ∈ α.dnfResolutions, (DELKhFormula.k (.ofIntFormula ρ)).ValidInModel M := by
  induction α generalizing M with
  | var p =>
    simp only [dnfResolutions_var, List.mem_singleton, exists_eq_left]
    rw [← satisfies_kh_iff_validInModel M.nonempty.some_mem,
      ← satisfies_k_iff_validInModel M.nonempty.some_mem]
    have hv := DELKhFormula.valid_univ (valid_kh_var_biimp_k_var p) W M M.nonempty.some
      M.nonempty.some_mem
    exact (DELKhFormula.satisfies_biimp _ _ _ _).mp hv
  | bot =>
    simp only [dnfResolutions_bot, List.mem_singleton, exists_eq_left]
    rw [← satisfies_kh_iff_validInModel M.nonempty.some_mem]
    have hv := DELKhFormula.valid_univ (valid_kh_bot_biimp_bot (P := P)) W M M.nonempty.some
      M.nonempty.some_mem
    rw [DELKhFormula.satisfies_biimp, DELKhFormula.satisfies_bot] at hv
    refine hv.trans ⟨False.elim, fun h ↦ ?_⟩
    exact (InfoModel.validInModel_k_iff_forall_satisfies M _).mp h M.nonempty.some
      M.nonempty.some_mem
  | or α β ihα ihβ =>
    rw [dnfResolutions_or]
    simp only [List.mem_append]
    have hor : (DELKhFormula.kh (α.or β)).ValidInModel M ↔
        (DELKhFormula.kh α).ValidInModel M ∨ (DELKhFormula.kh β).ValidInModel M := by
      have hv := DELKhFormula.valid_univ (valid_kh_or_biimp_kh_or_kh α β) W M M.nonempty.some
        M.nonempty.some_mem
      rw [DELKhFormula.satisfies_biimp, DELKhFormula.satisfies_or] at hv
      rw [← satisfies_kh_iff_validInModel M.nonempty.some_mem,
        ← satisfies_kh_iff_validInModel M.nonempty.some_mem,
        ← satisfies_kh_iff_validInModel M.nonempty.some_mem]
      exact hv
    rw [hor, ihα M, ihβ M]
    exact ⟨fun h ↦ h.elim (fun ⟨ρ, hρ, hk⟩ ↦ ⟨ρ, Or.inl hρ, hk⟩)
        (fun ⟨ρ, hρ, hk⟩ ↦ ⟨ρ, Or.inr hρ, hk⟩),
      fun ⟨ρ, hρ, hk⟩ ↦ hρ.elim (fun h1 ↦ Or.inl ⟨ρ, h1, hk⟩) (fun h2 ↦ Or.inr ⟨ρ, h2, hk⟩)⟩
  | and α β ihα ihβ =>
    rw [dnfResolutions_and]
    have hand : (DELKhFormula.kh (α.and β)).ValidInModel M ↔
        (DELKhFormula.kh α).ValidInModel M ∧ (DELKhFormula.kh β).ValidInModel M := by
      have hv := DELKhFormula.valid_univ (valid_kh_and_biimp_kh_and_kh α β) W M M.nonempty.some
        M.nonempty.some_mem
      rw [DELKhFormula.satisfies_biimp, DELKhFormula.satisfies_and] at hv
      rw [← satisfies_kh_iff_validInModel M.nonempty.some_mem,
        ← satisfies_kh_iff_validInModel M.nonempty.some_mem,
        ← satisfies_kh_iff_validInModel M.nonempty.some_mem]
      exact hv
    rw [hand, ihα M, ihβ M]
    simp only [andResolutions_def, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨⟨ρ₁, hρ₁, hk₁⟩, ⟨ρ₂, hρ₂, hk₂⟩⟩
      refine ⟨ρ₁.and ρ₂, ⟨ρ₁, hρ₁, ρ₂, hρ₂, rfl⟩, ?_⟩
      rw [InfoModel.validInModel_k_iff_forall_satisfies] at hk₁ hk₂ ⊢
      intro w hw
      rw [DELKhFormula.ofIntFormula_and, DELKhFormula.satisfies_and]
      exact ⟨hk₁ w hw, hk₂ w hw⟩
    · rintro ⟨_, ⟨ρ₁, hρ₁, ρ₂, hρ₂, rfl⟩, hk⟩
      rw [InfoModel.validInModel_k_iff_forall_satisfies] at hk
      refine ⟨⟨ρ₁, hρ₁, ?_⟩, ⟨ρ₂, hρ₂, ?_⟩⟩
      · rw [InfoModel.validInModel_k_iff_forall_satisfies]
        exact fun w hw ↦ ((DELKhFormula.satisfies_and _ _ _ _).mp (hk w hw)).1
      · rw [InfoModel.validInModel_k_iff_forall_satisfies]
        exact fun w hw ↦ ((DELKhFormula.satisfies_and _ _ _ _).mp (hk w hw)).2
  | imp α β ihα ihβ =>
    rw [dnfResolutions_imp,
      exists_mem_impResolutions_validInModel_k_iff M (IntFormula.dnfResolutions_ne_nil α)]
    have himp_box : (DELKhFormula.kh (α.imp β)).ValidInModel M ↔
        ∀ M' : InfoModel P W, M'.IsSubmodel M →
          (∃ ρ ∈ α.dnfResolutions, (DELKhFormula.k (.ofIntFormula ρ)).ValidInModel M') →
            ∃ σ ∈ β.dnfResolutions, (DELKhFormula.k (.ofIntFormula σ)).ValidInModel M' := by
      have hv := DELKhFormula.valid_univ (valid_kh_imp_biimp_k_box_imp α β) W M M.nonempty.some
        M.nonempty.some_mem
      rw [DELKhFormula.satisfies_biimp, satisfies_kh_iff_validInModel M.nonempty.some_mem,
        DELKhFormula.satisfies_k] at hv
      rw [hv]
      refine ⟨fun h M' hsub hα' ↦ ?_, fun h w hw M' hsub hw' hα' ↦ ?_⟩
      · have hw' := M'.nonempty.some_mem
        have hwM := (InfoModel.isSubmodel_iff.mp hsub).1 hw'
        have hbox := h M'.nonempty.some hwM
        rw [DELKhFormula.satisfies_box] at hbox
        have himp := hbox M' hsub hw'
        rw [DELKhFormula.satisfies_imp] at himp
        exact (ihβ M').mp ((satisfies_kh_iff_validInModel hw' β).mp
          (himp ((satisfies_kh_iff_validInModel hw' α).mpr ((ihα M').mpr hα'))))
      · have hα_sub := (ihα M').mp ((satisfies_kh_iff_validInModel hw' α).mp hα')
        exact (satisfies_kh_iff_validInModel hw' β).mpr ((ihβ M').mpr (h M' hsub hα_sub))
    rw [himp_box]
    classical
    constructor
    · intro hsub_imp
      have hchoice : ∀ ρ : {x : IntFormula P // x ∈ α.dnfResolutions},
          ∃ σ : {y : IntFormula P // y ∈ β.dnfResolutions},
            (DELKhFormula.k ((DELKhFormula.ofIntFormula ρ.1).imp
              (.ofIntFormula σ.1))).ValidInModel M := by
        intro ⟨ρ, hρ⟩
        by_cases hex : ∃ w ∈ M.worlds, (DELKhFormula.ofIntFormula ρ).Satisfies M w
        · let s : Set W := {w ∈ M.worlds | (DELKhFormula.ofIntFormula ρ).Satisfies M w}
          have hs : s.Nonempty := hex
          let Mρ : InfoModel P W := M.restrict s hs
          have hsubρ : Mρ.IsSubmodel M :=
            InfoModel.isSubmodel_restrict (s := s) (fun _ hmem ↦ hmem.1) hs
          have hρ_valid : (DELKhFormula.k (.ofIntFormula ρ)).ValidInModel Mρ := by
            rw [InfoModel.validInModel_k_iff_forall_satisfies]
            intro v hv
            have heq : Mρ.val v = M.val v := rfl
            rw [satisfies_ofIntFormula_iff_nonempty_actualRes]
            rw [actualRes_eq_of_val_eq heq ρ]
            exact (satisfies_ofIntFormula_iff_nonempty_actualRes M v ρ).mp hv.2
          obtain ⟨σ, hσ, hσ_valid⟩ := hsub_imp Mρ hsubρ ⟨ρ, hρ, hρ_valid⟩
          refine ⟨⟨σ, hσ⟩, validInModel_k_imp_of_restrict_max M ρ σ fun _ _ ↦ ?_⟩
          exact hσ_valid
        · push Not at hex
          have hne_β := IntFormula.dnfResolutions_ne_nil β
          let σ₀ : IntFormula P := β.dnfResolutions.head hne_β
          refine ⟨⟨σ₀, List.head_mem hne_β⟩, ?_⟩
          rw [InfoModel.validInModel_k_iff_forall_satisfies]
          intro w hw
          rw [DELKhFormula.satisfies_imp]
          intro hρw
          exact absurd hρw (hex w hw)
      exact ⟨fun ρ ↦ Classical.choose (hchoice ρ), fun ρ ↦ Classical.choose_spec (hchoice ρ)⟩
    · rintro ⟨g, hg⟩ M' hsub ⟨ρ, hρ, hρ_valid⟩
      refine ⟨(g ⟨ρ, hρ⟩).1, (g ⟨ρ, hρ⟩).2, ?_⟩
      rw [InfoModel.validInModel_k_iff_forall_satisfies] at hρ_valid ⊢
      intro w hw'
      have hsub' := InfoModel.isSubmodel_iff.mp hsub
      have himp := (InfoModel.validInModel_k_iff_forall_satisfies M _).mp
        (hg ⟨ρ, hρ⟩) w (hsub'.1 hw')
      rw [DELKhFormula.satisfies_imp] at himp
      have heq : M.val w = M'.val w := (hsub'.2 w hw').symm
      have hρM : (DELKhFormula.ofIntFormula ρ).Satisfies M w := by
        have hρM' := (satisfies_ofIntFormula_iff_nonempty_actualRes M' w ρ).mp (hρ_valid w hw')
        rw [satisfies_ofIntFormula_iff_nonempty_actualRes, actualRes_eq_of_val_eq heq ρ]
        exact hρM'
      have hσM := (satisfies_ofIntFormula_iff_nonempty_actualRes M w _).mp (himp hρM)
      rw [satisfies_ofIntFormula_iff_nonempty_actualRes]
      rwa [actualRes_eq_of_val_eq heq _] at hσM

/-- Direct inductive equivalence `(2) ↔ (3)` in Theorem  (L1838–1894):
in any information model `M`, `M ⊨ Kh α` if and only if `M ⊨ ⋁_{ρ ∈ R(α)} K ρ`. -/
theorem validInModel_kh_iff_validInModel_listOr_k_dnfResolutions (M : InfoModel P W)
    (α : IntFormula P) :
    (DELKhFormula.kh α).ValidInModel M ↔
      (DELKhFormula.listOr (α.dnfResolutions.map fun ρ ↦ .k (.ofIntFormula ρ))).ValidInModel M := by
  have hdisj_iff :
      (DELKhFormula.listOr (α.dnfResolutions.map fun ρ ↦ .k (.ofIntFormula ρ))).ValidInModel M ↔
        ∃ ρ ∈ α.dnfResolutions, (DELKhFormula.k (.ofIntFormula ρ)).ValidInModel M :=
    (altSatisfiesKh_iff_validInModel_listOr_k M M.nonempty.some_mem α).symm.trans <|
      exists_congr fun ρ ↦ and_congr_right fun _ ↦
        satisfies_k_iff_validInModel M.nonempty.some_mem _
  exact (validInModel_kh_iff_exists_mem_dnfResolutions M α).trans hdisj_iff.symm

/-- **Theorem**: For any information model `M`, nonempty state
`s ⊆ M.worlds`, and formula `α : IntFormula P`, all four formulations coincide:
1. `M.Supports s α`,
2. `(DELKhFormula.kh α).ValidInModel (M.restrict s hs)`,
3. `(DELKhFormula.listOr (α.dnfResolutions.map fun ρ ↦ .k (.ofIntFormula ρ))).ValidInModel
    (M.restrict s hs)`,
4. `AltSatisfiesKh (M.restrict s hs) hs.some α`. -/
theorem supports_kh_disj_dnf_equiv (M : InfoModel P W) (s : Set W) (hs : s.Nonempty)
    (hsM : s ⊆ M.worlds) (α : IntFormula P) :
    (M.Supports s α ↔ (DELKhFormula.kh α).ValidInModel (M.restrict s hs)) ∧
    ((DELKhFormula.kh α).ValidInModel (M.restrict s hs) ↔
      (DELKhFormula.listOr (α.dnfResolutions.map fun ρ ↦ .k (.ofIntFormula ρ))).ValidInModel
        (M.restrict s hs)) ∧
    ((DELKhFormula.listOr (α.dnfResolutions.map fun ρ ↦ .k (.ofIntFormula ρ))).ValidInModel
        (M.restrict s hs) ↔
      AltSatisfiesKh (M.restrict s hs) hs.some α) := by
  refine ⟨supports_iff_validInModel_restrict_kh M s hs hsM α,
    validInModel_kh_iff_validInModel_listOr_k_dnfResolutions (M.restrict s hs) α,
    (altSatisfiesKh_iff_validInModel_listOr_k (M.restrict s hs) hs.some_mem α).symm⟩

/-- Global validity translation: `⊨ Kh α ↔ ⋁_{ρ ∈ α.dnfResolutions} K ρ` in $\mathbf{DELKh}$. -/
theorem valid_kh_biimp_listOr_k_dnfResolutions (α : IntFormula P) :
    ((DELKhFormula.kh α).biimp
      (.listOr (α.dnfResolutions.map fun ρ ↦ .k (.ofIntFormula ρ)))).Valid := by
  rw [DELKhFormula.valid_iff]
  intro W M w hw
  rw [DELKhFormula.satisfies_biimp, satisfies_kh_iff_validInModel hw,
    validInModel_kh_iff_validInModel_listOr_k_dnfResolutions M α,
    DELKhFormula.validInModel_iff]
  refine ⟨fun h ↦ h w hw, fun h v hv ↦ ?_⟩
  rw [DELKhFormula.satisfies_listOr] at h ⊢
  obtain ⟨_, hmem, hsat⟩ := h
  obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hmem
  exact ⟨.k (.ofIntFormula ρ), List.mem_map.mpr ⟨ρ, hρ, rfl⟩,
    (satisfies_k_iff_validInModel hw _).mp hsat v hv⟩

end TransS5

end Papers.arxiv_2203_12253
