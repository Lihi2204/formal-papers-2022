module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Borgwardt, Jörg Hoffmann, Alisa
   Kovtunova, Markus Krötzsch, Bernhard Nebel, Marcel Steinmetz, "Expressivity of Planning with
   Horn Description Logic Ontologies (Technical Report)", arXiv:2203.09361,
   https://arxiv.org/abs/2203.09361. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_09361.HornSROIQDef
public import Papers.arxiv_2203_09361.HornSROIQNFABase
import Mathlib.Tactic.Linarith

/-!
# Soundness, Completeness, Simple-Role Invariance, and Size Bounds for Role NFAs

This module proves completeness (`buildRoleNFAs_accepts_roleSub`,
`buildRoleNFAs_accepts_roleChain`), model soundness (`buildRoleNFAs_sound`), simple-role
invariance (`buildRoleNFAs_simple`), and single-exponential state-count bounds
(`buildRoleNFAs_numStates_le`) for `buildRoleNFAs`.
-/

public section

namespace Papers.arxiv_2203_09361

private theorem buildEvenNFA_sym_inv {T : HornSROIQTBox} {rank : ℕ → ℕ} {dir : ℕ → Bool}
    {k : ℕ} {prev : ℕ → RoleNFA} (hprev : ∀ s, (prev s).WellFormed) {e : ℕ}
    (hsym : .roleSub (invRole e) e ∈ T.base.axioms ∨ .roleSub e (invRole e) ∈ T.base.axioms)
    {w : List ℕ} (h : (buildEvenNFA T rank dir k prev e).Accepts w) :
    (buildEvenNFA T rank dir k prev e).Accepts (invWord w) := by
  have hsymB : (T.base.axioms.contains (.roleSub (invRole e) e) ||
      T.base.axioms.contains (.roleSub e (invRole e))) = true := by
    simp only [Bool.or_eq_true, List.contains_iff_mem]; exact hsym
  let base := buildBaseEvenNFA T rank k prev e
  have hBaseNo : NoIn0Out1 base := (buildBaseEvenNFA_spec T rank k prev hprev e).1
  let a1 := base.glue (revNFA base) 0 1
  have ha1_inv : ∀ u, a1.Accepts u → a1.Accepts (invWord u) := by
    intro u hu
    rw [accepts_glue_01_iff hBaseNo (revNFA_wellFormed hBaseNo.1), revNFA_accepts_iff] at hu ⊢
    rcases hu with hb | hbi
    · exact Or.inr (by rwa [invWord_invWord])
    · exact Or.inl hbi
  dsimp only [buildEvenNFA_def] at h ⊢
  simp only [hsymB, ↓reduceIte] at h ⊢
  split_ifs at h ⊢
  · exact (steps_addBackEps_iff a1 (invWord w)).mpr
      (((steps_addBackEps_iff a1 w).mp h).inv ha1_inv)
  · exact ha1_inv w h

private theorem buildEvenNFA_trans_append {T : HornSROIQTBox} {rank : ℕ → ℕ} {dir : ℕ → Bool}
    {k : ℕ} {prev : ℕ → RoleNFA} {e : ℕ}
    (htrans : (e, e, e) ∈ T.roleChains ∨ (invRole e, invRole e, invRole e) ∈ T.roleChains)
    {w₁ w₂ : List ℕ} (h₁ : (buildEvenNFA T rank dir k prev e).Accepts w₁)
    (h₂ : (buildEvenNFA T rank dir k prev e).Accepts w₂) :
    (buildEvenNFA T rank dir k prev e).Accepts (w₁ ++ w₂) := by
  have htB : (T.roleChains.contains (e, e, e) ||
      T.roleChains.contains (invRole e, invRole e, invRole e)) = true := by
    simp only [Bool.or_eq_true, List.contains_iff_mem]; exact htrans
  dsimp only [buildEvenNFA_def] at h₁ h₂ ⊢
  simp only [htB, ↓reduceIte] at h₁ h₂ ⊢
  exact (steps_addBackEps_iff _ (w₁ ++ w₂)).mpr
    (((steps_addBackEps_iff _ w₁).mp h₁).trans ((steps_addBackEps_iff _ w₂).mp h₂))

private theorem foldl_glue_mem {α : Type*} (l : List α) (f : RoleNFA → α → RoleNFA)
    (hmono : ∀ acc x e, e ∈ acc.edges → e ∈ (f acc x).edges)
    {x₀ : α} (hx : x₀ ∈ l) {src dst : ℕ} {w : List ℕ}
    (hhit : ∀ acc, RoleNFA.Steps (f acc x₀).edges src w dst) (acc : RoleNFA) :
    RoleNFA.Steps (l.foldl f acc).edges src w dst := by
  induction l generalizing acc with
  | nil => cases hx
  | cons a tl ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | htl
    · exact foldl_steps_mono tl f hmono _ (hhit acc)
    · exact ih htl (f acc a)

private theorem list_contains_eq_false_iff {α : Type*} [BEq α] [LawfulBEq α]
    (l : List α) (a : α) : l.contains a = false ↔ a ∉ l := by
  rw [Bool.eq_false_iff, ne_eq, List.contains_iff_mem]

private theorem buildEvenNFA_rightLoop {T : HornSROIQTBox} {rank : ℕ → ℕ} {dir : ℕ → Bool}
    {k : ℕ} {prev : ℕ → RoleNFA} {e : ℕ}
    (hnsym : .roleSub (invRole e) e ∉ T.base.axioms ∧ .roleSub e (invRole e) ∉ T.base.axioms)
    (hdir : dir e = true) {sub : RoleNFA} {w₁ w₂ : List ℕ}
    (h₁ : (buildEvenNFA T rank dir k prev e).Accepts w₁)
    (hsub : (∃ r₂, (e, r₂, e) ∈ T.roleChains ∧ rank r₂ < k ∧ sub = prev r₂) ∨
      (∃ r₁, (r₁, invRole e, invRole e) ∈ T.roleChains ∧ rank r₁ < k ∧ sub = revNFA (prev r₁)))
    (h₂ : sub.Accepts w₂) :
    (buildEvenNFA T rank dir k prev e).Accepts (w₁ ++ w₂) := by
  have hsymB : (T.base.axioms.contains (.roleSub (invRole e) e) ||
      T.base.axioms.contains (.roleSub e (invRole e))) = false := by
    simp only [Bool.or_eq_false_iff, list_contains_eq_false_iff]; exact hnsym
  have hInvNe : invRole e ≠ e := by dsimp only [invRole_def]; split_ifs <;> omega
  let stepF : RoleNFA → ℕ × ℕ × ℕ → RoleNFA := fun acc c =>
    if c.2.2 == e && c.1 == e && decide (rank c.2.1 < k) then acc.glue (prev c.2.1) 1 1
    else if c.2.2 == invRole e && c.2.1 == invRole e && decide (rank c.1 < k) then
      acc.glue (revNFA (prev c.1)) 1 1
    else acc
  have hmonoF : ∀ acc c ed, ed ∈ acc.edges → ed ∈ (stepF acc c).edges := fun acc c ed hed => by
    dsimp [stepF]; split_ifs <;> simp [RoleNFA.glue_def, hed]
  have hloop : ∀ base, RoleNFA.Steps (T.roleChains.foldl stepF base).edges 1 w₂ 1 := by
    intro base
    rcases hsub with ⟨r₂, hc, hr, rfl⟩ | ⟨r₁, hc, hr, rfl⟩
    · exact foldl_glue_mem T.roleChains stepF hmonoF hc (fun acc => by
        have ht : (e == e && e == e && decide (rank r₂ < k)) = true := by simp [hr]
        dsimp only [stepF]; simp only [ht, ↓reduceIte]
        exact RoleNFA.steps_glue_sub (acc := acc) (src := 1) (dst := 1) h₂) base
    · exact foldl_glue_mem T.roleChains stepF hmonoF hc (fun acc => by
        have hf : (invRole e == e && r₁ == e && decide (rank (invRole e) < k)) = false := by
          simp [hInvNe]
        have ht : (invRole e == invRole e && invRole e == invRole e &&
            decide (rank r₁ < k)) = true := by simp [hr]
        dsimp only [stepF]; simp only [hf, Bool.false_eq_true, ↓reduceIte, ht]
        exact RoleNFA.steps_glue_sub (acc := acc) (src := 1) (dst := 1) h₂) base
  dsimp only [buildEvenNFA_def] at h₁ ⊢
  simp only [hsymB, Bool.false_eq_true, ↓reduceIte, hdir] at h₁ ⊢
  split_ifs at h₁ ⊢
  · exact h₁.trans ((hloop _).mono fun ed hed => List.mem_cons_of_mem _ hed)
  · exact h₁.trans (hloop _)

private theorem buildEvenNFA_leftLoop {T : HornSROIQTBox} {rank : ℕ → ℕ} {dir : ℕ → Bool}
    {k : ℕ} {prev : ℕ → RoleNFA} {e : ℕ}
    (hnsym : .roleSub (invRole e) e ∉ T.base.axioms ∧ .roleSub e (invRole e) ∉ T.base.axioms)
    (hdir : dir e = false) {sub : RoleNFA} {w₁ w₂ : List ℕ}
    (hsub : (∃ r₁, (r₁, e, e) ∈ T.roleChains ∧ rank r₁ < k ∧ sub = prev r₁) ∨
      (∃ r₂, (invRole e, r₂, invRole e) ∈ T.roleChains ∧ rank r₂ < k ∧ sub = revNFA (prev r₂)))
    (h₁ : sub.Accepts w₁)
    (h₂ : (buildEvenNFA T rank dir k prev e).Accepts w₂) :
    (buildEvenNFA T rank dir k prev e).Accepts (w₁ ++ w₂) := by
  have hsymB : (T.base.axioms.contains (.roleSub (invRole e) e) ||
      T.base.axioms.contains (.roleSub e (invRole e))) = false := by
    simp only [Bool.or_eq_false_iff, list_contains_eq_false_iff]; exact hnsym
  have hInvNe : invRole e ≠ e := by dsimp only [invRole_def]; split_ifs <;> omega
  let stepF : RoleNFA → ℕ × ℕ × ℕ → RoleNFA := fun acc c =>
    if c.2.2 == e && c.2.1 == e && decide (rank c.1 < k) then acc.glue (prev c.1) 0 0
    else if c.2.2 == invRole e && c.1 == invRole e && decide (rank c.2.1 < k) then
      acc.glue (revNFA (prev c.2.1)) 0 0
    else acc
  have hmonoF : ∀ acc c ed, ed ∈ acc.edges → ed ∈ (stepF acc c).edges := fun acc c ed hed => by
    dsimp [stepF]; split_ifs <;> simp [RoleNFA.glue_def, hed]
  have hloop : ∀ base, RoleNFA.Steps (T.roleChains.foldl stepF base).edges 0 w₁ 0 := by
    intro base
    rcases hsub with ⟨r₁, hc, hr, rfl⟩ | ⟨r₂, hc, hr, rfl⟩
    · exact foldl_glue_mem T.roleChains stepF hmonoF hc (fun acc => by
        have ht : (e == e && e == e && decide (rank r₁ < k)) = true := by simp [hr]
        dsimp only [stepF]; simp only [ht, ↓reduceIte]
        exact RoleNFA.steps_glue_sub (acc := acc) (src := 0) (dst := 0) h₁) base
    · exact foldl_glue_mem T.roleChains stepF hmonoF hc (fun acc => by
        have hf : (invRole e == e && r₂ == e && decide (rank (invRole e) < k)) = false := by
          simp [hInvNe]
        have ht : (invRole e == invRole e && invRole e == invRole e &&
            decide (rank r₂ < k)) = true := by simp [hr]
        dsimp only [stepF]; simp only [hf, Bool.false_eq_true, ↓reduceIte, ht]
        exact RoleNFA.steps_glue_sub (acc := acc) (src := 0) (dst := 0) h₁) base
  dsimp only [buildEvenNFA_def] at h₂ ⊢
  simp only [hsymB, Bool.false_eq_true, ↓reduceIte, hdir] at h₂ ⊢
  split_ifs at h₂ ⊢
  · exact ((hloop _).mono fun ed hed => List.mem_cons_of_mem _ hed).trans h₂
  · exact (hloop _).trans h₂

/-- Exact evaluation of `buildRoleNFAs` on any `s ∈ T.base.roles` with `rank s < B`. -/
private theorem buildRoleNFAs_eq_at_rank {T : HornSROIQTBox} {rank : ℕ → ℕ} {dir : ℕ → Bool}
    {B s : ℕ} (hsR : s ∈ T.base.roles) (hsB : rank s < B) :
    buildRoleNFAs T rank dir B s =
      if s % 2 = 0 then buildEvenNFA T rank dir (rank s) (buildRoleNFAsUpTo T rank dir (rank s)) s
      else revNFA (buildEvenNFA T rank dir (rank s) (buildRoleNFAsUpTo T rank dir (rank s))
        (invRole s)) := by
  dsimp only [buildRoleNFAs_def]
  rw [buildRoleNFAsUpTo_eq_of_rank_lt T rank dir (k := rank s + 1) (k' := B)
    (Nat.lt_succ_self _) hsB]
  dsimp only [buildRoleNFAsUpTo_eq1, buildRoleNFAsUpTo_eq2]
  simp [hsR]

/-- Completeness of `buildRoleNFAs` for role inclusions `r ⊑ s`. -/
theorem buildRoleNFAs_accepts_roleSub {T : HornSROIQTBox} (hwf : T.WellFormed)
    {rank : ℕ → ℕ} {dir : ℕ → Bool} {B : ℕ}
    (hrankInv : ∀ r, rank (invRole r) = rank r)
    (hregSub : ∀ r s, .roleSub r s ∈ T.base.axioms →
      rank r ≤ rank s ∧ (rank r = rank s → r = s ∨ r = invRole s))
    (hB : ∀ r ∈ T.base.roles, rank r < B)
    {r s : ℕ} (hax : .roleSub r s ∈ T.base.axioms) {w : List ℕ}
    (h : (buildRoleNFAs T rank dir B r).Accepts w) :
    (buildRoleNFAs T rank dir B s).Accepts w := by
  have ⟨hrR, hsR⟩ := hwf.1.2.2.2 _ hax
  have ⟨hle, heq⟩ := hregSub r s hax
  have hprevWF : ∀ k' x, (buildRoleNFAsUpTo T rank dir k' x).WellFormed :=
    fun k' x => (buildRoleNFAsUpTo_wellFormed hwf rank dir k' x).1
  by_cases hlt : rank r < rank s
  · have hprev_eq : buildRoleNFAsUpTo T rank dir (rank s) r = buildRoleNFAs T rank dir B r :=
      (buildRoleNFAsUpTo_eq_of_rank_lt T rank dir hlt (le_of_lt (hB s hsR))).symm
    rw [buildRoleNFAs_eq_at_rank hsR (hB s hsR)]
    split_ifs with hs2
    · apply buildEvenNFA_accepts_base
      rw [(buildBaseEvenNFA_spec T rank (rank s) _ (hprevWF _) s).2]
      exact Or.inr (Or.inl ⟨r, hax, hlt, by rwa [hprev_eq]⟩)
    · rw [revNFA_accepts_iff]
      apply buildEvenNFA_accepts_base
      rw [(buildBaseEvenNFA_spec T rank (rank s) _ (hprevWF _) (invRole s)).2]
      refine Or.inr (Or.inr (Or.inl ⟨r, ?_, hlt, ?_⟩))
      · rwa [invRole_invRole]
      · rwa [invWord_invWord, hprev_eq]
  · have hrk : rank r = rank s := by omega
    rcases heq hrk with rfl | rfl
    · exact h
    · -- `invRole s ⊑ s`, so `s` is symmetric
      have h1 : (buildRoleNFAs T rank dir B s).Accepts (invWord w) := by
        have h' : (buildRoleNFAsUpTo T rank dir B (invRole s)).Accepts (invWord (invWord w)) := by
          rwa [invWord_invWord]
        exact (buildRoleNFAsUpTo_accepts_inv_iff hwf.1.2.2.1 hrankInv dir B s (invWord w)).mp h'
      rw [buildRoleNFAs_eq_at_rank hsR (hB s hsR)] at h1 ⊢
      split_ifs at h1 ⊢ with hs2
      · simpa [invWord_invWord] using
          buildEvenNFA_sym_inv (hprevWF _) (Or.inl hax) h1
      · rw [revNFA_accepts_iff] at h1 ⊢
        rw [invWord_invWord] at h1
        have hsym : .roleSub (invRole (invRole s)) (invRole s) ∈ T.base.axioms ∨
            .roleSub (invRole s) (invRole (invRole s)) ∈ T.base.axioms :=
          Or.inr (by rwa [invRole_invRole])
        exact buildEvenNFA_sym_inv (hprevWF _) hsym h1

/-- Completeness of `buildRoleNFAs` for role chains `r₁ ∘ r₂ ⊑ s`. -/
theorem buildRoleNFAs_accepts_roleChain {T : HornSROIQTBox} (hwf : T.WellFormed)
    {rank : ℕ → ℕ} {dir : ℕ → Bool} {B : ℕ}
    (_hrankInv : ∀ r, rank (invRole r) = rank r)
    (hdirInv : ∀ r, dir (invRole r) = !dir r)
    (hregCh : ∀ r₁ r₂ s, (r₁, r₂, s) ∈ T.roleChains →
      (rank r₁ < rank s ∧ rank r₂ < rank s) ∨
      (r₁ = s ∧ r₂ = s) ∨
      (.roleSub (invRole s) s ∉ T.base.axioms ∧
       .roleSub s (invRole s) ∉ T.base.axioms ∧
       ((dir s = true ∧ r₁ = s ∧ rank r₂ < rank s) ∨
        (dir s = false ∧ rank r₁ < rank s ∧ r₂ = s))))
    (hB : ∀ r ∈ T.base.roles, rank r < B)
    {r₁ r₂ s : ℕ} (hc : (r₁, r₂, s) ∈ T.roleChains) {w₁ w₂ : List ℕ}
    (h₁ : (buildRoleNFAs T rank dir B r₁).Accepts w₁)
    (h₂ : (buildRoleNFAs T rank dir B r₂).Accepts w₂) :
    (buildRoleNFAs T rank dir B s).Accepts (w₁ ++ w₂) := by
  have ⟨h1R, h2R, hsR⟩ := hwf.2.1 _ hc
  have hprevWF : ∀ k' x, (buildRoleNFAsUpTo T rank dir k' x).WellFormed :=
    fun k' x => (buildRoleNFAsUpTo_wellFormed hwf rank dir k' x).1
  rcases hregCh r₁ r₂ s hc with ⟨hlt1, hlt2⟩ | ⟨heq1, heq2⟩ | ⟨hn1, hn2, hside⟩
  · have hp1 : buildRoleNFAsUpTo T rank dir (rank s) r₁ = buildRoleNFAs T rank dir B r₁ :=
      (buildRoleNFAsUpTo_eq_of_rank_lt T rank dir hlt1 (le_of_lt (hB s hsR))).symm
    have hp2 : buildRoleNFAsUpTo T rank dir (rank s) r₂ = buildRoleNFAs T rank dir B r₂ :=
      (buildRoleNFAsUpTo_eq_of_rank_lt T rank dir hlt2 (le_of_lt (hB s hsR))).symm
    rw [buildRoleNFAs_eq_at_rank hsR (hB s hsR)]
    split_ifs with hs2
    · apply buildEvenNFA_accepts_base
      rw [(buildBaseEvenNFA_spec T rank (rank s) _ (hprevWF _) s).2]
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨r₁, r₂, hc, hlt1, hlt2, w₁, w₂, rfl,
        by rwa [hp1], by rwa [hp2]⟩)))
    · rw [revNFA_accepts_iff]
      apply buildEvenNFA_accepts_base
      rw [(buildBaseEvenNFA_spec T rank (rank s) _ (hprevWF _) (invRole s)).2]
      refine Or.inr (Or.inr (Or.inr (Or.inr ⟨r₁, r₂, ?_, hlt1, hlt2, invWord w₂, invWord w₁,
        invWord_append w₁ w₂, ?_, ?_⟩)))
      · rwa [invRole_invRole]
      · rwa [invWord_invWord, hp2]
      · rwa [invWord_invWord, hp1]
  · subst heq1; subst heq2
    rw [buildRoleNFAs_eq_at_rank hsR (hB _ hsR)] at h₁ h₂ ⊢
    split_ifs at h₁ h₂ ⊢ with hs2
    · exact buildEvenNFA_trans_append (Or.inl hc) h₁ h₂
    · rw [revNFA_accepts_iff] at h₁ h₂ ⊢
      rw [invWord_append]
      exact buildEvenNFA_trans_append (Or.inr (by rwa [invRole_invRole])) h₂ h₁
  · rcases hside with ⟨hds, heq1, hlt2⟩ | ⟨hds, hlt1, heq2⟩
    · subst heq1
      have hp2 : buildRoleNFAsUpTo T rank dir (rank r₁) r₂ = buildRoleNFAs T rank dir B r₂ :=
        (buildRoleNFAsUpTo_eq_of_rank_lt T rank dir hlt2 (le_of_lt (hB r₁ hsR))).symm
      rw [buildRoleNFAs_eq_at_rank hsR (hB r₁ hsR)] at h₁ ⊢
      split_ifs at h₁ ⊢ with hs2
      · exact buildEvenNFA_rightLoop ⟨hn1, hn2⟩ hds h₁ (Or.inl ⟨r₂, hc, hlt2, rfl⟩)
          (by rwa [hp2])
      · rw [revNFA_accepts_iff] at h₁ ⊢
        rw [invWord_append]
        have hdirI : dir (invRole r₁) = false := by rw [hdirInv, hds]; rfl
        have hnsymI : .roleSub (invRole (invRole r₁)) (invRole r₁) ∉ T.base.axioms ∧
            .roleSub (invRole r₁) (invRole (invRole r₁)) ∉ T.base.axioms := by
          rw [invRole_invRole]; exact ⟨hn2, hn1⟩
        exact buildEvenNFA_leftLoop hnsymI hdirI
          (Or.inr ⟨r₂, by rwa [invRole_invRole], hlt2, rfl⟩)
          ((revNFA_accepts_iff _ _).mpr (by rwa [invWord_invWord, hp2])) h₁
    · subst heq2
      have hp1 : buildRoleNFAsUpTo T rank dir (rank r₂) r₁ = buildRoleNFAs T rank dir B r₁ :=
        (buildRoleNFAsUpTo_eq_of_rank_lt T rank dir hlt1 (le_of_lt (hB r₂ hsR))).symm
      rw [buildRoleNFAs_eq_at_rank hsR (hB r₂ hsR)] at h₂ ⊢
      split_ifs at h₂ ⊢ with hs2
      · exact buildEvenNFA_leftLoop ⟨hn1, hn2⟩ hds (Or.inl ⟨r₁, hc, hlt1, rfl⟩)
          (by rwa [hp1]) h₂
      · rw [revNFA_accepts_iff] at h₂ ⊢
        rw [invWord_append]
        have hdirI : dir (invRole r₂) = true := by rw [hdirInv, hds]; rfl
        have hnsymI : .roleSub (invRole (invRole r₂)) (invRole r₂) ∉ T.base.axioms ∧
            .roleSub (invRole r₂) (invRole (invRole r₂)) ∉ T.base.axioms := by
          rw [invRole_invRole]; exact ⟨hn2, hn1⟩
        exact buildEvenNFA_rightLoop hnsymI hdirI h₂
          (Or.inr ⟨r₁, by rwa [invRole_invRole], hlt1, rfl⟩)
          ((revNFA_accepts_iff _ _).mpr (by rwa [invWord_invWord, hp1]))

private theorem roleWalk_append_split {Δ : Type*} {I : Interpretation Δ}
    {w₁ w₂ : List ℕ} {x z : Δ} (hw : RoleWalk I x (w₁ ++ w₂) z) :
    ∃ y, RoleWalk I x w₁ y ∧ RoleWalk I y w₂ z := by
  induction w₁ generalizing x with
  | nil => exact ⟨x, RoleWalk.nil x, hw⟩
  | cons r tl ih =>
    cases hw with
    | cons hr hrest =>
      obtain ⟨y, h1, h2⟩ := ih hrest
      exact ⟨y, RoleWalk.cons hr h1, h2⟩

/-- Soundness of `buildRoleNFAsUpTo` with respect to any model `I` of `T`. -/
theorem buildRoleNFAsUpTo_sound {T : HornSROIQTBox} (hwf : T.WellFormed)
    {Δ : Type*} {I : Interpretation Δ} (hI : I.satisfiesTBox T.toTBox)
    {rank : ℕ → ℕ} (_hrankInv : ∀ r, rank (invRole r) = rank r) (dir : ℕ → Bool)
    (k r : ℕ) {w : List ℕ} (hacc : (buildRoleNFAsUpTo T rank dir k r).Accepts w)
    {x y : Δ} (hw : RoleWalk I x w y) :
    I.interp (rolePred r) [x, y] := by
  have : Nonempty Δ := ⟨x⟩
  have ⟨hbaseSat, hchSat⟩ := (HornSROIQTBox.satisfiesTBox_iff I T).mp hI
  have ⟨hinvSat, haxSat⟩ := (satisfies_hornALCHOIQ_iff I T.base).mp hbaseSat
  have hchI : ∀ r₁ r₂ s, (r₁, r₂, s) ∈ T.roleChains →
      ∀ a b c, I.interp (rolePred r₁) [a, b] → I.interp (rolePred r₂) [b, c] →
        I.interp (rolePred s) [a, c] := fun r₁ r₂ s hc a b c h1 h2 =>
    hchSat (r₁, r₂, s) hc a b c h1 h2
  have hsubI : ∀ r s, .roleSub r s ∈ T.base.axioms →
      ∀ a b, I.interp (rolePred r) [a, b] → I.interp (rolePred s) [a, b] := fun r s hax a b h1 =>
    haxSat (.roleSub r s) hax a b h1
  have hinvI : ∀ r a b, r ∈ T.base.roles →
      (I.interp (rolePred (invRole r)) [a, b] ↔ I.interp (rolePred r) [b, a]) := fun r a b hr =>
    ⟨fun h => by simpa [invRole_invRole] using hinvSat (invRole r) (hwf.1.2.2.1 r hr) a b h,
     fun h => hinvSat r hr b a h⟩
  have hwalkRoles : ∀ k' r' w', r' ∈ T.base.roles →
      (buildRoleNFAsUpTo T rank dir k' r').Accepts w' →
      ∀ u ∈ w', u ∈ T.base.roles := fun k' r' w' hr' ha u hu => by
    have hE := (buildRoleNFAsUpTo_wellFormed hwf rank dir k' r').2 hr'
    have hgen : ∀ q₁ l q₂, RoleNFA.Steps (buildRoleNFAsUpTo T rank dir k' r').edges q₁ l q₂ →
        ∀ u ∈ l, u ∈ T.base.roles := by
      intro q₁ l q₂ hs
      induction hs with
      | refl => intro _ h; cases h
      | eps _ _ ih => exact ih
      | role hr _ ih =>
        intro u hu
        rcases List.mem_cons.mp hu with rfl | htl
        · exact hE _ hr u rfl
        · exact ih u htl
    exact hgen 0 w' 1 ha u hu
  have hwalkInv : ∀ w' a b, (∀ u ∈ w', u ∈ T.base.roles) → RoleWalk I a w' b →
      RoleWalk I b (invWord w') a := by
    intro w' a b hR hw'
    induction hw' with
    | nil a => exact RoleWalk.nil a
    | @cons a b c r rest hr hrest ih =>
      have hrR := hR r List.mem_cons_self
      have hrestR : ∀ u ∈ rest, u ∈ T.base.roles := fun u hu => hR u (List.mem_cons_of_mem _ hu)
      simp only [invWord_def, List.map_cons, List.reverse_cons]
      exact (ih hrestR).append (RoleWalk.cons ((hinvI r b a hrR).mpr hr) (RoleWalk.nil _))
  induction k generalizing r w x y with
  | zero =>
    rw [buildRoleNFAsUpTo_eq1, singleRoleNFA_accepts_iff] at hacc
    subst hacc; cases hw with | cons hr hnil => cases hnil; exact hr
  | succ k ih =>
    have hprevWF : ∀ s, (buildRoleNFAsUpTo T rank dir k s).WellFormed :=
      fun s => (buildRoleNFAsUpTo_wellFormed hwf rank dir k s).1
    have hEvenSound : ∀ e ∈ T.base.roles, ∀ u a b,
        (buildEvenNFA T rank dir k (buildRoleNFAsUpTo T rank dir k) e).Accepts u →
        RoleWalk I a u b → I.interp (rolePred e) [a, b] := by
      intro e heR
      have hiR : invRole e ∈ T.base.roles := hwf.1.2.2.1 e heR
      let base := buildBaseEvenNFA T rank k (buildRoleNFAsUpTo T rank dir k) e
      have hBaseSpec := buildBaseEvenNFA_spec T rank k (buildRoleNFAsUpTo T rank dir k) hprevWF e
      have hBaseSound : ∀ u a b, base.Accepts u → RoleWalk I a u b →
          I.interp (rolePred e) [a, b] := by
        intro u a b hu hwu
        rw [hBaseSpec.2] at hu
        rcases hu with rfl | ⟨s, hax, _, hs⟩ | ⟨s, hax, _, hs⟩ |
          ⟨r₁, r₂, hc, _, _, w₁, w₂, rfl, h1, h2⟩ | ⟨r₁, r₂, hc, _, _, w₁, w₂, rfl, h1, h2⟩
        · cases hwu with | cons hr hn => cases hn; exact hr
        · exact hsubI s e hax a b (ih s hs hwu)
        · have hsR := (hwf.1.2.2.2 _ hax).1
          have hwi := hwalkInv u a b (fun z hz => by
            have := hwalkRoles k s (invWord u) hsR hs (invRole z)
              (by simp only [invWord_def, List.mem_map, List.mem_reverse]; exact ⟨z, hz, rfl⟩)
            simpa [invRole_invRole] using hwf.1.2.2.1 _ this) hwu
          exact (hinvI e b a heR).mp (hsubI s (invRole e) hax b a (ih s hs hwi))
        · obtain ⟨mid, hw1, hw2⟩ := roleWalk_append_split hwu
          exact hchI r₁ r₂ e hc a mid b (ih r₁ h1 hw1) (ih r₂ h2 hw2)
        · have ⟨h1R, h2R, _⟩ := hwf.2.1 _ hc
          obtain ⟨mid, hw1, hw2⟩ := roleWalk_append_split hwu
          have hwi1 := hwalkInv w₁ a mid (fun z hz => by
            have := hwalkRoles k r₂ (invWord w₁) h2R h1 (invRole z)
              (by simp only [invWord_def, List.mem_map, List.mem_reverse]; exact ⟨z, hz, rfl⟩)
            simpa [invRole_invRole] using hwf.1.2.2.1 _ this) hw1
          have hwi2 := hwalkInv w₂ mid b (fun z hz => by
            have := hwalkRoles k r₁ (invWord w₂) h1R h2 (invRole z)
              (by simp only [invWord_def, List.mem_map, List.mem_reverse]; exact ⟨z, hz, rfl⟩)
            simpa [invRole_invRole] using hwf.1.2.2.1 _ this) hw2
          exact (hinvI e b a heR).mp (hchI r₁ r₂ (invRole e) hc b mid a (ih r₁ h2 hwi2)
            (ih r₂ h1 hwi1))
      -- Step 1: `a1` (optional symmetric gluing)
      let isSym := T.base.axioms.contains (.roleSub (invRole e) e) ||
                   T.base.axioms.contains (.roleSub e (invRole e))
      let a1 := if isSym then base.glue (revNFA base) 0 1 else base
      have ha1No : NoIn0Out1 a1 := by
        dsimp only [a1]; split_ifs
        · exact hBaseSpec.1.glue01 (revNFA_wellFormed hBaseSpec.1.1)
        · exact hBaseSpec.1
      have hBaseRoles : ∀ u, base.Accepts u → ∀ z ∈ u, z ∈ T.base.roles := by
        intro u hu z hz
        rw [hBaseSpec.2] at hu
        rcases hu with rfl | ⟨s, hax, _, hs⟩ | ⟨s, hax, _, hs⟩ |
          ⟨r₁, r₂, hc, _, _, w₁, w₂, rfl, h1, h2⟩ | ⟨r₁, r₂, hc, _, _, w₁, w₂, rfl, h1, h2⟩
        · simp only [List.mem_singleton] at hz; subst hz; exact heR
        · exact hwalkRoles k s u (hwf.1.2.2.2 _ hax).1 hs z hz
        · have := hwalkRoles k s (invWord u) (hwf.1.2.2.2 _ hax).1 hs (invRole z)
            (by simp only [invWord_def, List.mem_map, List.mem_reverse]; exact ⟨z, hz, rfl⟩)
          simpa [invRole_invRole] using hwf.1.2.2.1 _ this
        · rcases List.mem_append.mp hz with hz1 | hz2
          · exact hwalkRoles k r₁ w₁ (hwf.2.1 _ hc).1 h1 z hz1
          · exact hwalkRoles k r₂ w₂ (hwf.2.1 _ hc).2.1 h2 z hz2
        · rcases List.mem_append.mp hz with hz1 | hz2
          · have := hwalkRoles k r₂ (invWord w₁) (hwf.2.1 _ hc).2.1 h1 (invRole z)
              (by simp only [invWord_def, List.mem_map, List.mem_reverse]; exact ⟨z, hz1, rfl⟩)
            simpa [invRole_invRole] using hwf.1.2.2.1 _ this
          · have := hwalkRoles k r₁ (invWord w₂) (hwf.2.1 _ hc).1 h2 (invRole z)
              (by simp only [invWord_def, List.mem_map, List.mem_reverse]; exact ⟨z, hz2, rfl⟩)
            simpa [invRole_invRole] using hwf.1.2.2.1 _ this
      have ha1Sound : ∀ u a b, a1.Accepts u → RoleWalk I a u b →
          I.interp (rolePred e) [a, b] := by
        intro u a b hu hwu
        dsimp only [a1] at hu
        split_ifs at hu with hsym
        · rw [accepts_glue_01_iff hBaseSpec.1 (revNFA_wellFormed hBaseSpec.1.1),
            revNFA_accepts_iff] at hu
          rcases hu with hb | hbi
          · exact hBaseSound u a b hb hwu
          · have hsym' : .roleSub (invRole e) e ∈ T.base.axioms ∨
                .roleSub e (invRole e) ∈ T.base.axioms := by
              simpa [isSym, Bool.or_eq_true, List.contains_iff_mem] using hsym
            have hflip : I.interp (rolePred e) [b, a] → I.interp (rolePred e) [a, b] :=
              fun hba => by
              rcases hsym' with h1 | h2
              · exact hsubI _ _ h1 a b ((hinvI e a b heR).mpr hba)
              · exact (hinvI e b a heR).mp (hsubI _ _ h2 b a hba)
            have huR : ∀ z ∈ u, z ∈ T.base.roles := fun z hz => by
              have := hBaseRoles (invWord u) hbi (invRole z)
                (by simp only [invWord_def, List.mem_map, List.mem_reverse]; exact ⟨z, hz, rfl⟩)
              simpa [invRole_invRole] using hwf.1.2.2.1 _ this
            exact hflip (hBaseSound (invWord u) b a hbi (hwalkInv u a b huR hwu))
        · exact hBaseSound u a b hu hwu
      -- Step 2: `a2` (right loops `1 → 1` or left loops `0 → 0`)
      let RightStep (v : List ℕ) : Prop :=
        ∀ a b, RoleWalk I a v b → ∀ z, I.interp (rolePred e) [z, a] → I.interp (rolePred e) [z, b]
      let LeftStep (v : List ℕ) : Prop :=
        ∀ a b, RoleWalk I a v b → ∀ z, I.interp (rolePred e) [b, z] → I.interp (rolePred e) [a, z]
      have hGlueRight : ∀ (acc sub : RoleNFA), acc.WellFormed → sub.WellFormed →
          (∀ u a b, acc.Accepts u → RoleWalk I a u b → I.interp (rolePred e) [a, b]) →
          (∀ u, RoleNFA.Steps acc.edges 1 u 1 → RightStep u) →
          (∀ u, sub.Accepts u → RightStep u) →
          (acc.glue sub 1 1).WellFormed ∧
          (∀ u a b, (acc.glue sub 1 1).Accepts u → RoleWalk I a u b →
            I.interp (rolePred e) [a, b]) ∧
          (∀ u, RoleNFA.Steps (acc.glue sub 1 1).edges 1 u 1 → RightStep u) := by
        intro acc sub haccWF hsubWF haccS haccR hsubR
        have hwfG := RoleNFA.glue_wellFormed (src := 1) (dst := 1) haccWF hsubWF
          (by have := haccWF.1; omega) (by have := haccWF.1; omega)
        let P (q₁ : ℕ) (v : List ℕ) (q₂ : ℕ) : Prop :=
          RoleNFA.Steps acc.edges q₁ v q₂ ∨
          ∃ v₁ v₂ v₃, v = v₁ ++ v₂ ++ v₃ ∧
            RoleNFA.Steps acc.edges q₁ v₁ 1 ∧ RightStep v₂ ∧ RoleNFA.Steps acc.edges 1 v₃ q₂
        have hP : ∀ q₁ q₂, q₁ < acc.numStates → q₂ < acc.numStates → ∀ v,
            RoleNFA.Steps (acc.glue sub 1 1).edges q₁ v q₂ → P q₁ v q₂ := fun q₁ q₂ h1 h2 v hs =>
          steps_glue_decomp haccWF hsubWF (by have := haccWF.1; omega) (by have := haccWF.1; omega)
            (P := P) (fun q _ => Or.inl (RoleNFA.Steps.refl q))
            (fun a b c w₁ w₂ hp1 hp2 => by
              rcases hp1 with hs1 | ⟨v₁, v₂, v₃, rfl, ha1, hrt1, h1b⟩
              · rcases hp2 with hs2 | ⟨u₁, u₂, u₃, rfl, hb1, hrt2, h1c⟩
                · exact Or.inl (hs1.trans hs2)
                · exact Or.inr ⟨w₁ ++ u₁, u₂, u₃, by simp [List.append_assoc],
                    hs1.trans hb1, hrt2, h1c⟩
              · rcases hp2 with hs2 | ⟨u₁, u₂, u₃, rfl, hb1, hrt2, h1c⟩
                · exact Or.inr ⟨v₁, v₂, v₃ ++ w₂, by simp [List.append_assoc],
                    ha1, hrt1, h1b.trans hs2⟩
                · refine Or.inr ⟨v₁, v₂ ++ (v₃ ++ u₁) ++ u₂, u₃, by simp [List.append_assoc],
                    ha1, ?_, h1c⟩
                  intro x y hxy z hzx
                  obtain ⟨m₁, hm1, hm2⟩ := roleWalk_append_split hxy
                  obtain ⟨m₀, hm0, hm01⟩ := roleWalk_append_split hm1
                  have hmid : RightStep (v₃ ++ u₁) := haccR _ (h1b.trans hb1)
                  exact hrt2 m₁ y hm2 z (hmid m₀ m₁ hm01 z (hrt1 x m₀ hm0 z hzx)))
            (fun ed hed => by
              cases hl : ed.2.1 with
              | none => exact Or.inl (RoleNFA.Steps.eps (by rwa [← hl]) (RoleNFA.Steps.refl _))
              | some r' => exact Or.inl (RoleNFA.Steps.role (by rwa [← hl]) (RoleNFA.Steps.refl _)))
            (fun v hv => Or.inr ⟨[], v, [], by simp, RoleNFA.Steps.refl 1, hsubR v hv,
              RoleNFA.Steps.refl 1⟩)
            h1 h2 hs
        refine ⟨hwfG, ?_, ?_⟩
        · intro u a b hu hwu
          rcases hP 0 1 (by have := haccWF.1; omega) (by have := haccWF.1; omega) u hu with
            hs | ⟨v₁, v₂, v₃, rfl, h01, hrt, h11⟩
          · exact haccS u a b hs hwu
          · obtain ⟨m₂, hm12, hm3⟩ := roleWalk_append_split hwu
            obtain ⟨m₁, hm1, hm2⟩ := roleWalk_append_split hm12
            exact haccR v₃ h11 m₂ b hm3 a (hrt m₁ m₂ hm2 a (haccS v₁ a m₁ h01 hm1))
        · intro u hu a b hwu z hza
          rcases hP 1 1 (by have := haccWF.1; omega) (by have := haccWF.1; omega) u hu with
            hs | ⟨v₁, v₂, v₃, rfl, h11a, hrt, h11b⟩
          · exact haccR u hs a b hwu z hza
          · obtain ⟨m₂, hm12, hm3⟩ := roleWalk_append_split hwu
            obtain ⟨m₁, hm1, hm2⟩ := roleWalk_append_split hm12
            exact haccR v₃ h11b m₂ b hm3 z (hrt m₁ m₂ hm2 z (haccR v₁ h11a a m₁ hm1 z hza))
      have hGlueLeft : ∀ (acc sub : RoleNFA), acc.WellFormed → sub.WellFormed →
          (∀ u a b, acc.Accepts u → RoleWalk I a u b → I.interp (rolePred e) [a, b]) →
          (∀ u, RoleNFA.Steps acc.edges 0 u 0 → LeftStep u) →
          (∀ u, sub.Accepts u → LeftStep u) →
          (acc.glue sub 0 0).WellFormed ∧
          (∀ u a b, (acc.glue sub 0 0).Accepts u → RoleWalk I a u b →
            I.interp (rolePred e) [a, b]) ∧
          (∀ u, RoleNFA.Steps (acc.glue sub 0 0).edges 0 u 0 → LeftStep u) := by
        intro acc sub haccWF hsubWF haccS haccL hsubL
        have hwfG := RoleNFA.glue_wellFormed (src := 0) (dst := 0) haccWF hsubWF
          (by have := haccWF.1; omega) (by have := haccWF.1; omega)
        let P (q₁ : ℕ) (v : List ℕ) (q₂ : ℕ) : Prop :=
          RoleNFA.Steps acc.edges q₁ v q₂ ∨
          ∃ v₁ v₂ v₃, v = v₁ ++ v₂ ++ v₃ ∧
            RoleNFA.Steps acc.edges q₁ v₁ 0 ∧ LeftStep v₂ ∧ RoleNFA.Steps acc.edges 0 v₃ q₂
        have hP : ∀ q₁ q₂, q₁ < acc.numStates → q₂ < acc.numStates → ∀ v,
            RoleNFA.Steps (acc.glue sub 0 0).edges q₁ v q₂ → P q₁ v q₂ := fun q₁ q₂ h1 h2 v hs =>
          steps_glue_decomp haccWF hsubWF (by have := haccWF.1; omega) (by have := haccWF.1; omega)
            (P := P) (fun q _ => Or.inl (RoleNFA.Steps.refl q))
            (fun a b c w₁ w₂ hp1 hp2 => by
              rcases hp1 with hs1 | ⟨v₁, v₂, v₃, rfl, ha0, hlt1, h0b⟩
              · rcases hp2 with hs2 | ⟨u₁, u₂, u₃, rfl, hb0, hlt2, h0c⟩
                · exact Or.inl (hs1.trans hs2)
                · exact Or.inr ⟨w₁ ++ u₁, u₂, u₃, by simp [List.append_assoc],
                    hs1.trans hb0, hlt2, h0c⟩
              · rcases hp2 with hs2 | ⟨u₁, u₂, u₃, rfl, hb0, hlt2, h0c⟩
                · exact Or.inr ⟨v₁, v₂, v₃ ++ w₂, by simp [List.append_assoc],
                    ha0, hlt1, h0b.trans hs2⟩
                · refine Or.inr ⟨v₁, v₂ ++ (v₃ ++ u₁) ++ u₂, u₃, by simp [List.append_assoc],
                    ha0, ?_, h0c⟩
                  intro x y hxy z hyz
                  obtain ⟨m₁, hm1, hm2⟩ := roleWalk_append_split hxy
                  obtain ⟨m₀, hm0, hm01⟩ := roleWalk_append_split hm1
                  have hmid : LeftStep (v₃ ++ u₁) := haccL _ (h0b.trans hb0)
                  exact hlt1 x m₀ hm0 z (hmid m₀ m₁ hm01 z (hlt2 m₁ y hm2 z hyz)))
            (fun ed hed => by
              cases hl : ed.2.1 with
              | none => exact Or.inl (RoleNFA.Steps.eps (by rwa [← hl]) (RoleNFA.Steps.refl _))
              | some r' => exact Or.inl (RoleNFA.Steps.role (by rwa [← hl]) (RoleNFA.Steps.refl _)))
            (fun v hv => Or.inr ⟨[], v, [], by simp, RoleNFA.Steps.refl 0, hsubL v hv,
              RoleNFA.Steps.refl 0⟩)
            h1 h2 hs
        refine ⟨hwfG, ?_, ?_⟩
        · intro u a b hu hwu
          rcases hP 0 1 (by have := haccWF.1; omega) (by have := haccWF.1; omega) u hu with
            hs | ⟨v₁, v₂, v₃, rfl, h00, hlt, h01⟩
          · exact haccS u a b hs hwu
          · obtain ⟨m₂, hm12, hm3⟩ := roleWalk_append_split hwu
            obtain ⟨m₁, hm1, hm2⟩ := roleWalk_append_split hm12
            exact haccL v₁ h00 a m₁ hm1 b (hlt m₁ m₂ hm2 b (haccS v₃ m₂ b h01 hm3))
        · intro u hu a b hwu z hbz
          rcases hP 0 0 (by have := haccWF.1; omega) (by have := haccWF.1; omega) u hu with
            hs | ⟨v₁, v₂, v₃, rfl, h00a, hlt, h00b⟩
          · exact haccL u hs a b hwu z hbz
          · obtain ⟨m₂, hm12, hm3⟩ := roleWalk_append_split hwu
            obtain ⟨m₁, hm1, hm2⟩ := roleWalk_append_split hm12
            exact haccL v₁ h00a a m₁ hm1 z (hlt m₁ m₂ hm2 z (haccL v₃ h00b m₂ b hm3 z hbz))
      let a2 := if isSym then a1
        else if dir e then
          T.roleChains.foldl (fun acc c =>
            let r₁ := c.1; let r₂ := c.2.1; let t := c.2.2
            if t == e && r₁ == e && decide (rank r₂ < k) then
              acc.glue (buildRoleNFAsUpTo T rank dir k r₂) 1 1
            else if t == invRole e && r₂ == invRole e && decide (rank r₁ < k) then
              acc.glue (revNFA (buildRoleNFAsUpTo T rank dir k r₁)) 1 1
            else acc) a1
        else
          T.roleChains.foldl (fun acc c =>
            let r₁ := c.1; let r₂ := c.2.1; let t := c.2.2
            if t == e && r₂ == e && decide (rank r₁ < k) then
              acc.glue (buildRoleNFAsUpTo T rank dir k r₁) 0 0
            else if t == invRole e && r₁ == invRole e && decide (rank r₂ < k) then
              acc.glue (revNFA (buildRoleNFAsUpTo T rank dir k r₂)) 0 0
            else acc) a1
      have ha2Sound : ∀ u a b, a2.Accepts u → RoleWalk I a u b →
          I.interp (rolePred e) [a, b] := by
        dsimp only [a2]
        split_ifs with hsym hdir
        · exact ha1Sound
        · have hfoldR : ∀ (l : List (ℕ × ℕ × ℕ)) (acc : RoleNFA),
              (∀ c ∈ l, c ∈ T.roleChains) → acc.WellFormed →
              (∀ u a b, acc.Accepts u → RoleWalk I a u b → I.interp (rolePred e) [a, b]) →
              (∀ u, RoleNFA.Steps acc.edges 1 u 1 → RightStep u) →
              let res := l.foldl (fun acc c =>
                if c.2.2 == e && c.1 == e && decide (rank c.2.1 < k) then
                  acc.glue (buildRoleNFAsUpTo T rank dir k c.2.1) 1 1
                else if c.2.2 == invRole e && c.2.1 == invRole e && decide (rank c.1 < k) then
                  acc.glue (revNFA (buildRoleNFAsUpTo T rank dir k c.1)) 1 1
                else acc) acc
              res.WellFormed ∧
              (∀ u a b, res.Accepts u → RoleWalk I a u b → I.interp (rolePred e) [a, b]) ∧
              (∀ u, RoleNFA.Steps res.edges 1 u 1 → RightStep u) := by
            intro l
            induction l with
            | nil => intro acc _ hwfA hS hR; exact ⟨hwfA, hS, hR⟩
            | cons c tl ihL =>
              intro acc hsub hwfA hS hR
              have hc := hsub c List.mem_cons_self
              have hsub' : ∀ c' ∈ tl, c' ∈ T.roleChains :=
                fun c' hc' => hsub c' (List.mem_cons_of_mem _ hc')
              dsimp only [List.foldl_cons]
              split_ifs with h1 h2
              · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
                have hc' : (e, c.2.1, e) ∈ T.roleChains := by
                  rcases c with ⟨r₁, r₂, t⟩; dsimp only at h1 ⊢; rw [h1.1.1, h1.1.2] at hc; exact hc
                have hstep := hGlueRight acc (buildRoleNFAsUpTo T rank dir k c.2.1) hwfA
                  (hprevWF c.2.1) hS hR (fun u hu a b hwu z hza =>
                    hchI e c.2.1 e hc' z a b hza (ih c.2.1 hu hwu))
                exact ihL _ hsub' hstep.1 hstep.2.1 hstep.2.2
              · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h2
                have hc' : (c.1, invRole e, invRole e) ∈ T.roleChains := by
                  rcases c with ⟨r₁, r₂, t⟩; dsimp only at h2 ⊢; rw [h2.1.1, h2.1.2] at hc; exact hc
                have h1R : c.1 ∈ T.base.roles := (hwf.2.1 _ hc).1
                have hstep := hGlueRight acc (revNFA (buildRoleNFAsUpTo T rank dir k c.1)) hwfA
                  (revNFA_wellFormed (hprevWF c.1)) hS hR (fun u hu a b hwu z hza => by
                    rw [revNFA_accepts_iff] at hu
                    have huR : ∀ q ∈ u, q ∈ T.base.roles := fun q hq => by
                      have := hwalkRoles k c.1 (invWord u) h1R hu (invRole q)
                        (by simp only [
                          invWord_def, List.mem_map, List.mem_reverse]; exact ⟨q, hq, rfl⟩)
                      simpa [invRole_invRole] using hwf.1.2.2.1 _ this
                    have hr1 : I.interp (rolePred c.1) [b, a] :=
                      ih c.1 hu (hwalkInv u a b huR hwu)
                    exact (hinvI e b z heR).mp
                      (hchI c.1 (invRole e) (invRole e) hc' b a z hr1 ((hinvI e a z heR).mpr hza)))
                exact ihL _ hsub' hstep.1 hstep.2.1 hstep.2.2
              · exact ihL acc hsub' hwfA hS hR
          have ha1R : ∀ u, RoleNFA.Steps a1.edges 1 u 1 → RightStep u := by
            intro u hu a b hwu z hza
            obtain ⟨_, rfl⟩ := steps_from_one_of_noOut1 (fun ed hed => (ha1No.2 ed hed).1) hu
            cases hwu; exact hza
          exact (hfoldR T.roleChains a1 (fun _ h => h) ha1No.1 ha1Sound ha1R).2.1
        · have hfoldL : ∀ (l : List (ℕ × ℕ × ℕ)) (acc : RoleNFA),
              (∀ c ∈ l, c ∈ T.roleChains) → acc.WellFormed →
              (∀ u a b, acc.Accepts u → RoleWalk I a u b → I.interp (rolePred e) [a, b]) →
              (∀ u, RoleNFA.Steps acc.edges 0 u 0 → LeftStep u) →
              let res := l.foldl (fun acc c =>
                if c.2.2 == e && c.2.1 == e && decide (rank c.1 < k) then
                  acc.glue (buildRoleNFAsUpTo T rank dir k c.1) 0 0
                else if c.2.2 == invRole e && c.1 == invRole e && decide (rank c.2.1 < k) then
                  acc.glue (revNFA (buildRoleNFAsUpTo T rank dir k c.2.1)) 0 0
                else acc) acc
              res.WellFormed ∧
              (∀ u a b, res.Accepts u → RoleWalk I a u b → I.interp (rolePred e) [a, b]) ∧
              (∀ u, RoleNFA.Steps res.edges 0 u 0 → LeftStep u) := by
            intro l
            induction l with
            | nil => intro acc _ hwfA hS hL; exact ⟨hwfA, hS, hL⟩
            | cons c tl ihL =>
              intro acc hsub hwfA hS hL
              have hc := hsub c List.mem_cons_self
              have hsub' : ∀ c' ∈ tl, c' ∈ T.roleChains :=
                fun c' hc' => hsub c' (List.mem_cons_of_mem _ hc')
              dsimp only [List.foldl_cons]
              split_ifs with h1 h2
              · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
                have hc' : (c.1, e, e) ∈ T.roleChains := by
                  rcases c with ⟨r₁, r₂, t⟩; dsimp only at h1 ⊢; rw [h1.1.1, h1.1.2] at hc; exact hc
                have hstep := hGlueLeft acc (buildRoleNFAsUpTo T rank dir k c.1) hwfA
                  (hprevWF c.1) hS hL (fun u hu a b hwu z hbz =>
                    hchI c.1 e e hc' a b z (ih c.1 hu hwu) hbz)
                exact ihL _ hsub' hstep.1 hstep.2.1 hstep.2.2
              · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h2
                have hc' : (invRole e, c.2.1, invRole e) ∈ T.roleChains := by
                  rcases c with ⟨r₁, r₂, t⟩; dsimp only at h2 ⊢; rw [h2.1.1, h2.1.2] at hc; exact hc
                have h2R : c.2.1 ∈ T.base.roles := (hwf.2.1 _ hc).2.1
                have hstep := hGlueLeft acc (revNFA (buildRoleNFAsUpTo T rank dir k c.2.1)) hwfA
                  (revNFA_wellFormed (hprevWF c.2.1)) hS hL (fun u hu a b hwu z hbz => by
                    rw [revNFA_accepts_iff] at hu
                    have huR : ∀ q ∈ u, q ∈ T.base.roles := fun q hq => by
                      have := hwalkRoles k c.2.1 (invWord u) h2R hu (invRole q)
                        (by simp only [
                          invWord_def, List.mem_map, List.mem_reverse]; exact ⟨q, hq, rfl⟩)
                      simpa [invRole_invRole] using hwf.1.2.2.1 _ this
                    have hr2 : I.interp (rolePred c.2.1) [b, a] :=
                      ih c.2.1 hu (hwalkInv u a b huR hwu)
                    exact (hinvI e z a heR).mp
                      (hchI (invRole e) c.2.1 (invRole e) hc' z b a
                        ((hinvI e z b heR).mpr hbz) hr2))
                exact ihL _ hsub' hstep.1 hstep.2.1 hstep.2.2
              · exact ihL acc hsub' hwfA hS hL
          have ha1L : ∀ u, RoleNFA.Steps a1.edges 0 u 0 → LeftStep u := by
            intro u hu a b hwu z hbz
            obtain ⟨_, rfl⟩ := steps_to_zero_of_noIn0 (fun ed hed => (ha1No.2 ed hed).2) hu
            cases hwu; exact hbz
          exact (hfoldL T.roleChains a1 (fun _ h => h) ha1No.1 ha1Sound ha1L).2.1
      -- Step 3: optional transitivity back-edge `(1, none, 0)`
      intro u a b hu hwu
      have hEvenEq : buildEvenNFA T rank dir k (buildRoleNFAsUpTo T rank dir k) e =
          if (T.roleChains.contains (e, e, e) ||
              T.roleChains.contains (invRole e, invRole e, invRole e)) = true then
            RoleNFA.mk a2.numStates ((1, none, 0) :: a2.edges) else a2 := rfl
      rw [hEvenEq] at hu
      split_ifs at hu with htr
      · have htr' : (e, e, e) ∈ T.roleChains ∨
        (invRole e, invRole e, invRole e) ∈ T.roleChains := by
          simpa [Bool.or_eq_true, List.contains_iff_mem] using htr
        have htransE : ∀ x₁ x₂ x₃, I.interp (rolePred e) [x₁, x₂] →
            I.interp (rolePred e) [x₂, x₃] → I.interp (rolePred e) [x₁, x₃] := by
          intro x₁ x₂ x₃ h12 h23
          rcases htr' with h1 | h2
          · exact hchI e e e h1 x₁ x₂ x₃ h12 h23
          · exact (hinvI e x₃ x₁ heR).mp
              (hchI _ _ _ h2 x₃ x₂ x₁ ((hinvI e x₃ x₂ heR).mpr h23) ((hinvI e x₂ x₁ heR).mpr h12))
        have hplus : PlusAccept a2 u := (steps_addBackEps_iff a2 u).mp hu
        clear hu
        induction hplus generalizing a b with
        | single hs => exact ha2Sound _ a b hs hwu
        | append hs _ ihp =>
          obtain ⟨m, hm1, hm2⟩ := roleWalk_append_split hwu
          exact htransE a m b (ha2Sound _ a m hs hm1) (ihp m b hm2)
      · exact ha2Sound u a b hu hwu
    dsimp only [buildRoleNFAsUpTo_eq1, buildRoleNFAsUpTo_eq2] at hacc
    split_ifs at hacc with hR hlt heq heven
    · exact ih r hacc hw
    · exact hEvenSound r hR w x y hacc hw
    · have hiR := hwf.1.2.2.1 r hR
      rw [revNFA_accepts_iff] at hacc
      have hwi := hwalkInv w x y (hwalkRoles (k + 1) r w hR (by
        dsimp only [buildRoleNFAsUpTo_eq1, buildRoleNFAsUpTo_eq2]; simp only [hR, heq, heven,
          Nat.lt_irrefl, ↓reduceIte]
        rwa [revNFA_accepts_iff])) hw
      exact (hinvI r y x hR).mp (hEvenSound (invRole r) hiR (invWord w) y x hacc hwi)
    · rw [singleRoleNFA_accepts_iff] at hacc; subst hacc
      cases hw with | cons hr hn => cases hn; exact hr
    · rw [singleRoleNFA_accepts_iff] at hacc; subst hacc
      cases hw with | cons hr hn => cases hn; exact hr

/-- Soundness of `buildRoleNFAs`: every accepted role-word walk implies the head role in any model
of `T`. -/
theorem buildRoleNFAs_sound {T : HornSROIQTBox} (hwf : T.WellFormed)
    {Δ : Type*} {I : Interpretation Δ} (hI : I.satisfiesTBox T.toTBox)
    {rank : ℕ → ℕ} (hrankInv : ∀ r, rank (invRole r) = rank r) (dir : ℕ → Bool)
    (B r : ℕ) {w : List ℕ} (hacc : (buildRoleNFAs T rank dir B r).Accepts w)
    {x y : Δ} (hw : RoleWalk I x w y) :
    I.interp (rolePred r) [x, y] :=
  buildRoleNFAsUpTo_sound hwf hI hrankInv dir B r hacc hw

/-- Simple-role invariance: if `r` is simple in `T`, then every word accepted by
`buildRoleNFAsUpTo T rank dir k r` is a singleton `[s]` whose role entails `r` in every
interpretation satisfying the inverse-role and simple role-inclusion axioms of `T.base`. -/
theorem buildRoleNFAs_simple.{u} {T : HornSROIQTBox} (hwf : T.WellFormed)
    (rank : ℕ → ℕ) (dir : ℕ → Bool) :
    ∀ k r w, ¬ T.IsNonSimple r → (buildRoleNFAsUpTo T rank dir k r).Accepts w →
      ∃ s, w = [s] ∧ ∀ {Δ : Type u} (I : Interpretation Δ),
        (∀ r' ∈ T.base.roles, ∀ a b : Δ,
          I.interp (rolePred r') [a, b] → I.interp (rolePred (invRole r')) [b, a]) →
        (∀ r₁ r₂, HornALCHOIQAxiom.roleSub r₁ r₂ ∈ T.base.axioms → ∀ a b : Δ,
          I.interp (rolePred r₁) [a, b] → I.interp (rolePred r₂) [a, b]) →
        ∀ x y : Δ, I.interp (rolePred s) [x, y] → I.interp (rolePred r) [x, y] := by
  intro k
  induction k with
  | zero =>
    intro r w _ hw
    rw [buildRoleNFAsUpTo_eq1, singleRoleNFA_accepts_iff] at hw
    exact ⟨r, hw, fun _ _ _ _ _ h => h⟩
  | succ k ih =>
    have hprevWF : ∀ s, (buildRoleNFAsUpTo T rank dir k s).WellFormed :=
      fun s => (buildRoleNFAsUpTo_wellFormed hwf rank dir k s).1
    have hEvenSimple : ∀ e, e ∈ T.base.roles → ¬ T.IsNonSimple e → ∀ w,
        (buildEvenNFA T rank dir k (buildRoleNFAsUpTo T rank dir k) e).Accepts w →
        ∃ s, w = [s] ∧ ∀ {Δ : Type u} (I : Interpretation Δ),
          (∀ r' ∈ T.base.roles, ∀ a b : Δ,
            I.interp (rolePred r') [a, b] → I.interp (rolePred (invRole r')) [b, a]) →
          (∀ r₁ r₂, HornALCHOIQAxiom.roleSub r₁ r₂ ∈ T.base.axioms → ∀ a b : Δ,
            I.interp (rolePred r₁) [a, b] → I.interp (rolePred r₂) [a, b]) →
          ∀ x y : Δ, I.interp (rolePred s) [x, y] → I.interp (rolePred e) [x, y] := by
      intro e heR hsimp w hw
      have hsimpI : ¬ T.IsNonSimple (invRole e) :=
        fun h => hsimp (by simpa [invRole_invRole] using HornSROIQTBox.IsNonSimple.inv h)
      have hnoChE : ∀ c ∈ T.roleChains, c.2.2 ≠ e ∧ c.2.2 ≠ invRole e := by
        intro c hc
        refine ⟨fun heq => hsimp (heq ▸ HornSROIQTBox.IsNonSimple.chain hc),
          fun heq => hsimpI (heq ▸ HornSROIQTBox.IsNonSimple.chain hc)⟩
      have hnoTr : (T.roleChains.contains (e, e, e) ||
          T.roleChains.contains (invRole e, invRole e, invRole e)) = false := by
        simp only [Bool.or_eq_false_iff, list_contains_eq_false_iff]
        exact ⟨fun h => (hnoChE _ h).1 rfl, fun h => (hnoChE _ h).2 rfl⟩
      have hfoldId : ∀ (f : RoleNFA → ℕ × ℕ × ℕ → RoleNFA),
          (∀ acc c, c ∈ T.roleChains → f acc c = acc) →
          ∀ (l : List (ℕ × ℕ × ℕ)), (∀ c ∈ l, c ∈ T.roleChains) →
            ∀ (acc : RoleNFA), l.foldl f acc = acc := by
        intro f hf l
        induction l with
        | nil => intro _ acc; rfl
        | cons c tl ihL =>
          intro hsub acc
          rw [List.foldl_cons, hf acc c (hsub c List.mem_cons_self)]
          exact ihL (fun c' hc' => hsub c' (List.mem_cons_of_mem _ hc')) acc
      let base := buildBaseEvenNFA T rank k (buildRoleNFAsUpTo T rank dir k) e
      have hBaseSpec := buildBaseEvenNFA_spec T rank k (buildRoleNFAsUpTo T rank dir k) hprevWF e
      have hBaseSimple : ∀ u, base.Accepts u →
          ∃ s, u = [s] ∧ ∀ {Δ : Type u} (I : Interpretation Δ),
            (∀ r' ∈ T.base.roles, ∀ a b : Δ,
              I.interp (rolePred r') [a, b] → I.interp (rolePred (invRole r')) [b, a]) →
            (∀ r₁ r₂, HornALCHOIQAxiom.roleSub r₁ r₂ ∈ T.base.axioms → ∀ a b : Δ,
              I.interp (rolePred r₁) [a, b] → I.interp (rolePred r₂) [a, b]) →
            ∀ x y : Δ, I.interp (rolePred s) [x, y] → I.interp (rolePred e) [x, y] := by
        intro u hu
        rw [hBaseSpec.2] at hu
        rcases hu with rfl | ⟨s', hax, _, hs⟩ | ⟨s', hax, _, hs⟩ |
          ⟨r₁, r₂, hc, _⟩ | ⟨r₁, r₂, hc, _⟩
        · exact ⟨e, rfl, fun _ _ _ _ _ h => h⟩
        · have hsSimp : ¬ T.IsNonSimple s' := fun h => hsimp (HornSROIQTBox.IsNonSimple.sub h hax)
          obtain ⟨s, rfl, hI⟩ := ih s' u hsSimp hs
          exact ⟨s, rfl, fun I hinv hsub x y hxy =>
            hsub s' e hax x y (hI I hinv hsub x y hxy)⟩
        · have hsSimp : ¬ T.IsNonSimple s' := fun h => hsimpI (HornSROIQTBox.IsNonSimple.sub h hax)
          obtain ⟨s, heq, hI⟩ := ih s' (invWord u) hsSimp hs
          have huEq : u = [invRole s] := by
            have := congrArg invWord heq
            rw [invWord_invWord] at this
            simpa [invWord_def] using this
          have hs'R : s' ∈ T.base.roles := (hwf.1.2.2.2 _ hax).1
          have hE := (buildRoleNFAsUpTo_wellFormed hwf rank dir k s').2 hs'R
          have hsR : s ∈ T.base.roles := by
            have hgen : ∀ q₁ l q₂, RoleNFA.Steps (buildRoleNFAsUpTo T rank dir k s').edges
                q₁ l q₂ → ∀ z ∈ l, z ∈ T.base.roles := by
              intro q₁ l q₂ hst
              induction hst with
              | refl => intro _ h; cases h
              | eps _ _ ihg => exact ihg
              | role hr _ ihg =>
                intro z hz; rcases List.mem_cons.mp hz with rfl | htl
                · exact hE _ hr z rfl
                · exact ihg z htl
            exact hgen 0 [s] 1 (heq ▸ hs) s List.mem_cons_self
          refine ⟨invRole s, huEq, fun I hinv hsub x y hxy => ?_⟩
          have hinvS : I.interp (rolePred s) [y, x] := by
            simpa [invRole_invRole] using hinv (invRole s) (hwf.1.2.2.1 s hsR) x y hxy
          have h1 := hsub s' (invRole e) hax y x (hI I hinv hsub y x hinvS)
          simpa [invRole_invRole] using hinv (invRole e) (hwf.1.2.2.1 e heR) y x h1
        · exact absurd rfl (hnoChE _ hc).1
        · exact absurd rfl (hnoChE _ hc).2
      dsimp only [buildEvenNFA_def] at hw
      simp only [hnoTr, Bool.false_eq_true, ↓reduceIte] at hw
      split_ifs at hw with hsym hdir
      · rw [accepts_glue_01_iff hBaseSpec.1 (revNFA_wellFormed hBaseSpec.1.1),
          revNFA_accepts_iff] at hw
        rcases hw with hb | hbi
        · exact hBaseSimple w hb
        · obtain ⟨s, heq, hI⟩ := hBaseSimple (invWord w) hbi
          have hwEq : w = [invRole s] := by
            have := congrArg invWord heq
            rw [invWord_invWord] at this
            simpa [invWord_def] using this
          have hsym' : .roleSub (invRole e) e ∈ T.base.axioms ∨
              .roleSub e (invRole e) ∈ T.base.axioms := by
            simpa [Bool.or_eq_true, List.contains_iff_mem] using hsym
          have hsR : s ∈ T.base.roles := by
            rw [heq] at hbi
            rw [hBaseSpec.2] at hbi
            rcases hbi with heq' | ⟨s', hax, _, hs'⟩ | ⟨s', hax, _, hs'⟩ |
              ⟨_, _, hc, _⟩ | ⟨_, _, hc, _⟩
            · injection heq' with heq''; exact heq'' ▸ heR
            · have hE' := (buildRoleNFAsUpTo_wellFormed hwf rank dir k s').2 (hwf.1.2.2.2 _ hax).1
              have hgen : ∀ q₁ l q₂, RoleNFA.Steps (buildRoleNFAsUpTo T rank dir k s').edges
                  q₁ l q₂ → ∀ z ∈ l, z ∈ T.base.roles := by
                intro q₁ l q₂ hst; induction hst with
                | refl => intro _ h; cases h
                | eps _ _ ihg => exact ihg
                | role hr _ ihg =>
                  intro z hz; rcases List.mem_cons.mp hz with rfl | htl
                  · exact hE' _ hr z rfl
                  · exact ihg z htl
              exact hgen 0 [s] 1 hs' s List.mem_cons_self
            · have hE' := (buildRoleNFAsUpTo_wellFormed hwf rank dir k s').2 (hwf.1.2.2.2 _ hax).1
              have hgen : ∀ q₁ l q₂, RoleNFA.Steps (buildRoleNFAsUpTo T rank dir k s').edges
                  q₁ l q₂ → ∀ z ∈ l, z ∈ T.base.roles := by
                intro q₁ l q₂ hst; induction hst with
                | refl => intro _ h; cases h
                | eps _ _ ihg => exact ihg
                | role hr _ ihg =>
                  intro z hz; rcases List.mem_cons.mp hz with rfl | htl
                  · exact hE' _ hr z rfl
                  · exact ihg z htl
              have := hgen 0 [invRole s] 1 (by
                simpa [RoleNFA.Accepts_def, invWord_def] using hs') (invRole s)
                List.mem_cons_self
              simpa [invRole_invRole] using hwf.1.2.2.1 _ this
            · exact absurd rfl (hnoChE _ hc).1
            · exact absurd rfl (hnoChE _ hc).2
          refine ⟨invRole s, hwEq, fun I hinv hsub x y hxy => ?_⟩
          have hinvS : I.interp (rolePred s) [y, x] := by
            simpa [invRole_invRole] using hinv (invRole s) (hwf.1.2.2.1 s hsR) x y hxy
          have heyx : I.interp (rolePred e) [y, x] := hI I hinv hsub y x hinvS
          rcases hsym' with h1 | h2
          · exact hsub (invRole e) e h1 x y (hinv e heR y x heyx)
          · have h3 := hsub e (invRole e) h2 y x heyx
            simpa [invRole_invRole] using hinv (invRole e) (hwf.1.2.2.1 e heR) y x h3
      · rw [hfoldId _ (fun acc c hc => by
          have ⟨h1, h2⟩ := hnoChE c hc
          simp [beq_iff_eq, h1, h2]) T.roleChains (fun _ h => h)] at hw
        exact hBaseSimple w hw
      · rw [hfoldId _ (fun acc c hc => by
          have ⟨h1, h2⟩ := hnoChE c hc
          simp [beq_iff_eq, h1, h2]) T.roleChains (fun _ h => h)] at hw
        exact hBaseSimple w hw
    intro r w hsimp hw
    dsimp only [buildRoleNFAsUpTo_eq1, buildRoleNFAsUpTo_eq2] at hw
    split_ifs at hw with hR hlt heq heven
    · exact ih r w hsimp hw
    · exact hEvenSimple r hR hsimp w hw
    · have hiR := hwf.1.2.2.1 r hR
      have hsimpI : ¬ T.IsNonSimple (invRole r) :=
        fun h => hsimp (by simpa [invRole_invRole] using HornSROIQTBox.IsNonSimple.inv h)
      rw [revNFA_accepts_iff] at hw
      obtain ⟨s, heq', hI⟩ := hEvenSimple (invRole r) hiR hsimpI (invWord w) hw
      have hwEq : w = [invRole s] := by
        have := congrArg invWord heq'
        rw [invWord_invWord] at this
        simpa [invWord_def] using this
      have hsR : s ∈ T.base.roles := by
        have hE := (buildRoleNFAsUpTo_wellFormed hwf rank dir (k + 1) r).2 hR
        have hgen : ∀ q₁ l q₂, RoleNFA.Steps (buildRoleNFAsUpTo T rank dir (k + 1) r).edges
            q₁ l q₂ → ∀ z ∈ l, z ∈ T.base.roles := by
          intro q₁ l q₂ hst; induction hst with
          | refl => intro _ h; cases h
          | eps _ _ ihg => exact ihg
          | role hr _ ihg =>
            intro z hz; rcases List.mem_cons.mp hz with rfl | htl
            · exact hE _ hr z rfl
            · exact ihg z htl
        have hmem := hgen 0 [invRole s] 1 (by
          dsimp only [buildRoleNFAsUpTo_eq1, buildRoleNFAsUpTo_eq2]; simp only [hR, heq, heven,
            Nat.lt_irrefl, ↓reduceIte]
          change (revNFA _).Accepts [invRole s]
          rw [revNFA_accepts_iff]; simpa [invWord_def, invRole_invRole] using heq' ▸ hw)
          (invRole s) List.mem_cons_self
        simpa [invRole_invRole] using hwf.1.2.2.1 _ hmem
      refine ⟨invRole s, hwEq, fun I hinv hsub x y hxy => ?_⟩
      have hinvS : I.interp (rolePred s) [y, x] := by
        simpa [invRole_invRole] using hinv (invRole s) (hwf.1.2.2.1 s hsR) x y hxy
      have h1 := hI I hinv hsub y x hinvS
      simpa [invRole_invRole] using hinv (invRole r) hiR y x h1
    · rw [singleRoleNFA_accepts_iff] at hw
      exact ⟨r, hw, fun _ _ _ _ _ h => h⟩
    · rw [singleRoleNFA_accepts_iff] at hw
      exact ⟨r, hw, fun _ _ _ _ _ h => h⟩

/-- Single-exponential state-count bound for `buildRoleNFAsUpTo`. -/
theorem buildRoleNFAsUpTo_numStates_le (T : HornSROIQTBox) (rank : ℕ → ℕ) (dir : ℕ → Bool)
    (k r : ℕ) :
    (buildRoleNFAsUpTo T rank dir k r).numStates ≤
      (4 * T.base.axioms.length + 6 * T.roleChains.length + 4) ^ (k + 1) := by
  let M := 4 * T.base.axioms.length + 6 * T.roleChains.length + 4
  have hM : 4 ≤ M := by omega
  induction k generalizing r with
  | zero =>
    simp only [buildRoleNFAsUpTo_eq1, singleRoleNFA_def, Nat.zero_add, pow_one]; omega
  | succ k ih =>
    let Bk := M ^ (k + 1)
    have hBk1 : 1 ≤ Bk := Nat.one_le_pow _ _ (by omega)
    have hfold_add : ∀ {α : Type} (l : List α) (f : RoleNFA → α → RoleNFA) (step : ℕ),
        (∀ acc x, (f acc x).numStates ≤ acc.numStates + step) →
        ∀ acc, (l.foldl f acc).numStates ≤ acc.numStates + l.length * step := by
      intro α l f step hstep
      induction l with
      | nil => intro acc; simp
      | cons a tl ihL =>
        intro acc
        simp only [List.foldl_cons, List.length_cons]
        have h1 := ihL (f acc a)
        have h2 := hstep acc a
        have h3 : (tl.length + 1) * step = tl.length * step + step := by ring
        omega
    have hEvenLe : ∀ e, (buildEvenNFA T rank dir k (buildRoleNFAsUpTo T rank dir k) e).numStates ≤
        M ^ (k + 2) := by
      intro e
      have hBaseLe : (buildBaseEvenNFA T rank k (buildRoleNFAsUpTo T rank dir k) e).numStates ≤
          2 + T.base.axioms.length * Bk + T.roleChains.length * (2 * Bk) := by
        dsimp only [buildBaseEvenNFA_def]
        refine (hfold_add T.roleChains _ (2 * Bk) (fun acc c => by
            split_ifs
            · have h1' : (buildRoleNFAsUpTo T rank dir k c.1).numStates ≤ Bk := ih c.1
              have h2' : (buildRoleNFAsUpTo T rank dir k c.2.1).numStates ≤ Bk := ih c.2.1
              simp only [RoleNFA.glueSeq_def]; omega
            · have h1' : (buildRoleNFAsUpTo T rank dir k c.1).numStates ≤ Bk := ih c.1
              have h2' : (buildRoleNFAsUpTo T rank dir k c.2.1).numStates ≤ Bk := ih c.2.1
              simp only [RoleNFA.glueSeq_def, revNFA_def]; omega
            · omega) _).trans ?_
        have h1 := hfold_add T.base.axioms (fun acc ax => match ax with
          | HornALCHOIQAxiom.roleSub s t =>
              if t == e && decide (rank s < k) then acc.glue (buildRoleNFAsUpTo T rank dir k s) 0 1
              else if t == invRole e && decide (rank s < k) then
                acc.glue (revNFA (buildRoleNFAsUpTo T rank dir k s)) 0 1
              else acc
          | _ => acc) Bk (fun acc ax => by
            cases ax with
            | roleSub s t =>
              dsimp only; split_ifs
              · have := ih s; simp [RoleNFA.glue_def, Bk]; omega
              · have := ih s; simp [RoleNFA.glue_def, revNFA_def, Bk]; omega
              · omega
            | _ => dsimp only; omega) (singleRoleNFA e)
        have h0 : (singleRoleNFA e).numStates = 2 := rfl
        exact Nat.add_le_add_right (h1.trans (by rw [h0])) _
      have ha2Le : ∀ (acc : RoleNFA), acc.numStates ≤
            4 + 2 * T.base.axioms.length * Bk + 4 * T.roleChains.length * Bk →
          (if dir e then
            T.roleChains.foldl (fun acc c =>
              if c.2.2 == e && c.1 == e && decide (rank c.2.1 < k) then
                acc.glue (buildRoleNFAsUpTo T rank dir k c.2.1) 1 1
              else if c.2.2 == invRole e && c.2.1 == invRole e && decide (rank c.1 < k) then
                acc.glue (revNFA (buildRoleNFAsUpTo T rank dir k c.1)) 1 1
              else acc) acc
          else
            T.roleChains.foldl (fun acc c =>
              if c.2.2 == e && c.2.1 == e && decide (rank c.1 < k) then
                acc.glue (buildRoleNFAsUpTo T rank dir k c.1) 0 0
              else if c.2.2 == invRole e && c.1 == invRole e && decide (rank c.2.1 < k) then
                acc.glue (revNFA (buildRoleNFAsUpTo T rank dir k c.2.1)) 0 0
              else acc) acc).numStates ≤
            4 + 2 * T.base.axioms.length * Bk + 5 * T.roleChains.length * Bk := by
        intro acc hacc
        cases dir e <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · refine (hfold_add T.roleChains _ Bk (fun a c => by
            split_ifs
            · have := ih c.1; simp [RoleNFA.glue_def, Bk]; omega
            · have := ih c.2.1; simp [RoleNFA.glue_def, revNFA_def, Bk]; omega
            · omega) acc).trans ?_
          nlinarith
        · refine (hfold_add T.roleChains _ Bk (fun a c => by
            split_ifs
            · have := ih c.2.1; simp [RoleNFA.glue_def, Bk]; omega
            · have := ih c.1; simp [RoleNFA.glue_def, revNFA_def, Bk]; omega
            · omega) acc).trans ?_
          nlinarith
      have hFinal : 4 + 2 * T.base.axioms.length * Bk + 5 * T.roleChains.length * Bk ≤
          M ^ (k + 2) := by
        have hpow : M ^ (k + 2) = M * Bk := by
          dsimp only [Bk]; rw [pow_succ']
        have hMexp : M * Bk =
            4 * T.base.axioms.length * Bk + 6 * T.roleChains.length * Bk + 4 * Bk := by
          dsimp only [M]; ring
        rw [hpow, hMexp]; nlinarith
      dsimp only [buildEvenNFA_def]
      have htrLe : ∀ (A : RoleNFA), A.numStates ≤ M ^ (k + 2) →
          (if (T.roleChains.contains (e, e, e) ||
              T.roleChains.contains (invRole e, invRole e, invRole e)) = true then
            RoleNFA.mk A.numStates ((1, none, 0) :: A.edges)
          else A).numStates ≤ M ^ (k + 2) := by
        intro A hA; split_ifs <;> exact hA
      apply htrLe
      by_cases hsym : (T.base.axioms.contains (.roleSub (invRole e) e) ||
          T.base.axioms.contains (.roleSub e (invRole e))) = true
      · simp only [hsym, ↓reduceIte, RoleNFA.glue_def, revNFA_def]
        have h2Base : 2 * (buildBaseEvenNFA T rank k (buildRoleNFAsUpTo T rank dir k) e).numStates ≤
            4 + 2 * T.base.axioms.length * Bk + 4 * T.roleChains.length * Bk := by nlinarith
        nlinarith
      · have hsymF : (T.base.axioms.contains (.roleSub (invRole e) e) ||
            T.base.axioms.contains (.roleSub e (invRole e))) = false :=
          Bool.eq_false_iff.mpr hsym
        simp only [hsymF, Bool.false_eq_true, ↓reduceIte]
        exact (ha2Le _ (by nlinarith)).trans hFinal
    dsimp only [buildRoleNFAsUpTo_eq1, buildRoleNFAsUpTo_eq2]
    split_ifs with hR hlt heq heven
    · exact (ih r).trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
    · exact hEvenLe r
    · simpa [revNFA_def] using hEvenLe (invRole r)
    · simp only [singleRoleNFA_def]; exact (by omega : 2 ≤ M).trans
        (Nat.le_self_pow (by omega : k + 2 ≠ 0) M)
    · simp only [singleRoleNFA_def]; exact (by omega : 2 ≤ M).trans
        (Nat.le_self_pow (by omega : k + 2 ≠ 0) M)

/-- Single-exponential state-count bound for `buildRoleNFAs`. -/
theorem buildRoleNFAs_numStates_le (T : HornSROIQTBox) (rank : ℕ → ℕ) (dir : ℕ → Bool)
    (B r : ℕ) :
    (buildRoleNFAs T rank dir B r).numStates ≤
      (4 * T.base.axioms.length + 6 * T.roleChains.length + 4) ^ (B + 1) :=
  buildRoleNFAsUpTo_numStates_le T rank dir B r

end Papers.arxiv_2203_09361
