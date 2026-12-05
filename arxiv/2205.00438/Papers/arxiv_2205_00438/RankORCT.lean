module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Mansur Zubairu, Abdullahi Umar,
   Muhammad Jada Aliyu, "On the combinatorial and rank properties of certain subsemigroups of
   full contractions of a finite chain", arXiv:2205.00438, https://arxiv.org/abs/2205.00438.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00438.RankOCT

import Mathlib.Data.Fintype.Fin

/-!
# Rank of $\mathrm{Reg}(\mathcal{ORCT}_n)$ and its Ideals $M(n, p)$

Section 3.2 of Zubairu–Umar–Aliyu (`arXiv:2205.00438v1`): the class $L_{\delta^*}$, ideals
$M(n, p)$, Rees quotients $W_p = M(n, p) / M(n, p - 1)$, repaired generating and rank results,
and counterexamples to the unguarded claims.

## Main declarations

- `lDeltaStarSet`, `mem_rEtaSet_iff_greenL_regORCT`, `deltaMap_greenR_deltaStarMap`,
  `mem_lDeltaStarSet_iff_greenR`, `mRankSub`, `nontrivial_mRankSub`, `mRankSub_one_eq_lRankSub_one`,
  `wIdeal`, `wReesQuotient`, `nontrivial_wReesQuotient`, `reesMkW`, `reesZeroW`,
  `exists_rEta_lDeltaStar_mul_eq_of_mem_kpStarSet`,
  `kpStarSet_subset_closure_rEta_union_lDeltaStar`, `lemma_jp2_counterexample_orderPres`,
  `lemma_jp2_counterexample`, `not_lemma_jp2`, `kpSet_subset_closure_kpStarSet`,
  `jpSet_subset_closure_rEta_union_lDeltaStar`, `lemma_jp3_ne_jpSet`, `lemma_jp3_counterexample`,
  `lemma_jp3_counterexample_four`, `not_lemma_jp3`, `wGenSet`, `wGenSet_card`,
  `closure_wGenSet_eq_top`, `reesMkW_deltaStarMap_mem_wGenSet`,
  `closure_wGenSet_erase_deltaStar_eq_top`, `orctCycleMap`, `orctCycleGen`, `card_orctCycleGen`,
  `jpSet_subset_closure_orctCycleMap`, `jpSet_subset_closure_orctCycleGen`, `rank_wReesQuotient`,
  `not_isMinGeneratingSet_wGenSet`, `lemma_lrees2_counterexample`,
  `lemma_lrees2_counterexample_four_three`, `not_lemma_lrees2`, `jpSet_subset_closure_jpSet_succ`,
  `closure_jpSet_subset_closure_jpSet_succ`, `closure_jpSet_eq_top_of_mRankSub`,
  `closure_eq_top_of_reesMkW_closure_eq_top`, `closure_orctCycleGen_eq_top`, `rank_mRankSub`,
  `theorem_trank2_counterexample`, `not_theorem_trank2`, `rank_mRankSub_pred`,
  `corollary_cr3_counterexample`, `not_corollary_cr3`, `rank_regORCTSubsemigroup`,
  `rank_regORCTSubsemigroup_one`, `corollary_cr4_counterexample`, `not_corollary_cr4`,
  `rank_idempORCTSubsemigroup_one`, `rank_idempORCTSubsemigroup_three`,
  `not_forall_rank_idempORCTSubsemigroup_eq_three`.

## Source correspondence & formalization notes (`arXiv:2205.00438v1`, Section 3.2, `main.tex`)

- Green's-relation characterization (`main.tex:401`): `mem_rEtaSet_iff_greenL_regORCT`,
  `deltaMap_greenR_deltaStarMap`, `mem_lDeltaStarSet_iff_greenR`.
- `\label{jp2}`, `\label{jp3}`: inclusions only (`lemma_jp2_counterexample*`, `not_lemma_jp2`,
  `kpSet_subset_closure_kpStarSet`, `lemma_jp3_ne_jpSet`, `lemma_jp3_counterexample`,
  `lemma_jp3_counterexample_four`, `not_lemma_jp3`).
- `\eqref{mp}`, `\label{lrees2}`: $\delta^* = \tau^* \eta$ makes $\delta^*$ redundant
  (`closure_wGenSet_erase_deltaStar_eq_top`), $\mathrm{rank}(W_p) = n - p + 1$
  (`rank_wReesQuotient`, `lemma_lrees2_counterexample`, `lemma_lrees2_counterexample_four_three`,
  `not_lemma_lrees2`).
- `\label{prees2}` & Remark (lines 483–485): `jpSet_subset_closure_jpSet_succ`,
  `closure_jpSet_eq_top_of_mRankSub`, `closure_eq_top_of_reesMkW_closure_eq_top`.
- `\label{trank2}`, `\label{cr4}`: ranks $n - p + 1$, $2$, and $2$ ($1$ at $n = 1$),
  refuting the unguarded paper values (`theorem_trank2_counterexample`, `not_theorem_trank2`,
  `corollary_cr3_counterexample`, `not_corollary_cr3`, `corollary_cr4_counterexample`,
  `not_corollary_cr4`).
- Section 1 (line 86) stray mention of rank $3$ for $\mathrm{E}(\mathcal{ORCT}_n)$:
  `rank_idempORCTSubsemigroup_one`, `rank_idempORCTSubsemigroup_three`,
  `not_forall_rank_idempORCTSubsemigroup_eq_three`.
- All declarations in this module rely only on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2205_00438

private lemma finite_endOp' (n : ℕ) : Finite (Function.End (Fin n))ᵐᵒᵖ :=
  Finite.of_equiv (Fin n → Fin n) MulOpposite.opEquiv
private lemma unop_mul_apply' {n : ℕ} (α β : (Function.End (Fin n))ᵐᵒᵖ) (i : Fin n) :
    (α * β).unop i = β.unop (α.unop i) := rfl
private lemma shiftOP_eq_of_params' {n : ℕ} (p₁ p₂ a₁ a₂ b₁ b₂ : ℕ) (hp₁ : 1 ≤ p₁)
    (hb₁ : b₁ + p₁ ≤ n) (hp₂ : 1 ≤ p₂) (hb₂ : b₂ + p₂ ≤ n) (hp : p₁ = p₂) (ha : a₁ = a₂)
    (hb : b₁ = b₂) : shiftOP p₁ a₁ b₁ hp₁ hb₁ = shiftOP p₂ a₂ b₂ hp₂ hb₂ := by subst hp ha hb; rfl
private lemma shiftOR_eq_of_params' {n : ℕ} (p₁ p₂ a₁ a₂ b₁ b₂ : ℕ) (hp₁ : 1 ≤ p₁)
    (hb₁ : b₁ + p₁ ≤ n) (hp₂ : 1 ≤ p₂) (hb₂ : b₂ + p₂ ≤ n) (hp : p₁ = p₂) (ha : a₁ = a₂)
    (hb : b₁ = b₂) : shiftOR p₁ a₁ b₁ hp₁ hb₁ = shiftOR p₂ a₂ b₂ hp₂ hb₂ := by subst hp ha hb; rfl

section SetsAndReesQuotient

/-- The class $L_{\delta^*} = \{\alpha \in K_p^* : \ker \alpha = \ker \delta^*\}$. -/
def lDeltaStarSet (n p : ℕ) (hp : 1 ≤ p) (hpn : p ≤ n) : Set (Function.End (Fin n))ᵐᵒᵖ :=
  {α ∈ kpStarSet n p | Setoid.ker α.unop = Setoid.ker (deltaStarMap hp hpn).unop}
lemma lDeltaStarSet_def (n p : ℕ) (hp : 1 ≤ p) (hpn : p ≤ n) : lDeltaStarSet n p hp hpn =
    {α ∈ kpStarSet n p | Setoid.ker α.unop = Setoid.ker (deltaStarMap hp hpn).unop} := by rfl
@[simp, grind =] theorem mem_lDeltaStarSet_iff {n p : ℕ} {hp : 1 ≤ p} {hpn : p ≤ n}
    {α : (Function.End (Fin n))ᵐᵒᵖ} : α ∈ lDeltaStarSet n p hp hpn ↔
      α ∈ kpStarSet n p ∧ Setoid.ker α.unop = Setoid.ker (deltaStarMap hp hpn).unop := Iff.rfl

/-- Shift-form characterization of `lDeltaStarSet`. -/
theorem mem_lDeltaStarSet_iff_exists_shiftOR {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n)
    {α : (Function.End (Fin n))ᵐᵒᵖ} :
    α ∈ lDeltaStarSet n p hp hpn ↔ ∃ b : ℕ, ∃ hb : b + p ≤ n, α = shiftOR p 0 b hp hb := by
  refine ⟨fun ⟨hkp, hker⟩ ↦ ?_, fun ⟨b, hbn, h⟩ ↦ h ▸ ⟨(mem_kpStarSet_iff_exists_shiftOR hp hpn).mpr
    ⟨0, b, by omega, hbn, rfl⟩, Setoid.ext fun x y ↦ by
      rw [deltaStarMap_def]; change _ = _ ↔ _ = _
      simp only [Fin.ext_iff, unop_shiftOR, val_shiftORFun_apply]; omega⟩⟩
  obtain ⟨a, b, _, hbn, rfl⟩ := (mem_kpStarSet_iff_exists_shiftOR hp hpn).mp hkp
  by_cases hp1 : p = 1
  · subst hp1; exact ⟨b, hbn, MulOpposite.unop_injective
      ((shiftOR_one_eq_const a b hbn).trans (shiftOR_one_eq_const 0 b hbn).symm)⟩
  · obtain rfl : a = 0 := Classical.byContradiction fun _ ↦ by
      have h1 : Setoid.ker (shiftOR p a b hp hbn).unop ⟨0, by omega⟩ ⟨a, by omega⟩ :=
        Fin.ext (by simp only [unop_shiftOR, val_shiftORFun_apply]; omega)
      rw [hker, deltaStarMap_def] at h1; have := congrArg Fin.val h1
      simp only [unop_shiftOR, val_shiftORFun_apply] at this; omega
    exact ⟨b, hbn, rfl⟩

private lemma mapRank_eq_of_ker_eq' {n : ℕ} {α β : (Function.End (Fin n))ᵐᵒᵖ}
    (hker : Setoid.ker α.unop = Setoid.ker β.unop) : mapRank α = mapRank β := by
  classical
  have hker_iff : ∀ x y : Fin n, α.unop x = α.unop y ↔ β.unop x = β.unop y :=
    Setoid.ext_iff.mp hker
  let f : imgFinset α → imgFinset β := fun y ↦
    ⟨β.unop (Classical.choose (mem_imgFinset_iff.mp y.2)),
      mem_imgFinset_iff.mpr ⟨Classical.choose (mem_imgFinset_iff.mp y.2), rfl⟩⟩
  let g : imgFinset β → imgFinset α := fun z ↦
    ⟨α.unop (Classical.choose (mem_imgFinset_iff.mp z.2)),
      mem_imgFinset_iff.mpr ⟨Classical.choose (mem_imgFinset_iff.mp z.2), rfl⟩⟩
  let e : imgFinset α ≃ imgFinset β :=
    { toFun := f
      invFun := g
      left_inv := fun y ↦ Subtype.ext <| by
        have hx₁ := Classical.choose_spec (mem_imgFinset_iff.mp y.2)
        have hx₂ := Classical.choose_spec (mem_imgFinset_iff.mp (f y).2)
        exact ((hker_iff _ _).mpr hx₂).trans hx₁
      right_inv := fun z ↦ Subtype.ext <| by
        have hx₁ := Classical.choose_spec (mem_imgFinset_iff.mp z.2)
        have hx₂ := Classical.choose_spec (mem_imgFinset_iff.mp (g z).2)
        exact ((hker_iff _ _).mp hx₂).trans hx₁ }
  simpa only [mapRank_def, Fintype.card_coe] using Fintype.card_congr e

/-- Inside `\mathrm{Reg}(\mathcal{ORCT}_n)`, `\alpha \in R_\eta` iff `\alpha` is order-preserving
and `\mathcal{L}`-related to `\eta`. -/
theorem mem_rEtaSet_iff_greenL_regORCT {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n)
    {α : regORCTSubsemigroup n} :
    α.1 ∈ rEtaSet n p hp hpn ↔
      Monotone α.1.unop ∧
        Semigroup.GreenL α
          ⟨etaMap hp hpn,
            mem_regORCTSubsemigroup_iff.mpr
              (regOCTSet_subset_regORCTSet n (etaMap_mem_regOCTSet hp hpn))⟩ := by
  rw [regORCT_greenL_iff_imgFinset_eq, mem_rEtaSet_iff, mem_kpSet_iff]
  refine ⟨fun ⟨hkp, himg⟩ ↦ ?_, fun ⟨hm, himg⟩ ↦ ?_⟩
  · exact ⟨(mem_octSubsemigroup_iff.mp (regOCTSet_subset_octSubsemigroup n hkp.1)).2, himg⟩
  · refine ⟨⟨mem_regOCTSet_of_mem_regORCTSet_of_monotone
      (mem_regORCTSubsemigroup_iff.mp α.2) hm, ?_⟩, himg⟩
    rw [mapRank_def, himg, ← mapRank_def, mapRank_etaMap hp hpn]

/-- Inside `\mathrm{Reg}(\mathcal{ORCT}_n)`, `\delta` and `\delta^*` have the same kernel and
hence are `\mathcal{R}`-related. -/
theorem deltaMap_greenR_deltaStarMap {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) :
    Semigroup.GreenR
      (⟨deltaMap hp hpn,
        mem_regORCTSubsemigroup_iff.mpr
          (regOCTSet_subset_regORCTSet n (deltaMap_mem_regOCTSet hp hpn))⟩ :
        regORCTSubsemigroup n)
      ⟨deltaStarMap hp hpn,
        mem_regORCTSubsemigroup_iff.mpr (deltaStarMap_mem_regORCTSet hp hpn)⟩ := by
  rw [regORCT_greenR_iff_ker_eq]
  ext x y
  change (deltaMap hp hpn).unop x = (deltaMap hp hpn).unop y ↔
    (deltaStarMap hp hpn).unop x = (deltaStarMap hp hpn).unop y
  rw [deltaMap_def, deltaStarMap_def]
  simp only [Fin.ext_iff, unop_shiftOP, val_shiftOPFun_apply, unop_shiftOR, val_shiftORFun_apply]
  omega

/-- Inside `\mathrm{Reg}(\mathcal{ORCT}_n)`, `\alpha \in L_{\delta^*}` iff `\alpha` is
order-reversing and `\mathcal{R}`-related to `\delta^*`. -/
theorem mem_lDeltaStarSet_iff_greenR {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n)
    {α : regORCTSubsemigroup n} :
    α.1 ∈ lDeltaStarSet n p hp hpn ↔
      Antitone α.1.unop ∧
        Semigroup.GreenR α
          ⟨deltaStarMap hp hpn,
            mem_regORCTSubsemigroup_iff.mpr (deltaStarMap_mem_regORCTSet hp hpn)⟩ := by
  rw [regORCT_greenR_iff_ker_eq, mem_lDeltaStarSet_iff, mem_kpStarSet_iff, mem_jpSet_iff]
  refine ⟨fun ⟨⟨_, hanti⟩, hker⟩ ↦ ⟨hanti, hker⟩, fun ⟨hanti, hker⟩ ↦ ⟨⟨⟨?_, ?_⟩, hanti⟩, hker⟩⟩
  · exact mem_regORCTSubsemigroup_iff.mp α.2
  · exact (mapRank_eq_of_ker_eq' hker).trans (mapRank_deltaStarMap hp hpn)

/-- The rank-bounded subsemigroup
$M(n, p) = \{\alpha \in \mathrm{Reg}(\mathcal{ORCT}_n) : |\mathrm{Im}\,\alpha| \le p\}$. -/
def mRankSub (n p : ℕ) : Subsemigroup (Function.End (Fin n))ᵐᵒᵖ where
  carrier := {α ∈ regORCTSet n | mapRank α ≤ p}
  mul_mem' ha hb := ⟨regORCTSet_mul_mem ha.1 hb.1, (mapRank_mul_le_left _ _).trans ha.2⟩
lemma mRankSub_def (n p : ℕ) : (mRankSub n p : Set (Function.End (Fin n))ᵐᵒᵖ) =
    {α ∈ regORCTSet n | mapRank α ≤ p} := by rfl
@[simp, grind =] theorem mem_mRankSub_iff {n p : ℕ} {α : (Function.End (Fin n))ᵐᵒᵖ} :
    α ∈ mRankSub n p ↔ α ∈ regORCTSet n ∧ mapRank α ≤ p := Iff.rfl
/-- Every element of $J_p$ belongs to $M(n, p)$. -/
theorem jpSet_subset_mRankSub (n p : ℕ) :
    jpSet n p ⊆ (mRankSub n p : Set (Function.End (Fin n))ᵐᵒᵖ) :=
  fun _ h ↦ let h' := mem_jpSet_iff.mp h; ⟨h'.1, h'.2.le⟩
/-- Subsemigroup inclusion $L(n, p) \le M(n, p)$. -/
theorem lRankSub_le_mRankSub (n p : ℕ) : lRankSub n p ≤ mRankSub n p :=
  fun _ h ↦ let h' := mem_lRankSub_iff.mp h; ⟨regOCTSet_subset_regORCTSet n h'.1, h'.2⟩

/-- At rank $1$, `mRankSub n 1` coincides with `lRankSub n 1`. -/
theorem mRankSub_one_eq_lRankSub_one (n : ℕ) : mRankSub n 1 = lRankSub n 1 := by
  refine le_antisymm (fun α h ↦ ?_) (lRankSub_le_mRankSub n 1)
  obtain ⟨hreg, hle⟩ := mem_mRankSub_iff.mp h; refine mem_lRankSub_iff.mpr ⟨?_, hle⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact mem_regOCTSet_of_mem_regORCTSet_of_monotone hreg (fun x ↦ Fin.elim0 x)
  · obtain ⟨c, hc⟩ := mapRank_eq_one_iff.mp (hle.antisymm (mapRank_pos hn α))
    exact mem_regOCTSet_of_mem_regORCTSet_of_monotone hreg (fun _ _ _ ↦ by rw [hc])

private def shiftOPMRank {n p : ℕ} (a b : ℕ) (hp : 1 ≤ p) (hbn : b + p ≤ n) : mRankSub n p :=
  ⟨shiftOP p a b hp hbn, mem_mRankSub_iff.mpr ⟨shiftOP_mem_regORCTSet p a b hp hbn,
    mapRank_shiftOP_le p a b hp hbn⟩⟩
private def shiftORMRank {n p : ℕ} (a b : ℕ) (hp : 1 ≤ p) (hbn : b + p ≤ n) : mRankSub n p :=
  ⟨shiftOR p a b hp hbn, mem_mRankSub_iff.mpr ⟨shiftOR_mem_regORCTSet p a b hp hbn,
    mapRank_shiftOR_le p a b hp hbn⟩⟩

/-- The two-sided ideal $M(n, p - 1)$ inside `mRankSub n p`. -/
def wIdeal (n p : ℕ) : Set (mRankSub n p) := {α : mRankSub n p | mapRank α.1 ≤ p - 1}
lemma wIdeal_def (n p : ℕ) : wIdeal n p = {α : mRankSub n p | mapRank α.1 ≤ p - 1} := by rfl
@[simp, grind =] theorem mem_wIdeal_iff {n p : ℕ} {α : mRankSub n p} :
    α ∈ wIdeal n p ↔ mapRank α.1 ≤ p - 1 := Iff.rfl
/-- The subset `wIdeal n p` is a two-sided ideal of `mRankSub n p`. -/
theorem isTwoSidedIdeal_wIdeal (n p : ℕ) : Semigroup.IsTwoSidedIdeal (wIdeal n p) :=
  ⟨fun s _ h ↦ (mapRank_mul_le_right s.1 _).trans h,
   fun _ s h ↦ (mapRank_mul_le_left _ s.1).trans h⟩
/-- For $2 \le p \le n$, `wIdeal n p` is nonempty. -/
theorem wIdeal_nonempty {n p : ℕ} (hp : 2 ≤ p) (hpn : p ≤ n) : (wIdeal n p).Nonempty :=
  ⟨⟨shiftOP 1 0 0 le_rfl (by omega), mem_mRankSub_iff.mpr ⟨shiftOP_mem_regORCTSet _ _ _ _ _,
    (mapRank_shiftOP_le _ _ _ _ _).trans (by omega)⟩⟩,
    mem_wIdeal_iff.mpr ((mapRank_shiftOP_le 1 0 0 le_rfl (by omega)).trans (by omega))⟩

/-- The Rees quotient semigroup $W_p = M(n, p) / M(n, p - 1)$. -/
def wReesQuotient (n p : ℕ) : Type := Semigroup.ReesQuotient (isTwoSidedIdeal_wIdeal n p)
lemma wReesQuotient_def (n p : ℕ) :
    wReesQuotient n p = Semigroup.ReesQuotient (isTwoSidedIdeal_wIdeal n p) := by rfl
/-- Semigroup instance on $W_p = M(n, p) / M(n, p - 1)$. -/
instance instSemigroupWReesQuotient (n p : ℕ) : Semigroup (wReesQuotient n p) :=
  inferInstanceAs (Semigroup (Semigroup.ReesQuotient (isTwoSidedIdeal_wIdeal n p)))
/-- Finiteness of $W_p = M(n, p) / M(n, p - 1)$. -/
instance instFiniteWReesQuotient (n p : ℕ) : Finite (wReesQuotient n p) :=
  have := finite_endOp' n; Semigroup.finite_reesQuotient (hI := isTwoSidedIdeal_wIdeal n p)
/-- Decidable equality on $W_p = M(n, p) / M(n, p - 1)$. -/
noncomputable instance instDecidableEqWReesQuotient (n p : ℕ) : DecidableEq (wReesQuotient n p) :=
  Classical.decEq _
/-- The canonical quotient homomorphism $M(n, p) \to W_p$. -/
def reesMkW (n p : ℕ) : mRankSub n p →ₙ* wReesQuotient n p :=
  Semigroup.reesMk (isTwoSidedIdeal_wIdeal n p)
/-- The collapsed zero element $0 \in W_p$ for $2 \le p \le n$. -/
noncomputable def reesZeroW {n p : ℕ} (hp : 2 ≤ p) (hpn : p ≤ n) : wReesQuotient n p :=
  Semigroup.reesZero (isTwoSidedIdeal_wIdeal n p) (wIdeal_nonempty hp hpn)
@[simp, grind =] theorem reesMkW_eq_iff {n p : ℕ} {α β : mRankSub n p} : reesMkW n p α =
    reesMkW n p β ↔ α = β ∨ (α ∈ wIdeal n p ∧ β ∈ wIdeal n p) := Semigroup.reesMk_eq_iff
/-- Surjectivity of the Rees quotient homomorphism `reesMkW n p`. -/
theorem reesMkW_surjective (n p : ℕ) : Function.Surjective (reesMkW n p) :=
  Semigroup.reesMk_surjective (isTwoSidedIdeal_wIdeal n p)
@[simp, grind =] theorem reesMkW_eq_reesZeroW_iff {n p : ℕ} (hp : 2 ≤ p) (hpn : p ≤ n)
    {α : mRankSub n p} : reesMkW n p α = reesZeroW hp hpn ↔ α ∈ wIdeal n p :=
  Semigroup.reesMk_eq_reesZero_iff (wIdeal_nonempty hp hpn)
@[simp, grind =] theorem reesZeroW_mul {n p : ℕ} (hp : 2 ≤ p) (hpn : p ≤ n)
    (q : wReesQuotient n p) : reesZeroW hp hpn * q = reesZeroW hp hpn :=
  Semigroup.reesZero_mul (wIdeal_nonempty hp hpn) q
@[simp, grind =] theorem mul_reesZeroW {n p : ℕ} (hp : 2 ≤ p) (hpn : p ≤ n)
    (q : wReesQuotient n p) : q * reesZeroW hp hpn = reesZeroW hp hpn :=
  Semigroup.mul_reesZero (wIdeal_nonempty hp hpn) q
/-- Injectivity of `reesMkW n p` on elements outside `wIdeal n p`. -/
theorem reesMkW_eq_iff_of_notMem {n p : ℕ} {α β : mRankSub n p} (hα : α ∉ wIdeal n p) :
    reesMkW n p α = reesMkW n p β ↔ α = β := Semigroup.reesMk_eq_iff_of_notMem hα
/-- Product formula in $W_p$: rank-$p$ products descend to `reesMkW` while lower-rank products
collapse to `reesZeroW`. -/
theorem reesMkW_mul_eq_ite {n p : ℕ} (hp : 2 ≤ p) (hpn : p ≤ n) {α β : mRankSub n p} :
    reesMkW n p α * reesMkW n p β =
      if mapRank (α.1 * β.1) = p then reesMkW n p (α * β) else reesZeroW hp hpn := by
  rw [← map_mul (reesMkW n p)]; split_ifs with h
  · rfl
  · have := (mapRank_mul_le_left α.1 β.1).trans (mem_mRankSub_iff.mp α.2).2
    exact (reesMkW_eq_reesZeroW_iff hp hpn).mpr
      (by rw [mem_wIdeal_iff]; change mapRank (α.1 * β.1) ≤ p - 1; omega)

/-- Non-vacuity: `mRankSub n p` is nontrivial whenever $1 \le p \le n - 1$. -/
theorem nontrivial_mRankSub {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n - 1) :
    Nontrivial (mRankSub n p) :=
  ⟨⟨shiftOPMRank 0 0 hp (by omega), shiftOPMRank 0 1 hp (by omega), fun h ↦ by
    have h0 := congrArg (fun x : mRankSub n p ↦ (x.1.unop ⟨0, by omega⟩).val) h
    simp only [shiftOPMRank, unop_shiftOP, val_shiftOPFun_apply] at h0; omega⟩⟩

/-- Non-vacuity: `wReesQuotient n p` is nontrivial whenever $2 \le p \le n - 1$. -/
theorem nontrivial_wReesQuotient {n p : ℕ} (hp : 2 ≤ p) (hpn : p ≤ n - 1) :
    Nontrivial (wReesQuotient n p) :=
  ⟨⟨reesZeroW hp (by omega), reesMkW n p (shiftOPMRank 0 0 (by omega) (by omega)), fun h ↦ by
    have hmem := (reesMkW_eq_reesZeroW_iff hp (by omega)).mp h.symm
    rw [mem_wIdeal_iff] at hmem
    change mapRank (shiftOP (n := n) p 0 0 (by omega) (by omega)) ≤ p - 1 at hmem
    rw [mapRank_shiftOP p 0 0 (by omega) (by omega) (by omega)] at hmem; omega⟩⟩

end SetsAndReesQuotient

section GeneratingInclusionsAndCounterexamples

/-- Every $\alpha \in K_p^*$ factors as $\alpha = r l$ with $r \in R_\eta$,
$l \in L_{\delta^*}$, $\ker \alpha = \ker r$, and $\mathrm{Im}\,\alpha = \mathrm{Im}\,l$. -/
theorem exists_rEta_lDeltaStar_mul_eq_of_mem_kpStarSet {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n)
    {α : (Function.End (Fin n))ᵐᵒᵖ} (hα : α ∈ kpStarSet n p) :
    ∃ r ∈ rEtaSet n p hp hpn, ∃ l ∈ lDeltaStarSet n p hp hpn,
      Setoid.ker α.unop = Setoid.ker r.unop ∧ imgFinset α = imgFinset l ∧ α = r * l := by
  obtain ⟨a, b, hap, hbn, rfl⟩ := (mem_kpStarSet_iff_exists_shiftOR hp hpn).mp hα
  refine ⟨shiftOP p a 0 hp (by omega), (mem_rEtaSet_iff_exists_shiftOP hp hpn).mpr ⟨a, hap, rfl⟩,
    shiftOR p 0 b hp hbn, (mem_lDeltaStarSet_iff_exists_shiftOR hp hpn).mpr ⟨b, hbn, rfl⟩,
    Setoid.ext fun x y ↦ by
      change _ = _ ↔ _ = _
      simp only [Fin.ext_iff, unop_shiftOR, val_shiftORFun_apply, unop_shiftOP,
        val_shiftOPFun_apply]; omega,
    by rw [imgFinset_shiftOR p a b hp hap hbn, imgFinset_shiftOR p 0 b hp (by omega) hbn],
    (shiftOP_mul_shiftOR_of_eq p a 0 b hp (by omega) hbn).symm⟩

/-- Every element of $K_p^*$ lies in $\langle R_\eta \cup L_{\delta^*} \rangle$. -/
theorem kpStarSet_subset_closure_rEta_union_lDeltaStar {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) :
    kpStarSet n p ⊆ (Subsemigroup.closure (rEtaSet n p hp hpn ∪ lDeltaStarSet n p hp hpn) :
      Set (Function.End (Fin n))ᵐᵒᵖ) := fun _ hα ↦ by
  obtain ⟨r, hr, l, hl, _, _, rfl⟩ := exists_rEta_lDeltaStar_mul_eq_of_mem_kpStarSet hp hpn hα
  exact mul_mem (Subsemigroup.subset_closure (Or.inl hr)) (Subsemigroup.subset_closure (Or.inr hl))

/-- For $2 \le p \le n$, $\delta = (\delta^*)^2$ lies in
$\langle R_\eta \cup L_{\delta^*} \rangle$ but not in $K_p^*$. -/
theorem lemma_jp2_counterexample_orderPres {n p : ℕ} (hp : 2 ≤ p) (hpn : p ≤ n) :
    let hp1 : 1 ≤ p := Nat.le_of_lt hp
    deltaMap (n := n) (p := p) hp1 hpn ∈
        Subsemigroup.closure (rEtaSet n p hp1 hpn ∪ lDeltaStarSet n p hp1 hpn) ∧
      deltaMap (n := n) (p := p) hp1 hpn ∉ kpStarSet n p ∧
      (Subsemigroup.closure (rEtaSet n p hp1 hpn ∪ lDeltaStarSet n p hp1 hpn) :
        Set (Function.End (Fin n))ᵐᵒᵖ) ≠ kpStarSet n p := by
  intro hp1
  have hd : deltaStarMap (n := n) (p := p) hp1 hpn ∈
      Subsemigroup.closure (rEtaSet n p hp1 hpn ∪ lDeltaStarSet n p hp1 hpn) :=
    Subsemigroup.subset_closure (Or.inr ((mem_lDeltaStarSet_iff_exists_shiftOR hp1 hpn).mpr
      ⟨0, by omega, deltaStarMap_def hp1 hpn⟩))
  have hm := (deltaStarMap_mul_deltaStarMap hp1 hpn).symm ▸ mul_mem hd hd
  have hn := (Set.disjoint_left.mp (disjoint_kpSet_kpStarSet (n := n) hp))
    (deltaMap_mem_kpSet hp1 hpn)
  exact ⟨hm, hn, fun h ↦ hn (h ▸ SetLike.mem_coe.mpr hm)⟩

private lemma deltaMap_mul_etaMap_rank_lt :
    mapRank (deltaMap (n := 3) (p := 2) (by decide) (by decide) *
      etaMap (n := 3) (p := 2) (by decide) (by decide)) < 2 := by
  rw [deltaMap_def, etaMap_def]
  exact mapRank_shiftOP_mul_shiftOP_lt (n := 3) (p := 2) le_rfl (by decide) (by decide) (by decide)

/-- Rank-drop counterexample at $n = 3, p = 2$ showing
$\langle R_\eta \cup L_{\delta^*} \rangle \neq K_2^*$. -/
theorem lemma_jp2_counterexample :
    let hp : 1 ≤ 2 := by decide
    let hpn : 2 ≤ 3 := by decide
    deltaMap (n := 3) (p := 2) hp hpn * etaMap (n := 3) (p := 2) hp hpn ∈
        Subsemigroup.closure (rEtaSet 3 2 hp hpn ∪ lDeltaStarSet 3 2 hp hpn) ∧
      deltaMap (n := 3) (p := 2) hp hpn * etaMap (n := 3) (p := 2) hp hpn ∉ kpStarSet 3 2 ∧
      (Subsemigroup.closure (rEtaSet 3 2 hp hpn ∪ lDeltaStarSet 3 2 hp hpn) :
        Set (Function.End (Fin 3))ᵐᵒᵖ) ≠ kpStarSet 3 2 := by
  intro hp hpn
  have hm : deltaMap (n := 3) (p := 2) hp hpn * etaMap (n := 3) (p := 2) hp hpn ∈
      Subsemigroup.closure (rEtaSet 3 2 hp hpn ∪ lDeltaStarSet 3 2 hp hpn) := mul_mem
    (Subsemigroup.subset_closure (Or.inl (remark_rtabl_i hp hpn).1)) (Subsemigroup.subset_closure
      (Or.inl ((mem_rEtaSet_iff_exists_shiftOP hp hpn).mpr ⟨1, by decide, etaMap_def hp hpn⟩)))
  exact ⟨hm, fun h ↦ absurd (mem_jpSet_iff.mp (mem_kpStarSet_iff.mp h).1).2
      (Nat.ne_of_lt deltaMap_mul_etaMap_rank_lt), fun h ↦ absurd (mem_jpSet_iff.mp
        (mem_kpStarSet_iff.mp (h ▸ SetLike.mem_coe.mpr hm)).1).2
      (Nat.ne_of_lt deltaMap_mul_etaMap_rank_lt)⟩

/-- Refutation of the universal claim `\langle R_\eta \cup L_{\delta^*} \rangle = K_p^*`
for all `4 ≤ n` and `2 ≤ p ≤ n`. -/
theorem not_lemma_jp2 :
    ¬ (∀ (n p : ℕ), 4 ≤ n → (hp : 2 ≤ p) → (hpn : p ≤ n) →
      (Subsemigroup.closure (rEtaSet n p (by omega) hpn ∪ lDeltaStarSet n p (by omega) hpn) :
        Set (Function.End (Fin n))ᵐᵒᵖ) = kpStarSet n p) :=
  fun h ↦ (lemma_jp2_counterexample_orderPres (n := 4) (p := 2) (by decide) (by decide)).2.2
    (h 4 2 (by decide) (by decide) (by decide))

/-- Every element of `K_p` lies in `\langle K_p^* \rangle` for `1 ≤ p ≤ n`
(`main.tex` lines 432–438). -/
theorem kpSet_subset_closure_kpStarSet {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) :
    kpSet n p ⊆ (Subsemigroup.closure (kpStarSet n p) : Set (Function.End (Fin n))ᵐᵒᵖ) :=
  fun _ hα ↦ by
  obtain ⟨a, b, hap, hbn, rfl⟩ := (mem_kpSet_iff_exists_shiftOP hp hpn).mp hα
  rw [← shiftOR_mul_shiftOR_of_eq p a b b hp hbn hbn]
  exact mul_mem
    (Subsemigroup.subset_closure
      ((mem_kpStarSet_iff_exists_shiftOR hp hpn).mpr ⟨a, b, hap, hbn, rfl⟩))
    (Subsemigroup.subset_closure
      ((mem_kpStarSet_iff_exists_shiftOR hp hpn).mpr ⟨b, b, hbn, hbn, rfl⟩))

/-- Every element of $J_p$ lies in $\langle R_\eta \cup L_{\delta^*} \rangle$. -/
theorem jpSet_subset_closure_rEta_union_lDeltaStar {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) :
    jpSet n p ⊆ (Subsemigroup.closure (rEtaSet n p hp hpn ∪ lDeltaStarSet n p hp hpn) :
      Set (Function.End (Fin n))ᵐᵒᵖ) := fun _ hα ↦ by
  rcases (jpSet_eq_kpSet_union_kpStarSet n p ▸ hα) with hkp | hkps
  · obtain ⟨a, b, hap, hbn, rfl⟩ := (mem_kpSet_iff_exists_shiftOP hp hpn).mp hkp
    rw [← shiftOR_mul_shiftOR_of_eq p a 0 b hp (by omega) hbn,
      ← shiftOP_mul_shiftOR_of_eq p a 0 0 hp (by omega) (by omega), ← deltaStarMap_def hp hpn]
    exact mul_mem (mul_mem (Subsemigroup.subset_closure (Or.inl
      ((mem_rEtaSet_iff_exists_shiftOP hp hpn).mpr ⟨a, hap, rfl⟩)))
      (Subsemigroup.subset_closure (Or.inr ((mem_lDeltaStarSet_iff_exists_shiftOR hp hpn).mpr
        ⟨0, by omega, deltaStarMap_def _ _⟩)))) (Subsemigroup.subset_closure (Or.inr
      ((mem_lDeltaStarSet_iff_exists_shiftOR hp hpn).mpr ⟨b, hbn, rfl⟩)))
  · exact kpStarSet_subset_closure_rEta_union_lDeltaStar hp hpn hkps

/-- For all $2 \le p < n$, $\delta \eta$ lies in $\langle R_\eta \cup L_{\delta^*} \rangle$ with
rank strictly below $p$, so $\langle R_\eta \cup L_{\delta^*} \rangle \neq J_p$. -/
theorem lemma_jp3_ne_jpSet {n p : ℕ} (hp : 2 ≤ p) (hpn : p < n) :
    let hp1 : 1 ≤ p := Nat.le_of_lt hp
    let hpn' : p ≤ n := Nat.le_of_lt hpn
    deltaMap (n := n) (p := p) hp1 hpn' * etaMap (n := n) (p := p) hp1 hpn' ∈
        Subsemigroup.closure (rEtaSet n p hp1 hpn' ∪ lDeltaStarSet n p hp1 hpn') ∧
      deltaMap (n := n) (p := p) hp1 hpn' * etaMap (n := n) (p := p) hp1 hpn' ∉ jpSet n p ∧
      (Subsemigroup.closure (rEtaSet n p hp1 hpn' ∪ lDeltaStarSet n p hp1 hpn') :
        Set (Function.End (Fin n))ᵐᵒᵖ) ≠ jpSet n p := by
  intro hp1 hpn'
  have hm : deltaMap (n := n) (p := p) hp1 hpn' * etaMap (n := n) (p := p) hp1 hpn' ∈
      Subsemigroup.closure (rEtaSet n p hp1 hpn' ∪ lDeltaStarSet n p hp1 hpn') := mul_mem
    (Subsemigroup.subset_closure (Or.inl (remark_rtabl_i hp1 hpn').1))
    (Subsemigroup.subset_closure
      (Or.inl ((mem_rEtaSet_iff_exists_shiftOP hp1 hpn').mpr ⟨n - p, by omega, etaMap_def _ _⟩)))
  have hlt : mapRank (deltaMap (n := n) (p := p) hp1 hpn' *
      etaMap (n := n) (p := p) hp1 hpn') < p := by
    rw [deltaMap_def, etaMap_def]
    exact mapRank_shiftOP_mul_shiftOP_lt hp (by omega) (by omega) (by omega)
  exact ⟨hm, fun h ↦ absurd (mem_jpSet_iff.mp h).2 (Nat.ne_of_lt hlt),
    fun h ↦ absurd (mem_jpSet_iff.mp (h ▸ SetLike.mem_coe.mpr hm)).2 (Nat.ne_of_lt hlt)⟩

/-- Counterexample at $n = 3, p = 2$ showing
$\langle R_\eta \cup L_{\delta^*} \rangle \neq J_2$. -/
theorem lemma_jp3_counterexample :
    let hp : 1 ≤ 2 := by decide
    let hpn : 2 ≤ 3 := by decide
    deltaMap (n := 3) (p := 2) hp hpn * etaMap (n := 3) (p := 2) hp hpn ∈
        Subsemigroup.closure (rEtaSet 3 2 hp hpn ∪ lDeltaStarSet 3 2 hp hpn) ∧
      deltaMap (n := 3) (p := 2) hp hpn * etaMap (n := 3) (p := 2) hp hpn ∉ jpSet 3 2 ∧
      (Subsemigroup.closure (rEtaSet 3 2 hp hpn ∪ lDeltaStarSet 3 2 hp hpn) :
        Set (Function.End (Fin 3))ᵐᵒᵖ) ≠ jpSet 3 2 :=
  lemma_jp3_ne_jpSet (n := 3) (p := 2) (by decide) (by decide)

/-- Counterexample at $n = 4, p = 3$ (satisfying $n \ge 4$ and $2 < p \le n - 1$) showing
$\langle R_\eta \cup L_{\delta^*} \rangle \neq J_3$. -/
theorem lemma_jp3_counterexample_four :
    let hp : 1 ≤ 3 := by decide
    let hpn : 3 ≤ 4 := by decide
    deltaMap (n := 4) (p := 3) hp hpn * etaMap (n := 4) (p := 3) hp hpn ∈
        Subsemigroup.closure (rEtaSet 4 3 hp hpn ∪ lDeltaStarSet 4 3 hp hpn) ∧
      deltaMap (n := 4) (p := 3) hp hpn * etaMap (n := 4) (p := 3) hp hpn ∉ jpSet 4 3 ∧
      (Subsemigroup.closure (rEtaSet 4 3 hp hpn ∪ lDeltaStarSet 4 3 hp hpn) :
        Set (Function.End (Fin 4))ᵐᵒᵖ) ≠ jpSet 4 3 :=
  lemma_jp3_ne_jpSet (n := 4) (p := 3) (by decide) (by decide)

/-- Refutation of the universal claim `\langle R_\eta \cup L_{\delta^*} \rangle = J_p`
for all `4 ≤ n` and `2 ≤ p ≤ n`. -/
theorem not_lemma_jp3 :
    ¬ (∀ (n p : ℕ), 4 ≤ n → (hp : 2 ≤ p) → (hpn : p ≤ n) →
      (Subsemigroup.closure (rEtaSet n p (by omega) hpn ∪ lDeltaStarSet n p (by omega) hpn) :
        Set (Function.End (Fin n))ᵐᵒᵖ) = jpSet n p) :=
  fun h ↦ lemma_jp3_counterexample_four.2.2 (h 4 3 (by decide) (by decide) (by decide))

end GeneratingInclusionsAndCounterexamples

section ReesQuotientAndCycleGenerators

private lemma shiftOPMRank_notMem_wIdeal {n p a b : ℕ} (hp : 1 ≤ p) (hap : a + p ≤ n)
    (hbn : b + p ≤ n) : shiftOPMRank a b hp hbn ∉ wIdeal n p := by
  rw [mem_wIdeal_iff]; change ¬ mapRank (shiftOP p a b hp hbn) ≤ p - 1
  rw [mapRank_shiftOP p a b hp hap hbn]; omega
private lemma shiftORMRank_notMem_wIdeal {n p a b : ℕ} (hp : 1 ≤ p) (hap : a + p ≤ n)
    (hbn : b + p ≤ n) : shiftORMRank a b hp hbn ∉ wIdeal n p := by
  rw [mem_wIdeal_iff]; change ¬ mapRank (shiftOR p a b hp hbn) ≤ p - 1
  rw [mapRank_shiftOR p a b hp hap hbn]; omega
private lemma shiftOP_left_mem_rEta_lDeltaStar_diff {n p a : ℕ} (hp : 2 ≤ p) (ha : 1 ≤ a)
    (han : a + p ≤ n) : shiftOP p a 0 (by omega) (by omega) ∈
      (rEtaSet n p (by omega) (by omega) ∪ lDeltaStarSet n p (by omega) (by omega)) \
        {deltaMap (n := n) (p := p) (by omega) (by omega)} :=
  ⟨Or.inl ((mem_rEtaSet_iff_exists_shiftOP (by omega) (by omega)).mpr ⟨a, han, rfl⟩),
    fun h ↦ absurd (shiftOP_inj hp han (by omega) (by omega) (h.trans (deltaMap_def _ _))).1
      (by omega)⟩
private lemma shiftOR_zero_mem_rEta_lDeltaStar_diff {n p b : ℕ} (hp : 2 ≤ p) (hbn : b + p ≤ n) :
    shiftOR p 0 b (by omega) hbn ∈
      (rEtaSet n p (by omega) (by omega) ∪ lDeltaStarSet n p (by omega) (by omega)) \
        {deltaMap (n := n) (p := p) (by omega) (by omega)} :=
  ⟨Or.inr ((mem_lDeltaStarSet_iff_exists_shiftOR (by omega) (by omega)).mpr ⟨b, hbn, rfl⟩),
    fun h ↦ absurd (h.trans (deltaMap_def _ _)).symm
      (shiftOP_ne_shiftOR hp (by omega) (by omega) (by omega) (by omega) hbn)⟩

private def wGenMap (n p : ℕ) (hp : 2 ≤ p) (hpn : p ≤ n - 1) :
    Fin (n - p) ⊕ Fin (n - p + 1) → wReesQuotient n p
  | Sum.inl a => reesMkW n p (shiftOPMRank (a.val + 1) 0 (by omega) (by omega))
  | Sum.inr b => reesMkW n p (shiftORMRank 0 b.val (by omega) (by omega))

private lemma wGenMap_injective (n p : ℕ) (hp : 2 ≤ p) (hpn : p ≤ n - 1) :
    Function.Injective (wGenMap n p hp hpn) := fun x y h ↦ by
  have unmk : ∀ {α β : mRankSub n p}, α ∉ wIdeal n p → reesMkW n p α = reesMkW n p β →
      α.1 = β.1 := fun hα h ↦ congrArg Subtype.val ((reesMkW_eq_iff_of_notMem hα).mp h)
  rcases x with a₁ | b₁ <;> rcases y with a₂ | b₂
  · exact congrArg Sum.inl (Fin.ext (by have := (shiftOP_inj hp (by omega) (by omega) (by omega)
      (unmk (shiftOPMRank_notMem_wIdeal (by omega) (by omega) (by omega)) h)).1; omega))
  · exact absurd (unmk (shiftOPMRank_notMem_wIdeal (by omega) (by omega) (by omega)) h)
      (shiftOP_ne_shiftOR hp (by omega) (by omega) (by omega) (by omega) (by omega))
  · exact absurd (unmk (shiftORMRank_notMem_wIdeal (by omega) (by omega) (by omega)) h).symm
      (shiftOP_ne_shiftOR hp (by omega) (by omega) (by omega) (by omega) (by omega))
  · exact congrArg Sum.inr (Fin.ext (shiftOR_inj hp (by omega) (by omega) (by omega)
      (unmk (shiftORMRank_notMem_wIdeal (by omega) (by omega) (by omega)) h)).2)

/-- The $W_p$-image of $(R_\eta \cup L_{\delta^*}) \setminus \{\delta\}$ as a `Finset`. -/
def wGenSet (n p : ℕ) (hp : 2 ≤ p) (hpn : p ≤ n - 1) : Finset (wReesQuotient n p) :=
  Finset.univ.map ⟨wGenMap n p hp hpn, wGenMap_injective n p hp hpn⟩

theorem mem_wGenSet_iff {n p : ℕ} (hp : 2 ≤ p) (hpn : p ≤ n - 1) {q : wReesQuotient n p} :
    q ∈ wGenSet n p hp hpn ↔ ∃ α : mRankSub n p,
      α.1 ∈ (rEtaSet n p (by omega) (by omega) ∪ lDeltaStarSet n p (by omega) (by omega)) \
        {deltaMap (n := n) (p := p) (by omega) (by omega)} ∧ reesMkW n p α = q := by
  simp only [wGenSet, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
  refine ⟨fun ⟨x, hx⟩ ↦ hx ▸ match x with
    | Sum.inl a => have := a.isLt
      ⟨_, shiftOP_left_mem_rEta_lDeltaStar_diff hp (by omega) (by omega), rfl⟩
    | Sum.inr b => have := b.isLt; ⟨_, shiftOR_zero_mem_rEta_lDeltaStar_diff hp (by omega), rfl⟩,
    fun ⟨α, ⟨hmem, hne⟩, hq⟩ ↦ hq ▸ hmem.elim
      (fun h ↦ match (mem_rEtaSet_iff_exists_shiftOP (by omega) (by omega)).mp h with
        | ⟨0, _, heq⟩ => absurd (heq.trans (deltaMap_def _ _).symm) hne
        | ⟨a' + 1, _, heq⟩ => ⟨Sum.inl ⟨a', by omega⟩, congrArg _ (Subtype.ext heq.symm)⟩)
      (fun h ↦ let ⟨b, _, heq⟩ := (mem_lDeltaStarSet_iff_exists_shiftOR (by omega) (by omega)).mp h
        ⟨Sum.inr ⟨b, by omega⟩, congrArg _ (Subtype.ext heq.symm)⟩)⟩

/-- Cardinality of $(R_\eta \cup L_{\delta^*}) \setminus \{\delta\}$ in $W_p$: $2(n - p) + 1$. -/
theorem wGenSet_card {n p : ℕ} (hp : 2 ≤ p) (hpn : p ≤ n - 1) :
    (wGenSet n p hp hpn).card = 2 * (n - p) + 1 := by
  rw [wGenSet, Finset.card_map, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin]; omega

/-- For $2 \le p \le n - 1$, the image of $\delta^*$ belongs to `wGenSet`. -/
theorem reesMkW_deltaStarMap_mem_wGenSet {n p : ℕ} (hp : 2 ≤ p) (hpn : p ≤ n - 1) :
    reesMkW n p ⟨deltaStarMap (n := n) (p := p) (by omega) (by omega), mem_mRankSub_iff.mpr
      ⟨deltaStarMap_mem_regORCTSet _ _, (mapRank_deltaStarMap _ _).le⟩⟩ ∈
        wGenSet n p hp hpn :=
  (mem_wGenSet_iff hp hpn).mpr ⟨_, by
    change deltaStarMap _ _ ∈ _; rw [deltaStarMap_def]
    exact shiftOR_zero_mem_rEta_lDeltaStar_diff hp (by omega), rfl⟩

/-- $(R_\eta \cup L_{\delta^*}) \setminus \{\delta\}$ generates $W_p$ for $2 \le p \le n - 1$. -/
theorem closure_wGenSet_eq_top {n p : ℕ} (hp : 2 ≤ p) (hpn : p ≤ n - 1) :
    Subsemigroup.closure (wGenSet n p hp hpn : Set (wReesQuotient n p)) = ⊤ := by
  let T := rEtaSet n p (by omega) (by omega) ∪ lDeltaStarSet n p (by omega) (by omega)
  let S := Subsemigroup.closure (wGenSet n p hp hpn : Set (wReesQuotient n p))
  have hTm : T ⊆ (mRankSub n p : Set (Function.End (Fin n))ᵐᵒᵖ) := Set.union_subset
    (fun _ h ↦ jpSet_subset_mRankSub n p (kpSet_subset_jpSet n p (mem_rEtaSet_iff.mp h).1))
    (fun _ h ↦ jpSet_subset_mRankSub n p
      (kpStarSet_subset_jpSet n p (mem_lDeltaStarSet_iff.mp h).1))
  have hcl : ∀ x ∈ Subsemigroup.closure T, ∀ hx : x ∈ mRankSub n p, reesMkW n p ⟨x, hx⟩ ∈ S :=
    fun x hxT ↦ Subsemigroup.closure_induction (fun y hyT hy ↦ by
      by_cases hyδ : y = deltaMap (n := n) (p := p) (by omega) (by omega)
      · let d : mRankSub n p := ⟨deltaStarMap (by omega) (by omega), mem_mRankSub_iff.mpr
          ⟨deltaStarMap_mem_regORCTSet _ _, (mapRank_deltaStarMap _ _).le⟩⟩
        have hd : reesMkW n p d ∈ S := Subsemigroup.subset_closure
          (Finset.mem_coe.mpr (reesMkW_deltaStarMap_mem_wGenSet hp hpn))
        exact ((Subtype.ext (hyδ.trans (deltaStarMap_mul_deltaStarMap (n := n) _ _).symm) :
          (⟨y, hy⟩ : mRankSub n p) = d * d)) ▸ (map_mul (reesMkW n p) d d).symm ▸ mul_mem hd hd
      · exact Subsemigroup.subset_closure (Finset.mem_coe.mpr ((mem_wGenSet_iff hp hpn).mpr
          ⟨⟨y, hy⟩, ⟨hyT, hyδ⟩, rfl⟩)))
      (fun u v hu hv ihu ihv _ ↦ (map_mul (reesMkW n p) ⟨u, Subsemigroup.closure_le.mpr hTm hu⟩
        ⟨v, Subsemigroup.closure_le.mpr hTm hv⟩).symm ▸ mul_mem (ihu _) (ihv _)) hxT
  rw [eq_top_iff]; intro q _; obtain ⟨α, rfl⟩ := reesMkW_surjective n p q
  by_cases hrank : mapRank α.1 = p
  · exact hcl α.1 (jpSet_subset_closure_rEta_union_lDeltaStar (by omega) (by omega)
      (mem_jpSet_iff.mpr ⟨(mem_mRankSub_iff.mp α.2).1, hrank⟩)) α.2
  · let r := shiftOPMRank (n := n) (p := p) 1 0 (by omega) (by omega)
    have hr : reesMkW n p r ∈ S := Subsemigroup.subset_closure (Finset.mem_coe.mpr
      ((mem_wGenSet_iff hp hpn).mpr ⟨r, shiftOP_left_mem_rEta_lDeltaStar_diff hp le_rfl (by omega),
        rfl⟩))
    have hmul : reesMkW n p r * reesMkW n p r = reesMkW n p α := by
      rw [← map_mul, reesMkW_eq_iff]; right; have := (mem_mRankSub_iff.mp α.2).2
      have hlt : mapRank (r.1 * r.1) < p :=
        mapRank_shiftOP_mul_shiftOP_lt hp (by omega) (by omega) (by decide)
      exact ⟨by rw [mem_wIdeal_iff]; change mapRank (r.1 * r.1) ≤ p - 1; omega,
        by rw [mem_wIdeal_iff]; omega⟩
    exact hmul ▸ mul_mem hr hr

/-- Redundancy of $\delta^*$: deleting $\delta^*$ from `wGenSet` generates $W_p$ via
$\tau^* \eta = \delta^*$. -/
theorem closure_wGenSet_erase_deltaStar_eq_top {n p : ℕ} (hp : 2 ≤ p) (hpn : p ≤ n - 1) :
    Subsemigroup.closure (((wGenSet n p hp hpn).erase (reesMkW n p
      ⟨deltaStarMap (n := n) (p := p) (by omega) (by omega), mem_mRankSub_iff.mpr
        ⟨deltaStarMap_mem_regORCTSet _ _, (mapRank_deltaStarMap _ _).le⟩⟩) :
          Finset (wReesQuotient n p)) : Set (wReesQuotient n p)) = ⊤ := by
  have hp1 : 1 ≤ p := by omega
  have hpn' : p ≤ n := by omega
  let d : mRankSub n p := ⟨deltaStarMap hp1 hpn', mem_mRankSub_iff.mpr
    ⟨deltaStarMap_mem_regORCTSet hp1 hpn', (mapRank_deltaStarMap hp1 hpn').le⟩⟩
  let t : mRankSub n p := ⟨tauStarMap hp1 hpn', mem_mRankSub_iff.mpr
    ⟨tauStarMap_mem_regORCTSet hp1 hpn', (mapRank_tauStarMap hp1 hpn').le⟩⟩
  let e : mRankSub n p := ⟨etaMap hp1 hpn', mem_mRankSub_iff.mpr
    ⟨regOCTSet_subset_regORCTSet n (etaMap_mem_regOCTSet _ _), (mapRank_etaMap hp1 hpn').le⟩⟩
  have hne : ∀ {x : mRankSub n p}, mapRank x.1 = p → x.1 ≠ d.1 →
      reesMkW n p x ≠ reesMkW n p d := fun _ hne h ↦
    hne (congrArg Subtype.val ((reesMkW_eq_iff_of_notMem (by rw [mem_wIdeal_iff]; omega)).mp h))
  have ht_mem : reesMkW n p t ∈ (wGenSet n p hp hpn).erase (reesMkW n p d) :=
    Finset.mem_erase.mpr ⟨hne (mapRank_tauStarMap hp1 hpn') fun h ↦ by
      dsimp [t, d] at h; rw [tauStarMap_def, deltaStarMap_def] at h
      have := (shiftOR_inj hp (by omega) (by omega) (by omega) h).2; omega,
      (mem_wGenSet_iff hp hpn).mpr ⟨t, by
        change tauStarMap hp1 hpn' ∈ _; rw [tauStarMap_def]
        exact shiftOR_zero_mem_rEta_lDeltaStar_diff hp (by omega), rfl⟩⟩
  have he_mem : reesMkW n p e ∈ (wGenSet n p hp hpn).erase (reesMkW n p d) :=
    Finset.mem_erase.mpr ⟨hne (mapRank_etaMap hp1 hpn') fun h ↦ by
      dsimp [e, d] at h; rw [etaMap_def, deltaStarMap_def] at h
      exact absurd h (shiftOP_ne_shiftOR hp hp1 (by omega) (by omega) (by omega) (by omega)),
      (mem_wGenSet_iff hp hpn).mpr ⟨e, by
        change etaMap hp1 hpn' ∈ _; rw [etaMap_def]
        exact shiftOP_left_mem_rEta_lDeltaStar_diff hp (by omega) (by omega), rfl⟩⟩
  have hd_mem : reesMkW n p d ∈ Subsemigroup.closure (((wGenSet n p hp hpn).erase (reesMkW n p d) :
      Finset (wReesQuotient n p)) : Set (wReesQuotient n p)) := by
    have hmul := mul_mem (Subsemigroup.subset_closure ht_mem) (Subsemigroup.subset_closure he_mem)
    rwa [(map_mul (reesMkW n p) t e).symm.trans (congrArg (reesMkW n p)
      (Subtype.ext (tauStarMap_mul_etaMap hp1 hpn') : t * e = d))] at hmul
  rw [eq_top_iff, ← closure_wGenSet_eq_top hp hpn]
  exact Subsemigroup.closure_le.mpr fun q hq ↦ if hqd : q = reesMkW n p d then hqd ▸ hd_mem
    else Subsemigroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hqd, hq⟩))

/-- Cyclic shift generator $h_i$ for $J_p$, agreeing with `octCycleMap` for $i \neq 0$ and taking
$\mathrm{shiftOR}(p, 0, (i + 1) \bmod (n - p + 1))$ at $i = 0$. -/
def orctCycleMap {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) (i : Fin (n - p + 1)) :
    (Function.End (Fin n))ᵐᵒᵖ :=
  if i.val = 0 then shiftOR p 0 ((i.val + 1) % (n - p + 1)) hp
    (by have := Nat.mod_lt (i.val + 1) (by omega : 0 < n - p + 1); omega)
  else octCycleMap hp hpn i
lemma orctCycleMap_def {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) (i : Fin (n - p + 1)) :
    orctCycleMap hp hpn i =
      if i.val = 0 then shiftOR p 0 ((i.val + 1) % (n - p + 1)) hp
        (by have := Nat.mod_lt (i.val + 1) (by omega : 0 < n - p + 1); omega)
      else octCycleMap hp hpn i := by rfl

private lemma orctCycleMap_injective {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) :
    Function.Injective (orctCycleMap hp hpn) := fun i j hij ↦ Fin.ext <| by
  have hi := i.isLt; have hj := j.isLt
  by_cases hp1 : p = 1
  · subst hp1
    have hval : ∀ k : Fin (n - 1 + 1), ((orctCycleMap le_rfl hpn k).unop ⟨0, by omega⟩).val =
        (k.val + 1) % (n - 1 + 1) := fun k ↦ by
      rw [orctCycleMap_def]; split_ifs
      · simp [unop_shiftOR]
      · rw [octCycleMap_def]; simp [unop_shiftOP]
    have h2 := congrArg (fun x ↦ (x + (n - 1)) % (n - 1 + 1)) ((hval i).symm.trans
      ((congrArg (fun γ ↦ (γ.unop ⟨0, by omega⟩).val) hij).trans (hval j)))
    rwa [Nat.mod_add_mod, Nat.mod_add_mod,
      show i.val + 1 + (n - 1) = i.val + (n - 1 + 1) from by omega,
      show j.val + 1 + (n - 1) = j.val + (n - 1 + 1) from by omega,
      Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h2
  · have hmi := Nat.mod_lt (i.val + 1) (by omega : 0 < n - p + 1)
    have hmj := Nat.mod_lt (j.val + 1) (by omega : 0 < n - p + 1)
    rw [orctCycleMap_def, orctCycleMap_def] at hij; split_ifs at hij with hi0 hj0 hj0
    · omega
    · rw [octCycleMap_def] at hij; exact absurd hij.symm
        (shiftOP_ne_shiftOR (by omega) hp (by omega) (by omega) (by omega) (by omega))
    · rw [octCycleMap_def] at hij; exact absurd hij
        (shiftOP_ne_shiftOR (by omega) hp (by omega) (by omega) (by omega) (by omega))
    · rw [octCycleMap_def, octCycleMap_def] at hij
      exact (shiftOP_inj (by omega) (by omega) (by omega) (by omega) hij).1

private lemma orctCycleMap_mem_mRankSub {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n)
    (i : Fin (n - p + 1)) : orctCycleMap hp hpn i ∈ mRankSub n p := by
  rw [orctCycleMap_def]; split_ifs
  · exact mem_mRankSub_iff.mpr ⟨shiftOR_mem_regORCTSet _ _ _ _ _, mapRank_shiftOR_le _ _ _ _ _⟩
  · rw [octCycleMap_def]
    exact mem_mRankSub_iff.mpr ⟨shiftOP_mem_regORCTSet _ _ _ _ _, mapRank_shiftOP_le _ _ _ _ _⟩

/-- The cyclic generating `Finset` of cardinality $n - p + 1$ inside `mRankSub n p`. -/
def orctCycleGen (n p : ℕ) (hp : 1 ≤ p) (hpn : p ≤ n) : Finset (mRankSub n p) :=
  Finset.univ.map ⟨fun i ↦ ⟨orctCycleMap hp hpn i, orctCycleMap_mem_mRankSub hp hpn i⟩,
    fun _ _ h ↦ orctCycleMap_injective hp hpn (congrArg Subtype.val h)⟩
/-- Cardinality of `orctCycleGen n p` is $n - p + 1$. -/
theorem card_orctCycleGen {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) :
    (orctCycleGen n p hp hpn).card = n - p + 1 := by
  rw [orctCycleGen, Finset.card_map, Finset.card_univ, Fintype.card_fin]
@[simp, grind =] theorem mem_orctCycleGen_iff {n p : ℕ} {hp : 1 ≤ p} {hpn : p ≤ n}
    {α : mRankSub n p} :
    α ∈ orctCycleGen n p hp hpn ↔ ∃ i : Fin (n - p + 1), α.1 = orctCycleMap hp hpn i := by
  simp only [orctCycleGen, Finset.mem_map, Finset.mem_univ, true_and, Subtype.ext_iff]
  exact ⟨fun ⟨i, h⟩ ↦ ⟨i, h.symm⟩, fun ⟨i, h⟩ ↦ ⟨i, h.symm⟩⟩

private lemma orctCycleMap_of_ne_zero {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n)
    {i : Fin (n - p + 1)} (hi : i.val ≠ 0) : orctCycleMap hp hpn i = octCycleMap hp hpn i := by
  rw [orctCycleMap_def, ite_eq_right_iff]; exact fun h ↦ absurd h hi

private lemma orctCycleMap_zero_eq {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n - 1) :
    orctCycleMap (n := n) hp (by omega) ⟨0, by omega⟩ = shiftOR p 0 1 hp (by omega) := by
  rw [orctCycleMap_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  have := Nat.mod_lt (0 + 1) (by omega : 0 < n - p + 1)
  exact shiftOR_eq_of_params' p p 0 0 ((0 + 1) % (n - p + 1)) 1 hp (by omega) hp (by omega) rfl
    rfl (Nat.mod_eq_of_lt (by omega : 1 < n - p + 1))

private lemma shiftOP_one_mod_mem_closure_orctCycleMap {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n - 1) :
    ∀ k : ℕ, 1 ≤ k → k ≤ n - p →
      shiftOP p 1 ((k + 1) % (n - p + 1)) hp
        (by have := Nat.mod_lt (k + 1) (by omega : 0 < n - p + 1); omega) ∈
          Subsemigroup.closure (Set.range (orctCycleMap (n := n) hp (by omega)))
  | 0, h0, _ => absurd h0 (by omega)
  | 1, _, _ => Subsemigroup.subset_closure ⟨⟨1, by omega⟩, by
      rw [orctCycleMap_of_ne_zero _ _ (by dsimp; omega), octCycleMap_def]⟩
  | k + 2, _, hk => by
    have _ := Nat.mod_lt (k + 3) (by omega : 0 < n - p + 1)
    have _ := Nat.mod_lt (k + 2) (by omega : 0 < n - p + 1)
    have _ := Nat.mod_lt (k + 1 + 1) (by omega : 0 < n - p + 1)
    exact ((shiftOP_mul_shiftOP_same_rank (n := n) p 1 (k + 2) ((k + 3) % (n - p + 1)) hp
      (by omega) (by omega)).trans (shiftOP_eq_of_params' (n := n) _ _ _ _ _ _ hp (by omega) hp
        (by omega) rfl rfl rfl)) ▸
      mul_mem ((shiftOP_eq_of_params' (n := n) p p 1 1 ((k + 1 + 1) % (n - p + 1)) (k + 2) hp
          (by omega) hp (by omega) rfl rfl (Nat.mod_eq_of_lt (by omega))) ▸
          shiftOP_one_mod_mem_closure_orctCycleMap hp hpn (k + 1) (by omega) (by omega))
        (Subsemigroup.subset_closure ⟨⟨k + 2, by omega⟩, by
          rw [orctCycleMap_of_ne_zero _ _ (by dsimp; omega), octCycleMap_def]⟩)

/-- For $1 \le p \le n - 1$, $J_p \subseteq \langle \mathrm{orctCycleMap} \rangle$. -/
theorem jpSet_subset_closure_orctCycleMap {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n - 1) :
    jpSet n p ⊆ (Subsemigroup.closure (Set.range (orctCycleMap (n := n) hp (by omega))) :
      Set (Function.End (Fin n))ᵐᵒᵖ) := by
  have hpn' : p ≤ n := by omega
  let S := Subsemigroup.closure (Set.range (orctCycleMap (n := n) hp hpn'))
  have h0_mem : shiftOR p 0 1 hp (by omega) ∈ S :=
    orctCycleMap_zero_eq hp hpn ▸ Subsemigroup.subset_closure ⟨⟨0, by omega⟩, rfl⟩
  have hds_mem : shiftOR p 0 0 hp (by omega) ∈ S :=
    (shiftOR_mul_shiftOP_of_eq (n := n) p 0 1 0 hp (by omega) (by omega)) ▸ mul_mem h0_mem
      ((shiftOP_eq_of_params' (n := n) p p 1 1 ((n - p + 1) % (n - p + 1)) 0 hp
        (by rw [Nat.mod_self]; omega) hp (by omega) rfl rfl (Nat.mod_self _)) ▸
        shiftOP_one_mod_mem_closure_orctCycleMap hp hpn (n - p) (by omega) le_rfl)
  have hkp : kpSet n p ⊆ (S : Set (Function.End (Fin n))ᵐᵒᵖ) :=
    (kpSet_subset_closure_octCycleMap hp hpn').trans (Subsemigroup.closure_le.mpr fun _ ⟨i, hi⟩ ↦
      hi ▸ if hi0 : i.val = 0 then by
        have := Nat.mod_lt (i.val + 1) (by omega : 0 < n - p + 1)
        rw [octCycleMap_def, shiftOP_eq_of_params' (n := n) p p i.val 0
          ((i.val + 1) % (n - p + 1)) 1 hp (by omega) hp (by omega) rfl hi0
          (by simp [hi0, Nat.mod_eq_of_lt (by omega : 1 < n - p + 1)]),
          ← shiftOR_mul_shiftOR_of_eq (n := n) p 0 0 1 hp (by omega) (by omega)]
        exact mul_mem hds_mem h0_mem
      else Subsemigroup.subset_closure ⟨i, orctCycleMap_of_ne_zero hp hpn' hi0⟩)
  intro α hα; rcases (jpSet_eq_kpSet_union_kpStarSet n p ▸ hα) with h | h
  · exact hkp h
  · obtain ⟨a, b, hap, hbn, rfl⟩ := (mem_kpStarSet_iff_exists_shiftOR hp hpn').mp h
    rw [← shiftOR_mul_shiftOP_of_eq (n := n) p a 0 b hp (by omega) hbn,
      ← shiftOP_mul_shiftOR_of_eq (n := n) p a 0 0 hp (by omega) (by omega)]
    exact mul_mem (mul_mem (hkp ((mem_kpSet_iff_exists_shiftOP hp hpn').mpr
      ⟨a, 0, hap, by omega, rfl⟩)) hds_mem) (hkp ((mem_kpSet_iff_exists_shiftOP hp hpn').mpr
        ⟨0, b, by omega, hbn, rfl⟩))

private lemma mem_closure_mRankSub_of_mem_closure {n p : ℕ} {S : Set (mRankSub n p)}
    (T : Set (Function.End (Fin n))ᵐᵒᵖ) (hT : T ⊆ (mRankSub n p : Set (Function.End (Fin n))ᵐᵒᵖ))
    (hST : ∀ x ∈ T, ∀ hx : x ∈ mRankSub n p, (⟨x, hx⟩ : mRankSub n p) ∈ Subsemigroup.closure S)
    {α : mRankSub n p} (hα : α.1 ∈ Subsemigroup.closure T) : α ∈ Subsemigroup.closure S :=
  Subsemigroup.closure_induction (s := T) (p := fun x _ ↦ ∀ hx : x ∈ mRankSub n p,
      (⟨x, hx⟩ : mRankSub n p) ∈ Subsemigroup.closure S) hST
    (fun _ _ hu hv ihu ihv _ ↦ have hcl := Subsemigroup.closure_le.mpr hT
      mul_mem (ihu (hcl hu)) (ihv (hcl hv))) hα α.2

/-- Every element of $J_p$ inside `mRankSub n p` lies in $\langle \mathrm{orctCycleGen} \rangle$
for $1 \le p \le n - 1$. -/
theorem jpSet_subset_closure_orctCycleGen {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n - 1) :
    {α : mRankSub n p | α.1 ∈ jpSet n p} ⊆
      (Subsemigroup.closure (orctCycleGen n p hp (by omega) : Set (mRankSub n p)) :
        Set (mRankSub n p)) := fun _ hα ↦
  mem_closure_mRankSub_of_mem_closure (Set.range (orctCycleMap hp (by omega)))
    (fun _ ⟨i, hy⟩ ↦ hy ▸ orctCycleMap_mem_mRankSub hp (by omega) i)
    (fun _ ⟨i, hi⟩ _ ↦ Subsemigroup.subset_closure (Finset.mem_coe.mpr (by
      rw [orctCycleGen, Finset.mem_map]; exact ⟨i, Finset.mem_univ i, Subtype.ext hi⟩)))
    (jpSet_subset_closure_orctCycleMap hp hpn hα)

private noncomputable def firstKerSize' {n : ℕ} (hn : 1 ≤ n)
    (α : (Function.End (Fin n))ᵐᵒᵖ) : ℕ :=
  Nat.card {i : Fin n | α.unop i = α.unop ⟨0, hn⟩}
private lemma firstKerSize'_eq_of_mul_eq_same_rank {n p : ℕ} (hn : 1 ≤ n)
    {x u v : (Function.End (Fin n))ᵐᵒᵖ} (hx : mapRank x = p) (hu : mapRank u ≤ p)
    (hmul : x = u * v) : firstKerSize' hn x = firstKerSize' hn u := by
  rw [mapRank_def] at hx hu
  have hinj := Finset.card_image_iff.mp (le_antisymm
    (Finset.card_image_le (f := v.unop) (s := imgFinset u))
    (by rw [← imgFinset_mul_eq_image, ← hmul]; exact hx.symm ▸ hu))
  refine congrArg (fun S : Set (Fin n) ↦ Nat.card S) (Set.ext fun i ↦ ?_)
  simp only [Set.mem_ofPred_eq, hmul, unop_mul_apply']
  refine ⟨fun h ↦ hinj ?_ ?_ h, fun h ↦ congrArg v.unop h⟩ <;>
    exact Finset.mem_coe.mpr (mem_imgFinset_iff.mpr ⟨_, rfl⟩)
private lemma firstKerSize'_shiftOP {n p a b : ℕ} (hp2 : 2 ≤ p) (hap : a + p ≤ n)
    (hbn : b + p ≤ n) :
    firstKerSize' (by omega : 1 ≤ n) (shiftOP p a b (by omega) hbn) = a + 1 := by
  let e : Fin (a + 1) ≃ {i : Fin n | (shiftOP p a b (by omega) hbn).unop i =
      (shiftOP p a b (by omega) hbn).unop ⟨0, by omega⟩} :=
    ⟨fun k ↦ ⟨⟨k.val, by omega⟩, Fin.ext (by simp [unop_shiftOP]; omega)⟩,
     fun i ↦ ⟨i.1.val, by have h := congrArg Fin.val i.2; simp [unop_shiftOP] at h; omega⟩,
     fun _ ↦ Fin.ext rfl, fun _ ↦ Subtype.ext (Fin.ext rfl)⟩
  rw [firstKerSize', ← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma rank_le_wReesQuotient_of_invariant {n p : ℕ} (hp : 2 ≤ p) (hpn : p ≤ n - 1) :
    n - p + 1 ≤ Semigroup.rank (wReesQuotient n p) := by
  classical
  have hn : 1 ≤ n := by omega
  have : Semigroup.FG (wReesQuotient n p) := inferInstance
  let L := {α : mRankSub n p | α.1 ∈ jpSet n p}
  let f : wReesQuotient n p → ℕ := fun q ↦
    if h : ∃ α ∈ L, reesMkW n p α = q then firstKerSize' hn (Classical.choose h).1 else 0
  have hf_mk : ∀ {α : mRankSub n p}, α ∈ L → f (reesMkW n p α) = firstKerSize' hn α.1 :=
    fun {α} hα ↦ by
      have hex : ∃ β ∈ L, reesMkW n p β = reesMkW n p α := ⟨α, hα, rfl⟩
      simp only [f, hex, ↓reduceDIte]; have hs := Classical.choose_spec hex
      rw [(reesMkW_eq_iff_of_notMem (by
        rw [mem_wIdeal_iff]; have := (mem_jpSet_iff.mp hs.1).2; omega)).mp hs.2]
  have hinv : ∀ q ∈ reesMkW n p '' L, ∀ a : wReesQuotient n p, ∀ v : WithOne (wReesQuotient n p),
      (q : WithOne (wReesQuotient n p)) = (a : WithOne (wReesQuotient n p)) * v → f q = f a := by
    rintro q ⟨x, hx, rfl⟩ a v hv; cases v with
    | one => rw [mul_one, WithOne.coe_inj] at hv; rw [hv]
    | coe b =>
      rw [← WithOne.coe_mul, WithOne.coe_inj] at hv
      obtain ⟨u, rfl⟩ := reesMkW_surjective n p a; obtain ⟨w, rfl⟩ := reesMkW_surjective n p b
      rw [← map_mul] at hv; have hxp := (mem_jpSet_iff.mp hx).2
      have hmul' : x.1 = u.1 * w.1 := congrArg Subtype.val
        ((reesMkW_eq_iff_of_notMem (by rw [mem_wIdeal_iff]; omega)).mp hv)
      have hu : u ∈ L := mem_jpSet_iff.mpr ⟨(mem_mRankSub_iff.mp u.2).1, by
        have := (mem_mRankSub_iff.mp u.2).2; have := hmul'.symm ▸ mapRank_mul_le_left u.1 w.1
        omega⟩
      rw [hf_mk hx, hf_mk hu]
      exact firstKerSize'_eq_of_mul_eq_same_rank hn hxp (mem_mRankSub_iff.mp u.2).2 hmul'
  have hI : ∀ k ∈ Finset.Icc 1 (n - p + 1), ∃ q ∈ reesMkW n p '' L, f q = k := fun k hk ↦ by
    rw [Finset.mem_Icc] at hk
    let x := shiftOPMRank (n := n) (p := p) (k - 1) 0 (by omega) (by omega)
    have hx : x ∈ L := kpSet_subset_jpSet n p
      ((mem_kpSet_iff_exists_shiftOP (by omega) (by omega)).mpr ⟨k - 1, 0, by omega, by omega, rfl⟩)
    exact ⟨reesMkW n p x, ⟨x, hx, rfl⟩, (hf_mk hx).trans
      ((firstKerSize'_shiftOP (n := n) (p := p) hp (by omega) (by omega)).trans (by omega))⟩
  have hcard := Semigroup.card_le_rank_of_invariant_on_layer hinv hI
  rw [Nat.card_Icc] at hcard; omega

end ReesQuotientAndCycleGenerators

section PropositionPrees2AndRanks

private lemma lDeltaStar_subset_closure_jpSet_succ {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n - 2) :
    lDeltaStarSet n p hp (by omega) ⊆
      (Subsemigroup.closure (jpSet n (p + 1)) : Set (Function.End (Fin n))ᵐᵒᵖ) := by
  intro α hα; obtain ⟨b, hbn, rfl⟩ := (mem_lDeltaStarSet_iff_exists_shiftOR hp (by omega)).mp hα
  by_cases hlt : b < n - p
  · exact (MulOpposite.unop_injective (funext fun i ↦ Fin.ext (by
      simp only [unop_mul_apply', unop_shiftOP, val_shiftOPFun_apply, unop_shiftOR,
        val_shiftORFun_apply]; omega)) : shiftOP (p + 1) 0 1 (by omega) (by omega) *
      shiftOR (p + 1) 0 b (by omega) (by omega) = shiftOR p 0 b hp hbn) ▸ mul_mem
      (Subsemigroup.subset_closure (mem_jpSet_iff.mpr ⟨shiftOP_mem_regORCTSet _ _ _ _ _,
        mapRank_shiftOP _ _ _ _ (by omega) (by omega)⟩)) (Subsemigroup.subset_closure
        (mem_jpSet_iff.mpr ⟨shiftOR_mem_regORCTSet _ _ _ _ _,
          mapRank_shiftOR _ _ _ _ (by omega) (by omega)⟩))
  · obtain rfl : b = n - p := by omega
    exact (MulOpposite.unop_injective (funext fun i ↦ Fin.ext (by
      rw [deltaMap_def, tauStarMap_def]; simp only [unop_mul_apply', unop_shiftOP,
        val_shiftOPFun_apply, unop_shiftOR, val_shiftORFun_apply]; omega)) : deltaMap (n := n)
      (p := p) hp (by omega) * tauStarMap (n := n) (p := p + 1) (by omega) (by omega) =
        shiftOR p 0 (n - p) hp hbn) ▸ mul_mem (Subsemigroup.closure_mono (kpSet_subset_jpSet n
      (p + 1)) (kpSet_subset_closure_kpSet_succ (by omega) hp hpn (deltaMap_mem_kpSet hp _)))
      (Subsemigroup.subset_closure (kpStarSet_subset_jpSet n (p + 1)
        (tauStarMap_mem_kpStarSet _ _)))

/-- Element inclusion: for $3 \le n$ and $1 \le p \le n - 2$, $J_p \subseteq \langle J_{p + 1}
\rangle$. -/
theorem jpSet_subset_closure_jpSet_succ {n p : ℕ} (hn : 3 ≤ n) (hp : 1 ≤ p) (hpn : p ≤ n - 2) :
    jpSet n p ⊆ (Subsemigroup.closure (jpSet n (p + 1)) : Set (Function.End (Fin n))ᵐᵒᵖ) := by
  have hkp := (kpSet_subset_closure_kpSet_succ hn hp hpn).trans
    (Subsemigroup.closure_mono (kpSet_subset_jpSet n (p + 1)))
  intro α hα; rcases (jpSet_eq_kpSet_union_kpStarSet n p ▸ hα) with h | h
  · exact hkp h
  · exact (Subsemigroup.closure_le.mpr (Set.union_subset
      (fun _ hr ↦ hkp (mem_rEtaSet_iff.mp hr).1) (lDeltaStar_subset_closure_jpSet_succ hp hpn)))
      (kpStarSet_subset_closure_rEta_union_lDeltaStar hp (by omega) h)

/-- For $3 \le n$ and $1 \le p \le n - 2$, $\langle J_p \rangle \subseteq \langle J_{p + 1}
\rangle$. -/
theorem closure_jpSet_subset_closure_jpSet_succ {n p : ℕ} (hn : 3 ≤ n) (hp : 1 ≤ p)
    (hpn : p ≤ n - 2) : (Subsemigroup.closure (jpSet n p) : Set (Function.End (Fin n))ᵐᵒᵖ) ⊆
      Subsemigroup.closure (jpSet n (p + 1)) :=
  Subsemigroup.closure_le.mpr (jpSet_subset_closure_jpSet_succ hn hp hpn)

private lemma jpSet_le_subset_closure_jpSet {n : ℕ} (hn : 3 ≤ n) :
    ∀ d p : ℕ, 1 ≤ p - d → p ≤ n - 1 → jpSet n (p - d) ⊆
      (Subsemigroup.closure (jpSet n p) : Set (Function.End (Fin n))ᵐᵒᵖ)
  | 0, _, _, _ => Nat.sub_zero _ ▸ Subsemigroup.subset_closure
  | d + 1, p, hq, hpn => ((show p - (d + 1) + 1 = p - d from by omega) ▸
      jpSet_subset_closure_jpSet_succ hn hq (by omega)).trans
      (Subsemigroup.closure_le.mpr (jpSet_le_subset_closure_jpSet hn d p (by omega) hpn))

/-- Layer generation: for $3 \le n$ and $p \le n - 1$, $J_p$ generates `mRankSub n p`. -/
theorem closure_jpSet_eq_top_of_mRankSub {n p : ℕ} (hn : 3 ≤ n) (hpn : p ≤ n - 1) :
    Subsemigroup.closure {α : mRankSub n p | α.1 ∈ jpSet n p} = ⊤ := by
  rw [eq_top_iff]; rintro ⟨α, hα⟩ _
  have hα' := mem_mRankSub_iff.mp hα; have := mapRank_pos (by omega) α; have := hα'.2
  exact mem_closure_mRankSub_of_mem_closure (jpSet n p) (jpSet_subset_mRankSub n p)
    (fun _ hx _ ↦ Subsemigroup.subset_closure hx) (jpSet_le_subset_closure_jpSet hn
      (p - mapRank α) p (by omega) hpn (by
        rw [show p - (p - mapRank α) = mapRank α from by omega]
        exact mem_jpSet_iff.mpr ⟨hα'.1, rfl⟩))

/-- Quotient lifting: for $3 \le n$ and $p \le n - 1$, any subset $A \subseteq M(n, p)$
whose image generates $W_p$ generates all of $M(n, p)$. -/
theorem closure_eq_top_of_reesMkW_closure_eq_top {n p : ℕ} (hn : 3 ≤ n) (hpn : p ≤ n - 1)
    {A : Set (mRankSub n p)} (hW : Subsemigroup.closure (reesMkW n p '' A) = ⊤) :
    Subsemigroup.closure A = ⊤ := by
  have hlift : ∀ q ∈ Subsemigroup.closure (reesMkW n p '' A), ∀ α : mRankSub n p,
      α ∉ wIdeal n p → reesMkW n p α = q → α ∈ Subsemigroup.closure A := fun q hq ↦
    Subsemigroup.closure_induction (fun _ ⟨_, hβA, hβg⟩ _ hγ hmk ↦ Subsemigroup.subset_closure
      (((reesMkW_eq_iff_of_notMem hγ).mp (hmk.trans hβg.symm)) ▸ hβA))
      (fun q₁ q₂ _ _ ih₁ ih₂ α hα hmk ↦ by
        obtain ⟨u₁, rfl⟩ := reesMkW_surjective n p q₁; obtain ⟨u₂, rfl⟩ := reesMkW_surjective n p q₂
        have hα_eq := (reesMkW_eq_iff_of_notMem hα).mp ((map_mul (reesMkW n p) u₁ u₂).symm ▸ hmk)
        have hv : α.1 = u₁.1 * u₂.1 := congrArg Subtype.val hα_eq
        exact hα_eq ▸ mul_mem
          (ih₁ u₁ (fun h ↦ hα (mem_wIdeal_iff.mpr ((hv ▸ mapRank_mul_le_left _ _).trans h))) rfl)
          (ih₂ u₂ (fun h ↦ hα (mem_wIdeal_iff.mpr ((hv ▸ mapRank_mul_le_right _ _).trans h))) rfl))
      hq
  rw [eq_top_iff, ← closure_jpSet_eq_top_of_mRankSub hn hpn]
  exact Subsemigroup.closure_le.mpr fun α hα ↦ hlift (reesMkW n p α) (by rw [hW]; trivial) α
    (by
      rw [mem_wIdeal_iff]
      have := (mem_jpSet_iff.mp hα).2; have := mapRank_pos (by omega) α.1
      omega) rfl

/-- `orctCycleGen n p` generates `mRankSub n p` for $3 \le n$ and $1 \le p \le n - 1$. -/
theorem closure_orctCycleGen_eq_top {n p : ℕ} (hn : 3 ≤ n) (hp : 1 ≤ p) (hpn : p ≤ n - 1) :
    Subsemigroup.closure (orctCycleGen n p hp (by omega) : Set (mRankSub n p)) = ⊤ :=
  top_le_iff.mp ((closure_jpSet_eq_top_of_mRankSub hn hpn).symm.trans_le
    (Subsemigroup.closure_le.mpr (jpSet_subset_closure_orctCycleGen hp hpn)))

private lemma fg_mRankSub (n p : ℕ) : Semigroup.FG (mRankSub n p) :=
  have := finite_endOp' n; Semigroup.instFGOfFinite (mRankSub n p)

/-- True rank of the Rees quotient $W_p$ for $2 \le p \le n - 1$: $n - p + 1$. -/
theorem rank_wReesQuotient {n p : ℕ} (hp : 2 ≤ p) (hpn : p ≤ n - 1) :
    Semigroup.rank (wReesQuotient n p) = n - p + 1 := by
  have := fg_mRankSub n p
  exact le_antisymm ((Semigroup.rank_le_of_surjective (reesMkW n p) (reesMkW_surjective n p)).trans
    ((Semigroup.rank_le (closure_orctCycleGen_eq_top (by omega) (by omega) hpn)).trans_eq
      (card_orctCycleGen (by omega) (by omega)))) (rank_le_wReesQuotient_of_invariant hp hpn)

/-- For $2 \le p \le n - 1$, $(R_\eta \cup L_{\delta^*}) \setminus \{\delta\}$ is not a
minimum-cardinality generating set of $W_p$. -/
theorem not_isMinGeneratingSet_wGenSet {n p : ℕ} (hp : 2 ≤ p) (hpn : p ≤ n - 1) :
    ¬ Semigroup.IsMinGeneratingSet (wGenSet n p hp hpn : Set (wReesQuotient n p)) := by
  intro hmin; have hcard := (Semigroup.isMinGeneratingSet_finset_iff.mp hmin).2
  rw [wGenSet_card hp hpn, rank_wReesQuotient hp hpn] at hcard; omega

/-- Counterexample at $n = 4, p = 2$ showing $(R_\eta \cup L_{\delta^*}) \setminus \{\delta\}$ has
size $5$, $W_2$ has rank $3$, and `wGenSet` is redundant and not minimum-cardinality. -/
theorem lemma_lrees2_counterexample :
    let hp : 2 ≤ 2 := le_rfl; let hpn : 2 ≤ 4 - 1 := by decide
    (wGenSet 4 2 hp hpn).card = 5 ∧ Semigroup.rank (wReesQuotient 4 2) = 3 ∧
      ¬ Semigroup.IsMinGeneratingSet (wGenSet 4 2 hp hpn : Set (wReesQuotient 4 2)) ∧
      Subsemigroup.closure (((wGenSet 4 2 hp hpn).erase (reesMkW 4 2
        ⟨deltaStarMap (n := 4) (p := 2) (by decide) (by decide), mem_mRankSub_iff.mpr
          ⟨deltaStarMap_mem_regORCTSet _ _, (mapRank_deltaStarMap _ _).le⟩⟩) :
            Finset (wReesQuotient 4 2)) : Set (wReesQuotient 4 2)) = ⊤ :=
  ⟨wGenSet_card le_rfl (by decide), rank_wReesQuotient le_rfl (by decide),
   not_isMinGeneratingSet_wGenSet le_rfl (by decide), closure_wGenSet_erase_deltaStar_eq_top _ _⟩

/-- Counterexample at $n = 4, p = 3$ (satisfying $n \ge 4$ and $2 < p \le n - 1$) showing
$(R_\eta \cup L_{\delta^*}) \setminus \{\delta\}$ has size $3$, $W_3$ has rank $2$, and
`wGenSet` is redundant and not minimum-cardinality. -/
theorem lemma_lrees2_counterexample_four_three :
    let hp : 2 ≤ 3 := by decide
    let hpn : 3 ≤ 4 - 1 := by decide
    (wGenSet 4 3 hp hpn).card = 3 ∧ Semigroup.rank (wReesQuotient 4 3) = 2 ∧
      ¬ Semigroup.IsMinGeneratingSet (wGenSet 4 3 hp hpn : Set (wReesQuotient 4 3)) ∧
      Subsemigroup.closure (((wGenSet 4 3 hp hpn).erase (reesMkW 4 3
        ⟨deltaStarMap (n := 4) (p := 3) (by decide) (by decide), mem_mRankSub_iff.mpr
          ⟨deltaStarMap_mem_regORCTSet _ _, (mapRank_deltaStarMap _ _).le⟩⟩) :
            Finset (wReesQuotient 4 3)) : Set (wReesQuotient 4 3)) = ⊤ :=
  ⟨wGenSet_card (by decide) (by decide), rank_wReesQuotient (by decide) (by decide),
   not_isMinGeneratingSet_wGenSet (by decide) (by decide),
   closure_wGenSet_erase_deltaStar_eq_top _ _⟩

/-- Refutation of the universal claim that $(R_\eta \cup L_{\delta^*}) \setminus \{\delta\}$ is a
minimum-cardinality generating set of $W_p$ for all $2 \le p \le n - 1$. -/
theorem not_lemma_lrees2 :
    ¬ (∀ (n p : ℕ) (hp : 2 ≤ p) (hpn : p ≤ n - 1),
      Semigroup.IsMinGeneratingSet (wGenSet n p hp hpn : Set (wReesQuotient n p))) :=
  fun h ↦ lemma_lrees2_counterexample.2.2.1 (h 4 2 le_rfl (by decide))

/-- Repaired rank of $M(n, p)$: for $3 \le n$ and $2 \le p \le n - 1$,
$\mathrm{rank}(M(n, p)) = n - p + 1$. -/
theorem rank_mRankSub {n p : ℕ} (hn : 3 ≤ n) (hp : 2 ≤ p) (hpn : p ≤ n - 1) :
    Semigroup.rank (mRankSub n p) = n - p + 1 := by
  have := fg_mRankSub n p
  exact le_antisymm ((Semigroup.rank_le (closure_orctCycleGen_eq_top hn (by omega) hpn)).trans_eq
    (card_orctCycleGen (by omega) (by omega))) ((rank_le_wReesQuotient_of_invariant hp hpn).trans
      (Semigroup.rank_le_of_surjective (reesMkW n p) (reesMkW_surjective n p)))

/-- Counterexamples refuting $2(n - p) + 1$ for $\mathrm{rank}(M(n, p))$ at $(4, 3), (5, 3)$. -/
theorem theorem_trank2_counterexample :
    (Semigroup.rank (mRankSub 4 3) = 2 ∧ 2 * (4 - 3) + 1 = 3 ∧
      Semigroup.rank (mRankSub 4 3) ≠ 2 * (4 - 3) + 1) ∧
    (Semigroup.rank (mRankSub 5 3) = 3 ∧ 2 * (5 - 3) + 1 = 5 ∧
      Semigroup.rank (mRankSub 5 3) ≠ 2 * (5 - 3) + 1) := by
  have h43 := rank_mRankSub (n := 4) (p := 3) (by decide) (by decide) (by decide)
  have h53 := rank_mRankSub (n := 5) (p := 3) (by decide) (by decide) (by decide)
  exact ⟨⟨h43, rfl, by omega⟩, ⟨h53, rfl, by omega⟩⟩

/-- Refutation of the universal formula $\mathrm{rank}(M(n, p)) = 2(n - p) + 1$ for all $n \ge 4$
and $2 < p \le n - 1$. -/
theorem not_theorem_trank2 :
    ¬ (∀ n p : ℕ, 4 ≤ n → 2 < p → p ≤ n - 1 →
      Semigroup.rank (mRankSub n p) = 2 * (n - p) + 1) :=
  fun h ↦ theorem_trank2_counterexample.1.2.2 (h 4 3 (by decide) (by decide) (by decide))

/-- For $2 \le n$, $\mathrm{rank}(M(n, n - 1)) = 2$. -/
theorem rank_mRankSub_pred {n : ℕ} (hn : 2 ≤ n) : Semigroup.rank (mRankSub n (n - 1)) = 2 := by
  by_cases hn2 : n = 2
  · subst hn2; exact (mRankSub_one_eq_lRankSub_one 2).symm ▸ rank_lRankSub_pred (by decide)
  · rw [rank_mRankSub (by omega) (by omega) le_rfl]; omega

/-- Counterexamples refuting rank $3$ for $M(n, n - 1)$ at $n = 2$ and $n = 4$. -/
theorem corollary_cr3_counterexample :
    (Semigroup.rank (mRankSub 2 1) = 2 ∧ Semigroup.rank (mRankSub 2 1) ≠ 3) ∧
      (Semigroup.rank (mRankSub 4 3) = 2 ∧ Semigroup.rank (mRankSub 4 3) ≠ 3) := by
  have h2 : Semigroup.rank (mRankSub 2 1) = 2 := rank_mRankSub_pred (n := 2) (by decide)
  have h4 : Semigroup.rank (mRankSub 4 3) = 2 := rank_mRankSub_pred (n := 4) (by decide)
  exact ⟨⟨h2, by omega⟩, ⟨h4, by omega⟩⟩

/-- Refutation of the universal claim $\mathrm{rank}(M(n, n - 1)) = 3$ for all $n \ge 2$. -/
theorem not_corollary_cr3 :
    ¬ (∀ n : ℕ, 2 ≤ n → Semigroup.rank (mRankSub n (n - 1)) = 3) :=
  fun h ↦ corollary_cr3_counterexample.1.2 (h 2 (by decide))

private lemma two_le_rank_of_noncomm {S : Type*} [Semigroup S] [Semigroup.FG S]
    (x y : S) (hxy : x * y ≠ y * x) : 2 ≤ Semigroup.rank S := Semigroup.le_rank_iff.mpr fun B hB ↦
  by_contra fun hlt ↦ hxy <| by
    have h1 : ∀ u ∈ Subsemigroup.closure (B : Set S), ∀ b ∈ (B : Set S), u * b = b * u :=
      fun u hu b hb ↦ Subsemigroup.closure_induction
        (fun a ha ↦ (Finset.card_le_one.mp (by omega : B.card ≤ 1) a ha b hb) ▸ rfl)
        (fun _ _ _ _ ih1 ih2 ↦ by rw [mul_assoc, ih2, ← mul_assoc, ih1, mul_assoc]) hu
    exact Subsemigroup.closure_induction (p := fun v _ ↦ x * v = v * x)
      (fun b hb ↦ h1 x (by rw [hB]; trivial) b hb)
      (fun _ _ _ _ ih1 ih2 ↦ by rw [← mul_assoc, ih1, mul_assoc, ih2, ← mul_assoc])
      (by rw [hB]; trivial)

/-- For $2 \le n$, $\mathrm{rank}(\mathrm{Reg}(\mathcal{ORCT}_n)) = 2$, generated by
$\{\mathrm{revMap}\,n, \eta_{n-1}\}$. -/
theorem rank_regORCTSubsemigroup {n : ℕ} (hn : 2 ≤ n) :
    Semigroup.rank (regORCTSubsemigroup n) = 2 := by
  classical
  have : Finite (regORCTSubsemigroup n) := have := finite_endOp' n; Subtype.finite
  let mkR : ∀ γ, γ ∈ regOCTSet n → regORCTSubsemigroup n :=
    fun γ h ↦ ⟨γ, mem_regORCTSubsemigroup_iff.mpr (regOCTSet_subset_regORCTSet n h)⟩
  let r : regORCTSubsemigroup n :=
    ⟨revMap n, mem_regORCTSubsemigroup_iff.mpr (revMap_mem_regORCTSet n)⟩
  let e := mkR _ (etaMap_mem_regOCTSet (n := n) (p := n - 1) (by omega) (by omega))
  let S := Subsemigroup.closure (({r, e} : Finset (regORCTSubsemigroup n)) :
    Set (regORCTSubsemigroup n))
  have hcl : S = ⊤ := by
    rw [eq_top_iff]; rintro ⟨α, hα⟩ _
    have hr : r ∈ S := Subsemigroup.subset_closure (by simp)
    have he : e ∈ S := Subsemigroup.subset_closure (by simp)
    have h1 : mkR 1 (one_mem_regOCTSet n) ∈ S :=
      (Subtype.ext (revMap_mul_revMap n) : r * r = mkR 1 (one_mem_regOCTSet n)) ▸ mul_mem hr hr
    have hconj : mkR (shiftOP (n - 1) 0 1 (by omega) (by omega))
        (shiftOP_mem_regOCTSet _ _ _ _ _) ∈ S :=
      (Subtype.ext (by
        change revMap n * etaMap (n := n) (p := n - 1) (by omega) (by omega) * revMap n = _
        rw [etaMap_def, revMap_mul_shiftOP_mul_revMap _ _ _ (by omega) (by omega) (by omega)]
        exact shiftOP_eq_of_params' _ (n - 1) _ 0 _ 1 (by omega) (by omega) (by omega) (by omega)
          rfl (by omega) (by omega)) : r * e * r = mkR (shiftOP (n - 1) 0 1 (by omega) (by omega))
            (shiftOP_mem_regOCTSet _ _ _ _ _)) ▸ mul_mem (mul_mem hr he) hr
    have hregOCT : ∀ γ (hγ : γ ∈ regOCTSet n), mkR γ hγ ∈ S := fun γ hγ ↦ by
      by_cases hγ1 : γ = 1
      · convert h1 using 1; exact Subtype.ext hγ1
      · have hβ : γ ∈ lRankSub n (n - 1) := Set.mem_ofPred_eq.mp ((Set.ext_iff.mp
          (lRankSub_pred_eq_nonOne (by omega : 1 ≤ n)) ⟨γ, mem_regOCTSubmonoid_iff.mpr hγ⟩).mpr
          fun h ↦ hγ1 (congrArg Subtype.val h))
        have hgen : (⟨γ, hβ⟩ : lRankSub n (n - 1)) ∈ Subsemigroup.closure
            (octCycleGen n (n - 1) (by omega) (by omega) : Set (lRankSub n (n - 1))) := by
          by_cases hn2 : n = 2
          · subst hn2; exact kpSet_subset_closure_octCycleGen le_rfl (by decide) (mem_kpSet_iff.mpr
              ⟨hγ, (mem_lRankSub_iff.mp hβ).2.antisymm (mapRank_pos (by decide) γ)⟩)
          · rw [closure_octCycleGen_eq_top (by omega) (by omega) le_rfl]; trivial
        exact Subsemigroup.closure_induction
          (p := fun x _ ↦ mkR x.1 (mem_lRankSub_iff.mp x.2).1 ∈ S) (fun x hx ↦ by
            obtain ⟨i, hi⟩ := mem_octCycleGen_iff.mp (Finset.mem_coe.mp hx)
            have hm2 : n - (n - 1) + 1 = 2 := by omega
            have hlt := Nat.mod_lt (i.val + 1) (by omega : 0 < n - (n - 1) + 1)
            rcases show i.val = 0 ∨ i.val = 1 from by omega with hi0 | hi1
            · convert hconj using 1; exact Subtype.ext (hi.trans (by
                rw [octCycleMap_def]; exact shiftOP_eq_of_params' _ _ _ _ _ _ (by omega)
                  (by omega) (by omega) (by omega) rfl hi0 (by simp [hi0, hm2])))
            · convert he using 1; exact Subtype.ext (hi.trans (by
                change octCycleMap _ _ i = etaMap (n := n) (p := n - 1) (by omega) (by omega)
                rw [octCycleMap_def, etaMap_def]; exact shiftOP_eq_of_params' _ _ _ _ _ _
                  (by omega) (by omega) (by omega) (by omega) rfl (by omega) (by simp [hi1, hm2]))))
          (fun _ _ _ _ ↦ mul_mem) hgen
    rcases mem_regORCTSet_iff_mem_or_mul_revMap.mp (mem_regORCTSubsemigroup_iff.mp hα) with h | h
    · exact hregOCT α h
    · exact (Subtype.ext (by dsimp [mkR, r]; rw [mul_assoc, revMap_mul_revMap, mul_one]) :
        mkR (α * revMap n) h * r = ⟨α, hα⟩) ▸ mul_mem (hregOCT (α * revMap n) h) hr
  let c0 := mkR (shiftOP 1 0 0 le_rfl (by omega)) (shiftOP_mem_regOCTSet _ _ _ _ _)
  let c1 := mkR (shiftOP 1 0 1 le_rfl (by omega)) (shiftOP_mem_regOCTSet _ _ _ _ _)
  have hnc : c0 * c1 ≠ c1 * c0 := fun h ↦ by
    have h0 := congrArg (fun x : regORCTSubsemigroup n ↦ (x.1.unop ⟨0, by omega⟩).val) h
    change ((shiftOP (n := n) 1 0 0 le_rfl (by omega) * shiftOP 1 0 1 le_rfl (by omega)).unop
      ⟨0, by omega⟩).val = ((shiftOP (n := n) 1 0 1 le_rfl (by omega) *
      shiftOP 1 0 0 le_rfl (by omega)).unop ⟨0, by omega⟩).val at h0
    simp [unop_mul_apply', unop_shiftOP] at h0
  exact le_antisymm ((Semigroup.rank_le hcl).trans Finset.card_le_two)
    (two_le_rank_of_noncomm c0 c1 hnc)

/-- Boundary case: $\mathrm{rank}(\mathrm{Reg}(\mathcal{ORCT}_1)) = 1$. -/
theorem rank_regORCTSubsemigroup_one : Semigroup.rank (regORCTSubsemigroup 1) = 1 :=
  have : Unique (regORCTSubsemigroup 1) := ⟨⟨⟨1, mem_regORCTSubsemigroup_iff.mpr
    (one_mem_regORCTSet 1)⟩⟩, fun ⟨α, _⟩ ↦ Subtype.ext (MulOpposite.unop_injective (funext fun i ↦
      Fin.ext (by have := (α.unop i).isLt; have := i.isLt; omega)))⟩
  Semigroup.rank_unique (regORCTSubsemigroup 1)

/-- Counterexamples refuting rank $4$ for $\mathrm{Reg}(\mathcal{ORCT}_n)$ at $n = 2, 3, 4$. -/
theorem corollary_cr4_counterexample :
    (Semigroup.rank (regORCTSubsemigroup 2) = 2 ∧ Semigroup.rank (regORCTSubsemigroup 2) ≠ 4) ∧
    (Semigroup.rank (regORCTSubsemigroup 3) = 2 ∧ Semigroup.rank (regORCTSubsemigroup 3) ≠ 4) ∧
    (Semigroup.rank (regORCTSubsemigroup 4) = 2 ∧ Semigroup.rank (regORCTSubsemigroup 4) ≠ 4) := by
  have h2 := rank_regORCTSubsemigroup (n := 2) (by decide)
  have h3 := rank_regORCTSubsemigroup (n := 3) (by decide)
  have h4 := rank_regORCTSubsemigroup (n := 4) (by decide)
  exact ⟨⟨h2, by omega⟩, ⟨h3, by omega⟩, ⟨h4, by omega⟩⟩

/-- Refutation of the universal claim $\mathrm{rank}(\mathrm{Reg}(\mathcal{ORCT}_n)) = 4$ for all
$n \ge 1$. -/
theorem not_corollary_cr4 :
    ¬ (∀ n : ℕ, 1 ≤ n → Semigroup.rank (regORCTSubsemigroup n) = 4) :=
  fun h ↦ corollary_cr4_counterexample.1.2 (h 2 (by decide))

/-- Boundary case: $\mathrm{rank}(\mathrm{E}(\mathcal{ORCT}_1)) = 1$. -/
theorem rank_idempORCTSubsemigroup_one : Semigroup.rank (idempORCTSubsemigroup 1) = 1 :=
  have : Unique (idempORCTSubsemigroup 1) :=
    ⟨⟨⟨1, mem_idempORCTSubsemigroup_iff.mpr (mem_idempORCTSet_iff.mpr
      ⟨regORCTSet_subset_orctSubsemigroup 1 (one_mem_regORCTSet 1), IsIdempotentElem.one⟩)⟩⟩,
      fun ⟨α, _⟩ ↦ Subtype.ext (MulOpposite.unop_injective (funext fun i ↦
        Fin.ext (by have := (α.unop i).isLt; have := i.isLt; omega)))⟩
  Semigroup.rank_unique (idempORCTSubsemigroup 1)

private lemma mem_of_avoiding_subsemigroup {S : Type*} [Semigroup S] {B : Finset S}
    (hB : Subsemigroup.closure (B : Set S) = ⊤) (P : S → Prop)
    (hmul : ∀ x y : S, P x → P y → P (x * y)) {z : S} (hz : ¬ P z)
    (hall : ∀ x : S, x ≠ z → P x) : z ∈ B := by
  by_contra hzB
  have hP : ∀ x ∈ Subsemigroup.closure (B : Set S), P x := fun x hx ↦
    Subsemigroup.closure_induction (fun b hb ↦ hall b (fun h ↦ hzB (h ▸ Finset.mem_coe.mp hb)))
      (fun _ _ _ _ ↦ hmul _ _) hx
  exact hz (hP z (by rw [hB]; trivial))

/-- Counterexample at $n = 3$ refuting rank $3$ for $\mathrm{E}(\mathcal{ORCT}_n)$:
$\mathrm{rank}(\mathrm{E}(\mathcal{ORCT}_3)) = 5 \neq 3$. -/
theorem rank_idempORCTSubsemigroup_three :
    Semigroup.rank (idempORCTSubsemigroup 3) = 5 ∧
      Semigroup.rank (idempORCTSubsemigroup 3) ≠ 3 := by
  classical
  have : Finite (idempORCTSubsemigroup 3) := have := finite_endOp' 3; Subtype.finite
  let mk3 (p a : ℕ) (hp : 1 ≤ p) (ha : a + p ≤ 3) : idempORCTSubsemigroup 3 :=
    ⟨shiftOP p a a hp ha, mem_idempORCTSubsemigroup_iff.mpr (idempORCTSet_eq_idempOCTSet 3 ▸
      shiftOP_self_mem_idempOCTSet p a hp ha)⟩
  let e30 := mk3 3 0 (by decide) (by decide)
  let e20 := mk3 2 0 (by decide) (by decide)
  let e21 := mk3 2 1 (by decide) (by decide)
  let c0 := mk3 1 0 le_rfl (by decide)
  let c1 := mk3 1 1 le_rfl (by decide)
  let c2 := mk3 1 2 le_rfl (by decide)
  have hc1_mul : e20 * e21 = c1 := Subtype.ext <| by
    change shiftOP (n := 3) 2 0 0 _ _ * shiftOP 2 1 1 _ _ = shiftOP 1 1 1 _ _
    rw [shiftOP_mul_shiftOP]; exact shiftOP_eq_of_params' _ 1 _ 1 _ 1 _ _ le_rfl _ rfl rfl rfl
  have hall : ∀ x : idempORCTSubsemigroup 3,
      x = e30 ∨ x = e20 ∨ x = e21 ∨ x = c0 ∨ x = c1 ∨ x = c2 := fun ⟨α, hα⟩ ↦ by
    obtain ⟨p, a, hp, ha, rfl⟩ := (mem_idempORCTSet_iff_exists_shiftOP (by decide : 1 ≤ 3)).mp
      (mem_idempORCTSubsemigroup_iff.mp hα)
    rcases show p = 3 ∧ a = 0 ∨ p = 2 ∧ a = 0 ∨ p = 2 ∧ a = 1 ∨ p = 1 ∧ a = 0 ∨
        p = 1 ∧ a = 1 ∨ p = 1 ∧ a = 2 by omega with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [e30, e20, e21, c0, c1, c2, mk3]
  let G : Finset (idempORCTSubsemigroup 3) := {e30, e20, e21, c0, c2}
  have hG_cl : Subsemigroup.closure (G : Set (idempORCTSubsemigroup 3)) = ⊤ := by
    rw [eq_top_iff]; intro x _
    rcases hall x with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Subsemigroup.subset_closure (by simp [G])
    · exact Subsemigroup.subset_closure (by simp [G])
    · exact Subsemigroup.subset_closure (by simp [G])
    · exact Subsemigroup.subset_closure (by simp [G])
    · exact hc1_mul ▸ mul_mem (Subsemigroup.subset_closure (by simp [G]))
        (Subsemigroup.subset_closure (by simp [G]))
    · exact Subsemigroup.subset_closure (by simp [G])
  have htri : ∀ {u v : idempORCTSubsemigroup 3},
      ((u.1.unop ⟨0, by decide⟩).val, (u.1.unop ⟨1, by decide⟩).val,
        (u.1.unop ⟨2, by decide⟩).val) ≠
      ((v.1.unop ⟨0, by decide⟩).val, (v.1.unop ⟨1, by decide⟩).val,
        (v.1.unop ⟨2, by decide⟩).val) → u ≠ v :=
    fun hne huv ↦ hne (by rw [huv])
  have hG_card : G.card = 5 := by
    simp only [G]
    rw [Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨htri (by simp [e30, e20, mk3, unop_shiftOP]),
            htri (by simp [e30, e21, mk3, unop_shiftOP]),
            htri (by simp [e30, c0, mk3, unop_shiftOP]),
            htri (by simp [e30, c2, mk3, unop_shiftOP])⟩),
      Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨htri (by simp [e20, e21, mk3, unop_shiftOP]),
            htri (by simp [e20, c0, mk3, unop_shiftOP]),
            htri (by simp [e20, c2, mk3, unop_shiftOP])⟩),
      Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨htri (by simp [e21, c0, mk3, unop_shiftOP]),
            htri (by simp [e21, c2, mk3, unop_shiftOP])⟩),
      Finset.card_insert_of_notMem (by
          simp only [Finset.mem_singleton]
          exact htri (by simp [c0, c2, mk3, unop_shiftOP])),
      Finset.card_singleton]
  have hrank : Semigroup.rank (idempORCTSubsemigroup 3) = 5 := by
    refine le_antisymm ((Semigroup.rank_le hG_cl).trans_eq hG_card)
      (Semigroup.le_rank_iff.mpr fun B hB ↦ hG_card ▸ Finset.card_le_card fun z hz ↦ ?_)
    have hval : ∀ {p a} (hp : 1 ≤ p) (ha : a + p ≤ 3) (i : Fin 3),
        ((mk3 p a hp ha).1.unop i).val = max a (min i.val (a + p - 1)) :=
      fun hp _ _ ↦ by simp [mk3, unop_shiftOP]; omega
    have hrk : ∀ {p a} (hp : 1 ≤ p) (ha : a + p ≤ 3), mapRank (mk3 p a hp ha).1 = p :=
      fun hp ha ↦ mapRank_shiftOP _ _ _ hp ha ha
    simp only [G, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · refine mem_of_avoiding_subsemigroup hB (fun x ↦ mapRank x.1 ≤ 2)
        (fun x _ hx _ ↦ (mapRank_mul_le_left _ _).trans hx)
        (by simp [e30, hrk]) fun x hne ↦ ?_
      rcases hall x with rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hne
      all_goals simp [e20, e21, c0, c1, c2, hrk]
    · refine mem_of_avoiding_subsemigroup hB
        (fun x ↦ x.1.unop ⟨2, by decide⟩ = ⟨2, by decide⟩ ∨ mapRank x.1 ≤ 1)
        (fun x y hx hy ↦ by
          rcases hx with hx | hx
          · rcases hy with hy | hy
            · left; exact show y.1.unop (x.1.unop ⟨2, by decide⟩) = ⟨2, by decide⟩ by rw [hx, hy]
            · right; exact (mapRank_mul_le_right _ _).trans hy
          · right; exact (mapRank_mul_le_left _ _).trans hx)
        (by rintro (h | h)
            · have := congrArg Fin.val h; simp [e20, hval] at this
            · simp [e20, hrk] at h) fun x hne ↦ ?_
      rcases hall x with rfl | rfl | rfl | rfl | rfl | rfl
      · left; exact Fin.ext (by simp [e30, mk3, unop_shiftOP])
      · exact absurd rfl hne
      · left; exact Fin.ext (by simp [e21, mk3, unop_shiftOP])
      all_goals right; simp [c0, c1, c2, hrk]
    · refine mem_of_avoiding_subsemigroup hB
        (fun x ↦ x.1.unop ⟨0, by decide⟩ = ⟨0, by decide⟩ ∨ mapRank x.1 ≤ 1)
        (fun x y hx hy ↦ by
          rcases hx with hx | hx
          · rcases hy with hy | hy
            · left; exact show y.1.unop (x.1.unop ⟨0, by decide⟩) = ⟨0, by decide⟩ by rw [hx, hy]
            · right; exact (mapRank_mul_le_right _ _).trans hy
          · right; exact (mapRank_mul_le_left _ _).trans hx)
        (by rintro (h | h)
            · have := congrArg Fin.val h; simp [e21, hval] at this
            · simp [e21, hrk] at h) fun x hne ↦ ?_
      rcases hall x with rfl | rfl | rfl | rfl | rfl | rfl
      · left; exact Fin.ext (by simp [e30, mk3, unop_shiftOP])
      · left; exact Fin.ext (by simp [e20, mk3, unop_shiftOP])
      · exact absurd rfl hne
      all_goals right; simp [c0, c1, c2, hrk]
    · refine mem_of_avoiding_subsemigroup hB
        (fun x ↦ ∀ i : Fin 3, 1 ≤ i.val → 1 ≤ (x.1.unop i).val)
        (fun x y hx hy i hi ↦ hy (x.1.unop i) (hx i hi))
        (fun h ↦ by have := h ⟨1, by decide⟩ le_rfl; simp [c0, hval] at this)
        fun x hne i hi ↦ ?_
      have hi3 := i.isLt
      rcases hall x with rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [e30, hval]; omega
      · simp only [e20, hval]; omega
      · simp only [e21, hval]; omega
      · exact absurd rfl hne
      · simp only [c1, hval]; omega
      · simp only [c2, hval]; omega
    · refine mem_of_avoiding_subsemigroup hB
        (fun x ↦ ∀ i : Fin 3, i.val ≤ 1 → (x.1.unop i).val ≤ 1)
        (fun x y hx hy i hi ↦ hy (x.1.unop i) (hx i hi))
        (fun h ↦ by have := h ⟨1, by decide⟩ le_rfl; simp [c2, hval] at this)
        fun x hne i hi ↦ ?_
      rcases hall x with rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [e30, hval]; omega
      · simp only [e20, hval]; omega
      · simp only [e21, hval]; omega
      · simp only [c0, hval]; omega
      · simp only [c1, hval]; omega
      · exact absurd rfl hne
  exact ⟨hrank, by omega⟩

/-- Refutation of the overview claim `\mathrm{rank}(\mathrm{E}(\mathcal{ORCT}_n)) = 3`
for all `1 ≤ n` (`main.tex` lines 86, 243). -/
theorem not_forall_rank_idempORCTSubsemigroup_eq_three :
    ¬ (∀ n : ℕ, 1 ≤ n → Semigroup.rank (idempORCTSubsemigroup n) = 3) :=
  fun h ↦ rank_idempORCTSubsemigroup_three.2 (h 3 (by decide))

end PropositionPrees2AndRanks

end Papers.arxiv_2205_00438
