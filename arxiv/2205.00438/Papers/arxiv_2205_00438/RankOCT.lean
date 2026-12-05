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

public import Papers.arxiv_2205_00438.Structure
public import PaperLib.GroupTheory.Semigroup.ReesQuotient

import Mathlib.Data.Fintype.Fin

/-!
# Rank of $\mathrm{Reg}(\mathcal{OCT}_n)$ and its Ideals $L(n, p)$

Section 3.1 of Zubairu–Umar–Aliyu (`arXiv:2205.00438v1`): classes $R_\eta$, $L_\delta$, ideals
$L(n, p)$, Rees quotients $Q_p = L(n, p) / L(n, p - 1)$, Lemma `jp`, Remark `rtabl`, Lemma
`lrees`, Proposition `prees`, Remark `rrank`, Theorem `trank`, and Corollaries `cr1`, `cr2`.

## Main declarations

- `rEtaSet`, `mem_rEtaSet_iff_greenL`, `lDeltaSet`, `mem_lDeltaSet_iff_greenR`, `lRankSub`,
  `nontrivial_lRankSub`, `lRankSub_pred_eq_nonOne`, `qIdeal`, `qReesQuotient`,
  `nontrivial_qReesQuotient`, `reesMkQ`, `reesZeroQ` (and `isTwoSidedIdeal_qIdeal`,
  `qIdeal_nonempty`, `_def`/`_iff` API).
- `exists_rEta_lDelta_mul_eq_of_mem_kpSet`, `kpSet_subset_closure_rEta_union_lDelta`,
  `lemma_jp_ne_kpSet`, `lemma_jp_counterexample`, `lemma_jp_counterexample_four`, `not_lemma_jp`,
  `remark_rtabl_i`–`remark_rtabl_v`, `not_remark_rtabl_iii`, `not_remark_rtabl_iv`,
  and counterexamples.
- `qGenSet`, `qGenSet_card`, `closure_qGenSet_eq_top`, `qGenSet_irredundant`, `octCycleMap`,
  `octCycleGen`, `card_octCycleGen`, `kpSet_subset_closure_octCycleMap`,
  `kpSet_subset_closure_octCycleGen`, `rank_qReesQuotient`, `not_isMinGeneratingSet_qGenSet`,
  `lemma_lrees_counterexample`, `not_lemma_lrees`, `kpSet_subset_closure_kpSet_succ`,
  `closure_kpSet_subset_closure_kpSet_succ`, `closure_kpSet_eq_top_of_lRankSub`,
  `closure_eq_top_of_reesMkQ_closure_eq_top`, `closure_octCycleGen_eq_top`, `rank_lRankSub`,
  `theorem_trank_counterexample`, `not_theorem_trank`, `rank_lRankSub_pred`,
  `rank_lRankSub_one_zero`, `rank_regOCTSubsemigroup`,
  `rank_regOCTSubsemigroup_one`, `not_forall_rank_regOCTSubsemigroup_eq_three`.

## Source correspondence & formalization notes

- `main.tex` (`arXiv:2205.00438v1`, Section 3.1):
  - $R_\eta$, $L_\delta$: `mem_rEtaSet_iff_greenL`, `mem_lDeltaSet_iff_greenR`.
  - `\label{jp}`: `exists_rEta_lDelta_mul_eq_of_mem_kpSet`,
    `kpSet_subset_closure_rEta_union_lDelta`, `lemma_jp_ne_kpSet`, `lemma_jp_counterexample`,
    `lemma_jp_counterexample_four`, `not_lemma_jp`.
  - `\label{rtabl}`: `remark_rtabl_i`–`remark_rtabl_v`, `not_remark_rtabl_iii`,
    `not_remark_rtabl_iv`, and counterexamples.
  - `\eqref{lnp}`, `\label{lrees}`: `lRankSub`, `nontrivial_lRankSub`, `qReesQuotient`,
    `nontrivial_qReesQuotient`, `qGenSet`, `qGenSet_irredundant`, `rank_qReesQuotient`,
    `not_isMinGeneratingSet_qGenSet`, `lemma_lrees_counterexample`, `not_lemma_lrees`.
  - `\label{prees}`, `\label{rrank}`: `kpSet_subset_closure_kpSet_succ`,
    `closure_kpSet_subset_closure_kpSet_succ`, `closure_kpSet_eq_top_of_lRankSub`,
    `closure_eq_top_of_reesMkQ_closure_eq_top`.
  - `\label{trank}`, `\label{cr2}`: `rank_lRankSub`,
    `theorem_trank_counterexample`, `not_theorem_trank`, `rank_lRankSub_pred`,
    `rank_lRankSub_one_zero`, `rank_regOCTSubsemigroup`,
    `rank_regOCTSubsemigroup_one`, `not_forall_rank_regOCTSubsemigroup_eq_three`.

## Axioms

All declarations in this module rely only on standard Lean axioms.
-/

public section

namespace Semigroup

class FG (S : Type*) [Semigroup S] : Prop where
  out : ∃ B : Finset S, Subsemigroup.closure (B : Set S) = ⊤

instance instFGOfFinite (S : Type*) [Semigroup S] [Finite S] : FG S := by
  classical
  have := Fintype.ofFinite S
  exact ⟨⟨Finset.univ,
    eq_top_iff.mpr fun x _ ↦ Subsemigroup.subset_closure (Finset.mem_univ x)⟩⟩

theorem FG.of_surjective {S T : Type*} [Semigroup S] [Semigroup T] [FG S]
    (f : S →ₙ* T) (hf : Function.Surjective f) : FG T := by
  classical
  obtain ⟨B, hB⟩ := ‹FG S›.out
  refine ⟨B.image f, eq_top_iff.mpr fun y _ ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hf y
  have hx : x ∈ Subsemigroup.closure (B : Set S) := hB ▸ trivial
  exact Subsemigroup.closure_induction
    (fun s hs ↦ Subsemigroup.subset_closure
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem f hs)))
    (fun _ _ _ _ ih1 ih2 ↦ (map_mul f _ _).symm ▸ mul_mem ih1 ih2) hx

noncomputable def rank (S : Type*) [Semigroup S] : ℕ :=
  sInf {k : ℕ | ∃ B : Finset S, B.card = k ∧ Subsemigroup.closure (B : Set S) = ⊤}

theorem rank_le {S : Type*} [Semigroup S] {B : Finset S}
    (hB : Subsemigroup.closure (B : Set S) = ⊤) : rank S ≤ B.card :=
  Nat.sInf_le ⟨B, rfl, hB⟩

theorem le_rank_iff {S : Type*} [Semigroup S] [FG S] {k : ℕ} :
    k ≤ rank S ↔ ∀ B : Finset S, Subsemigroup.closure (B : Set S) = ⊤ → k ≤ B.card := by
  obtain ⟨B₀, hB₀⟩ := ‹FG S›.out
  have hne : {n : ℕ | ∃ B : Finset S, B.card = n ∧
      Subsemigroup.closure (B : Set S) = ⊤}.Nonempty := ⟨B₀.card, B₀, rfl, hB₀⟩
  refine ⟨fun hk B hB ↦ hk.trans (rank_le hB), fun h ↦ ?_⟩
  exact le_csInf hne fun n ⟨B, hn, hB⟩ ↦ hn ▸ h B hB

theorem rank_eq_iff {S : Type*} [Semigroup S] [FG S] {k : ℕ} :
    rank S = k ↔ (∃ B : Finset S, B.card = k ∧ Subsemigroup.closure (B : Set S) = ⊤) ∧
      ∀ B : Finset S, Subsemigroup.closure (B : Set S) = ⊤ → k ≤ B.card := by
  refine ⟨fun h ↦ ⟨?_, fun B hB ↦ h ▸ rank_le hB⟩, fun ⟨⟨B, hcard, hB⟩, hmin⟩ ↦
    le_antisymm ((rank_le hB).trans_eq hcard) (le_rank_iff.mpr hmin)⟩
  obtain ⟨B₀, hB₀⟩ := ‹FG S›.out
  have hmem := Nat.sInf_mem (s := {n : ℕ | ∃ B : Finset S, B.card = n ∧
    Subsemigroup.closure (B : Set S) = ⊤}) ⟨B₀.card, B₀, rfl, hB₀⟩
  change rank S ∈ _ at hmem
  rwa [h] at hmem

theorem rank_le_of_surjective {S T : Type*} [Semigroup S] [Semigroup T] [FG S]
    (f : S →ₙ* T) (hf : Function.Surjective f) : rank T ≤ rank S := by
  classical
  obtain ⟨B, hcard, hB⟩ := (rank_eq_iff.mp (rfl : rank S = rank S)).1
  have hT : Subsemigroup.closure ((B.image f : Finset T) : Set T) = ⊤ :=
    eq_top_iff.mpr fun y _ ↦ by
      obtain ⟨x, rfl⟩ := hf y
      have hx : x ∈ Subsemigroup.closure (B : Set S) := hB ▸ trivial
      exact Subsemigroup.closure_induction
        (fun s hs ↦ Subsemigroup.subset_closure
          (Finset.mem_coe.mpr (Finset.mem_image_of_mem f hs)))
        (fun _ _ _ _ ih1 ih2 ↦ (map_mul f _ _).symm ▸ mul_mem ih1 ih2) hx
  exact (rank_le hT).trans (Finset.card_image_le.trans_eq hcard)

private lemma closure_image_mulEquiv {A B : Type*} [Semigroup A] [Semigroup B] [DecidableEq B]
    (φ : A ≃* B) (G : Finset A) (hG : Subsemigroup.closure (G : Set A) = ⊤) :
    Subsemigroup.closure ((G.image φ : Finset B) : Set B) = ⊤ := by
  refine eq_top_iff.mpr fun y _ ↦ ?_
  have hx : φ.symm y ∈ Subsemigroup.closure (G : Set A) := hG ▸ trivial
  have hy : y = φ (φ.symm y) := (φ.apply_symm_apply y).symm
  rw [hy]
  exact Subsemigroup.closure_induction
    (fun s hs ↦ Subsemigroup.subset_closure
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem φ hs)))
    (fun _ _ _ _ ih1 ih2 ↦ (map_mul φ _ _).symm ▸ mul_mem ih1 ih2) hx

theorem rank_congr {S T : Type*} [Semigroup S] [Semigroup T] (e : S ≃* T) :
    rank S = rank T := by
  classical
  refine congrArg sInf (Set.ext fun k ↦ ⟨fun ⟨G, hcard, hG⟩ ↦
    ⟨G.image e, by rw [Finset.card_image_of_injective _ e.injective, hcard],
      closure_image_mulEquiv e G hG⟩,
    fun ⟨G, hcard, hG⟩ ↦ ⟨G.image e.symm,
      by rw [Finset.card_image_of_injective _ e.symm.injective, hcard],
      closure_image_mulEquiv e.symm G hG⟩⟩)

theorem rank_eq_zero_of_isEmpty (S : Type*) [Semigroup S] [IsEmpty S] : rank S = 0 :=
  Nat.eq_zero_of_le_zero (rank_le (B := ∅) (eq_top_iff.mpr fun x _ ↦ isEmptyElim x))

theorem rank_unique (S : Type*) [Semigroup S] [Unique S] : rank S = 1 := by
  have : FG S := instFGOfFinite S
  refine rank_eq_iff.mpr ⟨⟨{default}, Finset.card_singleton _,
    eq_top_iff.mpr fun x _ ↦ Subsemigroup.subset_closure (by simp [Unique.eq_default x])⟩,
    fun B hB ↦ Finset.card_pos.mpr ⟨default, ?_⟩⟩
  by_contra hne
  have hcl : default ∈ Subsemigroup.closure (B : Set S) := hB ▸ trivial
  have hmem : ∀ y ∈ Subsemigroup.closure (B : Set S), y ∈ B := fun y hy ↦
    Subsemigroup.closure_induction (fun _ hx ↦ Finset.mem_coe.mp hx)
      (fun a b _ _ ha _ ↦ by rw [Unique.eq_default (a * b), ← Unique.eq_default a]; exact ha) hy
  exact hne (hmem default hcl)

theorem rank_monoid_eq_rank_nonOne_add_one {M : Type*} [Monoid M]
    (I : Subsemigroup M) [FG I] (hI : (I : Set M) = {a : M | a ≠ 1}) :
    rank M = rank I + 1 := by
  classical
  have hmemI : ∀ {x : M}, x ≠ 1 → x ∈ I := fun {x} hx ↦ by
    change x ∈ (I : Set M); rw [hI]; exact hx
  have hne1 : ∀ {x : M}, x ∈ I → x ≠ 1 := fun {x} hx ↦ by
    change x ∈ (I : Set M) at hx; rw [hI] at hx; exact hx
  obtain ⟨B, hcard, hB⟩ := (rank_eq_iff.mp (rfl : rank I = rank I)).1
  let B' : Finset M := insert 1 (B.image Subtype.val)
  have hB' : Subsemigroup.closure (B' : Set M) = ⊤ := eq_top_iff.mpr fun x _ ↦ by
    by_cases hx1 : x = 1
    · exact hx1 ▸ Subsemigroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_insert_self 1 _))
    · have hxI : (⟨x, hmemI hx1⟩ : I) ∈ Subsemigroup.closure (B : Set I) := hB ▸ trivial
      exact Subsemigroup.closure_induction
        (p := fun y _ ↦ y.1 ∈ Subsemigroup.closure (B' : Set M))
        (fun y hy ↦ Subsemigroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem Subtype.val hy))))
        (fun _ _ _ _ ih1 ih2 ↦ mul_mem ih1 ih2) hxI
  have hFG_M : FG M := ⟨⟨B', hB'⟩⟩
  have hle : rank M ≤ rank I + 1 :=
    (rank_le hB').trans ((Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ (Finset.card_image_le.trans_eq hcard)))
  have hge : rank I + 1 ≤ rank M := by
    refine le_rank_iff.mpr fun A hA ↦ ?_
    have h1A : (1 : M) ∈ A := by
      by_contra h1
      have hsub : ∀ x ∈ Subsemigroup.closure (A : Set M), x ∈ I := fun x hx ↦
        Subsemigroup.closure_induction
          (fun a ha ↦ hmemI (fun ha1 ↦ h1 (ha1 ▸ ha)))
          (fun _ _ _ _ ih1 ih2 ↦ I.mul_mem ih1 ih2) hx
      exact hne1 (hsub 1 (hA ▸ trivial)) rfl
    let A' : Finset I := (A.erase 1).subtype (fun x ↦ x ∈ I)
    have hA' : Subsemigroup.closure (A' : Set I) = ⊤ := eq_top_iff.mpr fun x _ ↦ by
      have hx : x.1 ∈ Subsemigroup.closure (A : Set M) := hA ▸ trivial
      have hcases : ∀ y ∈ Subsemigroup.closure (A : Set M),
          y = 1 ∨ ∃ hy : y ∈ I, (⟨y, hy⟩ : I) ∈ Subsemigroup.closure (A' : Set I) :=
        fun y hy ↦ by
          refine Subsemigroup.closure_induction (fun a ha ↦ ?_) (fun u v _ _ ihu ihv ↦ ?_) hy
          · by_cases ha1 : a = 1
            · exact Or.inl ha1
            · exact Or.inr ⟨hmemI ha1, Subsemigroup.subset_closure (Finset.mem_coe.mpr
                (Finset.mem_subtype.mpr (Finset.mem_erase.mpr ⟨ha1, ha⟩)))⟩
          · rcases ihu with rfl | ⟨hu, ihu⟩
            · rcases ihv with rfl | ⟨hv, ihv⟩
              · exact Or.inl (mul_one 1)
              · exact Or.inr
                  ⟨by simpa only [one_mul] using hv, by simpa only [one_mul] using ihv⟩
            · rcases ihv with rfl | ⟨hv, ihv⟩
              · exact Or.inr
                  ⟨by simpa only [mul_one] using hu, by simpa only [mul_one] using ihu⟩
              · exact Or.inr ⟨I.mul_mem hu hv, mul_mem ihu ihv⟩
      rcases hcases x.1 hx with h1 | ⟨_, hxcl⟩
      · exact absurd h1 (hne1 x.2)
      · exact hxcl
    have hcard_le : A'.card + 1 ≤ A.card := by
      have h1 : A'.card ≤ (A.erase 1).card := by
        rw [Finset.card_subtype]; exact Finset.card_filter_le _ _
      rw [Finset.card_erase_of_mem h1A] at h1
      have hpos : 1 ≤ A.card := Finset.card_pos.mpr ⟨1, h1A⟩
      omega
    exact (Nat.succ_le_succ (rank_le hA')).trans hcard_le
  exact le_antisymm hle hge

theorem card_le_rank_of_invariant_on_layer {S β : Type*} [Semigroup S] [FG S]
    {L : Set S} {f : S → β} {T : Finset β}
    (hinv : ∀ q ∈ L, ∀ a : S, ∀ v : WithOne S,
      (q : WithOne S) = (a : WithOne S) * v → f q = f a)
    (hI : ∀ k ∈ T, ∃ q ∈ L, f q = k) : T.card ≤ rank S := by
  classical
  refine le_rank_iff.mpr fun B hB ↦ ?_
  have hsub : T ⊆ B.image f := fun k hk ↦ by
    obtain ⟨q, hqL, hfq⟩ := hI k hk
    have hq : q ∈ Subsemigroup.closure (B : Set S) := hB ▸ trivial
    have hex : ∃ a ∈ B, ∃ v : WithOne S, (q : WithOne S) = (a : WithOne S) * v := by
      refine Subsemigroup.closure_induction
        (fun a ha ↦ ⟨a, ha, 1, (mul_one (a : WithOne S)).symm⟩)
        (fun x y _ _ ihx _ ↦ ?_) hq
      obtain ⟨a, ha, v, hv⟩ := ihx
      exact ⟨a, ha, v * (y : WithOne S), by rw [WithOne.coe_mul, hv, mul_assoc]⟩
    obtain ⟨a, ha, v, hv⟩ := hex
    exact Finset.mem_image.mpr ⟨a, ha, (hinv q hqL a v hv).symm.trans hfq⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

def IsMinGeneratingSet {S : Type*} [Semigroup S] (A : Set S) : Prop :=
  ∃ B : Finset S, (B : Set S) = A ∧ Subsemigroup.closure A = ⊤ ∧ B.card = rank S

theorem isMinGeneratingSet_finset_iff {S : Type*} [Semigroup S] {B : Finset S} :
    IsMinGeneratingSet (B : Set S) ↔
      Subsemigroup.closure (B : Set S) = ⊤ ∧ B.card = rank S :=
  ⟨fun ⟨_, hB', hcl, hcard⟩ ↦
    ⟨hcl, (congrArg Finset.card (Finset.coe_injective hB')).symm.trans hcard⟩,
   fun ⟨hcl, hcard⟩ ↦ ⟨B, rfl, hcl, hcard⟩⟩

end Semigroup

namespace Papers.arxiv_2205_00438

private lemma finite_endOp (n : ℕ) : Finite (Function.End (Fin n))ᵐᵒᵖ :=
  Finite.of_equiv (Fin n → Fin n) MulOpposite.opEquiv
private lemma unop_mul_apply {n : ℕ} (α β : (Function.End (Fin n))ᵐᵒᵖ) (i : Fin n) :
    (α * β).unop i = β.unop (α.unop i) := rfl
private lemma shiftOP_eq_of_params {n : ℕ} (p₁ p₂ a₁ a₂ b₁ b₂ : ℕ) (hp₁ : 1 ≤ p₁)
    (hb₁ : b₁ + p₁ ≤ n) (hp₂ : 1 ≤ p₂) (hb₂ : b₂ + p₂ ≤ n) (hp : p₁ = p₂) (ha : a₁ = a₂)
    (hb : b₁ = b₂) : shiftOP p₁ a₁ b₁ hp₁ hb₁ = shiftOP p₂ a₂ b₂ hp₂ hb₂ := by subst hp ha hb; rfl
private lemma shiftOP_mul_shiftOP_eq {n : ℕ} (p a b q c d r a' b' : ℕ) (hp : 1 ≤ p)
    (hbn : b + p ≤ n) (hq : 1 ≤ q) (hdn : d + q ≤ n) (hr : 1 ≤ r) (hb'n : b' + r ≤ n)
    (hp_eq : max 1 (min (p - (c - b)) (q - (b - c))) = r) (ha_eq : a + (c - b) = a')
    (hb_eq : d + min (b - c) (q - 1) = b') :
    shiftOP p a b hp hbn * shiftOP q c d hq hdn = shiftOP r a' b' hr hb'n := by
  rw [shiftOP_mul_shiftOP]; exact shiftOP_eq_of_params _ r _ a' _ b' _ _ hr hb'n hp_eq ha_eq hb_eq

section SetsAndReesQuotient

/-- The class $R_\eta = \{\alpha \in K_p : \mathrm{Im}\,\alpha = \mathrm{Im}\,\eta\}$. -/
def rEtaSet (n p : ℕ) (hp : 1 ≤ p) (hpn : p ≤ n) : Set (Function.End (Fin n))ᵐᵒᵖ :=
  {α ∈ kpSet n p | imgFinset α = imgFinset (etaMap hp hpn)}
lemma rEtaSet_def (n p : ℕ) (hp : 1 ≤ p) (hpn : p ≤ n) :
    rEtaSet n p hp hpn = {α ∈ kpSet n p | imgFinset α = imgFinset (etaMap hp hpn)} := by rfl
@[simp, grind =] theorem mem_rEtaSet_iff {n p : ℕ} {hp : 1 ≤ p} {hpn : p ≤ n}
    {α : (Function.End (Fin n))ᵐᵒᵖ} :
    α ∈ rEtaSet n p hp hpn ↔ α ∈ kpSet n p ∧ imgFinset α = imgFinset (etaMap hp hpn) := Iff.rfl

/-- Shift-form characterization of `rEtaSet`. -/
theorem mem_rEtaSet_iff_exists_shiftOP {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n)
    {α : (Function.End (Fin n))ᵐᵒᵖ} :
    α ∈ rEtaSet n p hp hpn ↔ ∃ a : ℕ, a + p ≤ n ∧ α = shiftOP p a 0 hp (by omega) := by
  refine ⟨fun ⟨hkp, himg⟩ ↦ ?_, fun ⟨a, hap, h⟩ ↦ h ▸ ⟨(mem_kpSet_iff_exists_shiftOP hp hpn).mpr
    ⟨a, 0, hap, by omega, rfl⟩, by rw [etaMap_def, imgFinset_shiftOP p a 0 hp hap (by omega),
      imgFinset_shiftOP p (n - p) 0 hp (by omega) (by omega)]⟩⟩
  obtain ⟨a, b, hap, hbn, rfl⟩ := (mem_kpSet_iff_exists_shiftOP hp hpn).mp hkp
  rw [etaMap_def, imgFinset_shiftOP p a b hp hap hbn,
    imgFinset_shiftOP p (n - p) 0 hp (by omega) (by omega)] at himg
  have h0 : (⟨0, by omega⟩ : Fin n) ∈ Finset.Icc ⟨b, by omega⟩ ⟨b + p - 1, by omega⟩ :=
    himg ▸ Finset.mem_Icc.mpr ⟨le_rfl, Fin.mk_le_mk.mpr (by omega)⟩
  rw [Finset.mem_Icc, Fin.le_def] at h0; obtain rfl : b = 0 := by dsimp only at h0; omega
  exact ⟨a, hap, rfl⟩

/-- Green's $\mathcal{L}$-characterization of $R_\eta$ inside $\mathrm{Reg}(\mathcal{OCT}_n)$:
$\alpha \in R_\eta \iff \alpha \mathrel{\mathcal{L}} \eta$. -/
theorem mem_rEtaSet_iff_greenL {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) {α : regOCTSubsemigroup n} :
    α.1 ∈ rEtaSet n p hp hpn ↔
      Semigroup.GreenL α
        ⟨etaMap hp hpn, mem_regOCTSubsemigroup_iff.mpr (etaMap_mem_regOCTSet hp hpn)⟩ := by
  rw [regOCT_greenL_iff_imgFinset_eq, mem_rEtaSet_iff, mem_kpSet_iff]
  refine ⟨fun ⟨_, himg⟩ ↦ himg, fun himg ↦ ⟨⟨mem_regOCTSubsemigroup_iff.mp α.2, ?_⟩, himg⟩⟩
  rw [mapRank_def, himg, ← mapRank_def, mapRank_etaMap hp hpn]

/-- The class $L_\delta = \{\alpha \in K_p : \ker \alpha = \ker \delta\}$. -/
def lDeltaSet (n p : ℕ) (hp : 1 ≤ p) (hpn : p ≤ n) : Set (Function.End (Fin n))ᵐᵒᵖ :=
  {α ∈ kpSet n p | Setoid.ker α.unop = Setoid.ker (deltaMap hp hpn).unop}
lemma lDeltaSet_def (n p : ℕ) (hp : 1 ≤ p) (hpn : p ≤ n) : lDeltaSet n p hp hpn =
    {α ∈ kpSet n p | Setoid.ker α.unop = Setoid.ker (deltaMap hp hpn).unop} := by rfl
@[simp, grind =] theorem mem_lDeltaSet_iff {n p : ℕ} {hp : 1 ≤ p} {hpn : p ≤ n}
    {α : (Function.End (Fin n))ᵐᵒᵖ} : α ∈ lDeltaSet n p hp hpn ↔
      α ∈ kpSet n p ∧ Setoid.ker α.unop = Setoid.ker (deltaMap hp hpn).unop := Iff.rfl

/-- Shift-form characterization of `lDeltaSet`. -/
theorem mem_lDeltaSet_iff_exists_shiftOP {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n)
    {α : (Function.End (Fin n))ᵐᵒᵖ} :
    α ∈ lDeltaSet n p hp hpn ↔ ∃ b : ℕ, ∃ hb : b + p ≤ n, α = shiftOP p 0 b hp hb := by
  refine ⟨fun ⟨hkp, hker⟩ ↦ ?_, fun ⟨b, hbn, h⟩ ↦ h ▸ ⟨(mem_kpSet_iff_exists_shiftOP hp hpn).mpr
    ⟨0, b, by omega, hbn, rfl⟩, by
      ext x y; rw [deltaMap_def]; change _ = _ ↔ _ = _
      simp only [Fin.ext_iff, unop_shiftOP, val_shiftOPFun_apply]; omega⟩⟩
  obtain ⟨a, b, _, hbn, rfl⟩ := (mem_kpSet_iff_exists_shiftOP hp hpn).mp hkp
  by_cases hp1 : p = 1
  · subst hp1; exact ⟨b, hbn, (shiftOP_one_eq_shiftOP_one_iff hbn hbn).mpr rfl⟩
  · obtain rfl : a = 0 := Classical.byContradiction fun _ ↦ by
      have h1 : Setoid.ker (shiftOP p a b hp hbn).unop ⟨0, by omega⟩ ⟨a, by omega⟩ :=
        Fin.ext (by simp only [unop_shiftOP, val_shiftOPFun_apply]; omega)
      rw [hker, deltaMap_def] at h1; have := congrArg Fin.val h1
      simp only [unop_shiftOP, val_shiftOPFun_apply] at this; omega
    exact ⟨b, hbn, rfl⟩

private lemma mapRank_eq_of_ker_eq {n : ℕ} {α β : (Function.End (Fin n))ᵐᵒᵖ}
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

/-- Green's $\mathcal{R}$-characterization of $L_\delta$ inside $\mathrm{Reg}(\mathcal{OCT}_n)$:
$\alpha \in L_\delta \iff \alpha \mathrel{\mathcal{R}} \delta$. -/
theorem mem_lDeltaSet_iff_greenR {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) {α : regOCTSubsemigroup n} :
    α.1 ∈ lDeltaSet n p hp hpn ↔
      Semigroup.GreenR α
        ⟨deltaMap hp hpn, mem_regOCTSubsemigroup_iff.mpr (deltaMap_mem_regOCTSet hp hpn)⟩ := by
  rw [regOCT_greenR_iff_ker_eq, mem_lDeltaSet_iff, mem_kpSet_iff]
  refine ⟨fun ⟨_, hker⟩ ↦ hker, fun hker ↦ ⟨⟨mem_regOCTSubsemigroup_iff.mp α.2, ?_⟩, hker⟩⟩
  exact (mapRank_eq_of_ker_eq hker).trans (mapRank_deltaMap hp hpn)

private lemma shiftOP_left_mem_rEta_diff {n p a : ℕ} (hp : 2 ≤ p) (ha : 1 ≤ a) (han : a + p ≤ n) :
    shiftOP p a 0 (by omega) (by omega) ∈
      rEtaSet n p (by omega) (by omega) \ {deltaMap (n := n) (p := p) (by omega) (by omega)} :=
  ⟨(mem_rEtaSet_iff_exists_shiftOP (by omega) (by omega)).mpr ⟨a, han, rfl⟩, fun h ↦ absurd
    (shiftOP_inj hp han (by omega) (by omega) (h.trans (deltaMap_def _ _))).1 (by omega)⟩
private lemma shiftOP_right_mem_lDelta_diff {n p b : ℕ} (hp : 2 ≤ p) (hb : 1 ≤ b)
    (hbn : b + p ≤ n) : shiftOP p 0 b (by omega) hbn ∈
      lDeltaSet n p (by omega) (by omega) \ {deltaMap (n := n) (p := p) (by omega) (by omega)} :=
  ⟨(mem_lDeltaSet_iff_exists_shiftOP (by omega) (by omega)).mpr ⟨b, hbn, rfl⟩, fun h ↦ absurd
    (shiftOP_inj hp (by omega) hbn (by omega) (h.trans (deltaMap_def _ _))).2 (by omega)⟩

/-- The rank-bounded subsemigroup $L(n, p) = \{\alpha \in \mathrm{Reg}(\mathcal{OCT}_n) :
|\mathrm{Im}\,\alpha| \le p\}$. -/
def lRankSub (n p : ℕ) : Subsemigroup (Function.End (Fin n))ᵐᵒᵖ where
  carrier := {α ∈ regOCTSet n | mapRank α ≤ p}
  mul_mem' ha hb := ⟨regOCTSet_mul_mem ha.1 hb.1, (mapRank_mul_le_left _ _).trans ha.2⟩
lemma lRankSub_def (n p : ℕ) :
    (lRankSub n p : Set (Function.End (Fin n))ᵐᵒᵖ) = {α ∈ regOCTSet n | mapRank α ≤ p} := by rfl
@[simp, grind =] theorem mem_lRankSub_iff {n p : ℕ} {α : (Function.End (Fin n))ᵐᵒᵖ} :
    α ∈ lRankSub n p ↔ α ∈ regOCTSet n ∧ mapRank α ≤ p := Iff.rfl
/-- Every element of $K_p$ belongs to $L(n, p)$. -/
theorem kpSet_subset_lRankSub (n p : ℕ) :
    kpSet n p ⊆ (lRankSub n p : Set (Function.End (Fin n))ᵐᵒᵖ) :=
  fun _ h ↦ let h' := mem_kpSet_iff.mp h; ⟨h'.1, h'.2.le⟩
private def shiftOPLRank {n p : ℕ} (a b : ℕ) (hp : 1 ≤ p) (hbn : b + p ≤ n) : lRankSub n p :=
  ⟨shiftOP p a b hp hbn, shiftOP_mem_regOCTSet p a b hp hbn, mapRank_shiftOP_le p a b hp hbn⟩

/-- For $1 \le n$, `L(n, n - 1)` inside `regOCTSubmonoid n` is `{α | α ≠ 1}`. -/
theorem lRankSub_pred_eq_nonOne {n : ℕ} (hn : 1 ≤ n) :
    {α : regOCTSubmonoid n | α.1 ∈ lRankSub n (n - 1)} = {α : regOCTSubmonoid n | α ≠ 1} := by
  ext ⟨α, hα⟩; have hreg := mem_regOCTSubmonoid_iff.mp hα
  simp only [Set.mem_ofPred_eq, mem_lRankSub_iff, ne_eq, Subtype.ext_iff, OneMemClass.coe_one]
  refine ⟨fun ⟨_, hle⟩ h1 ↦ by subst h1; rw [mapRank_one] at hle; omega, fun hne ↦ ⟨hreg, ?_⟩⟩
  have hle := mapRank_le α; suffices mapRank α ≠ n by omega
  rintro hrank; refine hne (MulOpposite.unop_injective (funext fun i ↦ Fin.ext ?_))
  obtain ⟨p, a, b, hp, hap, hbn, rfl⟩ := (mem_regOCTSet_iff_exists_shiftOP hn).mp hreg
  rw [mapRank_shiftOP p a b hp hap hbn] at hrank; subst hrank
  obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := ⟨by omega, by omega⟩
  change ((shiftOP p 0 0 hp hbn).unop i).val = i.val
  simp only [unop_shiftOP, val_shiftOPFun_apply]; have := i.isLt; omega

/-- The two-sided ideal $L(n, p - 1)$ inside `lRankSub n p`. -/
def qIdeal (n p : ℕ) : Set (lRankSub n p) := {α : lRankSub n p | mapRank α.1 ≤ p - 1}
lemma qIdeal_def (n p : ℕ) : qIdeal n p = {α : lRankSub n p | mapRank α.1 ≤ p - 1} := by rfl
@[simp, grind =] theorem mem_qIdeal_iff {n p : ℕ} {α : lRankSub n p} :
    α ∈ qIdeal n p ↔ mapRank α.1 ≤ p - 1 := Iff.rfl
/-- `qIdeal n p` is a two-sided ideal of `lRankSub n p`. -/
theorem isTwoSidedIdeal_qIdeal (n p : ℕ) : Semigroup.IsTwoSidedIdeal (qIdeal n p) :=
  ⟨fun s _ h ↦ (mapRank_mul_le_right s.1 _).trans h,
   fun _ s h ↦ (mapRank_mul_le_left _ s.1).trans h⟩
/-- `qIdeal n p` is nonempty whenever $2 \le p \le n$. -/
theorem qIdeal_nonempty {n p : ℕ} (hp : 2 ≤ p) (hpn : p ≤ n) : (qIdeal n p).Nonempty :=
  ⟨⟨shiftOP 1 0 0 le_rfl (by omega), shiftOP_mem_regOCTSet _ _ _ _ _,
    (mapRank_shiftOP_le _ _ _ _ _).trans (by omega)⟩, by
    rw [mem_qIdeal_iff, mapRank_shiftOP 1 0 0 le_rfl (by omega) (by omega)]; omega⟩

/-- The Rees quotient semigroup $Q_p = L(n, p) / L(n, p - 1)$. -/
def qReesQuotient (n p : ℕ) : Type := Semigroup.ReesQuotient (isTwoSidedIdeal_qIdeal n p)
lemma qReesQuotient_def (n p : ℕ) :
    qReesQuotient n p = Semigroup.ReesQuotient (isTwoSidedIdeal_qIdeal n p) := by rfl
/-- Semigroup instance on $Q_p = L(n, p) / L(n, p - 1)$. -/
instance instSemigroupQReesQuotient (n p : ℕ) : Semigroup (qReesQuotient n p) :=
  inferInstanceAs (Semigroup (Semigroup.ReesQuotient (isTwoSidedIdeal_qIdeal n p)))
/-- Finiteness of $Q_p = L(n, p) / L(n, p - 1)$. -/
instance instFiniteQReesQuotient (n p : ℕ) : Finite (qReesQuotient n p) :=
  have := finite_endOp n; Semigroup.finite_reesQuotient (hI := isTwoSidedIdeal_qIdeal n p)
/-- Decidable equality on $Q_p = L(n, p) / L(n, p - 1)$. -/
noncomputable instance instDecidableEqQReesQuotient (n p : ℕ) : DecidableEq (qReesQuotient n p) :=
  Classical.decEq _
/-- The canonical quotient homomorphism $L(n, p) \to_{\mathrm{n}*} Q_p$. -/
def reesMkQ (n p : ℕ) : lRankSub n p →ₙ* qReesQuotient n p :=
  Semigroup.reesMk (isTwoSidedIdeal_qIdeal n p)
/-- The collapsed zero element $0 \in Q_p$ for $2 \le p \le n$. -/
noncomputable def reesZeroQ {n p : ℕ} (hp : 2 ≤ p) (hpn : p ≤ n) : qReesQuotient n p :=
  Semigroup.reesZero (isTwoSidedIdeal_qIdeal n p) (qIdeal_nonempty hp hpn)
@[simp, grind =] theorem reesMkQ_eq_iff {n p : ℕ} {α β : lRankSub n p} :
    reesMkQ n p α = reesMkQ n p β ↔ α = β ∨ (α ∈ qIdeal n p ∧ β ∈ qIdeal n p) :=
  Semigroup.reesMk_eq_iff
/-- The Rees quotient homomorphism `reesMkQ n p` is surjective onto $Q_p$. -/
theorem reesMkQ_surjective (n p : ℕ) : Function.Surjective (reesMkQ n p) :=
  Semigroup.reesMk_surjective (isTwoSidedIdeal_qIdeal n p)
@[simp, grind =] theorem reesMkQ_eq_reesZeroQ_iff {n p : ℕ} (hp : 2 ≤ p) (hpn : p ≤ n)
    {α : lRankSub n p} : reesMkQ n p α = reesZeroQ hp hpn ↔ α ∈ qIdeal n p :=
  Semigroup.reesMk_eq_reesZero_iff (qIdeal_nonempty hp hpn)
@[simp, grind =] theorem reesZeroQ_mul {n p : ℕ} (hp : 2 ≤ p) (hpn : p ≤ n)
    (q : qReesQuotient n p) : reesZeroQ hp hpn * q = reesZeroQ hp hpn :=
  Semigroup.reesZero_mul (qIdeal_nonempty hp hpn) q
@[simp, grind =] theorem mul_reesZeroQ {n p : ℕ} (hp : 2 ≤ p) (hpn : p ≤ n)
    (q : qReesQuotient n p) : q * reesZeroQ hp hpn = reesZeroQ hp hpn :=
  Semigroup.mul_reesZero (qIdeal_nonempty hp hpn) q
/-- Equality under `reesMkQ n p` when the first argument lies outside $L(n, p - 1)$ holds if
and only if the arguments are equal. -/
theorem reesMkQ_eq_iff_of_notMem {n p : ℕ} {α β : lRankSub n p} (hα : α ∉ qIdeal n p) :
    reesMkQ n p α = reesMkQ n p β ↔ α = β := Semigroup.reesMk_eq_iff_of_notMem hα
/-- Multiplication formula in $Q_p$ for $2 \le p \le n$: rank-$p$ products descend to `reesMkQ`
and lower-rank products collapse to `reesZeroQ`. -/
theorem reesMkQ_mul_eq_ite {n p : ℕ} (hp : 2 ≤ p) (hpn : p ≤ n) {α β : lRankSub n p} :
    reesMkQ n p α * reesMkQ n p β =
      if mapRank (α.1 * β.1) = p then reesMkQ n p (α * β) else reesZeroQ hp hpn := by
  rw [← map_mul (reesMkQ n p)]; split_ifs with h
  · rfl
  · have := (mapRank_mul_le_left α.1 β.1).trans α.2.2
    exact (reesMkQ_eq_reesZeroQ_iff hp hpn).mpr
      (by rw [mem_qIdeal_iff]; change mapRank (α.1 * β.1) ≤ p - 1; omega)

/-- Non-vacuity: `lRankSub n p` is nontrivial whenever $1 \le p \le n - 1$. -/
theorem nontrivial_lRankSub {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n - 1) :
    Nontrivial (lRankSub n p) :=
  ⟨⟨shiftOPLRank 0 0 hp (by omega), shiftOPLRank 0 1 hp (by omega), fun h ↦ by
    have h0 := congrArg (fun x : lRankSub n p ↦ (x.1.unop ⟨0, by omega⟩).val) h
    simp only [shiftOPLRank, unop_shiftOP, val_shiftOPFun_apply] at h0; omega⟩⟩

/-- Non-vacuity: `qReesQuotient n p` is nontrivial whenever $2 \le p \le n - 1$. -/
theorem nontrivial_qReesQuotient {n p : ℕ} (hp : 2 ≤ p) (hpn : p ≤ n - 1) :
    Nontrivial (qReesQuotient n p) :=
  ⟨⟨reesZeroQ hp (by omega), reesMkQ n p (shiftOPLRank 0 0 (by omega) (by omega)), fun h ↦ by
    have hmem := (reesMkQ_eq_reesZeroQ_iff hp (by omega)).mp h.symm
    rw [mem_qIdeal_iff] at hmem
    change mapRank (shiftOP (n := n) p 0 0 (by omega) (by omega)) ≤ p - 1 at hmem
    rw [mapRank_shiftOP p 0 0 (by omega) (by omega) (by omega)] at hmem; omega⟩⟩

end SetsAndReesQuotient

section LemmaJpAndRemarkRtabl

/-- Every $\alpha \in K_p$ factors as $\alpha = r l$ with $r \in R_\eta$, $l \in L_\delta$,
$\ker \alpha = \ker r$, and $\mathrm{Im}\,\alpha = \mathrm{Im}\,l$. -/
theorem exists_rEta_lDelta_mul_eq_of_mem_kpSet {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n)
    {α : (Function.End (Fin n))ᵐᵒᵖ} (hα : α ∈ kpSet n p) :
    ∃ r ∈ rEtaSet n p hp hpn, ∃ l ∈ lDeltaSet n p hp hpn,
      Setoid.ker α.unop = Setoid.ker r.unop ∧ imgFinset α = imgFinset l ∧ α = r * l := by
  obtain ⟨a, b, hap, hbn, rfl⟩ := (mem_kpSet_iff_exists_shiftOP hp hpn).mp hα
  refine ⟨shiftOP p a 0 hp (by omega), (mem_rEtaSet_iff_exists_shiftOP hp hpn).mpr ⟨a, hap, rfl⟩,
    shiftOP p 0 b hp hbn, (mem_lDeltaSet_iff_exists_shiftOP hp hpn).mpr ⟨b, hbn, rfl⟩, by
      ext x y; change _ = _ ↔ _ = _
      simp only [Fin.ext_iff, unop_shiftOP, val_shiftOPFun_apply]; omega,
    by rw [imgFinset_shiftOP p a b hp hap hbn, imgFinset_shiftOP p 0 b hp (by omega) hbn],
    (shiftOP_mul_shiftOP_same_rank p a 0 b hp (by omega) hbn).symm⟩

/-- Every element of $K_p$ lies in $\langle R_\eta \cup L_\delta \rangle$. -/
theorem kpSet_subset_closure_rEta_union_lDelta {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) :
    kpSet n p ⊆ (Subsemigroup.closure (rEtaSet n p hp hpn ∪ lDeltaSet n p hp hpn) :
      Set (Function.End (Fin n))ᵐᵒᵖ) := fun _ hα ↦ by
  obtain ⟨r, hr, l, hl, _, _, rfl⟩ := exists_rEta_lDelta_mul_eq_of_mem_kpSet hp hpn hα
  exact mul_mem (Subsemigroup.subset_closure (Or.inl hr)) (Subsemigroup.subset_closure (Or.inr hl))

/-- The idempotent $\delta$ belongs to both $R_\eta$ and $L_\delta$. -/
theorem remark_rtabl_i {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) :
    deltaMap hp hpn ∈ rEtaSet n p hp hpn ∧ deltaMap hp hpn ∈ lDeltaSet n p hp hpn :=
  ⟨(mem_rEtaSet_iff_exists_shiftOP hp hpn).mpr ⟨0, by omega, deltaMap_def hp hpn⟩,
   (mem_lDeltaSet_iff_exists_shiftOP hp hpn).mpr ⟨0, by omega, deltaMap_def hp hpn⟩⟩

/-- For all $2 \le p < n$, $\delta \eta$ lies in $\langle R_\eta \cup L_\delta \rangle$ with rank
strictly less than $p$, so $\langle R_\eta \cup L_\delta \rangle \neq K_p$. -/
theorem lemma_jp_ne_kpSet {n p : ℕ} (hp : 2 ≤ p) (hpn : p < n) :
    let hp1 : 1 ≤ p := Nat.le_of_lt hp
    let hpn' : p ≤ n := Nat.le_of_lt hpn
    deltaMap (n := n) (p := p) hp1 hpn' * etaMap (n := n) (p := p) hp1 hpn' ∈
        Subsemigroup.closure (rEtaSet n p hp1 hpn' ∪ lDeltaSet n p hp1 hpn') ∧
      deltaMap (n := n) (p := p) hp1 hpn' * etaMap (n := n) (p := p) hp1 hpn' ∉ kpSet n p ∧
      (Subsemigroup.closure (rEtaSet n p hp1 hpn' ∪ lDeltaSet n p hp1 hpn') :
        Set (Function.End (Fin n))ᵐᵒᵖ) ≠ kpSet n p := by
  intro hp1 hpn'
  have hmem : deltaMap (n := n) (p := p) hp1 hpn' * etaMap (n := n) (p := p) hp1 hpn' ∈
      Subsemigroup.closure (rEtaSet n p hp1 hpn' ∪ lDeltaSet n p hp1 hpn') := mul_mem
    (Subsemigroup.subset_closure (Or.inl (remark_rtabl_i hp1 hpn').1))
    (Subsemigroup.subset_closure
      (Or.inl ((mem_rEtaSet_iff_exists_shiftOP hp1 hpn').mpr ⟨n - p, by omega, etaMap_def _ _⟩)))
  have hnot : deltaMap (n := n) (p := p) hp1 hpn' * etaMap (n := n) (p := p) hp1 hpn' ∉
      kpSet n p := fun h ↦ by
    have hlt : mapRank (deltaMap (n := n) (p := p) hp1 hpn' *
        etaMap (n := n) (p := p) hp1 hpn') < p := by
      rw [deltaMap_def, etaMap_def]
      exact mapRank_shiftOP_mul_shiftOP_lt hp (by omega) (by omega) (by omega)
    have := (mem_kpSet_iff.mp h).2; omega
  exact ⟨hmem, hnot, fun heq ↦ hnot (heq ▸ SetLike.mem_coe.mpr hmem)⟩

/-- Counterexample refuting $\langle R_\eta \cup L_\delta \rangle = K_p$ at $n = 3, p = 2$. -/
theorem lemma_jp_counterexample :
    let hp : 1 ≤ 2 := by decide
    let hpn : 2 ≤ 3 := by decide
    deltaMap (n := 3) (p := 2) hp hpn * etaMap (n := 3) (p := 2) hp hpn ∈
        Subsemigroup.closure (rEtaSet 3 2 hp hpn ∪ lDeltaSet 3 2 hp hpn) ∧
      deltaMap (n := 3) (p := 2) hp hpn * etaMap (n := 3) (p := 2) hp hpn ∉ kpSet 3 2 ∧
      (Subsemigroup.closure (rEtaSet 3 2 hp hpn ∪ lDeltaSet 3 2 hp hpn) :
        Set (Function.End (Fin 3))ᵐᵒᵖ) ≠ kpSet 3 2 :=
  lemma_jp_ne_kpSet (n := 3) (p := 2) (by decide) (by decide)

/-- Counterexample refuting $\langle R_\eta \cup L_\delta \rangle = K_p$ at $n = 4, p = 2$
(satisfying $n \ge 4$). -/
theorem lemma_jp_counterexample_four :
    let hp : 1 ≤ 2 := by decide
    let hpn : 2 ≤ 4 := by decide
    deltaMap (n := 4) (p := 2) hp hpn * etaMap (n := 4) (p := 2) hp hpn ∈
        Subsemigroup.closure (rEtaSet 4 2 hp hpn ∪ lDeltaSet 4 2 hp hpn) ∧
      deltaMap (n := 4) (p := 2) hp hpn * etaMap (n := 4) (p := 2) hp hpn ∉ kpSet 4 2 ∧
      (Subsemigroup.closure (rEtaSet 4 2 hp hpn ∪ lDeltaSet 4 2 hp hpn) :
        Set (Function.End (Fin 4))ᵐᵒᵖ) ≠ kpSet 4 2 :=
  lemma_jp_ne_kpSet (n := 4) (p := 2) (by decide) (by decide)

/-- Refutation of the universal claim $\langle R_\eta \cup L_\delta \rangle = K_p$ on
Table `\ref{tabl}`'s standing domain ($4 \le n$, $2 \le p \le n$). -/
theorem not_lemma_jp :
    ¬ (∀ (n p : ℕ), 4 ≤ n → (hp : 2 ≤ p) → (hpn : p ≤ n) →
      (Subsemigroup.closure
        (rEtaSet n p (by omega) hpn ∪ lDeltaSet n p (by omega) hpn) :
        Set (Function.End (Fin n))ᵐᵒᵖ) = kpSet n p) :=
  fun h ↦ lemma_jp_counterexample_four.2.2 (h 4 2 (by decide) (by decide) (by decide))

/-- Product identity $\tau \eta = \delta$. -/
theorem remark_rtabl_ii {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) :
    tauMap hp hpn * etaMap hp hpn = deltaMap hp hpn := tauMap_mul_etaMap hp hpn

/-- Right-identity and rank-drop properties on $R_\eta$: $\alpha \delta = \alpha$ for all
$\alpha \in R_\eta$, while $\delta \alpha$ has rank strictly less than $p$ for
$\alpha \in R_\eta \setminus \{\delta\}$. -/
theorem remark_rtabl_iii {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) :
    (∀ α ∈ rEtaSet n p hp hpn, α * deltaMap hp hpn = α) ∧
      (∀ α ∈ rEtaSet n p hp hpn \ {deltaMap hp hpn}, mapRank (deltaMap hp hpn * α) < p) := by
  refine ⟨fun α hα ↦ ?_, fun α ⟨hα, hne⟩ ↦ ?_⟩
  · obtain ⟨a, _, rfl⟩ := (mem_rEtaSet_iff_exists_shiftOP hp hpn).mp hα
    rw [deltaMap_def]; exact shiftOP_mul_shiftOP_same_rank p a 0 0 hp (by omega) (by omega)
  · obtain ⟨a, _, rfl⟩ := (mem_rEtaSet_iff_exists_shiftOP hp hpn).mp hα
    by_cases hp1 : p = 1
    · subst hp1; exact absurd ((shiftOP_one_eq_shiftOP_one_iff (by omega) (by omega)).mpr rfl)
        (fun h ↦ hne (h.trans (deltaMap_def le_rfl hpn).symm))
    · rw [deltaMap_def]; exact mapRank_shiftOP_mul_shiftOP_lt (by omega) (by omega) (by omega)
        (Ne.symm fun ha ↦ hne (by subst ha; exact (deltaMap_def hp hpn).symm))

/-- Counterexample showing $\delta \alpha$ has rank $p$ on $R_\eta$ when $\alpha = \delta$. -/
theorem remark_rtabl_iii_counterexample {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) :
    deltaMap hp hpn ∈ rEtaSet n p hp hpn ∧ mapRank (deltaMap hp hpn * deltaMap hp hpn) = p :=
  ⟨(remark_rtabl_i hp hpn).1, by rw [(isIdempotentElem_deltaMap hp hpn).eq, mapRank_deltaMap]⟩

/-- Left-identity and rank-drop properties on $L_\delta$: $\delta \alpha = \alpha$ for all
$\alpha \in L_\delta$, while for $2 \le p$ and $\alpha \in L_\delta \setminus \{\delta\}$,
$\alpha \delta$ has rank strictly less than $p$. -/
theorem remark_rtabl_iv {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) :
    (∀ α ∈ lDeltaSet n p hp hpn, deltaMap hp hpn * α = α) ∧
      (2 ≤ p → ∀ α ∈ lDeltaSet n p hp hpn \ {deltaMap hp hpn},
        mapRank (α * deltaMap hp hpn) < p) := by
  refine ⟨fun α hα ↦ ?_, fun hp2 α ⟨hα, hne⟩ ↦ ?_⟩
  · obtain ⟨b, hbn, rfl⟩ := (mem_lDeltaSet_iff_exists_shiftOP hp hpn).mp hα
    rw [deltaMap_def]; exact shiftOP_mul_shiftOP_same_rank p 0 0 b hp (by omega) hbn
  · obtain ⟨b, hbn, rfl⟩ := (mem_lDeltaSet_iff_exists_shiftOP hp hpn).mp hα
    rw [deltaMap_def]; exact mapRank_shiftOP_mul_shiftOP_lt hp2 hbn (by omega)
      (fun hb ↦ hne (by subst hb; exact (deltaMap_def hp hpn).symm))

/-- Counterexample showing $\alpha \delta$ has rank $p$ on $L_\delta$ when $\alpha = \delta$. -/
theorem remark_rtabl_iv_counterexample_delta {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) :
    deltaMap hp hpn ∈ lDeltaSet n p hp hpn ∧ mapRank (deltaMap hp hpn * deltaMap hp hpn) = p :=
  ⟨(remark_rtabl_i hp hpn).2, by rw [(isIdempotentElem_deltaMap hp hpn).eq, mapRank_deltaMap]⟩

/-- Rank-drop inside $R_\eta \setminus \{\delta\}$ and $L_\delta \setminus \{\delta\}$ for
$2 \le p \le n$. -/
theorem remark_rtabl_v {n p : ℕ} (hp2 : 2 ≤ p) (hpn : p ≤ n) :
    (∀ α ∈ rEtaSet n p (by omega) hpn \ {deltaMap (n := n) (p := p) (by omega) hpn},
      ∀ β ∈ rEtaSet n p (by omega) hpn \ {deltaMap (n := n) (p := p) (by omega) hpn},
        mapRank (α * β) < p) ∧
    (∀ α ∈ lDeltaSet n p (by omega) hpn \ {deltaMap (n := n) (p := p) (by omega) hpn},
      ∀ β ∈ lDeltaSet n p (by omega) hpn \ {deltaMap (n := n) (p := p) (by omega) hpn},
        mapRank (α * β) < p) := by
  refine ⟨fun α ⟨hα, _⟩ β ⟨hβ, hβne⟩ ↦ ?_, fun α ⟨hα, hαne⟩ β ⟨hβ, _⟩ ↦ ?_⟩
  · obtain ⟨_, _, rfl⟩ := (mem_rEtaSet_iff_exists_shiftOP (by omega) hpn).mp hα
    obtain ⟨c, _, rfl⟩ := (mem_rEtaSet_iff_exists_shiftOP (by omega) hpn).mp hβ
    exact mapRank_shiftOP_mul_shiftOP_lt hp2 (by omega) (by omega)
      (Ne.symm fun hc ↦ hβne (by subst hc; exact (deltaMap_def _ _).symm))
  · obtain ⟨b, hbn, rfl⟩ := (mem_lDeltaSet_iff_exists_shiftOP (by omega) hpn).mp hα
    obtain ⟨_, hdn, rfl⟩ := (mem_lDeltaSet_iff_exists_shiftOP (by omega) hpn).mp hβ
    exact mapRank_shiftOP_mul_shiftOP_lt hp2 hbn hdn
      (fun hb ↦ hαne (by subst hb; exact (deltaMap_def _ _).symm))

/-- Universal refutation of the unguarded rank-drop claim $\mathrm{rank}(\delta \alpha) < p$
for all $\alpha \in R_\eta$ on Table `\ref{tabl}`'s standing domain ($4 \le n$, $2 \le p \le n$;
`main.tex` line 290). -/
theorem not_remark_rtabl_iii :
    ¬ (∀ (n p : ℕ), 4 ≤ n → (hp : 2 ≤ p) → (hpn : p ≤ n) →
      ∀ α ∈ rEtaSet n p (by omega) hpn, mapRank (deltaMap (by omega) hpn * α) < p) := by
  intro h
  have hce := remark_rtabl_iii_counterexample (n := 4) (p := 2) (by decide) (by decide)
  have hlt := h 4 2 (by decide) (by decide) (by decide) _ hce.1
  rw [hce.2] at hlt
  exact Nat.lt_irrefl 2 hlt

/-- Universal refutation of the unguarded rank-drop claim $\mathrm{rank}(\alpha \delta) < p$
for all $\alpha \in L_\delta$ on Table `\ref{tabl}`'s standing domain ($4 \le n$, $2 \le p \le n$;
`main.tex` line 291). -/
theorem not_remark_rtabl_iv :
    ¬ (∀ (n p : ℕ), 4 ≤ n → (hp : 2 ≤ p) → (hpn : p ≤ n) →
      ∀ α ∈ lDeltaSet n p (by omega) hpn, mapRank (α * deltaMap (by omega) hpn) < p) := by
  intro h
  have hce := remark_rtabl_iv_counterexample_delta (n := 4) (p := 2) (by decide) (by decide)
  have hlt := h 4 2 (by decide) (by decide) (by decide) _ hce.1
  rw [hce.2] at hlt
  exact Nat.lt_irrefl 2 hlt

end LemmaJpAndRemarkRtabl

section LemmaLreesAndReesRank

private lemma shiftOPLRank_notMem_qIdeal {n p a b : ℕ} (hp : 1 ≤ p) (hap : a + p ≤ n)
    (hbn : b + p ≤ n) : shiftOPLRank a b hp hbn ∉ qIdeal n p := by
  rw [mem_qIdeal_iff]; change ¬ mapRank (shiftOP p a b hp hbn) ≤ p - 1
  rw [mapRank_shiftOP p a b hp hap hbn]; omega

private def qGenMap (n p : ℕ) (hp : 2 ≤ p) (hpn : p ≤ n - 1) :
    Fin (n - p) ⊕ Fin (n - p) → qReesQuotient n p
  | Sum.inl a => reesMkQ n p (shiftOPLRank (a.val + 1) 0 (by omega) (by omega))
  | Sum.inr b => reesMkQ n p (shiftOPLRank 0 (b.val + 1) (by omega) (by omega))

private lemma qGen_shiftOP_eq {n p a₁ a₂ b₁ b₂ : ℕ} (hp : 2 ≤ p) (ha₁ : a₁ + p ≤ n)
    (hb₁ : b₁ + p ≤ n) (hb₂ : b₂ + p ≤ n)
    (h : reesMkQ n p (shiftOPLRank a₁ b₁ (by omega) hb₁) =
      reesMkQ n p (shiftOPLRank a₂ b₂ (by omega) hb₂)) : a₁ = a₂ ∧ b₁ = b₂ :=
  shiftOP_inj hp ha₁ hb₁ hb₂ (congrArg Subtype.val
    ((reesMkQ_eq_iff_of_notMem (shiftOPLRank_notMem_qIdeal (by omega) ha₁ hb₁)).mp h))

private lemma qGenMap_injective (n p : ℕ) (hp : 2 ≤ p) (hpn : p ≤ n - 1) :
    Function.Injective (qGenMap n p hp hpn) := by
  rintro (a₁ | b₁) (a₂ | b₂) h <;>
    have heq := qGen_shiftOP_eq hp (by omega) (by omega) (by omega) h <;>
    first | exact congrArg Sum.inl (Fin.ext (by omega))
          | exact congrArg Sum.inr (Fin.ext (by omega)) | omega

/-- The $Q_p$-image of $(R_\eta \cup L_\delta) \setminus \{\delta\}$ as a `Finset` in `Q_p`. -/
def qGenSet (n p : ℕ) (hp : 2 ≤ p) (hpn : p ≤ n - 1) : Finset (qReesQuotient n p) :=
  Finset.univ.map ⟨qGenMap n p hp hpn, qGenMap_injective n p hp hpn⟩

theorem mem_qGenSet_iff {n p : ℕ} (hp : 2 ≤ p) (hpn : p ≤ n - 1) {q : qReesQuotient n p} :
    q ∈ qGenSet n p hp hpn ↔ ∃ α : lRankSub n p, α.1 ∈
      (rEtaSet n p (by omega) (by omega) \ {deltaMap (n := n) (p := p) (by omega) (by omega)}) ∪
      (lDeltaSet n p (by omega) (by omega) \ {deltaMap (n := n) (p := p) (by omega) (by omega)}) ∧
      reesMkQ n p α = q := by
  simp only [qGenSet, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
  refine ⟨fun ⟨x, hx⟩ ↦ hx ▸ match x with
    | Sum.inl a => have := a.isLt
      ⟨_, Or.inl (shiftOP_left_mem_rEta_diff hp (by omega) (by omega)), rfl⟩
    | Sum.inr b => have := b.isLt
      ⟨_, Or.inr (shiftOP_right_mem_lDelta_diff hp (by omega) (by omega)), rfl⟩,
    fun ⟨α, hα, hq⟩ ↦ hq ▸ hα.elim
      (fun ⟨h, hne⟩ ↦ match (mem_rEtaSet_iff_exists_shiftOP (by omega) (by omega)).mp h with
        | ⟨0, _, heq⟩ => absurd (heq.trans (deltaMap_def _ _).symm) hne
        | ⟨a' + 1, hap, heq⟩ =>
          ⟨Sum.inl ⟨a', by omega⟩, congrArg (reesMkQ n p) (Subtype.ext heq.symm)⟩)
      (fun ⟨h, hne⟩ ↦ match (mem_lDeltaSet_iff_exists_shiftOP (by omega) (by omega)).mp h with
        | ⟨0, _, heq⟩ => absurd (heq.trans (deltaMap_def _ _).symm) hne
        | ⟨b' + 1, hbn, heq⟩ =>
          ⟨Sum.inr ⟨b', by omega⟩, congrArg (reesMkQ n p) (Subtype.ext heq.symm)⟩)⟩

/-- Cardinality of `(R_\eta \cup L_\delta) \setminus \{\delta\}` inside `Q_p`: $2(n - p)$. -/
theorem qGenSet_card {n p : ℕ} (hp : 2 ≤ p) (hpn : p ≤ n - 1) :
    (qGenSet n p hp hpn).card = 2 * (n - p) := by
  rw [qGenSet, Finset.card_map, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Nat.two_mul]

/-- `(R_\eta \cup L_\delta) \setminus \{\delta\}` generates `Q_p` for $2 \le p \le n - 1$. -/
theorem closure_qGenSet_eq_top {n p : ℕ} (hp : 2 ≤ p) (hpn : p ≤ n - 1) :
    Subsemigroup.closure (qGenSet n p hp hpn : Set (qReesQuotient n p)) = ⊤ := by
  rw [eq_top_iff]; intro q _; obtain ⟨α, rfl⟩ := reesMkQ_surjective n p q
  have hmem : ∀ a b : ℕ, (a = 0 ∧ 1 ≤ b ∨ 1 ≤ a ∧ b = 0) → (hb : b + p ≤ n) → a + p ≤ n →
      reesMkQ n p (shiftOPLRank a b (by omega) hb) ∈
        Subsemigroup.closure (qGenSet n p hp hpn : Set (qReesQuotient n p)) := fun a b hab hbn hap ↦
    Subsemigroup.subset_closure (Finset.mem_coe.mpr ((mem_qGenSet_iff hp hpn).mpr ⟨_, hab.elim
      (fun ⟨ha0, hb1⟩ ↦ Or.inr (ha0 ▸ shiftOP_right_mem_lDelta_diff hp hb1 hbn))
      (fun ⟨ha1, hb0⟩ ↦ Or.inl (hb0 ▸ shiftOP_left_mem_rEta_diff hp ha1 hap)), rfl⟩))
  by_cases hrank : mapRank α.1 = p
  · obtain ⟨a, b, hap, hbn, heq⟩ := (mem_kpSet_iff_exists_shiftOP (by omega) (by omega)).mp
      (mem_kpSet_iff.mpr ⟨α.2.1, hrank⟩)
    rw [show α = shiftOPLRank a b (by omega) hbn from Subtype.ext heq]
    have hmul (x y z : ℕ) (hy : y + p ≤ n) (hz : z + p ≤ n) :
        shiftOPLRank (n := n) (p := p) x z (by omega) hz =
          shiftOPLRank x y (by omega) hy * shiftOPLRank y z (by omega) hz :=
      Subtype.ext (shiftOP_mul_shiftOP_same_rank p x y z (by omega) hy hz).symm
    rcases Nat.eq_zero_or_pos a with rfl | ha <;> rcases Nat.eq_zero_or_pos b with rfl | hb
    · rw [hmul 0 1 0 (by omega) (by omega), map_mul]
      exact mul_mem (hmem 0 1 (Or.inl ⟨rfl, le_rfl⟩) (by omega) (by omega))
        (hmem 1 0 (Or.inr ⟨le_rfl, rfl⟩) (by omega) (by omega))
    · exact hmem 0 b (Or.inl ⟨rfl, hb⟩) hbn hap
    · exact hmem a 0 (Or.inr ⟨ha, rfl⟩) (by omega) hap
    · rw [hmul a 0 b (by omega) hbn, map_mul]
      exact mul_mem (hmem a 0 (Or.inr ⟨ha, rfl⟩) (by omega) hap)
        (hmem 0 b (Or.inl ⟨rfl, hb⟩) hbn (by omega))
  · let r := shiftOPLRank (n := n) (p := p) 1 0 (by omega) (by omega)
    have hlt : mapRank (r.1 * r.1) < p :=
      mapRank_shiftOP_mul_shiftOP_lt hp (by omega) (by omega) (by decide)
    rw [show reesMkQ n p α = reesMkQ n p (r * r) from reesMkQ_eq_iff.mpr (Or.inr
      ⟨by rw [mem_qIdeal_iff]; have := α.2.2; omega,
       by rw [mem_qIdeal_iff]; change mapRank (r.1 * r.1) ≤ p - 1; omega⟩), map_mul]
    exact mul_mem (hmem 1 0 (Or.inr ⟨le_rfl, rfl⟩) (by omega) (by omega))
      (hmem 1 0 (Or.inr ⟨le_rfl, rfl⟩) (by omega) (by omega))

private lemma closure_lift_reesMkQ {n p : ℕ} {G : Set (qReesQuotient n p)}
    {S' : Set (lRankSub n p)}
    (hbase : ∀ g ∈ G, ∀ β : lRankSub n p, β ∉ qIdeal n p → reesMkQ n p β = g → β ∈ S') :
    ∀ q ∈ Subsemigroup.closure G, ∀ α : lRankSub n p, α ∉ qIdeal n p → reesMkQ n p α = q →
      α ∈ Subsemigroup.closure S' := fun _ hq ↦ Subsemigroup.closure_induction
  (fun g hg α hα hmk ↦ Subsemigroup.subset_closure (hbase g hg α hα hmk))
  (fun q₁ q₂ _ _ ih₁ ih₂ α hα hmk ↦ by
    obtain ⟨u₁, rfl⟩ := reesMkQ_surjective n p q₁; obtain ⟨u₂, rfl⟩ := reesMkQ_surjective n p q₂
    have hα_eq : α = u₁ * u₂ :=
      (reesMkQ_eq_iff_of_notMem hα).mp ((map_mul (reesMkQ n p) u₁ u₂).symm ▸ hmk)
    have hval : α.1 = u₁.1 * u₂.1 := congrArg Subtype.val hα_eq
    exact hα_eq ▸ mul_mem
      (ih₁ u₁ (fun h ↦ hα (mem_qIdeal_iff.mpr ((hval ▸ mapRank_mul_le_left _ _).trans h))) rfl)
      (ih₂ u₂ (fun h ↦ hα (mem_qIdeal_iff.mpr ((hval ▸ mapRank_mul_le_right _ _).trans h))) rfl)) hq

/-- Inclusion-minimality (irredundancy) of $(R_\eta \cup L_\delta) \setminus \{\delta\}$ in
$Q_p$ for $2 \le p \le n - 1$. -/
theorem qGenSet_irredundant {n p : ℕ} (hp : 2 ≤ p) (hpn : p ≤ n - 1) :
    ∀ g ∈ qGenSet n p hp hpn, Subsemigroup.closure
      (((qGenSet n p hp hpn).erase g : Finset (qReesQuotient n p)) : Set (qReesQuotient n p)) ≠
        ⊤ := by
  intro g hg htop; obtain ⟨γ, hγ_set, rfl⟩ := (mem_qGenSet_iff hp hpn).mp hg
  have hp1 : 1 ≤ p := Nat.le_of_lt hp; have hpn' : p ≤ n := by omega
  have hγ_rank : mapRank γ.1 = p :=
    hγ_set.elim (fun h ↦ (mem_kpSet_iff.mp h.1.1).2) (fun h ↦ (mem_kpSet_iff.mp h.1.1).2)
  have hγ_not : γ ∉ qIdeal n p := by rw [mem_qIdeal_iff]; omega
  let δ := deltaMap (n := n) (p := p) hp1 hpn'
  let S' : Set (lRankSub n p) := {α | α.1 ∈
    (rEtaSet n p hp1 hpn' \ {δ}) ∪ (lDeltaSet n p hp1 hpn' \ {δ}) ∧ α ≠ γ}
  let Good (u : lRankSub n p) : Prop := mapRank u.1 < p ∨ ∃ a b : ℕ, ∃ hb : b + p ≤ n,
    a + p ≤ n ∧ u.1 = shiftOP p a b hp1 hb ∧
    (1 ≤ a → shiftOP p a 0 hp1 (by omega) ≠ γ.1) ∧ (1 ≤ b → shiftOP p 0 b hp1 hb ≠ γ.1)
  have hGood : ∀ u ∈ Subsemigroup.closure S', Good u := fun u hu ↦
    Subsemigroup.closure_induction (s := S') (p := fun u _ ↦ Good u)
      (fun x ⟨hx, hne⟩ ↦ hx.elim
        (fun h ↦ let ⟨a, hap, heq⟩ := (mem_rEtaSet_iff_exists_shiftOP hp1 hpn').mp h.1
          Or.inr ⟨a, 0, by omega, hap, heq, fun _ h' ↦ hne (Subtype.ext (heq.trans h')),
            fun _ ↦ by omega⟩)
        (fun h ↦ let ⟨b, hbn, heq⟩ := (mem_lDeltaSet_iff_exists_shiftOP hp1 hpn').mp h.1
          Or.inr ⟨0, b, hbn, by omega, heq, fun _ ↦ by omega,
            fun _ h' ↦ hne (Subtype.ext (heq.trans h'))⟩))
      (fun u v _ _ hu hv ↦ by
        rcases hu with hu | ⟨a, b, hbn, hap, hu_eq, hua, _⟩
        · exact Or.inl ((mapRank_mul_le_left _ _).trans_lt hu)
        rcases hv with hv | ⟨c, d, hdn, _, hv_eq, _, hvd⟩
        · exact Or.inl ((mapRank_mul_le_right _ _).trans_lt hv)
        by_cases hbc : b = c
        · subst hbc; exact Or.inr ⟨a, d, hdn, hap, by
            change u.1 * v.1 = shiftOP p a d hp1 hdn
            rw [hu_eq, hv_eq, shiftOP_mul_shiftOP_same_rank p a b d hp1 hbn hdn], hua, hvd⟩
        · exact Or.inl (by
            change mapRank (u.1 * v.1) < p; rw [hu_eq, hv_eq]
            exact mapRank_shiftOP_mul_shiftOP_lt hp hbn hdn hbc)) hu
  have hγ_cl : γ ∈ Subsemigroup.closure S' := by
    refine closure_lift_reesMkQ (fun g hg β hβ hmk ↦ ?_)
      (reesMkQ n p γ) (by rw [htop]; trivial) γ hγ_not rfl
    rw [Finset.mem_coe, Finset.mem_erase, mem_qGenSet_iff hp hpn] at hg
    obtain ⟨hne_g, _, hη_set, rfl⟩ := hg
    exact ((reesMkQ_eq_iff_of_notMem hβ).mp hmk) ▸
      ⟨hη_set, fun h ↦ hne_g (congrArg (reesMkQ n p) h)⟩
  rcases hGood γ hγ_cl with hlt | ⟨a, b, hbn, hap, hγ_eq, ha_ne, hb_ne⟩
  · omega
  · rcases hγ_set with ⟨hre, hneδ⟩ | ⟨hld, hneδ⟩
    · obtain ⟨_ | a₀, _, heq₀⟩ := (mem_rEtaSet_iff_exists_shiftOP hp1 hpn').mp hre
      · exact absurd (heq₀.trans (deltaMap_def _ _).symm) hneδ
      · obtain ⟨ha, rfl⟩ := shiftOP_inj hp hap hbn (by omega) (hγ_eq.symm.trans heq₀)
        exact ha_ne (by omega) hγ_eq.symm
    · obtain ⟨_ | b₀, hb₀n, heq₀⟩ := (mem_lDeltaSet_iff_exists_shiftOP hp1 hpn').mp hld
      · exact absurd (heq₀.trans (deltaMap_def _ _).symm) hneδ
      · obtain ⟨rfl, hb⟩ := shiftOP_inj hp hap hbn hb₀n (hγ_eq.symm.trans heq₀)
        exact hb_ne (by omega) hγ_eq.symm

/-- Cyclic shift generator $g_i = \mathrm{shiftOP}(p, i, (i + 1) \bmod (n - p + 1))$. -/
def octCycleMap {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) (i : Fin (n - p + 1)) :
    (Function.End (Fin n))ᵐᵒᵖ := shiftOP p i.val ((i.val + 1) % (n - p + 1)) hp
  (by have := Nat.mod_lt (i.val + 1) (by omega : 0 < n - p + 1); omega)
lemma octCycleMap_def {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) (i : Fin (n - p + 1)) :
    octCycleMap hp hpn i = shiftOP p i.val ((i.val + 1) % (n - p + 1)) hp
      (by have := Nat.mod_lt (i.val + 1) (by omega : 0 < n - p + 1); omega) := by rfl

private lemma octCycleMap_injective {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) :
    Function.Injective (octCycleMap hp hpn) := fun i j hij ↦ Fin.ext <| by
  have hi := i.isLt; have hj := j.isLt
  have _ := Nat.mod_lt (i.val + 1) (by omega : 0 < n - p + 1)
  have _ := Nat.mod_lt (j.val + 1) (by omega : 0 < n - p + 1)
  by_cases hp1 : p = 1
  · subst hp1
    have h2 := congrArg (fun x ↦ (x + (n - 1)) % (n - 1 + 1))
      ((shiftOP_one_eq_shiftOP_one_iff (n := n) (by omega) (by omega)).mp hij)
    rwa [Nat.mod_add_mod, Nat.mod_add_mod,
      show i.val + 1 + (n - 1) = i.val + (n - 1 + 1) from by omega,
      show j.val + 1 + (n - 1) = j.val + (n - 1 + 1) from by omega,
      Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h2
  · exact (shiftOP_inj (by omega) (by omega) (by omega) (by omega) hij).1

/-- The cyclic generating `Finset` of cardinality $n - p + 1$ inside `lRankSub n p`. -/
def octCycleGen (n p : ℕ) (hp : 1 ≤ p) (hpn : p ≤ n) : Finset (lRankSub n p) :=
  Finset.univ.map
    ⟨fun i ↦ ⟨octCycleMap hp hpn i, shiftOP_mem_regOCTSet _ _ _ _ _, mapRank_shiftOP_le _ _ _ _ _⟩,
      fun _ _ h ↦ octCycleMap_injective hp hpn (congrArg Subtype.val h)⟩
/-- Cardinality of the cyclic generating set `octCycleGen n p`: $n - p + 1$. -/
theorem card_octCycleGen {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) :
    (octCycleGen n p hp hpn).card = n - p + 1 := by
  rw [octCycleGen, Finset.card_map, Finset.card_univ, Fintype.card_fin]
@[simp, grind =] theorem mem_octCycleGen_iff {n p : ℕ} {hp : 1 ≤ p} {hpn : p ≤ n}
    {α : lRankSub n p} :
    α ∈ octCycleGen n p hp hpn ↔ ∃ i : Fin (n - p + 1), α.1 = octCycleMap hp hpn i := by
  simp only [octCycleGen, Finset.mem_map, Finset.mem_univ, true_and, Subtype.ext_iff]
  exact ⟨fun ⟨i, h⟩ ↦ ⟨i, h.symm⟩, fun ⟨i, h⟩ ↦ ⟨i, h.symm⟩⟩

private lemma shiftOP_add_mod_mem_closure_octCycleMap {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) :
    ∀ k : ℕ, 1 ≤ k → ∀ a : ℕ, (ha : a < n - p + 1) → shiftOP p a ((a + k) % (n - p + 1)) hp
      (by have := Nat.mod_lt (a + k) (by omega : 0 < n - p + 1); omega) ∈
        Subsemigroup.closure (Set.range (octCycleMap hp hpn))
  | 0, h0, _, _ => absurd h0 (by omega)
  | 1, _, a, ha => Subsemigroup.subset_closure ⟨⟨a, ha⟩, rfl⟩
  | k + 2, _, a, ha => by
    let m := n - p + 1; let b := (a + (k + 1)) % m
    have hlt := fun x ↦ Nat.mod_lt x (by omega : 0 < m)
    have _ := hlt (a + (k + 1)); have _ := hlt (b + 1); have _ := hlt (a + (k + 2))
    have hbeq : (b + 1) % m = (a + (k + 2)) % m := by
      simp only [b]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    rw [← shiftOP_mul_shiftOP_eq (n := n) p a b p b ((b + 1) % m) p a ((a + (k + 2)) % m)
      hp (by omega) hp (by omega) hp (by omega) (by omega) (by omega) (by rw [hbeq]; simp)]
    exact mul_mem (shiftOP_add_mod_mem_closure_octCycleMap hp hpn (k + 1) (by omega) a ha)
      (Subsemigroup.subset_closure ⟨⟨b, hlt _⟩, rfl⟩)

/-- Every element of $K_p$ lies in $\langle \mathrm{octCycleMap} \rangle$. -/
theorem kpSet_subset_closure_octCycleMap {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) :
    kpSet n p ⊆ (Subsemigroup.closure (Set.range (octCycleMap hp hpn)) :
      Set (Function.End (Fin n))ᵐᵒᵖ) := fun _ hα ↦ by
  obtain ⟨a, b, _, hbn, rfl⟩ := (mem_kpSet_iff_exists_shiftOP hp hpn).mp hα
  have ha : a < n - p + 1 := by omega
  have hb : b < n - p + 1 := by omega
  let k := if a < b then b - a else (n - p + 1) + b - a
  have hmod : (a + k) % (n - p + 1) = b := by
    dsimp only [k]; split_ifs with hab
    · rw [Nat.add_sub_cancel' hab.le, Nat.mod_eq_of_lt hb]
    · rw [show a + ((n - p + 1) + b - a) = (n - p + 1) + b from by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt hb]
  exact (shiftOP_eq_of_params p p a a ((a + k) % (n - p + 1)) b hp (by
      have := Nat.mod_lt (a + k) (by omega : 0 < n - p + 1); omega) hp hbn rfl rfl hmod) ▸
    shiftOP_add_mod_mem_closure_octCycleMap hp hpn k (by dsimp only [k]; split_ifs <;> omega) a ha

private lemma mem_closure_lRankSub_of_mem_closure {n p : ℕ} {S : Set (lRankSub n p)}
    (T : Set (Function.End (Fin n))ᵐᵒᵖ) (hT : T ⊆ (lRankSub n p : Set (Function.End (Fin n))ᵐᵒᵖ))
    (hST : ∀ x ∈ T, ∀ hx : x ∈ lRankSub n p, (⟨x, hx⟩ : lRankSub n p) ∈ Subsemigroup.closure S)
    {α : lRankSub n p} (hα : α.1 ∈ Subsemigroup.closure T) : α ∈ Subsemigroup.closure S :=
  Subsemigroup.closure_induction (s := T) (p := fun x _ ↦ ∀ hx : x ∈ lRankSub n p,
      (⟨x, hx⟩ : lRankSub n p) ∈ Subsemigroup.closure S) hST
    (fun _ _ hu hv ihu ihv _ ↦ have hcl := Subsemigroup.closure_le.mpr hT
      mul_mem (ihu (hcl hu)) (ihv (hcl hv))) hα α.2

/-- Every element of $K_p$ inside `lRankSub n p` lies in $\langle \mathrm{octCycleGen} \rangle$.
-/
theorem kpSet_subset_closure_octCycleGen {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) :
    {α : lRankSub n p | α.1 ∈ kpSet n p} ⊆
      (Subsemigroup.closure (octCycleGen n p hp hpn : Set (lRankSub n p)) :
        Set (lRankSub n p)) := fun _ hα ↦
  mem_closure_lRankSub_of_mem_closure (Set.range (octCycleMap hp hpn))
    (fun _ ⟨_, hy⟩ ↦ hy ▸ ⟨shiftOP_mem_regOCTSet _ _ _ _ _, mapRank_shiftOP_le _ _ _ _ _⟩)
    (fun _ ⟨i, hi⟩ _ ↦ Subsemigroup.subset_closure (Finset.mem_coe.mpr (by
      rw [octCycleGen, Finset.mem_map]; exact ⟨i, Finset.mem_univ i, Subtype.ext hi⟩)))
    (kpSet_subset_closure_octCycleMap hp hpn hα)

private noncomputable def firstKerSize {n : ℕ} (hn : 1 ≤ n)
    (α : (Function.End (Fin n))ᵐᵒᵖ) : ℕ :=
  Nat.card {i : Fin n | α.unop i = α.unop ⟨0, hn⟩}

private lemma firstKerSize_eq_of_mul_eq_same_rank {n p : ℕ} (hn : 1 ≤ n)
    {x u v : (Function.End (Fin n))ᵐᵒᵖ} (hx : mapRank x = p) (hu : mapRank u ≤ p)
    (hmul : x = u * v) : firstKerSize hn x = firstKerSize hn u := by
  rw [mapRank_def] at hx hu
  have hinj := Finset.card_image_iff.mp (le_antisymm
    (Finset.card_image_le (f := v.unop) (s := imgFinset u))
    (by rw [← imgFinset_mul_eq_image, ← hmul]; exact hx.symm ▸ hu))
  refine congrArg (fun S : Set (Fin n) ↦ Nat.card S) (Set.ext fun i ↦ ?_)
  simp only [Set.mem_ofPred_eq, hmul, unop_mul_apply]
  refine ⟨fun h ↦ hinj ?_ ?_ h, fun h ↦ congrArg v.unop h⟩ <;>
    exact Finset.mem_coe.mpr (mem_imgFinset_iff.mpr ⟨_, rfl⟩)

private lemma firstKerSize_shiftOP {n p a b : ℕ} (hp2 : 2 ≤ p) (hap : a + p ≤ n)
    (hbn : b + p ≤ n) :
    firstKerSize (by omega : 1 ≤ n) (shiftOP p a b (by omega) hbn) = a + 1 := by
  let e : Fin (a + 1) ≃ {i : Fin n | (shiftOP p a b (by omega) hbn).unop i =
      (shiftOP p a b (by omega) hbn).unop ⟨0, by omega⟩} :=
    ⟨fun k ↦ ⟨⟨k.val, by omega⟩, Fin.ext (by
        simp only [unop_shiftOP, val_shiftOPFun_apply]; omega)⟩,
     fun i ↦ ⟨i.1.val, by
        have h := congrArg Fin.val i.2; simp only [unop_shiftOP, val_shiftOPFun_apply] at h; omega⟩,
     fun _ ↦ Fin.ext rfl, fun _ ↦ Subtype.ext (Fin.ext rfl)⟩
  rw [firstKerSize, ← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma rank_le_qReesQuotient_of_invariant {n p : ℕ} (hp : 2 ≤ p) (hpn : p ≤ n - 1) :
    n - p + 1 ≤ Semigroup.rank (qReesQuotient n p) := by
  classical
  have hn : 1 ≤ n := by omega
  have : Semigroup.FG (qReesQuotient n p) := inferInstance
  let f : qReesQuotient n p → ℕ := fun q ↦
    if h : ∃ α : lRankSub n p, α.1 ∈ kpSet n p ∧ reesMkQ n p α = q then
      firstKerSize hn (Classical.choose h).1 else 0
  have hf_mk : ∀ {α : lRankSub n p}, α.1 ∈ kpSet n p →
      f (reesMkQ n p α) = firstKerSize hn α.1 := fun {α} hα ↦ by
    have hex : ∃ β : lRankSub n p, β.1 ∈ kpSet n p ∧ reesMkQ n p β = reesMkQ n p α := ⟨α, hα, rfl⟩
    simp only [f, hex, ↓reduceDIte]; have hs := Classical.choose_spec hex
    rw [(reesMkQ_eq_iff_of_notMem (by
      rw [mem_qIdeal_iff]; have := (mem_kpSet_iff.mp hs.1).2; omega)).mp hs.2]
  have hinv : ∀ q ∈ reesMkQ n p '' {α : lRankSub n p | α.1 ∈ kpSet n p},
      ∀ a : qReesQuotient n p, ∀ v : WithOne (qReesQuotient n p),
      (q : WithOne (qReesQuotient n p)) = (a : WithOne (qReesQuotient n p)) * v → f q = f a := by
    rintro q ⟨x, hx, rfl⟩ a v hv; cases v with
    | one => rw [mul_one, WithOne.coe_inj] at hv; rw [hv]
    | coe b =>
      rw [← WithOne.coe_mul, WithOne.coe_inj] at hv
      obtain ⟨u, rfl⟩ := reesMkQ_surjective n p a; obtain ⟨w, rfl⟩ := reesMkQ_surjective n p b
      rw [← map_mul] at hv; have hxp := (mem_kpSet_iff.mp hx).2
      have hmul' : x.1 = u.1 * w.1 := congrArg Subtype.val
        ((reesMkQ_eq_iff_of_notMem (by rw [mem_qIdeal_iff]; omega)).mp hv)
      have hu_kp : u.1 ∈ kpSet n p := mem_kpSet_iff.mpr ⟨u.2.1, by
        have := u.2.2; have := hmul'.symm ▸ mapRank_mul_le_left u.1 w.1; omega⟩
      rw [hf_mk hx, hf_mk hu_kp]; exact firstKerSize_eq_of_mul_eq_same_rank hn hxp u.2.2 hmul'
  have hI : ∀ k ∈ Finset.Icc 1 (n - p + 1),
      ∃ q ∈ reesMkQ n p '' {α : lRankSub n p | α.1 ∈ kpSet n p}, f q = k := fun k hk ↦ by
    rw [Finset.mem_Icc] at hk
    let x := shiftOPLRank (n := n) (p := p) (k - 1) 0 (by omega) (by omega)
    have hx : x.1 ∈ kpSet n p :=
      (mem_kpSet_iff_exists_shiftOP (by omega) (by omega)).mpr ⟨k - 1, 0, by omega, by omega, rfl⟩
    exact ⟨reesMkQ n p x, ⟨x, hx, rfl⟩, (hf_mk hx).trans
      ((firstKerSize_shiftOP (n := n) (p := p) hp (by omega) (by omega)).trans (by omega))⟩
  have hcard := Semigroup.card_le_rank_of_invariant_on_layer hinv hI
  rw [Nat.card_Icc] at hcard; omega

end LemmaLreesAndReesRank

section PropositionPreesAndRanks

private lemma shiftOP_mem_closure_kpSet_of_mul {n q a b c d p a' b' : ℕ} (hq : 1 ≤ q)
    (hap : a + q ≤ n := by omega) (hbn : b + q ≤ n := by omega) (hcp : c + q ≤ n := by omega)
    (hdn : d + q ≤ n := by omega) (hp : 1 ≤ p := by omega) (hb'n : b' + p ≤ n := by omega)
    (hp_eq : max 1 (min (q - (c - b)) (q - (b - c))) = p := by omega)
    (ha_eq : a + (c - b) = a' := by omega) (hb_eq : d + min (b - c) (q - 1) = b' := by omega) :
    shiftOP p a' b' hp hb'n ∈ Subsemigroup.closure (kpSet n q) := by
  rw [← shiftOP_mul_shiftOP_eq q a b q c d p a' b' hq hbn hq hdn hp hb'n hp_eq ha_eq hb_eq]
  exact mul_mem (Subsemigroup.subset_closure ((mem_kpSet_iff_exists_shiftOP hq (by omega)).mpr
    ⟨a, b, hap, hbn, rfl⟩)) (Subsemigroup.subset_closure ((mem_kpSet_iff_exists_shiftOP hq
      (by omega)).mpr ⟨c, d, hcp, hdn, rfl⟩))

private lemma kpSet_one_subset_closure_kpSet_two {n : ℕ} (hn : 3 ≤ n) :
    kpSet n 1 ⊆ (Subsemigroup.closure (kpSet n 2) : Set (Function.End (Fin n))ᵐᵒᵖ) :=
  fun _ hα ↦ by
  obtain ⟨a, b, _, hbn, rfl⟩ := (mem_kpSet_iff_exists_shiftOP le_rfl (by omega)).mp hα
  rw [(shiftOP_one_eq_shiftOP_one_iff (a₁ := a) (a₂ := 1) hbn hbn).mpr rfl]
  by_cases hb : b + 2 ≤ n
  · exact shiftOP_mem_closure_kpSet_of_mul (q := 2) (a := 0) (b := 0) (c := 1) (d := b) (by decide)
  · exact shiftOP_mem_closure_kpSet_of_mul (q := 2) (a := 1) (b := b - 1) (c := 0) (d := b - 1)
      (by decide)

private lemma rEta_diff_subset_closure_kpSet_succ {n p : ℕ} (hp : 2 ≤ p) (hpn : p ≤ n - 2) :
    rEtaSet n p (by omega) (by omega) \ {deltaMap (n := n) (p := p) (by omega) (by omega)} ⊆
      (Subsemigroup.closure (kpSet n (p + 1)) : Set (Function.End (Fin n))ᵐᵒᵖ) :=
  fun _ ⟨hre, hne⟩ ↦ by
  obtain ⟨a, hap, rfl⟩ := (mem_rEtaSet_iff_exists_shiftOP (by omega) (by omega)).mp hre
  have ha1 : 1 ≤ a := Nat.pos_of_ne_zero fun h0 ↦ hne (h0 ▸ (deltaMap_def _ _).symm)
  by_cases ha_top : a = n - p
  · subst ha_top; exact shiftOP_mem_closure_kpSet_of_mul (a := n - p - 1) (b := n - p - 2)
      (c := n - p - 1) (d := 0) (by omega)
  · exact shiftOP_mem_closure_kpSet_of_mul (a := a - 1) (b := a - 1) (c := a) (d := 0) (by omega)

private lemma lDelta_diff_subset_closure_kpSet_succ {n p : ℕ} (hp : 2 ≤ p) (hpn : p ≤ n - 2) :
    lDeltaSet n p (by omega) (by omega) \ {deltaMap (n := n) (p := p) (by omega) (by omega)} ⊆
      (Subsemigroup.closure (kpSet n (p + 1)) : Set (Function.End (Fin n))ᵐᵒᵖ) :=
  fun _ ⟨hld, hne⟩ ↦ by
  obtain ⟨b, hbn, rfl⟩ := (mem_lDeltaSet_iff_exists_shiftOP (by omega) (by omega)).mp hld
  have hb1 : 1 ≤ b := Nat.pos_of_ne_zero fun h0 ↦ hne (h0 ▸ (deltaMap_def _ _).symm)
  exact shiftOP_mem_closure_kpSet_of_mul (a := 0) (b := 1) (c := 0) (d := b - 1) (by omega)

/-- Element inclusion: for $3 \le n$ and $1 \le p \le n - 2$,
$K_p \subseteq \langle K_{p + 1} \rangle$. -/
theorem kpSet_subset_closure_kpSet_succ {n p : ℕ} (hn : 3 ≤ n) (hp : 1 ≤ p) (hpn : p ≤ n - 2) :
    kpSet n p ⊆ (Subsemigroup.closure (kpSet n (p + 1)) : Set (Function.End (Fin n))ᵐᵒᵖ) := by
  classical
  by_cases hp1 : p = 1
  · subst hp1; exact kpSet_one_subset_closure_kpSet_two hn
  · have hp2 : 2 ≤ p := by omega
    have hmem_δ : deltaMap (n := n) (p := p) hp (by omega) ∈
        Subsemigroup.closure (kpSet n (p + 1)) := by
      rw [deltaMap_def, ← shiftOP_mul_shiftOP_same_rank (n := n) p 0 1 0 hp (by omega) (by omega)]
      exact mul_mem (lDelta_diff_subset_closure_kpSet_succ hp2 hpn
        (shiftOP_right_mem_lDelta_diff hp2 le_rfl (by omega))) (rEta_diff_subset_closure_kpSet_succ
        hp2 hpn (shiftOP_left_mem_rEta_diff hp2 le_rfl (by omega)))
    intro α hα; obtain ⟨r, hr, l, hl, _, _, rfl⟩ :=
      exists_rEta_lDelta_mul_eq_of_mem_kpSet hp (by omega) hα
    exact mul_mem
      (if hrδ : r = deltaMap hp (by omega) then hrδ ▸ hmem_δ
        else rEta_diff_subset_closure_kpSet_succ hp2 hpn ⟨hr, hrδ⟩)
      (if hlδ : l = deltaMap hp (by omega) then hlδ ▸ hmem_δ
        else lDelta_diff_subset_closure_kpSet_succ hp2 hpn ⟨hl, hlδ⟩)

/-- For $3 \le n$ and $1 \le p \le n - 2$,
$\langle K_p \rangle \subseteq \langle K_{p + 1} \rangle$. -/
theorem closure_kpSet_subset_closure_kpSet_succ {n p : ℕ} (hn : 3 ≤ n) (hp : 1 ≤ p)
    (hpn : p ≤ n - 2) : (Subsemigroup.closure (kpSet n p) : Set (Function.End (Fin n))ᵐᵒᵖ) ⊆
      Subsemigroup.closure (kpSet n (p + 1)) :=
  Subsemigroup.closure_le.mpr (kpSet_subset_closure_kpSet_succ hn hp hpn)

private lemma kpSet_le_subset_closure_kpSet {n : ℕ} (hn : 3 ≤ n) :
    ∀ d p : ℕ, 1 ≤ p - d → p ≤ n - 1 → kpSet n (p - d) ⊆
      (Subsemigroup.closure (kpSet n p) : Set (Function.End (Fin n))ᵐᵒᵖ)
  | 0, _, _, _ => Nat.sub_zero _ ▸ Subsemigroup.subset_closure
  | d + 1, p, hq, hpn =>
    ((show p - (d + 1) + 1 = p - d from by omega) ▸
      kpSet_subset_closure_kpSet_succ hn hq (by omega)).trans
      (Subsemigroup.closure_le.mpr (kpSet_le_subset_closure_kpSet hn d p (by omega) hpn))

/-- Layer generation: for $3 \le n$ and $p \le n - 1$, $K_p$ generates `lRankSub n p`. -/
theorem closure_kpSet_eq_top_of_lRankSub {n p : ℕ} (hn : 3 ≤ n) (hpn : p ≤ n - 1) :
    Subsemigroup.closure {α : lRankSub n p | α.1 ∈ kpSet n p} = ⊤ := by
  rw [eq_top_iff]; rintro ⟨α, hα⟩ _; have := mapRank_pos (by omega) α; have := hα.2
  exact mem_closure_lRankSub_of_mem_closure (kpSet n p) (kpSet_subset_lRankSub n p)
    (fun _ hx _ ↦ Subsemigroup.subset_closure hx)
    (kpSet_le_subset_closure_kpSet hn (p - mapRank α) p (by omega) hpn (by
      rw [show p - (p - mapRank α) = mapRank α from by omega]; exact mem_kpSet_iff.mpr ⟨hα.1, rfl⟩))

/-- Quotient lifting: for $3 \le n$ and $p \le n - 1$, any subset $A \subseteq L(n, p)$
whose image generates $Q_p$ generates all of $L(n, p)$. -/
theorem closure_eq_top_of_reesMkQ_closure_eq_top {n p : ℕ} (hn : 3 ≤ n) (hpn : p ≤ n - 1)
    {A : Set (lRankSub n p)} (hQ : Subsemigroup.closure (reesMkQ n p '' A) = ⊤) :
    Subsemigroup.closure A = ⊤ := by
  rw [eq_top_iff, ← closure_kpSet_eq_top_of_lRankSub hn hpn]
  exact Subsemigroup.closure_le.mpr fun α hα ↦ closure_lift_reesMkQ (G := reesMkQ n p '' A)
    (fun _ ⟨_, hβA, hβg⟩ _ hγ hmk ↦ ((reesMkQ_eq_iff_of_notMem hγ).mp (hmk.trans hβg.symm)) ▸ hβA)
    (reesMkQ n p α) (by rw [hQ]; trivial) α
    (by
      rw [mem_qIdeal_iff]
      have := (mem_kpSet_iff.mp hα).2; have := mapRank_pos (by omega) α.1
      omega) rfl

/-- `octCycleGen n p` generates `lRankSub n p` for $3 \le n$ and $1 \le p \le n - 1$. -/
theorem closure_octCycleGen_eq_top {n p : ℕ} (hn : 3 ≤ n) (hp : 1 ≤ p) (hpn : p ≤ n - 1) :
    Subsemigroup.closure (octCycleGen n p hp (by omega) : Set (lRankSub n p)) = ⊤ :=
  top_le_iff.mp ((closure_kpSet_eq_top_of_lRankSub hn hpn).symm.trans_le
    (Subsemigroup.closure_le.mpr (kpSet_subset_closure_octCycleGen hp (by omega))))

private lemma fg_lRankSub (n p : ℕ) : Semigroup.FG (lRankSub n p) :=
  have := finite_endOp n; Semigroup.instFGOfFinite (lRankSub n p)

/-- True rank of the Rees quotient $Q_p$ for $2 \le p \le n - 1$: $n - p + 1$. -/
theorem rank_qReesQuotient {n p : ℕ} (hp : 2 ≤ p) (hpn : p ≤ n - 1) :
    Semigroup.rank (qReesQuotient n p) = n - p + 1 := by
  have := fg_lRankSub n p
  exact le_antisymm ((Semigroup.rank_le_of_surjective (reesMkQ n p) (reesMkQ_surjective n p)).trans
    ((Semigroup.rank_le (closure_octCycleGen_eq_top (by omega) (by omega) hpn)).trans_eq
      (card_octCycleGen (by omega) (by omega)))) (rank_le_qReesQuotient_of_invariant hp hpn)

/-- For $2 \le p \le n - 2$, $(R_\eta \cup L_\delta) \setminus \{\delta\}$ is not a
minimum-cardinality generating set of $Q_p$. -/
theorem not_isMinGeneratingSet_qGenSet {n p : ℕ} (hp : 2 ≤ p) (hpn : p ≤ n - 2) :
    ¬ Semigroup.IsMinGeneratingSet (qGenSet n p hp (by omega) : Set (qReesQuotient n p)) := by
  intro hmin; have hcard := (Semigroup.isMinGeneratingSet_finset_iff.mp hmin).2
  rw [qGenSet_card hp (by omega), rank_qReesQuotient hp (by omega)] at hcard; omega

/-- Concrete counterexample at $n = 4, p = 2$ showing
$(R_\eta \cup L_\delta) \setminus \{\delta\}$ has size $4$, $Q_2$ has rank $3$, and
`qGenSet` is not minimum-cardinality. -/
theorem lemma_lrees_counterexample :
    let hp : 2 ≤ 2 := le_rfl; let hpn : 2 ≤ 4 - 1 := by decide
    (qGenSet 4 2 hp hpn).card = 4 ∧ Semigroup.rank (qReesQuotient 4 2) = 3 ∧
      ¬ Semigroup.IsMinGeneratingSet (qGenSet 4 2 hp hpn : Set (qReesQuotient 4 2)) :=
  ⟨qGenSet_card le_rfl (by decide), rank_qReesQuotient le_rfl (by decide),
   not_isMinGeneratingSet_qGenSet le_rfl (by decide)⟩

/-- Refutation of the universal claim that $(R_\eta \cup L_\delta) \setminus \{\delta\}$ is a
minimum-cardinality generating set of $Q_p$ for all $2 \le p \le n - 1$. -/
theorem not_lemma_lrees :
    ¬ (∀ (n p : ℕ) (hp : 2 ≤ p) (hpn : p ≤ n - 1),
      Semigroup.IsMinGeneratingSet (qGenSet n p hp hpn : Set (qReesQuotient n p))) :=
  fun h ↦ lemma_lrees_counterexample.2.2 (h 4 2 le_rfl (by decide))

/-- For $3 \le n$ and $1 < p \le n - 1$, $\mathrm{rank}(L(n, p)) = n - p + 1$. -/
theorem rank_lRankSub {n p : ℕ} (hn : 3 ≤ n) (hp : 1 < p) (hpn : p ≤ n - 1) :
    Semigroup.rank (lRankSub n p) = n - p + 1 := by
  have := fg_lRankSub n p
  exact le_antisymm ((Semigroup.rank_le (closure_octCycleGen_eq_top hn (by omega) hpn)).trans_eq
    (card_octCycleGen (by omega) (by omega))) ((rank_le_qReesQuotient_of_invariant hp hpn).trans
      (Semigroup.rank_le_of_surjective (reesMkQ n p) (reesMkQ_surjective n p)))

/-- Counterexample refuting $2(n - p)$ for $\mathrm{rank}(L(n, p))$ at $n = 4, p = 2$. -/
theorem theorem_trank_counterexample :
    Semigroup.rank (lRankSub 4 2) = 3 ∧ 2 * (4 - 2) = 4 ∧
      Semigroup.rank (lRankSub 4 2) ≠ 2 * (4 - 2) := by
  have h := rank_lRankSub (n := 4) (p := 2) (by decide) (by decide) (by decide)
  exact ⟨h, rfl, by omega⟩

/-- Refutation of the universal formula $\mathrm{rank}(L(n, p)) = 2(n - p)$ for all $n \ge 4$ and
$1 < p \le n - 1$. -/
theorem not_theorem_trank :
    ¬ (∀ n p : ℕ, 4 ≤ n → 1 < p → p ≤ n - 1 → Semigroup.rank (lRankSub n p) = 2 * (n - p)) :=
  fun h ↦ theorem_trank_counterexample.2.2 (h 4 2 (by decide) (by decide) (by decide))

/-- For $2 \le n$, $\mathrm{rank}(L(n, n - 1)) = 2$. -/
theorem rank_lRankSub_pred {n : ℕ} (hn : 2 ≤ n) : Semigroup.rank (lRankSub n (n - 1)) = 2 := by
  classical
  by_cases hn2 : n = 2
  · subst hn2; have := fg_lRankSub 2 1
    let c0 : lRankSub 2 1 := shiftOPLRank 0 0 le_rfl (by decide)
    let c1 : lRankSub 2 1 := shiftOPLRank 0 1 le_rfl (by decide)
    have hc01 : c0 ≠ c1 := fun h ↦ by
      have := (shiftOP_one_eq_shiftOP_one_iff (n := 2) (by decide) (by decide)).mp
        (congrArg Subtype.val h); omega
    have hmul_r : ∀ x y : lRankSub 2 1, x * y = y := fun x y ↦ by
      obtain ⟨_, hc⟩ := mapRank_eq_one_iff.mp (y.2.2.antisymm (mapRank_pos (by decide) y.1))
      exact Subtype.ext (MulOpposite.unop_injective (funext fun i ↦ by
        change y.1.unop (x.1.unop i) = y.1.unop i; simp only [hc]))
    refine Semigroup.rank_eq_iff.mpr ⟨⟨{c0, c1}, Finset.card_pair hc01, eq_top_iff.mpr fun α _ ↦
      Subsemigroup.subset_closure ?_⟩, fun B hB ↦ (Finset.card_pair hc01).symm.trans_le
      (Finset.card_le_card fun x hx ↦ ?_)⟩
    · obtain ⟨_, b, _, hb, heq⟩ := (mem_kpSet_iff_exists_shiftOP le_rfl (by decide)).mp
        (mem_kpSet_iff.mpr ⟨α.2.1, α.2.2.antisymm (mapRank_pos (by decide) α.1)⟩)
      have hc : α.1 = shiftOP 1 0 b le_rfl hb :=
        heq.trans ((shiftOP_one_eq_shiftOP_one_iff hb hb).mpr rfl)
      rcases show b = 0 ∨ b = 1 from by omega with rfl | rfl <;>
        simp [c0, c1, Subtype.ext_iff, hc, shiftOPLRank]
    · have hcl : ∀ z ∈ Subsemigroup.closure (B : Set (lRankSub 2 1)), z ∈ B := fun z hz ↦
        Subsemigroup.closure_induction (fun _ ha ↦ Finset.mem_coe.mp ha)
          (fun _ _ _ _ _ hy ↦ hmul_r _ _ ▸ hy) hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact hcl _ (by rw [hB]; trivial)
  · rw [rank_lRankSub (by omega) (by omega) le_rfl]; omega

/-- Computes the rank of $L(1, 0) = \emptyset$ outside `\eqref{lnp}`'s $1 \le p$ domain:
$\mathrm{rank}(L(1, 0)) = 0$. -/
theorem rank_lRankSub_one_zero : Semigroup.rank (lRankSub 1 0) = 0 :=
  have : IsEmpty (lRankSub 1 0) :=
    ⟨fun ⟨α, hα⟩ ↦ by have := mapRank_pos (n := 1) Nat.zero_lt_one α; have := hα.2; omega⟩
  Semigroup.rank_eq_zero_of_isEmpty (lRankSub 1 0)

/-- For $2 \le n$, $\mathrm{rank}(\mathrm{Reg}(\mathcal{OCT}_n)) = 3$. -/
theorem rank_regOCTSubsemigroup {n : ℕ} (hn : 2 ≤ n) :
    Semigroup.rank (regOCTSubsemigroup n) = 3 := by
  have hn1 : 1 ≤ n := by omega
  let I : Subsemigroup (regOCTSubmonoid n) :=
    { carrier := {α : regOCTSubmonoid n | α.1 ∈ lRankSub n (n - 1)}
      mul_mem' := fun ha hb ↦ (lRankSub n (n - 1)).mul_mem ha hb }
  let eI : I ≃* lRankSub n (n - 1) :=
    ⟨⟨fun α ↦ ⟨α.1.1, α.2⟩, fun β ↦ ⟨⟨β.1, mem_regOCTSubmonoid_iff.mpr β.2.1⟩, β.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  let eR : regOCTSubsemigroup n ≃* regOCTSubmonoid n :=
    ⟨⟨fun α ↦ ⟨α.1, mem_regOCTSubmonoid_iff.mpr (mem_regOCTSubsemigroup_iff.mp α.2)⟩,
      fun α ↦ ⟨α.1, mem_regOCTSubsemigroup_iff.mpr (mem_regOCTSubmonoid_iff.mp α.2)⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  have := fg_lRankSub n (n - 1)
  have : Semigroup.FG I := Semigroup.FG.of_surjective eI.symm.toMulHom eI.symm.surjective
  rw [Semigroup.rank_congr eR, Semigroup.rank_monoid_eq_rank_nonOne_add_one I
    (lRankSub_pred_eq_nonOne hn1), Semigroup.rank_congr eI, rank_lRankSub_pred hn]

/-- Boundary case: $\mathrm{rank}(\mathrm{Reg}(\mathcal{OCT}_1)) = 1$. -/
theorem rank_regOCTSubsemigroup_one : Semigroup.rank (regOCTSubsemigroup 1) = 1 :=
  have : Unique (regOCTSubsemigroup 1) := ⟨⟨⟨1, mem_regOCTSubsemigroup_iff.mpr
    (one_mem_regOCTSet 1)⟩⟩, fun ⟨α, _⟩ ↦ Subtype.ext (MulOpposite.unop_injective (funext fun i ↦
      Fin.ext (by have := (α.unop i).isLt; have := i.isLt; omega)))⟩
  Semigroup.rank_unique (regOCTSubsemigroup 1)

/-- Refutation of the universal claim $\mathrm{rank}(\mathrm{Reg}(\mathcal{OCT}_n)) = 3$ for all
$n \ge 1$ (fails at $n = 1$, where $\mathrm{rank}(\mathrm{Reg}(\mathcal{OCT}_1)) = 1$). -/
theorem not_forall_rank_regOCTSubsemigroup_eq_three :
    ¬ (∀ n : ℕ, 1 ≤ n → Semigroup.rank (regOCTSubsemigroup n) = 3) := fun h ↦ by
  have h1 := h 1 le_rfl
  rw [rank_regOCTSubsemigroup_one] at h1
  omega

end PropositionPreesAndRanks

end Papers.arxiv_2205_00438
