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

public import Papers.arxiv_2205_00438.ShiftAlgebra
public import PaperLib.GroupTheory.Semigroup.Regular

/-!
# Structure of $\mathrm{Reg}(\mathcal{OCT}_n)$, $\mathrm{Reg}(\mathcal{ORCT}_n)$, and
  $\mathrm{E}(\mathcal{ORCT}_n)$

Shift-form characterizations, subsemigroup/submonoid closures, regularity, $\mathcal{L}$-unipotency,
right-regular-band structure, Green's $\mathcal{L}$/$\mathcal{R}$-relations (with Section 2 Lemma
counterexamples), and rank layers $K_p$, $K_p^*$, $J_p$, $E_p$.

## Main declarations

- `mem_regOCTSet_iff_exists_shiftOP`, `mem_regORCTSet_iff_mem_or_mul_revMap`,
  `mem_regORCTSet_iff_exists_shift`, `mem_idempORCTSet_iff_exists_shiftOP`.
- `regOCTSubsemigroup`, `regOCTSubmonoid`, `regORCTSubsemigroup`, `regORCTSubmonoid`,
  `idempORCTSubsemigroup`, `idempOCTSubsemigroup`, `idempORCTSubsemigroupMulEquiv`,
  `idempORCTSubsemigroupMulEquiv_apply`, `idempORCTSubsemigroupMulEquiv_symm_apply`,
  `nontrivial_octSubsemigroup`, `nontrivial_orctSubsemigroup`, `nontrivial_regORCTSubsemigroup`,
  `nontrivial_regOCTSubsemigroup`, `nontrivial_idempORCTSubsemigroup`, and regularity /
  $\mathcal{L}$-unipotency / right-regular-band theorems.
- `regORCT_greenL_iff_imgFinset_eq`, `regORCT_greenR_iff_ker_eq`,
  `idempORCT_greenL_iff_imgFinset_eq`, `idempORCT_greenR_iff_ker_eq`,
  `regOCT_greenL_iff_imgFinset_eq`, `regOCT_greenR_iff_ker_eq`,
  `section2_lemma_counterexample_regORCT_of_ge_two`, `section2_lemma_counterexample_regORCT`,
  `section2_lemma_counterexample_idempORCT_of_ge_two`,
  `section2_lemma_counterexample_idempORCT`.
- `kpSet`, `jpSet`, `kpStarSet`, `epSet`, shift-form / decomposition lemmas,
  `exists_admissible_convex_transversal_of_mem_kpSet`, and
  `exists_admissible_convex_transversal_of_mem_kpStarSet`.

## Source correspondence

- `main.tex` (`arXiv:2205.00438v1`):
  - Section 1 (`[am]` Lemmas 12–13): shift-form characterizations, subsemigroup/unipotency recap.
  - Section 2 (Lemma repair, line 120, `\eqref{j}`, `E_p`): Green's relation equivalences,
    counterexamples, `kpSet`, `epSet`, `exists_admissible_convex_transversal_of_mem_kpSet`.
  - Section 3 (`J_p`, `K_p^*`): `jpSet`, `kpStarSet`, decomposition/disjointness lemmas,
    `exists_admissible_convex_transversal_of_mem_kpStarSet`.

## Formalization notes

- Section 2 Lemma (`main.tex` lines 99–106) swaps $\mathcal{L}$ and $\mathcal{R}$ under diagram
  composition; `regORCT_greenL_iff_imgFinset_eq`, `regORCT_greenR_iff_ker_eq`,
  `idempORCT_greenL_iff_imgFinset_eq`, and `idempORCT_greenR_iff_ker_eq` state the repaired
  equivalences, refuted for every $n \ge 2$ by `section2_lemma_counterexample_regORCT_of_ge_two`
  and `section2_lemma_counterexample_idempORCT_of_ge_two` (and at $n = 2$ by
  `section2_lemma_counterexample_regORCT` and `section2_lemma_counterexample_idempORCT`).

## Axioms

All declarations in this module rely only on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2205_00438

private lemma unop_mul_apply {n : ℕ} (α β : (Function.End (Fin n))ᵐᵒᵖ) (i : Fin n) :
    (α * β).unop i = β.unop (α.unop i) := rfl

private lemma monotone_and_antitone_const {n : ℕ} {f : Fin n → Fin n}
    (hm : Monotone f) (ha : Antitone f) : ∀ x y : Fin n, f x = f y := fun x y ↦
  (le_total x y).elim (fun h ↦ le_antisymm (hm h) (ha h)) (fun h ↦ le_antisymm (ha h) (hm h))

private lemma antitone_iff_monotone_mul_revMap {n : ℕ} {α : (Function.End (Fin n))ᵐᵒᵖ} :
    Antitone α.unop ↔ Monotone (α * revMap n).unop := by
  refine ⟨fun ha x y hxy ↦ ?_, fun hm x y hxy ↦ ?_⟩
  · have h : (α.unop y).val ≤ (α.unop x).val := ha hxy
    change ((α * revMap n).unop x).val ≤ ((α * revMap n).unop y).val
    simp only [unop_mul_apply, val_unop_revMap_apply]; omega
  · have h : ((α * revMap n).unop x).val ≤ ((α * revMap n).unop y).val := hm hxy
    simp only [unop_mul_apply, val_unop_revMap_apply] at h
    change (α.unop y).val ≤ (α.unop x).val
    have := (α.unop x).isLt; have := (α.unop y).isLt; omega

private lemma discrete_ivt_of_monotone_contraction {n : ℕ} (hn : 0 < n) {f : Fin n → Fin n}
    (hc : IsContraction f) (hm : Monotone f) :
    ∀ k : ℕ, ∀ hk : k < n, ∀ y : ℕ, (f ⟨0, hn⟩).val ≤ y → y ≤ (f ⟨k, hk⟩).val →
      ∃ x : Fin n, (f x).val = y
  | 0, _, _, hy0, hyk => ⟨⟨0, hn⟩, by omega⟩
  | k + 1, hk, y, hy0, hyk => by
    have hk' : k < n := by omega
    by_cases hle : y ≤ (f ⟨k, hk'⟩).val
    · exact discrete_ivt_of_monotone_contraction hn hc hm k hk' y hy0 hle
    · have hmono : (f ⟨k, hk'⟩).val ≤ (f ⟨k + 1, hk⟩).val :=
        hm (Fin.mk_le_mk.mpr (Nat.le_succ k))
      have hdist := isContraction_iff_forall_succ.mp hc k hk
      rw [Nat.dist_eq_max_sub_min] at hdist
      exact ⟨⟨k + 1, hk⟩, by omega⟩

private lemma imgFinset_eq_Icc_of_monotone_contraction {n : ℕ} (hn : 1 ≤ n)
    {α : (Function.End (Fin n))ᵐᵒᵖ} (hc : IsContraction α.unop) (hm : Monotone α.unop) :
    imgFinset α = Finset.Icc (α.unop ⟨0, hn⟩) (α.unop ⟨n - 1, by omega⟩) := by
  ext y; rw [mem_imgFinset_iff, Finset.mem_Icc, Fin.le_def, Fin.le_def]
  refine ⟨fun ⟨x, hx⟩ ↦ hx ▸ ⟨hm (Fin.mk_le_mk.mpr (Nat.zero_le _)),
      hm (Fin.mk_le_mk.mpr (Nat.le_pred_of_lt x.isLt))⟩, fun ⟨h0, h1⟩ ↦ ?_⟩
  obtain ⟨x, hx⟩ := discrete_ivt_of_monotone_contraction hn hc hm (n - 1) (by omega) y.val h0 h1
  exact ⟨x, Fin.ext hx⟩

section ShiftFormCharacterizations

/-- A monotone contraction `α ∈ orctSubsemigroup n` that is regular in `orctSubsemigroup n` is
already regular in `octSubsemigroup n`. -/
theorem mem_regOCTSet_of_mem_regORCTSet_of_monotone {n : ℕ} {α : (Function.End (Fin n))ᵐᵒᵖ}
    (hα : α ∈ regORCTSet n) (hm : Monotone α.unop) : α ∈ regOCTSet n := by
  obtain ⟨hα_orct, β, hβ_orct, hmul⟩ := mem_regORCTSet_iff.mp hα
  have hα_oct : α ∈ octSubsemigroup n :=
    mem_octSubsemigroup_iff.mpr ⟨(mem_orctSubsemigroup_iff.mp hα_orct).1, hm⟩
  rcases isOrderPresOrRev_iff.mp (mem_orctSubsemigroup_iff.mp hβ_orct).2 with hβm | hβa
  · exact mem_regOCTSet_iff.mpr
      ⟨hα_oct, β, mem_octSubsemigroup_iff.mpr ⟨(mem_orctSubsemigroup_iff.mp hβ_orct).1, hβm⟩, hmul⟩
  · have hanti : Antitone (α * β * α).unop := hm.comp_antitone (hβa.comp_monotone hm)
    rw [hmul] at hanti
    have hconst := monotone_and_antitone_const hm hanti
    refine mem_regOCTSet_iff.mpr ⟨hα_oct, α, hα_oct, MulOpposite.unop_injective (funext fun _ ↦ ?_)⟩
    simp only [unop_mul_apply]; exact hconst _ _

/-- Every element of `\mathrm{Reg}(\mathcal{OCT}_n)` ($n \ge 1$) has the canonical shift form
`shiftOP p a b` with $1 \le p$, $a + p \le n$, and $b + p \le n$, and conversely every
`shiftOP p a b` lies in `\mathrm{Reg}(\mathcal{OCT}_n)`. -/
theorem mem_regOCTSet_iff_exists_shiftOP {n : ℕ} (hn : 1 ≤ n)
    {α : (Function.End (Fin n))ᵐᵒᵖ} :
    α ∈ regOCTSet n ↔
      ∃ p a b : ℕ, ∃ hp : 1 ≤ p, ∃ _ : a + p ≤ n, ∃ hb : b + p ≤ n,
        α = shiftOP p a b hp hb := by
  refine ⟨fun hα ↦ ?_, fun ⟨p, a, b, hp, _, hb, h⟩ ↦ h ▸ shiftOP_mem_regOCTSet p a b hp hb⟩
  obtain ⟨hα_oct, β, hβ_oct, hmul⟩ := mem_regOCTSet_iff.mp hα
  obtain ⟨hαc, hαm⟩ := mem_octSubsemigroup_iff.mp hα_oct
  obtain ⟨hβc, hβm⟩ := mem_octSubsemigroup_iff.mp hβ_oct
  set b : ℕ := (α.unop ⟨0, hn⟩).val
  set c : ℕ := (α.unop ⟨n - 1, by omega⟩).val
  have hbc : b ≤ c := hαm (Fin.mk_le_mk.mpr (by omega))
  have himg : imgFinset α = Finset.Icc (α.unop ⟨0, hn⟩) (α.unop ⟨n - 1, by omega⟩) :=
    imgFinset_eq_Icc_of_monotone_contraction hn hαc hαm
  set p : ℕ := mapRank α
  have hp_eq : p = c + 1 - b := by
    change mapRank α = c + 1 - b; rw [mapRank_def, himg, Fin.card_Icc]
  have hp1 : 1 ≤ p := by omega
  have hbn : b + p ≤ n := by have := (α.unop ⟨n - 1, by omega⟩).isLt; omega
  have hαβ : ∀ k : ℕ, ∀ hk : k < p, α.unop (β.unop ⟨b + k, by omega⟩) = ⟨b + k, by omega⟩ := by
    intro k hk
    have hmem : (⟨b + k, by omega⟩ : Fin n) ∈ imgFinset α := by
      rw [himg, Finset.mem_Icc, Fin.le_def, Fin.le_def]
      exact ⟨by change b ≤ b + k; omega, by change b + k ≤ c; omega⟩
    obtain ⟨x, hx⟩ := mem_imgFinset_iff.mp hmem
    have hfix : α.unop (β.unop (α.unop x)) = α.unop x := by
      simpa only [unop_mul_apply] using
        congrArg (fun γ : (Function.End (Fin n))ᵐᵒᵖ ↦ γ.unop x) hmul
    rwa [hx] at hfix
  have hstep : ∀ k : ℕ, ∀ hk1 : k + 1 < p,
      (β.unop ⟨b + (k + 1), by omega⟩).val = (β.unop ⟨b + k, by omega⟩).val + 1 := by
    intro k hk1
    have hfin : (⟨b + (k + 1), by omega⟩ : Fin n) = ⟨(b + k) + 1, by omega⟩ :=
      Fin.ext (Nat.add_assoc b k 1).symm
    rw [hfin]
    have hle : (β.unop ⟨b + k, by omega⟩).val ≤ (β.unop ⟨(b + k) + 1, by omega⟩).val :=
      hβm (Fin.mk_le_mk.mpr (by omega))
    have hdist := isContraction_iff_forall_succ.mp hβc (b + k) (by omega)
    rw [Nat.dist_eq_max_sub_min] at hdist
    have hne : (β.unop ⟨(b + k) + 1, by omega⟩).val ≠ (β.unop ⟨b + k, by omega⟩).val := by
      intro heq
      have hfin_eq : β.unop ⟨b + (k + 1), by omega⟩ = β.unop ⟨b + k, by omega⟩ :=
        hfin ▸ Fin.ext heq
      have happ := congrArg α.unop hfin_eq
      rw [hαβ (k + 1) hk1, hαβ k (by omega)] at happ
      have hval := congrArg Fin.val happ; dsimp only at hval; omega
    omega
  set a : ℕ := (β.unop ⟨b, by omega⟩).val
  have hβ_vals : ∀ k : ℕ, ∀ hk : k < p, (β.unop ⟨b + k, by omega⟩).val = a + k := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih => intro hk; rw [hstep k hk, ih (by omega)]; omega
  have hap : a + p ≤ n := by
    have hlast := hβ_vals (p - 1) (by omega)
    have hlt := (β.unop ⟨b + (p - 1), by omega⟩).isLt; omega
  have hα_mid : ∀ k : ℕ, ∀ hk : k < p, (α.unop ⟨a + k, by omega⟩).val = b + k := by
    intro k hk
    have h1 := congrArg Fin.val (hαβ k hk)
    rwa [show β.unop ⟨b + k, by omega⟩ = ⟨a + k, by omega⟩ from Fin.ext (hβ_vals k hk)] at h1
  refine ⟨p, a, b, hp1, hap, hbn, MulOpposite.unop_injective (funext fun i ↦ Fin.ext ?_)⟩
  rw [unop_shiftOP, val_shiftOPFun_apply]
  have hlow : b ≤ (α.unop i).val := hαm (Fin.mk_le_mk.mpr (Nat.zero_le i.val))
  have hhigh : (α.unop i).val ≤ b + (p - 1) := by
    have hle : (α.unop i).val ≤ c := hαm (Fin.mk_le_mk.mpr (Nat.le_pred_of_lt i.isLt)); omega
  by_cases hia : i.val ≤ a
  · have hle : (α.unop i).val ≤ (α.unop ⟨a + 0, by omega⟩).val :=
      hαm (Fin.mk_le_mk.mpr (by omega))
    rw [hα_mid 0 (by omega)] at hle; omega
  · by_cases hip : i.val - a < p - 1
    · have hmid := hα_mid (i.val - a) (by omega)
      rw [← show i = ⟨a + (i.val - a), by omega⟩ from Fin.ext (by dsimp only; omega)] at hmid
      omega
    · have hge : (α.unop ⟨a + (p - 1), by omega⟩).val ≤ (α.unop i).val :=
        hαm (Fin.mk_le_mk.mpr (by omega))
      rw [hα_mid (p - 1) (by omega)] at hge; omega

/-- Every regular element of `\mathcal{ORCT}_n` is either in `\mathrm{Reg}(\mathcal{OCT}_n)` or
is sent into `\mathrm{Reg}(\mathcal{OCT}_n)` by right multiplication with `revMap n` (valid for
all `n : ℕ`, including `n = 0`). -/
theorem mem_regORCTSet_iff_mem_or_mul_revMap {n : ℕ} {α : (Function.End (Fin n))ᵐᵒᵖ} :
    α ∈ regORCTSet n ↔ α ∈ regOCTSet n ∨ α * revMap n ∈ regOCTSet n := by
  refine ⟨fun hα ↦ ?_, ?_⟩
  · have hα_orct := regORCTSet_subset_orctSubsemigroup n hα
    rcases isOrderPresOrRev_iff.mp (mem_orctSubsemigroup_iff.mp hα_orct).2 with hm | ha
    · exact Or.inl (mem_regOCTSet_of_mem_regORCTSet_of_monotone hα hm)
    · obtain ⟨_, β, hβ, hmul⟩ := mem_regORCTSet_iff.mp hα
      have hrev_reg : α * revMap n ∈ regORCTSet n := by
        refine mem_regORCTSet_iff.mpr
          ⟨(orctSubsemigroup n).mul_mem hα_orct (revMap_mem_orctSubsemigroup n),
            revMap n * β, (orctSubsemigroup n).mul_mem (revMap_mem_orctSubsemigroup n) hβ, ?_⟩
        calc (α * revMap n) * (revMap n * β) * (α * revMap n)
            = (α * (revMap n * revMap n) * β * α) * revMap n := by simp only [mul_assoc]
          _ = α * revMap n := by rw [revMap_mul_revMap, mul_one, hmul]
      exact Or.inr (mem_regOCTSet_of_mem_regORCTSet_of_monotone hrev_reg
        (antitone_iff_monotone_mul_revMap.mp ha))
  · rintro (h | h)
    · exact regOCTSet_subset_regORCTSet n h
    · obtain ⟨h_orct, γ, hγ, hmul⟩ := mem_regOCTSet_iff.mp h
      have hα_orct : α ∈ orctSubsemigroup n := by
        have h1 := (orctSubsemigroup n).mul_mem (octSubsemigroup_le_orctSubsemigroup n h_orct)
          (revMap_mem_orctSubsemigroup n)
        rwa [mul_assoc, revMap_mul_revMap, mul_one] at h1
      refine mem_regORCTSet_iff.mpr ⟨hα_orct, revMap n * γ,
        (orctSubsemigroup n).mul_mem (revMap_mem_orctSubsemigroup n)
          (octSubsemigroup_le_orctSubsemigroup n hγ), ?_⟩
      calc α * (revMap n * γ) * α
          = (α * revMap n) * γ * (α * revMap n) * revMap n := by
              simp only [mul_assoc, revMap_mul_revMap, mul_one]
        _ = α := by rw [hmul, mul_assoc, revMap_mul_revMap, mul_one]

/-- Every element of `\mathrm{Reg}(\mathcal{ORCT}_n)` ($n \ge 1$) is either `shiftOP p a b` or
`shiftOR p a b` with $1 \le p$, $a + p \le n$, and $b + p \le n$. -/
theorem mem_regORCTSet_iff_exists_shift {n : ℕ} (hn : 1 ≤ n)
    {α : (Function.End (Fin n))ᵐᵒᵖ} :
    α ∈ regORCTSet n ↔
      ∃ p a b : ℕ, ∃ hp : 1 ≤ p, ∃ _ : a + p ≤ n, ∃ hb : b + p ≤ n,
        α = shiftOP p a b hp hb ∨ α = shiftOR p a b hp hb := by
  refine ⟨fun hα ↦ ?_, ?_⟩
  · rcases mem_regORCTSet_iff_mem_or_mul_revMap.mp hα with h | h
    · obtain ⟨p, a, b, hp, hap, hb, rfl⟩ := (mem_regOCTSet_iff_exists_shiftOP hn).mp h
      exact ⟨p, a, b, hp, hap, hb, Or.inl rfl⟩
    · obtain ⟨p, a, b, hp, hap, hb, heq⟩ := (mem_regOCTSet_iff_exists_shiftOP hn).mp h
      have hmul := congrArg (· * revMap n) heq
      rw [mul_assoc, revMap_mul_revMap, mul_one, shiftOP_mul_revMap] at hmul
      exact ⟨p, a, n - b - p, hp, hap, by omega, Or.inr hmul⟩
  · rintro ⟨p, a, b, hp, _, hb, rfl | rfl⟩
    · exact shiftOP_mem_regORCTSet p a b hp hb
    · exact shiftOR_mem_regORCTSet p a b hp hb

/-- Every idempotent in `\mathcal{ORCT}_n` ($n \ge 1$) has the diagonal shift form
`shiftOP p a a` with $1 \le p$ and $a + p \le n$. -/
theorem mem_idempORCTSet_iff_exists_shiftOP {n : ℕ} (hn : 1 ≤ n)
    {α : (Function.End (Fin n))ᵐᵒᵖ} :
    α ∈ idempORCTSet n ↔
      ∃ p a : ℕ, ∃ hp : 1 ≤ p, ∃ ha : a + p ≤ n, α = shiftOP p a a hp ha := by
  refine ⟨fun hα ↦ ?_, fun ⟨p, a, hp, ha, h⟩ ↦ h ▸ idempORCTSet_eq_idempOCTSet n ▸
      shiftOP_self_mem_idempOCTSet p a hp ha⟩
  rw [idempORCTSet_eq_idempOCTSet] at hα
  have hreg := idempOCTSet_subset_regOCTSet n hα
  obtain ⟨_, hidemp⟩ := mem_idempOCTSet_iff.mp hα
  obtain ⟨p, a, b, hp, hap, hbn, rfl⟩ := (mem_regOCTSet_iff_exists_shiftOP hn).mp hreg
  by_cases hp1 : p = 1
  · subst hp1; exact ⟨1, b, le_rfl, hbn, (shiftOP_one_eq_shiftOP_one_iff hbn hbn).mpr rfl⟩
  · have hab : a = b := by
      by_contra hne
      have hlt := mapRank_shiftOP_mul_shiftOP_lt (n := n) (by omega) (a := a) (b := b) (c := a)
        (d := b) hbn hbn (Ne.symm hne)
      rw [hidemp.eq, mapRank_shiftOP p a b hp hap hbn] at hlt; omega
    subst hab; exact ⟨p, a, hp, hbn, rfl⟩

/-- Shift-form characterization of `idempOCTSet n` for $n \ge 1$. -/
theorem mem_idempOCTSet_iff_exists_shiftOP {n : ℕ} (hn : 1 ≤ n)
    {α : (Function.End (Fin n))ᵐᵒᵖ} :
    α ∈ idempOCTSet n ↔
      ∃ p a : ℕ, ∃ hp : 1 ≤ p, ∃ ha : a + p ≤ n, α = shiftOP p a a hp ha :=
  idempORCTSet_eq_idempOCTSet n ▸ mem_idempORCTSet_iff_exists_shiftOP hn

end ShiftFormCharacterizations

section SubsemigroupsAndUnipotency

private lemma fin_zero_eq (α β : (Function.End (Fin 0))ᵐᵒᵖ) : α = β :=
  MulOpposite.unop_injective (funext fun i ↦ Fin.elim0 i)

/-- `\mathrm{Reg}(\mathcal{OCT}_n)` is closed under multiplication. -/
theorem regOCTSet_mul_mem {n : ℕ} {α β : (Function.End (Fin n))ᵐᵒᵖ}
    (hα : α ∈ regOCTSet n) (hβ : β ∈ regOCTSet n) : α * β ∈ regOCTSet n := by
  by_cases hn : 1 ≤ n
  · obtain ⟨p, a, b, hp, _, hbn, rfl⟩ := (mem_regOCTSet_iff_exists_shiftOP hn).mp hα
    obtain ⟨q, c, d, hq, _, hdn, rfl⟩ := (mem_regOCTSet_iff_exists_shiftOP hn).mp hβ
    rw [shiftOP_mul_shiftOP]; exact shiftOP_mem_regOCTSet _ _ _ _ _
  · have h0 : n = 0 := by omega
    subst h0; rwa [fin_zero_eq (α * β) α]

/-- `\mathrm{Reg}(\mathcal{ORCT}_n)` is closed under multiplication. -/
theorem regORCTSet_mul_mem {n : ℕ} {α β : (Function.End (Fin n))ᵐᵒᵖ}
    (hα : α ∈ regORCTSet n) (hβ : β ∈ regORCTSet n) : α * β ∈ regORCTSet n := by
  by_cases hn : 1 ≤ n
  · obtain ⟨p, a, b, hp, _, hbn, rfl | rfl⟩ := (mem_regORCTSet_iff_exists_shift hn).mp hα <;>
      obtain ⟨q, c, d, hq, hcq, hdn, rfl | rfl⟩ := (mem_regORCTSet_iff_exists_shift hn).mp hβ
    · rw [shiftOP_mul_shiftOP]; exact shiftOP_mem_regORCTSet _ _ _ _ _
    · rw [shiftOP_mul_shiftOR]; exact shiftOR_mem_regORCTSet _ _ _ _ _
    · rw [shiftOR_eq_shiftOP_mul_revMap, mul_assoc, revMap_mul_shiftOP q c d hq hcq hdn,
        shiftOP_mul_shiftOR]
      exact shiftOR_mem_regORCTSet _ _ _ _ _
    · rw [shiftOR_eq_shiftOP_mul_revMap, mul_assoc, revMap_mul_shiftOR q c d hq hcq hdn,
        shiftOP_mul_shiftOP]
      exact shiftOP_mem_regORCTSet _ _ _ _ _
  · have h0 : n = 0 := by omega
    subst h0; rwa [fin_zero_eq (α * β) α]

/-- `\mathrm{E}(\mathcal{ORCT}_n)` is closed under multiplication. -/
theorem idempORCTSet_mul_mem {n : ℕ} {α β : (Function.End (Fin n))ᵐᵒᵖ}
    (hα : α ∈ idempORCTSet n) (hβ : β ∈ idempORCTSet n) : α * β ∈ idempORCTSet n := by
  by_cases hn : 1 ≤ n
  · obtain ⟨p, a, hp, han, rfl⟩ := (mem_idempORCTSet_iff_exists_shiftOP hn).mp hα
    obtain ⟨q, b, hq, hbn, rfl⟩ := (mem_idempORCTSet_iff_exists_shiftOP hn).mp hβ
    rw [shiftOP_mul_shiftOP]
    by_cases hab : a ≤ b
    · refine (mem_idempORCTSet_iff_exists_shiftOP hn).mpr
        ⟨max 1 (min (p - (b - a)) q), b, Nat.le_max_left _ _, by omega,
          MulOpposite.unop_injective (funext fun i ↦ Fin.ext ?_)⟩
      simp only [unop_shiftOP, val_shiftOPFun_apply]; omega
    · by_cases haq : a - b ≤ q - 1
      · refine (mem_idempORCTSet_iff_exists_shiftOP hn).mpr
          ⟨max 1 (min p (q - (a - b))), a, Nat.le_max_left _ _, by omega,
            MulOpposite.unop_injective (funext fun i ↦ Fin.ext ?_)⟩
        simp only [unop_shiftOP, val_shiftOPFun_apply]; omega
      · refine (mem_idempORCTSet_iff_exists_shiftOP hn).mpr
          ⟨1, b + min (a - b) (q - 1), le_rfl, by omega,
            MulOpposite.unop_injective (funext fun i ↦ Fin.ext ?_)⟩
        simp only [unop_shiftOP, val_shiftOPFun_apply]; omega
  · have h0 : n = 0 := by omega
    subst h0; rwa [fin_zero_eq (α * β) α]

/-- `\mathrm{E}(\mathcal{OCT}_n)` is closed under multiplication. -/
theorem idempOCTSet_mul_mem {n : ℕ} {α β : (Function.End (Fin n))ᵐᵒᵖ}
    (hα : α ∈ idempOCTSet n) (hβ : β ∈ idempOCTSet n) : α * β ∈ idempOCTSet n := by
  rw [← idempORCTSet_eq_idempOCTSet] at hα hβ ⊢; exact idempORCTSet_mul_mem hα hβ

/-- The subsemigroup `\mathrm{Reg}(\mathcal{OCT}_n)` of regular elements of `\mathcal{OCT}_n`. -/
def regOCTSubsemigroup (n : ℕ) : Subsemigroup (Function.End (Fin n))ᵐᵒᵖ where
  carrier := regOCTSet n
  mul_mem' ha hb := regOCTSet_mul_mem ha hb
lemma regOCTSubsemigroup_def (n : ℕ) :
    (regOCTSubsemigroup n : Set (Function.End (Fin n))ᵐᵒᵖ) = regOCTSet n := by rfl
theorem coe_regOCTSubsemigroup (n : ℕ) :
    (regOCTSubsemigroup n : Set (Function.End (Fin n))ᵐᵒᵖ) = regOCTSet n := by rfl
@[simp, grind =] theorem mem_regOCTSubsemigroup_iff {n : ℕ} {α : (Function.End (Fin n))ᵐᵒᵖ} :
    α ∈ regOCTSubsemigroup n ↔ α ∈ regOCTSet n := Iff.rfl
theorem one_mem_regOCTSubsemigroup (n : ℕ) :
    (1 : (Function.End (Fin n))ᵐᵒᵖ) ∈ regOCTSubsemigroup n := one_mem_regOCTSet n

/-- The submonoid `\mathrm{Reg}(\mathcal{OCT}_n)` of regular elements of `\mathcal{OCT}_n`. -/
def regOCTSubmonoid (n : ℕ) : Submonoid (Function.End (Fin n))ᵐᵒᵖ where
  carrier := regOCTSet n
  mul_mem' ha hb := regOCTSet_mul_mem ha hb
  one_mem' := one_mem_regOCTSet n
lemma regOCTSubmonoid_def (n : ℕ) :
    (regOCTSubmonoid n : Set (Function.End (Fin n))ᵐᵒᵖ) = regOCTSet n := by rfl
theorem coe_regOCTSubmonoid (n : ℕ) :
    (regOCTSubmonoid n : Set (Function.End (Fin n))ᵐᵒᵖ) = regOCTSet n := by rfl
@[simp, grind =] theorem mem_regOCTSubmonoid_iff {n : ℕ} {α : (Function.End (Fin n))ᵐᵒᵖ} :
    α ∈ regOCTSubmonoid n ↔ α ∈ regOCTSet n := Iff.rfl
theorem toSubsemigroup_regOCTSubmonoid (n : ℕ) :
    (regOCTSubmonoid n).toSubsemigroup = regOCTSubsemigroup n := by rfl

/-- The subsemigroup `\mathrm{Reg}(\mathcal{ORCT}_n)` of regular elements of
`\mathcal{ORCT}_n`. -/
def regORCTSubsemigroup (n : ℕ) : Subsemigroup (Function.End (Fin n))ᵐᵒᵖ where
  carrier := regORCTSet n
  mul_mem' ha hb := regORCTSet_mul_mem ha hb
lemma regORCTSubsemigroup_def (n : ℕ) :
    (regORCTSubsemigroup n : Set (Function.End (Fin n))ᵐᵒᵖ) = regORCTSet n := by rfl
theorem coe_regORCTSubsemigroup (n : ℕ) :
    (regORCTSubsemigroup n : Set (Function.End (Fin n))ᵐᵒᵖ) = regORCTSet n := by rfl
@[simp, grind =] theorem mem_regORCTSubsemigroup_iff {n : ℕ} {α : (Function.End (Fin n))ᵐᵒᵖ} :
    α ∈ regORCTSubsemigroup n ↔ α ∈ regORCTSet n := Iff.rfl
theorem one_mem_regORCTSubsemigroup (n : ℕ) :
    (1 : (Function.End (Fin n))ᵐᵒᵖ) ∈ regORCTSubsemigroup n := one_mem_regORCTSet n

/-- The submonoid `\mathrm{Reg}(\mathcal{ORCT}_n)` of regular elements of `\mathcal{ORCT}_n`. -/
def regORCTSubmonoid (n : ℕ) : Submonoid (Function.End (Fin n))ᵐᵒᵖ where
  carrier := regORCTSet n
  mul_mem' ha hb := regORCTSet_mul_mem ha hb
  one_mem' := one_mem_regORCTSet n
lemma regORCTSubmonoid_def (n : ℕ) :
    (regORCTSubmonoid n : Set (Function.End (Fin n))ᵐᵒᵖ) = regORCTSet n := by rfl
theorem coe_regORCTSubmonoid (n : ℕ) :
    (regORCTSubmonoid n : Set (Function.End (Fin n))ᵐᵒᵖ) = regORCTSet n := by rfl
@[simp, grind =] theorem mem_regORCTSubmonoid_iff {n : ℕ} {α : (Function.End (Fin n))ᵐᵒᵖ} :
    α ∈ regORCTSubmonoid n ↔ α ∈ regORCTSet n := Iff.rfl
theorem toSubsemigroup_regORCTSubmonoid (n : ℕ) :
    (regORCTSubmonoid n).toSubsemigroup = regORCTSubsemigroup n := by rfl

/-- The subsemigroup `\mathrm{E}(\mathcal{ORCT}_n)` of idempotent elements of
`\mathcal{ORCT}_n`. -/
def idempORCTSubsemigroup (n : ℕ) : Subsemigroup (Function.End (Fin n))ᵐᵒᵖ where
  carrier := idempORCTSet n
  mul_mem' ha hb := idempORCTSet_mul_mem ha hb
lemma idempORCTSubsemigroup_def (n : ℕ) :
    (idempORCTSubsemigroup n : Set (Function.End (Fin n))ᵐᵒᵖ) = idempORCTSet n := by rfl
theorem coe_idempORCTSubsemigroup (n : ℕ) :
    (idempORCTSubsemigroup n : Set (Function.End (Fin n))ᵐᵒᵖ) = idempORCTSet n := by rfl
@[simp, grind =] theorem mem_idempORCTSubsemigroup_iff {n : ℕ} {α : (Function.End (Fin n))ᵐᵒᵖ} :
    α ∈ idempORCTSubsemigroup n ↔ α ∈ idempORCTSet n := Iff.rfl
theorem one_mem_idempORCTSubsemigroup (n : ℕ) :
    (1 : (Function.End (Fin n))ᵐᵒᵖ) ∈ idempORCTSubsemigroup n :=
  mem_idempORCTSubsemigroup_iff.mpr (idempORCTSet_eq_idempOCTSet n ▸ one_mem_idempOCTSet n)

/-- The subsemigroup `\mathrm{E}(\mathcal{OCT}_n)` of idempotent elements of `\mathcal{OCT}_n`. -/
def idempOCTSubsemigroup (n : ℕ) : Subsemigroup (Function.End (Fin n))ᵐᵒᵖ where
  carrier := idempOCTSet n
  mul_mem' ha hb := idempOCTSet_mul_mem ha hb
lemma idempOCTSubsemigroup_def (n : ℕ) :
    (idempOCTSubsemigroup n : Set (Function.End (Fin n))ᵐᵒᵖ) = idempOCTSet n := by rfl
@[simp, grind =] theorem mem_idempOCTSubsemigroup_iff {n : ℕ} {α : (Function.End (Fin n))ᵐᵒᵖ} :
    α ∈ idempOCTSubsemigroup n ↔ α ∈ idempOCTSet n := Iff.rfl
theorem one_mem_idempOCTSubsemigroup (n : ℕ) :
    (1 : (Function.End (Fin n))ᵐᵒᵖ) ∈ idempOCTSubsemigroup n := one_mem_idempOCTSet n
theorem idempORCTSubsemigroup_eq_idempOCTSubsemigroup (n : ℕ) :
    idempORCTSubsemigroup n = idempOCTSubsemigroup n :=
  SetLike.ext fun _ ↦ by
    simp only [mem_idempORCTSubsemigroup_iff, mem_idempOCTSubsemigroup_iff,
      idempORCTSet_eq_idempOCTSet]
theorem regOCTSubsemigroup_le_octSubsemigroup (n : ℕ) :
    regOCTSubsemigroup n ≤ octSubsemigroup n := regOCTSet_subset_octSubsemigroup n
theorem regORCTSubsemigroup_le_orctSubsemigroup (n : ℕ) :
    regORCTSubsemigroup n ≤ orctSubsemigroup n := regORCTSet_subset_orctSubsemigroup n
theorem regOCTSubsemigroup_le_regORCTSubsemigroup (n : ℕ) :
    regOCTSubsemigroup n ≤ regORCTSubsemigroup n := regOCTSet_subset_regORCTSet n
theorem idempORCTSubsemigroup_le_regOCTSubsemigroup (n : ℕ) :
    idempORCTSubsemigroup n ≤ regOCTSubsemigroup n := fun _ hα ↦
  idempOCTSet_subset_regOCTSet n
    (idempORCTSet_eq_idempOCTSet n ▸ mem_idempORCTSubsemigroup_iff.mp hα)
theorem idempORCTSubsemigroup_le_regORCTSubsemigroup (n : ℕ) :
    idempORCTSubsemigroup n ≤ regORCTSubsemigroup n := idempORCTSet_subset_regORCTSet n

private lemma mul_self_mul_eq {M : Type*} [Semigroup M] {α β : M} (h : α * β * α = α) :
    (β * α * β) * α * (β * α * β) = β * α * β ∧ α * (β * α * β) * α = α := by
  refine ⟨?_, ?_⟩
  · calc (β * α * β) * α * (β * α * β)
        = β * ((α * β * α) * (β * α * β)) := by simp only [mul_assoc]
      _ = β * (α * (β * α * β)) := by rw [h]
      _ = β * ((α * β * α) * β) := by simp only [mul_assoc]
      _ = β * α * β := by rw [h, mul_assoc]
  · calc α * (β * α * β) * α = (α * β * α) * β * α := by simp only [mul_assoc]
      _ = α := by rw [h, h]

/-- `\mathrm{Reg}(\mathcal{OCT}_n)` is a regular subsemigroup of `(Function.End (Fin n))ᵐᵒᵖ`. -/
theorem isRegularSubsemigroup_regOCT (n : ℕ) :
    Semigroup.IsRegularSubsemigroup (regOCTSubsemigroup n) := by
  rw [Semigroup.isRegularSubsemigroup_iff]; intro α hα
  obtain ⟨hα_oct, β, hβ_oct, hmul⟩ := mem_regOCTSet_iff.mp (mem_regOCTSubsemigroup_iff.mp hα)
  have hβ'_oct : β * α * β ∈ octSubsemigroup n :=
    (octSubsemigroup n).mul_mem ((octSubsemigroup n).mul_mem hβ_oct hα_oct) hβ_oct
  obtain ⟨h1, h2⟩ := mul_self_mul_eq hmul
  exact ⟨β * α * β,
    mem_regOCTSubsemigroup_iff.mpr (mem_regOCTSet_iff.mpr ⟨hβ'_oct, α, hα_oct, h1⟩), h2⟩

/-- `\mathrm{Reg}(\mathcal{OCT}_n)` is a regular semigroup. -/
theorem isRegular_regOCTSubsemigroup (n : ℕ) : Semigroup.IsRegular (regOCTSubsemigroup n) :=
  isRegularSubsemigroup_regOCT n

/-- `\mathrm{Reg}(\mathcal{ORCT}_n)` is a regular subsemigroup of `(Function.End (Fin n))ᵐᵒᵖ`. -/
theorem isRegularSubsemigroup_regORCT (n : ℕ) :
    Semigroup.IsRegularSubsemigroup (regORCTSubsemigroup n) := by
  rw [Semigroup.isRegularSubsemigroup_iff]; intro α hα
  obtain ⟨hα_orct, β, hβ_orct, hmul⟩ := mem_regORCTSet_iff.mp (mem_regORCTSubsemigroup_iff.mp hα)
  have hβ'_orct : β * α * β ∈ orctSubsemigroup n :=
    (orctSubsemigroup n).mul_mem ((orctSubsemigroup n).mul_mem hβ_orct hα_orct) hβ_orct
  obtain ⟨h1, h2⟩ := mul_self_mul_eq hmul
  exact ⟨β * α * β,
    mem_regORCTSubsemigroup_iff.mpr (mem_regORCTSet_iff.mpr ⟨hβ'_orct, α, hα_orct, h1⟩), h2⟩

/-- `\mathrm{Reg}(\mathcal{ORCT}_n)` is a regular semigroup. -/
theorem isRegular_regORCTSubsemigroup (n : ℕ) : Semigroup.IsRegular (regORCTSubsemigroup n) :=
  isRegularSubsemigroup_regORCT n

/-- `\mathrm{E}(\mathcal{ORCT}_n)` is a regular subsemigroup of `(Function.End (Fin n))ᵐᵒᵖ`. -/
theorem isRegularSubsemigroup_idempORCT (n : ℕ) :
    Semigroup.IsRegularSubsemigroup (idempORCTSubsemigroup n) := by
  rw [Semigroup.isRegularSubsemigroup_iff]; intro α hα
  have hid := (mem_idempORCTSet_iff.mp (mem_idempORCTSubsemigroup_iff.mp hα)).2
  exact ⟨α, hα, by rw [hid.eq, hid.eq]⟩

/-- `\mathrm{E}(\mathcal{ORCT}_n)` is a regular semigroup. -/
theorem isRegular_idempORCTSubsemigroup (n : ℕ) :
    Semigroup.IsRegular (idempORCTSubsemigroup n) := isRegularSubsemigroup_idempORCT n

/-- `\mathrm{Reg}(\mathcal{ORCT}_n)` is an `\mathcal{L}`-unipotent semigroup: each
`\mathcal{L}`-class contains a unique idempotent. -/
theorem isLUnipotent_regORCTSubsemigroup (n : ℕ) :
    Semigroup.IsLUnipotent (regORCTSubsemigroup n) := by
  rw [Semigroup.isLUnipotent_iff]
  refine ⟨isRegular_regORCTSubsemigroup n, fun e f he hf hL ↦ ?_⟩
  by_cases hn : 1 ≤ n
  · have he_id : e.1 ∈ idempORCTSet n := mem_idempORCTSet_iff.mpr
      ⟨regORCTSet_subset_orctSubsemigroup n (mem_regORCTSubsemigroup_iff.mp e.2),
        congrArg (Subtype.val : regORCTSubsemigroup n → _) he.eq⟩
    have hf_id : f.1 ∈ idempORCTSet n := mem_idempORCTSet_iff.mpr
      ⟨regORCTSet_subset_orctSubsemigroup n (mem_regORCTSubsemigroup_iff.mp f.2),
        congrArg (Subtype.val : regORCTSubsemigroup n → _) hf.eq⟩
    obtain ⟨p, a, hp, ha, heq⟩ := (mem_idempORCTSet_iff_exists_shiftOP hn).mp he_id
    obtain ⟨q, b, hq, hb, hfq⟩ := (mem_idempORCTSet_iff_exists_shiftOP hn).mp hf_id
    have himg : imgFinset e.1 = imgFinset f.1 :=
      endOp_greenL_iff_imgFinset_eq.mp ((isRegularSubsemigroup_regORCT n).greenL_iff.mp hL)
    have hrank : mapRank e.1 = mapRank f.1 := by rw [mapRank_def, mapRank_def, himg]
    rw [heq, hfq, mapRank_shiftOP p a a hp ha ha, mapRank_shiftOP q b b hq hb hb] at hrank
    subst hrank
    rw [heq, hfq, imgFinset_shiftOP p a a hp ha ha, imgFinset_shiftOP p b b hp hb hb] at himg
    have ha_mem : (⟨a, by omega⟩ : Fin n) ∈ Finset.Icc ⟨b, by omega⟩ ⟨b + p - 1, by omega⟩ := by
      rw [← himg, Finset.mem_Icc, Fin.le_def, Fin.le_def]; exact ⟨le_rfl, by dsimp only; omega⟩
    have hb_mem : (⟨b, by omega⟩ : Fin n) ∈ Finset.Icc ⟨a, by omega⟩ ⟨a + p - 1, by omega⟩ := by
      rw [himg, Finset.mem_Icc, Fin.le_def, Fin.le_def]; exact ⟨le_rfl, by dsimp only; omega⟩
    rw [Finset.mem_Icc, Fin.le_def, Fin.le_def] at ha_mem hb_mem
    dsimp only at ha_mem hb_mem
    have hab : a = b := le_antisymm hb_mem.1 ha_mem.1
    subst hab; exact Subtype.ext (heq.trans hfq.symm)
  · have h0 : n = 0 := by omega
    subst h0; exact Subtype.ext (fin_zero_eq e.1 f.1)

/-- `\mathrm{Reg}(\mathcal{OCT}_n)` is an `\mathcal{L}`-unipotent semigroup. -/
theorem isLUnipotent_regOCTSubsemigroup (n : ℕ) :
    Semigroup.IsLUnipotent (regOCTSubsemigroup n) := by
  rw [Semigroup.isLUnipotent_iff]
  refine ⟨isRegular_regOCTSubsemigroup n, fun e f he hf hL ↦ ?_⟩
  let e' : regORCTSubsemigroup n :=
    ⟨e.1, mem_regORCTSubsemigroup_iff.mpr (regOCTSet_subset_regORCTSet n e.2)⟩
  let f' : regORCTSubsemigroup n :=
    ⟨f.1, mem_regORCTSubsemigroup_iff.mpr (regOCTSet_subset_regORCTSet n f.2)⟩
  have he' : IsIdempotentElem e' :=
    Subtype.ext (congrArg (Subtype.val : regOCTSubsemigroup n → _) he.eq)
  have hf' : IsIdempotentElem f' :=
    Subtype.ext (congrArg (Subtype.val : regOCTSubsemigroup n → _) hf.eq)
  have hL' : Semigroup.GreenL e' f' := (isRegularSubsemigroup_regORCT n).greenL_iff.mpr
    ((isRegularSubsemigroup_regOCT n).greenL_iff.mp hL)
  exact Subtype.ext (congrArg (Subtype.val : regORCTSubsemigroup n → _)
    ((isLUnipotent_regORCTSubsemigroup n).2 he' hf' hL'))

/-- `\mathrm{E}(\mathcal{ORCT}_n)` is a right regular band. -/
theorem isRightRegularBand_idempORCTSubsemigroup (n : ℕ) :
    Semigroup.IsRightRegularBand (idempORCTSubsemigroup n) := by
  rw [Semigroup.isRightRegularBand_iff]
  refine ⟨fun e ↦ Subtype.ext (mem_idempORCTSet_iff.mp e.2).2.eq, fun e f ↦ ?_⟩
  let e' : regORCTSubsemigroup n :=
    ⟨e.1, mem_regORCTSubsemigroup_iff.mpr (idempORCTSet_subset_regORCTSet n e.2)⟩
  let f' : regORCTSubsemigroup n :=
    ⟨f.1, mem_regORCTSubsemigroup_iff.mpr (idempORCTSet_subset_regORCTSet n f.2)⟩
  have he' : IsIdempotentElem e' := Subtype.ext (mem_idempORCTSet_iff.mp e.2).2.eq
  have hf' : IsIdempotentElem f' := Subtype.ext (mem_idempORCTSet_iff.mp f.2).2.eq
  exact Subtype.ext (congrArg (Subtype.val : regORCTSubsemigroup n → _)
    ((isLUnipotent_regORCTSubsemigroup n).idem_mul_idem_eq he' hf'))

/-- Canonical multiplicative equivalence between `\mathrm{E}(\mathcal{ORCT}_n)` and
`Semigroup.IsLUnipotent.idempotentSubsemigroup` for `regORCTSubsemigroup n`. -/
def idempORCTSubsemigroupMulEquiv (n : ℕ) :
    idempORCTSubsemigroup n ≃*
      (isLUnipotent_regORCTSubsemigroup n).idempotentSubsemigroup where
  toFun e :=
    ⟨⟨e.1, mem_regORCTSubsemigroup_iff.mpr (idempORCTSet_subset_regORCTSet n e.2)⟩,
      (isLUnipotent_regORCTSubsemigroup n).mem_idempotentSubsemigroup_iff.mpr
        (Subtype.ext (mem_idempORCTSet_iff.mp e.2).2.eq)⟩
  invFun e :=
    ⟨e.1.1, mem_idempORCTSet_iff.mpr
      ⟨regORCTSet_subset_orctSubsemigroup n (mem_regORCTSubsemigroup_iff.mp e.1.2),
        congrArg (Subtype.val : regORCTSubsemigroup n → _)
          ((isLUnipotent_regORCTSubsemigroup n).mem_idempotentSubsemigroup_iff.mp e.2).eq⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Subtype.ext rfl)
  map_mul' _ _ := Subtype.ext (Subtype.ext rfl)

/-- Coercion to `(Function.End (Fin n))ᵐᵒᵖ` of `idempORCTSubsemigroupMulEquiv`. -/
@[simp, grind =] theorem idempORCTSubsemigroupMulEquiv_apply (n : ℕ)
    (e : idempORCTSubsemigroup n) :
    ((idempORCTSubsemigroupMulEquiv n e : regORCTSubsemigroup n) :
      (Function.End (Fin n))ᵐᵒᵖ) = (e : (Function.End (Fin n))ᵐᵒᵖ) := by rfl

/-- Coercion to `(Function.End (Fin n))ᵐᵒᵖ` of `(idempORCTSubsemigroupMulEquiv n).symm`. -/
@[simp, grind =] theorem idempORCTSubsemigroupMulEquiv_symm_apply (n : ℕ)
    (e : (isLUnipotent_regORCTSubsemigroup n).idempotentSubsemigroup) :
    ((idempORCTSubsemigroupMulEquiv n).symm e : (Function.End (Fin n))ᵐᵒᵖ) =
      ((e : regORCTSubsemigroup n) : (Function.End (Fin n))ᵐᵒᵖ) := by rfl

end SubsemigroupsAndUnipotency

section GreensRelations

private lemma ker_eq_and_img_ne_of_shiftOP_one {n : ℕ} (hn : 2 ≤ n) (a₁ a₂ : ℕ) :
    let α := shiftOP (n := n) 1 a₁ 0 le_rfl (by omega)
    let β := shiftOP (n := n) 1 a₂ 1 le_rfl (by omega)
    Setoid.ker α.unop = Setoid.ker β.unop ∧ imgFinset α ≠ imgFinset β := by
  intro α β
  refine ⟨?_, fun heq ↦ ?_⟩
  · ext x y; change α.unop x = α.unop y ↔ β.unop x = β.unop y
    simp only [α, β, shiftOP_one_eq_const]
  have hmem0 : (⟨0, by omega⟩ : Fin n) ∈ imgFinset α :=
    mem_imgFinset_iff.mpr ⟨⟨0, by omega⟩, by simp only [α, shiftOP_one_eq_const]⟩
  rw [heq] at hmem0
  obtain ⟨_, hx⟩ := mem_imgFinset_iff.mp hmem0
  have hx' : (⟨1, by omega⟩ : Fin n) = ⟨0, by omega⟩ := by
    simpa only [β, shiftOP_one_eq_const] using hx
  have hval := congrArg Fin.val hx'; dsimp only at hval; omega

/-- Non-vacuity witness: for `2 ≤ n`, `\mathrm{Reg}(\mathcal{ORCT}_n)` is nontrivial. -/
theorem nontrivial_regORCTSubsemigroup {n : ℕ} (hn : 2 ≤ n) :
    Nontrivial (regORCTSubsemigroup n) := by
  let c₀ : regORCTSubsemigroup n :=
    ⟨shiftOP 1 0 0 le_rfl (by omega), shiftOP_mem_regORCTSet 1 0 0 le_rfl (by omega)⟩
  let c₁ : regORCTSubsemigroup n :=
    ⟨shiftOP 1 0 1 le_rfl (by omega), shiftOP_mem_regORCTSet 1 0 1 le_rfl (by omega)⟩
  obtain ⟨_, himg⟩ := ker_eq_and_img_ne_of_shiftOP_one hn 0 0
  exact ⟨⟨c₀, c₁, fun h ↦ himg (congrArg (fun x : regORCTSubsemigroup n ↦ imgFinset x.1) h)⟩⟩

/-- Non-vacuity witness: for `2 ≤ n`, `\mathrm{Reg}(\mathcal{OCT}_n)` is nontrivial. -/
theorem nontrivial_regOCTSubsemigroup {n : ℕ} (hn : 2 ≤ n) :
    Nontrivial (regOCTSubsemigroup n) := by
  let c₀ : regOCTSubsemigroup n :=
    ⟨shiftOP 1 0 0 le_rfl (by omega), shiftOP_mem_regOCTSet 1 0 0 le_rfl (by omega)⟩
  let c₁ : regOCTSubsemigroup n :=
    ⟨shiftOP 1 0 1 le_rfl (by omega), shiftOP_mem_regOCTSet 1 0 1 le_rfl (by omega)⟩
  obtain ⟨_, himg⟩ := ker_eq_and_img_ne_of_shiftOP_one hn 0 0
  exact ⟨⟨c₀, c₁, fun h ↦ himg (congrArg (fun x : regOCTSubsemigroup n ↦ imgFinset x.1) h)⟩⟩

/-- Non-vacuity witness: for `2 ≤ n`, `\mathrm{E}(\mathcal{ORCT}_n)` is nontrivial. -/
theorem nontrivial_idempORCTSubsemigroup {n : ℕ} (hn : 2 ≤ n) :
    Nontrivial (idempORCTSubsemigroup n) := by
  let c₀ : idempORCTSubsemigroup n :=
    ⟨shiftOP 1 0 0 le_rfl (by omega),
      idempORCTSet_eq_idempOCTSet n ▸ shiftOP_self_mem_idempOCTSet 1 0 le_rfl (by omega)⟩
  let c₁ : idempORCTSubsemigroup n :=
    ⟨shiftOP 1 1 1 le_rfl (by omega),
      idempORCTSet_eq_idempOCTSet n ▸ shiftOP_self_mem_idempOCTSet 1 1 le_rfl (by omega)⟩
  obtain ⟨_, himg⟩ := ker_eq_and_img_ne_of_shiftOP_one hn 0 1
  exact ⟨⟨c₀, c₁, fun h ↦ himg (congrArg (fun x : idempORCTSubsemigroup n ↦ imgFinset x.1) h)⟩⟩

/-- Non-vacuity witness: for `2 ≤ n`, `\mathcal{OCT}_n` is nontrivial. -/
theorem nontrivial_octSubsemigroup {n : ℕ} (hn : 2 ≤ n) :
    Nontrivial (octSubsemigroup n) := by
  obtain ⟨⟨a, b, hab⟩⟩ := nontrivial_regOCTSubsemigroup hn
  exact ⟨⟨⟨a.1, regOCTSubsemigroup_le_octSubsemigroup n a.2⟩,
    ⟨b.1, regOCTSubsemigroup_le_octSubsemigroup n b.2⟩,
    fun h ↦ hab (Subtype.ext (congrArg (Subtype.val : octSubsemigroup n → _) h))⟩⟩

/-- Non-vacuity witness: for `2 ≤ n`, `\mathcal{ORCT}_n` is nontrivial. -/
theorem nontrivial_orctSubsemigroup {n : ℕ} (hn : 2 ≤ n) :
    Nontrivial (orctSubsemigroup n) := by
  obtain ⟨⟨a, b, hab⟩⟩ := nontrivial_regORCTSubsemigroup hn
  exact ⟨⟨⟨a.1, regORCTSubsemigroup_le_orctSubsemigroup n a.2⟩,
    ⟨b.1, regORCTSubsemigroup_le_orctSubsemigroup n b.2⟩,
    fun h ↦ hab (Subtype.ext (congrArg (Subtype.val : orctSubsemigroup n → _) h))⟩⟩

/-- Green's `\mathcal{L}`-equivalence on `\mathrm{Reg}(\mathcal{ORCT}_n)`:
`\alpha \mathrel{\mathcal{L}} \beta \iff \mathrm{Im}\,\alpha = \mathrm{Im}\,\beta`. -/
theorem regORCT_greenL_iff_imgFinset_eq {n : ℕ} {α β : regORCTSubsemigroup n} :
    Semigroup.GreenL α β ↔ imgFinset α.1 = imgFinset β.1 :=
  (isRegularSubsemigroup_regORCT n).greenL_iff.trans endOp_greenL_iff_imgFinset_eq

/-- Green's `\mathcal{R}`-equivalence on `\mathrm{Reg}(\mathcal{ORCT}_n)`:
`\alpha \mathrel{\mathcal{R}} \beta \iff \ker\alpha = \ker\beta`. -/
theorem regORCT_greenR_iff_ker_eq {n : ℕ} {α β : regORCTSubsemigroup n} :
    Semigroup.GreenR α β ↔ Setoid.ker α.1.unop = Setoid.ker β.1.unop := by
  have h := Semigroup.endOp_greenR_iff_ker_eq (α := α.1.unop) (β := β.1.unop)
  simp only [MulOpposite.op_unop] at h
  exact (isRegularSubsemigroup_regORCT n).greenR_iff.trans h

/-- Green's `\mathcal{L}`-equivalence on `\mathrm{E}(\mathcal{ORCT}_n)`:
`\alpha \mathrel{\mathcal{L}} \beta \iff \mathrm{Im}\,\alpha = \mathrm{Im}\,\beta`. -/
theorem idempORCT_greenL_iff_imgFinset_eq {n : ℕ} {α β : idempORCTSubsemigroup n} :
    Semigroup.GreenL α β ↔ imgFinset α.1 = imgFinset β.1 :=
  (isRegularSubsemigroup_idempORCT n).greenL_iff.trans endOp_greenL_iff_imgFinset_eq

/-- Green's `\mathcal{R}`-equivalence on `\mathrm{E}(\mathcal{ORCT}_n)`:
`\alpha \mathrel{\mathcal{R}} \beta \iff \ker\alpha = \ker\beta`. -/
theorem idempORCT_greenR_iff_ker_eq {n : ℕ} {α β : idempORCTSubsemigroup n} :
    Semigroup.GreenR α β ↔ Setoid.ker α.1.unop = Setoid.ker β.1.unop := by
  have h := Semigroup.endOp_greenR_iff_ker_eq (α := α.1.unop) (β := β.1.unop)
  simp only [MulOpposite.op_unop] at h
  exact (isRegularSubsemigroup_idempORCT n).greenR_iff.trans h

/-- Green's `\mathcal{L}`-relation on `\mathrm{Reg}(\mathcal{OCT}_n)`. -/
theorem regOCT_greenL_iff_imgFinset_eq {n : ℕ} {α β : regOCTSubsemigroup n} :
    Semigroup.GreenL α β ↔ imgFinset α.1 = imgFinset β.1 :=
  (isRegularSubsemigroup_regOCT n).greenL_iff.trans endOp_greenL_iff_imgFinset_eq

/-- Green's `\mathcal{R}`-relation on `\mathrm{Reg}(\mathcal{OCT}_n)`. -/
theorem regOCT_greenR_iff_ker_eq {n : ℕ} {α β : regOCTSubsemigroup n} :
    Semigroup.GreenR α β ↔ Setoid.ker α.1.unop = Setoid.ker β.1.unop := by
  have h := Semigroup.endOp_greenR_iff_ker_eq (α := α.1.unop) (β := β.1.unop)
  simp only [MulOpposite.op_unop] at h
  exact (isRegularSubsemigroup_regOCT n).greenR_iff.trans h

/-- Counterexample inside `\mathrm{Reg}(\mathcal{ORCT}_n)` for every `2 ≤ n` showing Green's
`\mathcal{R}` does not equate images and `\mathcal{L}` does not equate kernels under diagram
order. -/
theorem section2_lemma_counterexample_regORCT_of_ge_two {n : ℕ} (hn : 2 ≤ n) :
    ∃ c₀ c₁ : regORCTSubsemigroup n,
      Semigroup.GreenR c₀ c₁ ∧ imgFinset c₀.1 ≠ imgFinset c₁.1 ∧
        ¬ Semigroup.GreenL c₀ c₁ ∧ Setoid.ker c₀.1.unop = Setoid.ker c₁.1.unop := by
  let c₀ : regORCTSubsemigroup n :=
    ⟨shiftOP 1 0 0 le_rfl (by omega), shiftOP_mem_regORCTSet 1 0 0 le_rfl (by omega)⟩
  let c₁ : regORCTSubsemigroup n :=
    ⟨shiftOP 1 0 1 le_rfl (by omega), shiftOP_mem_regORCTSet 1 0 1 le_rfl (by omega)⟩
  obtain ⟨hker, himg⟩ := ker_eq_and_img_ne_of_shiftOP_one hn 0 0
  exact ⟨c₀, c₁, regORCT_greenR_iff_ker_eq.mpr hker, himg,
    fun hL ↦ himg (regORCT_greenL_iff_imgFinset_eq.mp hL), hker⟩

/-- Counterexample inside `\mathrm{Reg}(\mathcal{ORCT}_2)` showing Green's `\mathcal{R}`
does not equate images and `\mathcal{L}` does not equate kernels under diagram order. -/
theorem section2_lemma_counterexample_regORCT :
    ∃ c₀ c₁ : regORCTSubsemigroup 2,
      Semigroup.GreenR c₀ c₁ ∧ imgFinset c₀.1 ≠ imgFinset c₁.1 ∧
        ¬ Semigroup.GreenL c₀ c₁ ∧ Setoid.ker c₀.1.unop = Setoid.ker c₁.1.unop :=
  section2_lemma_counterexample_regORCT_of_ge_two le_rfl

/-- Counterexample inside `\mathrm{E}(\mathcal{ORCT}_n)` for every `2 ≤ n` showing Green's
`\mathcal{R}` does not equate images and `\mathcal{L}` does not equate kernels under diagram
order. -/
theorem section2_lemma_counterexample_idempORCT_of_ge_two {n : ℕ} (hn : 2 ≤ n) :
    ∃ c₀ c₁ : idempORCTSubsemigroup n,
      Semigroup.GreenR c₀ c₁ ∧ imgFinset c₀.1 ≠ imgFinset c₁.1 ∧
        ¬ Semigroup.GreenL c₀ c₁ ∧ Setoid.ker c₀.1.unop = Setoid.ker c₁.1.unop := by
  let c₀ : idempORCTSubsemigroup n :=
    ⟨shiftOP 1 0 0 le_rfl (by omega),
      idempORCTSet_eq_idempOCTSet n ▸ shiftOP_self_mem_idempOCTSet 1 0 le_rfl (by omega)⟩
  let c₁ : idempORCTSubsemigroup n :=
    ⟨shiftOP 1 1 1 le_rfl (by omega),
      idempORCTSet_eq_idempOCTSet n ▸ shiftOP_self_mem_idempOCTSet 1 1 le_rfl (by omega)⟩
  obtain ⟨hker, himg⟩ := ker_eq_and_img_ne_of_shiftOP_one hn 0 1
  exact ⟨c₀, c₁, idempORCT_greenR_iff_ker_eq.mpr hker, himg,
    fun hL ↦ himg (idempORCT_greenL_iff_imgFinset_eq.mp hL), hker⟩

/-- Counterexample inside `\mathrm{E}(\mathcal{ORCT}_2)` showing Green's `\mathcal{R}`
does not equate images and `\mathcal{L}` does not equate kernels under diagram order. -/
theorem section2_lemma_counterexample_idempORCT :
    ∃ c₀ c₁ : idempORCTSubsemigroup 2,
      Semigroup.GreenR c₀ c₁ ∧ imgFinset c₀.1 ≠ imgFinset c₁.1 ∧
        ¬ Semigroup.GreenL c₀ c₁ ∧ Setoid.ker c₀.1.unop = Setoid.ker c₁.1.unop :=
  section2_lemma_counterexample_idempORCT_of_ge_two le_rfl

end GreensRelations

section RankLayerSets

/-- The rank-$p$ layer
`K_p = {\alpha \in \mathrm{Reg}(\mathcal{OCT}_n) : |\mathrm{Im}\,\alpha| = p}`. -/
def kpSet (n p : ℕ) : Set (Function.End (Fin n))ᵐᵒᵖ := {α ∈ regOCTSet n | mapRank α = p}
lemma kpSet_def (n p : ℕ) : kpSet n p = {α ∈ regOCTSet n | mapRank α = p} := by rfl
@[simp, grind =] theorem mem_kpSet_iff {n p : ℕ} {α : (Function.End (Fin n))ᵐᵒᵖ} :
    α ∈ kpSet n p ↔ α ∈ regOCTSet n ∧ mapRank α = p := Iff.rfl

/-- The rank-$p$ layer
`J_p = {\alpha \in \mathrm{Reg}(\mathcal{ORCT}_n) : |\mathrm{Im}\,\alpha| = p}`. -/
def jpSet (n p : ℕ) : Set (Function.End (Fin n))ᵐᵒᵖ := {α ∈ regORCTSet n | mapRank α = p}
lemma jpSet_def (n p : ℕ) : jpSet n p = {α ∈ regORCTSet n | mapRank α = p} := by rfl
@[simp, grind =] theorem mem_jpSet_iff {n p : ℕ} {α : (Function.End (Fin n))ᵐᵒᵖ} :
    α ∈ jpSet n p ↔ α ∈ regORCTSet n ∧ mapRank α = p := Iff.rfl

/-- The order-reversing rank-$p$ layer
`K_p^* = {\alpha \in J_p : \alpha \text{ order-reversing}}`. -/
def kpStarSet (n p : ℕ) : Set (Function.End (Fin n))ᵐᵒᵖ := {α ∈ jpSet n p | Antitone α.unop}
lemma kpStarSet_def (n p : ℕ) : kpStarSet n p = {α ∈ jpSet n p | Antitone α.unop} := by rfl
@[simp, grind =] theorem mem_kpStarSet_iff {n p : ℕ} {α : (Function.End (Fin n))ᵐᵒᵖ} :
    α ∈ kpStarSet n p ↔ α ∈ jpSet n p ∧ Antitone α.unop := Iff.rfl

/-- The rank-$p$ idempotent layer
`E_p = {\alpha \in \mathrm{E}(\mathcal{ORCT}_n) : |\mathrm{Im}\,\alpha| = p}`. -/
def epSet (n p : ℕ) : Set (Function.End (Fin n))ᵐᵒᵖ := {α ∈ idempORCTSet n | mapRank α = p}
lemma epSet_def (n p : ℕ) : epSet n p = {α ∈ idempORCTSet n | mapRank α = p} := by rfl
@[simp, grind =] theorem mem_epSet_iff {n p : ℕ} {α : (Function.End (Fin n))ᵐᵒᵖ} :
    α ∈ epSet n p ↔ α ∈ idempORCTSet n ∧ mapRank α = p := Iff.rfl

theorem kpSet_subset_jpSet (n p : ℕ) : kpSet n p ⊆ jpSet n p :=
  fun _ h ↦ ⟨regOCTSet_subset_regORCTSet n h.1, h.2⟩
theorem kpStarSet_subset_jpSet (n p : ℕ) : kpStarSet n p ⊆ jpSet n p := fun _ h ↦ h.1
theorem epSet_subset_kpSet (n p : ℕ) : epSet n p ⊆ kpSet n p :=
  fun _ h ↦ ⟨idempOCTSet_subset_regOCTSet n (idempORCTSet_eq_idempOCTSet n ▸ h.1), h.2⟩

/-- Shift-form characterization of `K_p` for `1 ≤ p ≤ n`. -/
theorem mem_kpSet_iff_exists_shiftOP {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n)
    {α : (Function.End (Fin n))ᵐᵒᵖ} :
    α ∈ kpSet n p ↔ ∃ a b : ℕ, ∃ _ : a + p ≤ n, ∃ hb : b + p ≤ n, α = shiftOP p a b hp hb := by
  refine ⟨fun hα ↦ ?_, fun ⟨a, b, hap, hbn, h⟩ ↦ h ▸
      ⟨shiftOP_mem_regOCTSet p a b hp hbn, mapRank_shiftOP p a b hp hap hbn⟩⟩
  obtain ⟨q, a, b, hq, haq, hbq, rfl⟩ := (mem_regOCTSet_iff_exists_shiftOP (hp.trans hpn)).mp hα.1
  have hqp : q = p := by simpa only [mapRank_shiftOP q a b hq haq hbq] using hα.2
  subst hqp; exact ⟨a, b, haq, hbq, rfl⟩

private lemma not_antitone_shiftOP {n q a b : ℕ} (hq : 2 ≤ q) (haq : a + q ≤ n)
    (hbq : b + q ≤ n) : ¬ Antitone (shiftOP q a b (by omega) hbq).unop := by
  intro hanti
  have hlt : (⟨a, by omega⟩ : Fin n) ≤ ⟨a + 1, by omega⟩ := Fin.mk_le_mk.mpr (by omega)
  have hm := monotone_shiftOPFun q a b (by omega) hbq hlt
  have ha' := hanti hlt; rw [unop_shiftOP] at ha'
  have heq := congrArg Fin.val (le_antisymm hm ha')
  simp only [val_shiftOPFun_apply] at heq; omega

/-- Shift-form characterization of `K_p^*` for `1 ≤ p ≤ n`. -/
theorem mem_kpStarSet_iff_exists_shiftOR {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n)
    {α : (Function.End (Fin n))ᵐᵒᵖ} :
    α ∈ kpStarSet n p ↔
      ∃ a b : ℕ, ∃ _ : a + p ≤ n, ∃ hb : b + p ≤ n, α = shiftOR p a b hp hb := by
  refine ⟨fun hα ↦ ?_, fun ⟨a, b, hap, hbn, h⟩ ↦ h ▸
      ⟨⟨shiftOR_mem_regORCTSet p a b hp hbn, mapRank_shiftOR p a b hp hap hbn⟩,
        by rw [unop_shiftOR]; exact antitone_shiftORFun p a b hp hbn⟩⟩
  obtain ⟨⟨hreg, hrank⟩, hanti⟩ := mem_kpStarSet_iff.mp hα
  obtain ⟨q, a, b, hq, haq, hbq, rfl | rfl⟩ :=
    (mem_regORCTSet_iff_exists_shift (hp.trans hpn)).mp hreg
  · have hqp : q = p := by simpa only [mapRank_shiftOP q a b hq haq hbq] using hrank
    by_cases hq1 : q = 1
    · have hp1 : p = 1 := hqp.symm.trans hq1
      subst hp1 hq1
      refine ⟨a, b, haq, hbq, MulOpposite.unop_injective ?_⟩
      rw [shiftOP_one_eq_const a b hbq, shiftOR_one_eq_const a b hbq]
    · exact False.elim (not_antitone_shiftOP (by omega) haq hbq hanti)
  · have hqp : q = p := by simpa only [mapRank_shiftOR q a b hq haq hbq] using hrank
    subst hqp; exact ⟨a, b, haq, hbq, rfl⟩

/-- Shift-form characterization of `E_p` for `1 ≤ p ≤ n`. -/
theorem mem_epSet_iff_exists_shiftOP {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n)
    {α : (Function.End (Fin n))ᵐᵒᵖ} :
    α ∈ epSet n p ↔ ∃ a : ℕ, ∃ ha : a + p ≤ n, α = shiftOP p a a hp ha := by
  refine ⟨fun hα ↦ ?_, fun ⟨a, ha, h⟩ ↦ h ▸
      ⟨idempORCTSet_eq_idempOCTSet n ▸ shiftOP_self_mem_idempOCTSet p a hp ha,
        mapRank_shiftOP p a a hp ha ha⟩⟩
  obtain ⟨q, a, hq, haq, rfl⟩ := (mem_idempORCTSet_iff_exists_shiftOP (hp.trans hpn)).mp hα.1
  have hqp : q = p := by simpa only [mapRank_shiftOP q a a hq haq haq] using hα.2
  subst hqp; exact ⟨a, haq, rfl⟩

/-- Decomposition `J_p = K_p ∪ K_p^*`. -/
theorem jpSet_eq_kpSet_union_kpStarSet (n p : ℕ) :
    jpSet n p = kpSet n p ∪ kpStarSet n p := by
  ext α
  refine ⟨fun ⟨hreg, hrank⟩ ↦ ?_, fun h ↦ h.elim (kpSet_subset_jpSet n p ·)
      (kpStarSet_subset_jpSet n p ·)⟩
  rcases isOrderPresOrRev_iff.mp
      (mem_orctSubsemigroup_iff.mp (regORCTSet_subset_orctSubsemigroup n hreg)).2 with hm | ha
  · exact Or.inl ⟨mem_regOCTSet_of_mem_regORCTSet_of_monotone hreg hm, hrank⟩
  · exact Or.inr ⟨⟨hreg, hrank⟩, ha⟩

/-- For `2 ≤ p`, `K_p` and `K_p^*` are disjoint. -/
theorem disjoint_kpSet_kpStarSet {n p : ℕ} (hp : 2 ≤ p) : Disjoint (kpSet n p) (kpStarSet n p) := by
  refine Set.disjoint_left.mpr fun α h1 h2 ↦ ?_
  obtain ⟨h1_reg, hrank⟩ := mem_kpSet_iff.mp h1
  obtain ⟨_, hanti⟩ := mem_kpStarSet_iff.mp h2
  have hm : Monotone α.unop :=
    (mem_octSubsemigroup_iff.mp (regOCTSet_subset_octSubsemigroup n h1_reg)).2
  have hconst := monotone_and_antitone_const hm hanti
  have hcard : mapRank α ≤ 1 := by
    rw [mapRank_def]
    refine Finset.card_le_one.mpr fun u hu v hv ↦ ?_
    obtain ⟨x, rfl⟩ := mem_imgFinset_iff.mp hu; obtain ⟨y, rfl⟩ := mem_imgFinset_iff.mp hv
    exact hconst x y
  omega

/-- At rank `1`, `K_1` and `K_1^*` coincide. -/
theorem kpSet_one_eq_kpStarSet_one (n : ℕ) : kpSet n 1 = kpStarSet n 1 := by
  ext α
  refine ⟨fun ⟨hreg, hrank⟩ ↦ ?_, fun ⟨⟨hreg, hrank⟩, _⟩ ↦ ?_⟩
  · obtain ⟨c, hc⟩ := mapRank_eq_one_iff.mp hrank
    exact ⟨⟨regOCTSet_subset_regORCTSet n hreg, hrank⟩, fun _ _ _ ↦ by rw [hc]⟩
  · obtain ⟨c, hc⟩ := mapRank_eq_one_iff.mp hrank
    exact ⟨mem_regOCTSet_of_mem_regORCTSet_of_monotone hreg (fun _ _ _ ↦ by rw [hc]), hrank⟩

theorem etaMap_mem_kpSet {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) : etaMap hp hpn ∈ kpSet n p :=
  ⟨etaMap_mem_regOCTSet hp hpn, mapRank_etaMap hp hpn⟩
theorem deltaMap_mem_kpSet {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) : deltaMap hp hpn ∈ kpSet n p :=
  ⟨deltaMap_mem_regOCTSet hp hpn, mapRank_deltaMap hp hpn⟩
theorem tauMap_mem_kpSet {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) : tauMap hp hpn ∈ kpSet n p :=
  ⟨tauMap_mem_regOCTSet hp hpn, mapRank_tauMap hp hpn⟩
theorem deltaMap_mem_epSet {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) : deltaMap hp hpn ∈ epSet n p :=
  (mem_epSet_iff_exists_shiftOP hp hpn).mpr ⟨0, by omega, deltaMap_def hp hpn⟩
theorem etaStarMap_mem_kpStarSet {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) :
    etaStarMap hp hpn ∈ kpStarSet n p :=
  (mem_kpStarSet_iff_exists_shiftOR hp hpn).mpr
    ⟨n - p, 0, by omega, by omega, etaStarMap_def hp hpn⟩
theorem deltaStarMap_mem_kpStarSet {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) :
    deltaStarMap hp hpn ∈ kpStarSet n p :=
  (mem_kpStarSet_iff_exists_shiftOR hp hpn).mpr
    ⟨0, 0, by omega, by omega, deltaStarMap_def hp hpn⟩
theorem tauStarMap_mem_kpStarSet {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n) :
    tauStarMap hp hpn ∈ kpStarSet n p :=
  (mem_kpStarSet_iff_exists_shiftOR hp hpn).mpr
    ⟨0, n - p, by omega, by omega, tauStarMap_def hp hpn⟩

/-- Every element of `K_p` ($1 \le p \le n$) admits a convex, admissible kernel transversal on
which `α` acts isometrically (`main.tex` line 120). -/
theorem exists_admissible_convex_transversal_of_mem_kpSet {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n)
    {α : (Function.End (Fin n))ᵐᵒᵖ} (hα : α ∈ kpSet n p) :
    ∃ T : Finset (Fin n), IsConvexTransversal α T ∧ IsAdmissibleTransversal α T ∧
      (∀ i j : Fin (imgFinset α).card, ∀ x ∈ T, ∀ y ∈ T,
        α.unop x = (imgFinset α).orderEmbOfFin rfl i →
        α.unop y = (imgFinset α).orderEmbOfFin rfl j →
        Nat.dist x y = Nat.dist i j) := by
  obtain ⟨a, b, hap, hbn, rfl⟩ := (mem_kpSet_iff_exists_shiftOP hp hpn).mp hα
  exact ⟨Finset.Icc ⟨a, by omega⟩ ⟨a + p - 1, by omega⟩,
    isConvexTransversal_shiftOP hp hap hbn, isAdmissibleTransversal_shiftOP hp hap hbn,
    fun i j x hx y hy hxi hyj ↦
      isAdmissibleTransversal_shiftOP_isometry hp hap hbn i j hx hy hxi hyj⟩

/-- Every element of `K_p^*` ($1 \le p \le n$) admits a convex, admissible kernel transversal on
which `α` acts isometrically (`main.tex` line 120). -/
theorem exists_admissible_convex_transversal_of_mem_kpStarSet {n p : ℕ} (hp : 1 ≤ p) (hpn : p ≤ n)
    {α : (Function.End (Fin n))ᵐᵒᵖ} (hα : α ∈ kpStarSet n p) :
    ∃ T : Finset (Fin n), IsConvexTransversal α T ∧ IsAdmissibleTransversal α T ∧
      (∀ i j : Fin (imgFinset α).card, ∀ x ∈ T, ∀ y ∈ T,
        α.unop x = (imgFinset α).orderEmbOfFin rfl i →
        α.unop y = (imgFinset α).orderEmbOfFin rfl j →
        Nat.dist x y = Nat.dist i j) := by
  obtain ⟨a, b, hap, hbn, rfl⟩ := (mem_kpStarSet_iff_exists_shiftOR hp hpn).mp hα
  exact ⟨Finset.Icc ⟨a, by omega⟩ ⟨a + p - 1, by omega⟩,
    isConvexTransversal_shiftOR hp hap hbn, isAdmissibleTransversal_shiftOR hp hap hbn,
    fun i j x hx y hy hxi hyj ↦
      isAdmissibleTransversal_shiftOR_isometry hp hap hbn i j hx hy hxi hyj⟩

end RankLayerSets

end Papers.arxiv_2205_00438
