module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yasmine Fittouhi, Anthony Joseph, "The
   composition tableau and reconstruction of the canonical Weierstrass section for parabolic
   adjoint action in type A", arXiv:2211.06851, https://arxiv.org/abs/2211.06851, DOI:
   https://doi.org/10.1016/j.jalgebra.2023.04.030. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2211_06851.PrefixStabilisation

/-!
# Window Calculus for $1$-Lines and $\ast$-Lines Between Neighbouring Columns

Formalizes the window predicates $R^t[C_p, C_q]$ between neighbouring columns, the uniqueness and
endpoint characterizations for $1$-lines and $\ast$-lines inside windows, and the column-staircase
and adjacent-staircase line descriptions.

## Main declarations and source correspondence (`main.tex`)

- §5.5 (L840–903): `InWindowClosed`, `InWindowOpen`, `InWindowLeftClosed`, `InWindowRightClosed`,
  `neighbourStarIdx`, `existsUnique_left_oneLine_inWindowOpen` (Corollary 5.5.1),
  `starSource_inWindowLeftClosed` and `right_oneLine_inWindowLeftClosed` (Corollary 5.5.2),
  `existsUnique_left_line_from_rightNeighbour` (Corollary 5.5.3).
- §5.6 (L904–949): `left_starLine_inWindowClosed` and `left_starLine_inWindowRightClosed`
  (Corollary 5.6.1), `oneLine_from_staircaseLeftBox`, `starLine_from_staircaseLeftBox_iff`, and
  `exists_right_starLine_iff_staircaseLeftBox` (Lemma 5.6.2),
  `adjacent_column_staircases_lines` (§5.6.3).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2211_06851

open LieAlgebra.SpecialLinear (IsNeighbouringBlock isNeighbouringBlock_def)

/-! ### Section 1: Window Predicates and $1$-Lines Between Neighbouring Columns -/

section WindowOneLines
variable {n : ℕ}

/-- Boxes in the closed window $R^t[C_p, C_q]$ of height $t = c_p$ between columns $p$ and $q$. -/
def InWindowClosed (c : Composition n) (p q : Fin c.length) (b : Fin n) : Prop :=
  p ≤ colOf c b ∧ colOf c b ≤ q ∧ rowOf c b < c.blocksFun p
/-- Decidability of `InWindowClosed`. -/
instance instDecidableInWindowClosed (c : Composition n) (p q : Fin c.length) (b : Fin n) :
    Decidable (InWindowClosed c p q b) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))
@[simp] lemma inWindowClosed_iff (c : Composition n) (p q : Fin c.length) (b : Fin n) :
    InWindowClosed c p q b ↔ p ≤ colOf c b ∧ colOf c b ≤ q ∧ rowOf c b < c.blocksFun p := Iff.rfl

/-- Boxes in the open window $R^t]C_p, C_q[$ strictly between columns $p$ and $q$. -/
def InWindowOpen (c : Composition n) (p q : Fin c.length) (b : Fin n) : Prop :=
  p < colOf c b ∧ colOf c b < q ∧ rowOf c b < c.blocksFun p
/-- Decidability of `InWindowOpen`. -/
instance instDecidableInWindowOpen (c : Composition n) (p q : Fin c.length) (b : Fin n) :
    Decidable (InWindowOpen c p q b) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))
@[simp] lemma inWindowOpen_iff (c : Composition n) (p q : Fin c.length) (b : Fin n) :
    InWindowOpen c p q b ↔ p < colOf c b ∧ colOf c b < q ∧ rowOf c b < c.blocksFun p := Iff.rfl

/-- Boxes in the half-open window $R^t[C_p, C_q[$ containing column $p$ and excluding $q$. -/
def InWindowLeftClosed (c : Composition n) (p q : Fin c.length) (b : Fin n) : Prop :=
  p ≤ colOf c b ∧ colOf c b < q ∧ rowOf c b < c.blocksFun p
/-- Decidability of `InWindowLeftClosed`. -/
instance instDecidableInWindowLeftClosed (c : Composition n) (p q : Fin c.length) (b : Fin n) :
    Decidable (InWindowLeftClosed c p q b) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))
@[simp] lemma inWindowLeftClosed_iff (c : Composition n) (p q : Fin c.length) (b : Fin n) :
    InWindowLeftClosed c p q b ↔
      p ≤ colOf c b ∧ colOf c b < q ∧ rowOf c b < c.blocksFun p := Iff.rfl

/-- Boxes in the half-open window $R^t]C_p, C_q]$ excluding column $p$ and containing $q$. -/
def InWindowRightClosed (c : Composition n) (p q : Fin c.length) (b : Fin n) : Prop :=
  p < colOf c b ∧ colOf c b ≤ q ∧ rowOf c b < c.blocksFun p
/-- Decidability of `InWindowRightClosed`. -/
instance instDecidableInWindowRightClosed (c : Composition n) (p q : Fin c.length) (b : Fin n) :
    Decidable (InWindowRightClosed c p q b) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))
@[simp] lemma inWindowRightClosed_iff (c : Composition n) (p q : Fin c.length) (b : Fin n) :
    InWindowRightClosed c p q b ↔
      p < colOf c b ∧ colOf c b ≤ q ∧ rowOf c b < c.blocksFun p := Iff.rfl

/-- The $\ast$-line index attached to the right column of a neighbouring block pair `(p, q)`. -/
def neighbourStarIdx (c : Composition n) {p q : Fin c.length}
    (hpq : IsNeighbouringBlock c p q) : StarIdx c :=
  ⟨q, ⟨p, ((isNeighbouringBlock_def c p q).mp hpq).1, ((isNeighbouringBlock_def c p q).mp hpq).2.1⟩⟩
@[simp] lemma neighbourStarIdx_val (c : Composition n) {p q : Fin c.length}
    (hpq : IsNeighbouringBlock c p q) : (neighbourStarIdx c hpq).1 = q := rfl

private lemma starLine_at_col_iff (c : Composition n) {a b : Fin n} (hb : 0 < (colOf c b).val) :
    starLine c a b ↔ HasLeftNeighbour c (colOf c b) ∧ rowOf c b + 1 = c.blocksFun (colOf c b) ∧
      compTableauInf c ⟨(colOf c b).val - 1, by omega⟩ (rowOf c b) = some a := by
  have hpos := c.one_le_blocksFun (colOf c b); refine ⟨fun hs ↦ ?_, fun ⟨hln, hr, ha⟩ ↦ ?_⟩
  · rcases (starLine_iff c a b).mp hs with ⟨s, rfl, htb⟩
    have hs_eq : s.1 = colOf c b := by rw [← colOf_starTarget c s, htb]
    have hsrc := compTableauInf_prev_starSource c s; have := starIdxPos c s
    have hprev : (⟨s.1.val - 1, by omega⟩ : Fin c.length) = ⟨(colOf c b).val - 1, by omega⟩ :=
      Fin.ext (by dsimp only; rw [hs_eq])
    have hrow : rowOf c b + 1 = c.blocksFun (colOf c b) := by
      have := rowOf_starTarget c s; rw [htb, hs_eq] at this; omega
    rw [hprev, hs_eq, show c.blocksFun (colOf c b) - 1 = rowOf c b by omega] at hsrc
    exact ⟨hs_eq ▸ s.2, hrow, hsrc⟩
  · let s : StarIdx c := ⟨colOf c b, hln⟩; have hsrc := compTableauInf_prev_starSource c s
    rw [show c.blocksFun (colOf c b) - 1 = rowOf c b by omega] at hsrc
    exact ⟨s, Option.some.inj (hsrc.symm.trans ha), eq_of_colOf_eq_of_rowOf_eq c
      (colOf_starTarget c s) (by rw [rowOf_starTarget]; dsimp [s]; omega)⟩

private lemma oneLine_at_col_cases (c : Composition n) (a b : Fin n) (hb : 0 < (colOf c b).val) :
    let prev : Fin c.length := ⟨(colOf c b).val - 1, by omega⟩
    (rowOf c b + 1 < c.blocksFun (colOf c b) →
      (oneLine c a b ↔ compTableauInf c prev (rowOf c b) = some a)) ∧
    (rowOf c b + 1 = c.blocksFun (colOf c b) → ¬ HasLeftNeighbour c (colOf c b) →
      (oneLine c a b ↔ compTableauInf c prev (rowOf c b) = some a)) ∧
    (rowOf c b + 1 = c.blocksFun (colOf c b) → HasLeftNeighbour c (colOf c b) →
      (oneLine c a b ↔ compTableauInf c prev (rowOf c b + 1) = some a)) := by
  intro prev
  have hcb : colOf c b = ⟨prev.val + 1, by dsimp [prev]; omega⟩ :=
    Fin.ext (by change (colOf c b).val = (colOf c b).val - 1 + 1; omega)
  have hne_iff : (∀ s', compTableauInf c prev (rowOf c b) = some s' →
      compTableauInf c (colOf c b) (rowOf c b + 1) ≠ some s') →
      (oneLine c a b ↔ compTableauInf c prev (rowOf c b) = some a) := fun hne ↦ by
    rw [oneLine_to_iff_cases]
    exact ⟨fun ⟨_, hc⟩ ↦ hc.elim And.left fun ⟨s', _, hs'', _⟩ ↦ absurd hs'' (hne s' ‹_›),
      fun ha ↦ ⟨hb, Or.inl ⟨ha, hne a ha⟩⟩⟩
  refine ⟨fun hlt ↦ hne_iff fun s' hs' hc ↦ ?_, fun heq hnln ↦ hne_iff fun s' hs' hc ↦ ?_,
    fun heq hln ↦ ?_⟩
  · rw [compTableauInf_subtableau c (colOf c b) hlt, boxAt_of_lt _ _ hlt] at hc
    have h1 : (colOf c s').val ≤ prev.val := (compTableauInf_mem_implies_colOf_le c hs').1
    have h2 := congrArg (fun x ↦ (colOf c x).val) (Option.some.inj hc)
    rw [colOf_embedding] at h2; dsimp [prev] at h1; omega
  · have hnln' : ¬ HasLeftNeighbour c ⟨prev.val + 1, by dsimp [prev]; omega⟩ := hcb ▸ hnln
    have hblk : c.blocksFun ⟨prev.val + 1, by dsimp [prev]; omega⟩ = rowOf c b + 1 :=
      (congrArg c.blocksFun hcb.symm).trans heq.symm
    rw [hcb, ← hblk, compTableauInf_succ_col] at hc
    simp only [lt_irrefl, hnln', ↓reduceIte, hblk] at hc
    have := compTableauInf_col_injective c prev hs' hc; omega
  · rw [oneLine_to_iff_cases]
    have hln' : HasLeftNeighbour c ⟨prev.val + 1, by dsimp [prev]; omega⟩ := hcb ▸ hln
    have hblk : c.blocksFun ⟨prev.val + 1, by dsimp [prev]; omega⟩ = rowOf c b + 1 :=
      (congrArg c.blocksFun hcb.symm).trans heq.symm
    have hlast : compTableauInf c (colOf c b) (rowOf c b + 1) =
        compTableauInf c prev (rowOf c b) := by
      rw [hcb, ← hblk, compTableauInf_succ_col]
      simp only [lt_irrefl, hln', ↓reduceIte, hblk, Nat.add_sub_cancel]
    obtain ⟨i, hilt, hbi⟩ := hln
    have hle : c.blocksFun (colOf c b) ≤ prefixMaxHeight c prev.val :=
      hbi ▸ blocksFun_le_prefixMaxHeight c (by
        have : i.val < (colOf c b).val := hilt; dsimp [prev]; omega)
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp
      (compTableauInf_isSome_of_lt_prefixMaxHeight c prev (by omega : rowOf c b < _))
    exact ⟨fun ⟨_, hc⟩ ↦ hc.elim (fun ⟨h1, hne⟩ ↦ absurd h1 (hlast ▸ hne))
      (fun ⟨_, _, _, ha⟩ ↦ ha), fun ha ↦ ⟨hb, Or.inr ⟨u, hu, hlast ▸ hu, ha⟩⟩⟩

private lemma compTableauInf_prev_neighbourStarIdx (c : Composition n) {p q : Fin c.length}
    (hpq : IsNeighbouringBlock c p q) :
    compTableauInf c ⟨q.val - 1, by have := starIdxPos c (neighbourStarIdx c hpq); omega⟩
      (c.blocksFun p - 1) = some (starSource c (neighbourStarIdx c hpq)) := by
  simpa only [neighbourStarIdx_val, ((isNeighbouringBlock_def c p q).mp hpq).2.1] using
    compTableauInf_prev_starSource c (neighbourStarIdx c hpq)

private lemma compTableauInf_row_ge_of_colOf_lt (c : Composition n) {p j : Fin c.length}
    {r : ℕ} {a : Fin n} (hjr : compTableauInf c j r = some a) (hap : colOf c a < p) (hpj : p ≤ j) :
    c.blocksFun p ≤ r := by
  obtain ⟨r', _, hr'le, hr'⟩ := compTableauInf_mem_between c hjr (le_of_lt hap) hpj
  by_contra hlt; push Not at hlt
  rw [compTableauInf_subtableau c p (lt_of_le_of_lt hr'le hlt), boxAt_eq_some_iff] at hr'
  exact absurd (hr'.1 ▸ hap) (lt_irrefl _)

private lemma compTableauInf_mem_inWindowLeftClosed (c : Composition n) {p q prev : Fin c.length}
    {r : ℕ} {a : Fin n} (hp_le : p ≤ prev) (hprev_lt : prev < q) (hr : r < c.blocksFun p)
    (htab : compTableauInf c prev r = some a) : InWindowLeftClosed c p q a :=
  have hm := compTableauInf_mem_implies_colOf_le c htab
  ⟨by_contra fun hlt ↦ absurd (compTableauInf_row_ge_of_colOf_lt c htab (not_le.mp hlt) hp_le)
    (not_le.mpr hr), lt_of_le_of_lt hm.1 hprev_lt, lt_of_le_of_lt hm.2 hr⟩

/-- An entry in `InWindowLeftClosed c p q` stays strictly above row `c.blocksFun p` in all
columns strictly before `q` of `compTableauInf`. -/
lemma compTableauInf_row_lt_of_inWindowLeftClosed (c : Composition n)
    {p q : Fin c.length} (hpq : IsNeighbouringBlock c p q) {a : Fin n}
    (ha : InWindowLeftClosed c p q a) {j : Fin c.length} {r : ℕ}
    (hjr : compTableauInf c j r = some a) (hjq : j < q) : r < c.blocksFun p := by
  obtain ⟨d, hd⟩ : ∃ d, j.val = (colOf c a).val + d :=
    Nat.exists_eq_add_of_le (compTableauInf_mem_implies_colOf_le c hjr).1
  induction d generalizing j r with
  | zero => exact (compTableauInf_col_injective c (colOf c a) (Fin.ext (by omega) ▸ hjr)
      (compTableauInf_colOf_rowOf c a)) ▸ ha.2.2
  | succ d ih =>
    have hj_eq : j = ⟨(colOf c a).val + d + 1, by omega⟩ := Fin.ext (by omega)
    let jp : Fin c.length := ⟨(colOf c a).val + d, by omega⟩
    have hplt : jp < j := Fin.lt_def.mpr (by dsimp [jp]; omega)
    obtain ⟨r', _, _, hr'⟩ := compTableauInf_mem_between c hjr
      (Fin.le_def.mpr (by dsimp [jp]; omega)) (le_of_lt hplt)
    have hr'_lt := ih hr' (lt_trans hplt hjq) rfl
    rcases compTableauInf_step_row c (j := jp) (by dsimp [jp]; omega) hr' (hj_eq ▸ hjr) with
      ⟨_, _⟩ | ⟨_, hblk, _⟩
    · omega
    · have := ((isNeighbouringBlock_def c p q).mp hpq).2.2 j
        (lt_of_le_of_lt ha.1 (Fin.lt_def.mpr (by omega))) hjq
      rw [← hj_eq] at hblk; omega

/-- The source of the $\ast$-line attached to `(p, q)` lies in `InWindowLeftClosed c p q`. -/
theorem starSource_inWindowLeftClosed (c : Composition n) {p q : Fin c.length}
    (hpq : IsNeighbouringBlock c p q) :
    InWindowLeftClosed c p q (starSource c (neighbourStarIdx c hpq)) := by
  have hpq' := (isNeighbouringBlock_def c p q).mp hpq
  have hpos := starIdxPos c (neighbourStarIdx c hpq)
  exact compTableauInf_mem_inWindowLeftClosed c
    (Fin.le_def.mpr (by dsimp only; have : p.val < q.val := hpq'.1; omega))
    (Fin.lt_def.mpr (by dsimp only; omega)) (Nat.sub_lt (c.one_le_blocksFun p) zero_lt_one)
    (compTableauInf_prev_neighbourStarIdx c hpq)

/-- Every box in $R^t]C_p, C_q[$ has a unique left-going $1$-line originating in $R^t[C_p, C_q[$. -/
theorem existsUnique_left_oneLine_inWindowOpen (c : Composition n) {p q : Fin c.length}
    (hpq : IsNeighbouringBlock c p q) {b : Fin n} (hb : InWindowOpen c p q b) :
    (∃! a : Fin n, oneLine c a b) ∧ ∀ a : Fin n, oneLine c a b → InWindowLeftClosed c p q a := by
  have hbp : 0 < (colOf c b).val := lt_of_le_of_lt (Nat.zero_le _) hb.1
  let prev : Fin c.length := ⟨(colOf c b).val - 1, by omega⟩
  have hp_le : p ≤ prev :=
    Fin.le_def.mpr (by dsimp [prev]; have : p.val < (colOf c b).val := hb.1; omega)
  have hprev_lt : prev < q := lt_trans (Fin.lt_def.mpr (by dsimp [prev]; omega)) hb.2.1
  have hfin : ∀ {r : ℕ}, r < c.blocksFun p →
      (∀ a, oneLine c a b ↔ compTableauInf c prev r = some a) →
      (∃! a, oneLine c a b) ∧ ∀ a, oneLine c a b → InWindowLeftClosed c p q a := by
    intro r hr hiff
    obtain ⟨a₀, ha₀⟩ := Option.isSome_iff_exists.mp (compTableauInf_isSome_of_lt_prefixMaxHeight c
      prev (lt_of_lt_of_le hr (blocksFun_le_prefixMaxHeight c hp_le)))
    exact ⟨⟨a₀, (hiff a₀).mpr ha₀, fun _ ha ↦ oneLine_inj_left c ha ((hiff a₀).mpr ha₀)⟩,
      fun a ha ↦ compTableauInf_mem_inWindowLeftClosed c hp_le hprev_lt hr ((hiff a).mp ha)⟩
  rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt (rowOf_lt_blocksFun c b)) with hlt | heq
  · exact hfin hb.2.2 (fun a ↦ (oneLine_at_col_cases c a b hbp).1 hlt)
  · by_cases hln : HasLeftNeighbour c (colOf c b)
    · have := ((isNeighbouringBlock_def c p q).mp hpq).2.2 (colOf c b) hb.1 hb.2.1
      exact hfin (by have := hb.2.2; omega) fun a ↦ (oneLine_at_col_cases c a b hbp).2.2 heq hln
    · exact hfin hb.2.2 (fun a ↦ (oneLine_at_col_cases c a b hbp).2.1 heq hln)

/-- Right-going lines from boxes in $R^t[C_p, C_q[$: non-source boxes have a unique right-going
$1$-line ending in $R^t]C_p, C_q]$, while the source of $\ell_\ast$ meets its target in
$R^t]C_p, C_q]$ and any $1$-line from it lands strictly right of $C_q$. -/
theorem right_oneLine_inWindowLeftClosed (c : Composition n) {p q : Fin c.length}
    (hpq : IsNeighbouringBlock c p q) {a : Fin n} (ha : InWindowLeftClosed c p q a) :
    let s := neighbourStarIdx c hpq
    (a = starSource c s →
      starLine c a (starTarget c s) ∧ InWindowRightClosed c p q (starTarget c s) ∧
      ∀ b : Fin n, oneLine c a b → q < colOf c b) ∧
    (a ≠ starSource c s →
      (∃! b : Fin n, oneLine c a b) ∧
        ∀ b : Fin n, oneLine c a b → InWindowRightClosed c p q b) := by
  intro s; have hpq' := (isNeighbouringBlock_def c p q).mp hpq
  refine ⟨fun heq ↦ ⟨⟨s, heq.symm, rfl⟩, ?_, fun b hb ↦ ?_⟩, fun hne ↦ ?_⟩
  · rw [inWindowRightClosed_iff, colOf_starTarget, rowOf_starTarget, neighbourStarIdx_val,
      ← hpq'.2.1]
    exact ⟨hpq'.1, le_rfl, Nat.sub_lt (c.one_le_blocksFun p) zero_lt_one⟩
  · have h1 := heq ▸ le_finColOf_of_compTableauInf_eq_some (compTableauInf_self_starSource c s)
    obtain ⟨_, hcol, _⟩ := (oneLine_iff_coords c a b).mp hb
    have h2 : (colOf c b).val = (finColOf c a).val + 1 := congrArg Fin.val hcol
    exact Fin.lt_def.mpr (by have : q.val ≤ (finColOf c a).val := h1; omega)
  · have hfc_lt : finColOf c a < q := by
      by_contra hge; push Not at hge; have hqpos := starIdxPos c s
      let prev : Fin c.length := ⟨q.val - 1, by omega⟩
      have hq_eq : q = ⟨prev.val + 1, by dsimp [prev]; omega⟩ :=
        Fin.ext (by change q.val = q.val - 1 + 1; omega)
      obtain ⟨rq, _, _, hrq⟩ := compTableauInf_lt_finColOf c (le_of_lt ha.2.1) hge
      have hplt : prev < q := Fin.lt_def.mpr (by dsimp [prev]; omega)
      obtain ⟨rp, _, _, hrp⟩ := compTableauInf_mem_between c hrq
        (Fin.le_def.mpr (by dsimp [prev]; have : (colOf c a).val < q.val := ha.2.1; omega))
        (le_of_lt hplt)
      have hrp_lt := compTableauInf_row_lt_of_inWindowLeftClosed c hpq ha hrp hplt
      rcases compTableauInf_step_row c (j := prev) (by dsimp [prev]; omega) hrp (hq_eq ▸ hrq) with
        ⟨_, hblk, _⟩ | ⟨_, hblk, _⟩
      · rw [← hq_eq, ← hpq'.2.1] at hblk; omega
      · rw [← hq_eq, ← hpq'.2.1] at hblk; rw [show rp = c.blocksFun p - 1 by omega] at hrp
        exact hne (Option.some.inj (hrp.symm.trans (compTableauInf_prev_neighbourStarIdx c hpq)))
    have hfc_succ : (finColOf c a).val + 1 < c.length := by
      have : (finColOf c a).val < q.val := hfc_lt; have := q.isLt; omega
    refine ⟨existsUnique_oneLine_of_finColOf_add_one_lt c hfc_succ, fun b hb ↦ ?_⟩
    obtain ⟨_, hcol, hrow⟩ := (oneLine_iff_coords c a b).mp hb
    have hfr_lt := compTableauInf_row_lt_of_inWindowLeftClosed c hpq ha
      (compTableauInf_finColOf_finRowOf c a) hfc_lt
    exact ⟨hcol ▸ lt_of_le_of_lt (le_trans ha.1 (colOf_le_finColOf c a)) (Fin.lt_def.mpr (by simp)),
      hcol ▸ Fin.le_def.mpr (by dsimp only; have : (finColOf c a).val < q.val := hfc_lt; omega),
      by rcases hrow with ⟨_, h⟩ | ⟨_, h⟩ <;> omega⟩

/-- Every box in $C_q$ has a unique left-going line from $R^t[C_p, C_q[$: a $1$-line above the
bottom row of $C_q$ and $\ell_\ast$ at the bottom row of $C_q$. -/
theorem existsUnique_left_line_from_rightNeighbour (c : Composition n) {p q : Fin c.length}
    (hpq : IsNeighbouringBlock c p q) (r : Fin (c.blocksFun q)) :
    let b := c.embedding q r
    let s := neighbourStarIdx c hpq
    (r.val + 1 < c.blocksFun q →
      (∃! a : Fin n, InWindowLeftClosed c p q a ∧ (oneLine c a b ∨ starLine c a b)) ∧
      ∀ a : Fin n, InWindowLeftClosed c p q a → (oneLine c a b ∨ starLine c a b) →
        oneLine c a b ∧ ¬ starLine c a b) ∧
    (r.val + 1 = c.blocksFun q →
      b = starTarget c s ∧
      (∃! a : Fin n, InWindowLeftClosed c p q a ∧ (oneLine c a b ∨ starLine c a b)) ∧
      ∀ a : Fin n, InWindowLeftClosed c p q a → (oneLine c a b ∨ starLine c a b) →
        a = starSource c s ∧ starLine c a b ∧ ¬ oneLine c a b) := by
  intro b s; have hpq' := (isNeighbouringBlock_def c p q).mp hpq
  have hcolb : colOf c b = q := colOf_embedding c q r
  have hrowb : rowOf c b = r.val := rowOf_embedding c q r
  have hqpos : 0 < (colOf c b).val := hcolb ▸ starIdxPos c s
  let prev : Fin c.length := ⟨q.val - 1, by have := starIdxPos c s; omega⟩
  have hprev_eq : (⟨(colOf c b).val - 1, by omega⟩ : Fin c.length) = prev :=
    Fin.ext (by dsimp [prev]; rw [hcolb])
  have hp_le : p ≤ prev := Fin.le_def.mpr (by dsimp [prev]; have : p.val < q.val := hpq'.1; omega)
  have hprev_lt : prev < q := Fin.lt_def.mpr (by dsimp [prev]; have := starIdxPos c s; omega)
  refine ⟨fun hr_lt ↦ ?_, fun hr_eq ↦ ?_⟩
  · have hno_star : ∀ a, ¬ starLine c a b := fun a hs ↦ by
      have := ((starLine_at_col_iff c hqpos).mp hs).2.1; rw [hcolb, hrowb] at this; omega
    have hone : ∀ a, oneLine c a b ↔ compTableauInf c prev r.val = some a := fun a ↦ by
      have h := (oneLine_at_col_cases c a b hqpos).1 (by rw [hcolb, hrowb]; exact hr_lt)
      rwa [hprev_eq, hrowb] at h
    have hr_lt_p : r.val < c.blocksFun p := by have := r.isLt; omega
    obtain ⟨a₀, ha₀⟩ := Option.isSome_iff_exists.mp (compTableauInf_isSome_of_lt_prefixMaxHeight c
      prev (lt_of_lt_of_le hr_lt_p (blocksFun_le_prefixMaxHeight c hp_le)))
    exact ⟨⟨a₀, ⟨compTableauInf_mem_inWindowLeftClosed c hp_le hprev_lt hr_lt_p ha₀,
        Or.inl ((hone a₀).mpr ha₀)⟩, fun a ⟨_, hl⟩ ↦
        oneLine_inj_left c (hl.resolve_right (hno_star a)) ((hone a₀).mpr ha₀)⟩,
      fun a _ hl ↦ ⟨hl.resolve_right (hno_star a), hno_star a⟩⟩
  · have hb_eq : b = starTarget c s := eq_of_colOf_eq_of_rowOf_eq c
      (hcolb.trans (colOf_starTarget c s).symm)
      (by rw [hrowb, rowOf_starTarget, neighbourStarIdx_val]; omega)
    have hstar : starLine c (starSource c s) b := ⟨s, rfl, hb_eq.symm⟩
    have hno_one : ∀ a, InWindowLeftClosed c p q a → ¬ oneLine c a b := fun a ha h1 ↦ by
      have hiff := (oneLine_at_col_cases c a b hqpos).2.2 (by rw [hcolb, hrowb]; exact hr_eq)
        (hcolb ▸ s.2)
      rw [hprev_eq, hrowb, hr_eq, ← hpq'.2.1] at hiff
      exact absurd (compTableauInf_row_lt_of_inWindowLeftClosed c hpq ha (hiff.mp h1) hprev_lt)
        (lt_irrefl _)
    refine ⟨hb_eq, ⟨starSource c s, ⟨starSource_inWindowLeftClosed c hpq, Or.inr hstar⟩,
      fun a ⟨ha, hl⟩ ↦ starLine_injective_source c (hl.resolve_left (hno_one a ha)) hstar⟩,
      fun a ha hl ↦ ?_⟩
    have hst := hl.resolve_left (hno_one a ha)
    exact ⟨starLine_injective_source c hst hstar, hst, hno_one a ha⟩

end WindowOneLines

/-! ### Section 2: $\ast$-Lines, Column Staircases, and Adjacent Staircases -/

section StarLinesStaircases
variable {n : ℕ}

/-- Every box in a neighbouring-column window $R^t[C_p, C_q]$ has at most one left-going
$\ast$-line, which exists precisely when it is the bottom box of a column with a left neighbour;
for boxes strictly right of $C_p$, its left endpoint lies in $R^t[C_p, C_q[$. -/
theorem left_starLine_inWindowClosed (c : Composition n) {p q : Fin c.length}
    {b : Fin n} (hb : InWindowClosed c p q b) :
    (∀ a₁ a₂ : Fin n, starLine c a₁ b → starLine c a₂ b → a₁ = a₂) ∧
    ((∃ a : Fin n, starLine c a b) ↔
      rowOf c b + 1 = c.blocksFun (colOf c b) ∧ HasLeftNeighbour c (colOf c b)) ∧
    (p < colOf c b → ∀ a : Fin n, starLine c a b → InWindowLeftClosed c p q a) := by
  refine ⟨fun _ _ h₁ h₂ ↦ starLine_injective_source c h₁ h₂, ⟨fun ⟨a, ha⟩ ↦ ?_, fun ⟨hr, hln⟩ ↦ ?_⟩,
    fun hpb a ha ↦ ?_⟩
  · have h := (starLine_at_col_iff c (lt_of_le_of_lt (Nat.zero_le _) (starLine_col_lt ha))).mp ha
    exact ⟨h.2.1, h.1⟩
  · let s : StarIdx c := ⟨colOf c b, hln⟩
    refine ⟨starSource c s, ⟨s, rfl, eq_of_colOf_eq_of_rowOf_eq c (colOf_starTarget c s) ?_⟩⟩
    rw [rowOf_starTarget]; dsimp [s]; omega
  · have h := (starLine_at_col_iff c (lt_of_le_of_lt (Nat.zero_le _) hpb)).mp ha
    have hp_le : p ≤ (⟨(colOf c b).val - 1, by omega⟩ : Fin c.length) :=
      Fin.le_def.mpr (by dsimp only; have : p.val < (colOf c b).val := hpb; omega)
    have hmem := compTableauInf_mem_implies_colOf_le c h.2.2
    refine ⟨by_contra fun hlt ↦ by
      have := compTableauInf_row_ge_of_colOf_lt c h.2.2 (not_le.mp hlt) hp_le
      have := hb.2.2; omega,
      lt_of_lt_of_le (starLine_col_lt ha) hb.2.1, lt_of_le_of_lt hmem.2 hb.2.2⟩

/-- Left-going $\ast$-lines from boxes in $R^t]C_p, C_q]$ always originate in $R^t[C_p, C_q[$. -/
theorem left_starLine_inWindowRightClosed (c : Composition n) {p q : Fin c.length}
    {b : Fin n} (hb : InWindowRightClosed c p q b) :
    (∀ a₁ a₂ : Fin n, starLine c a₁ b → starLine c a₂ b → a₁ = a₂) ∧
    ((∃ a : Fin n, starLine c a b) ↔
      rowOf c b + 1 = c.blocksFun (colOf c b) ∧ HasLeftNeighbour c (colOf c b)) ∧
    ∀ a : Fin n, starLine c a b → InWindowLeftClosed c p q a :=
  have h := left_starLine_inWindowClosed c ⟨le_of_lt hb.1, hb.2.1, hb.2.2⟩
  ⟨h.1, h.2.1, h.2.2 hb.1⟩

private lemma staircase_no_drop_before_start (c : Composition n) {u d : ℕ}
    {cols : Fin (d - u + 1) → Fin c.length} (hS : IsColumnStaircase c u d cols)
    {m : Fin c.length} (hm₁ : staircaseLeftCol c hS < m)
    (hm₂ : m < cols ⟨0, Nat.zero_lt_succ _⟩) :
    c.blocksFun m ≤ u - 1 ∧ ¬ (c.blocksFun m = u - 1 ∧ HasLeftNeighbour c m) := by
  have hu := hS.1; have hlt := blocksFun_lt_of_between_staircaseLeftCol c hS hm₁ hm₂
  refine ⟨by omega, fun ⟨hblk, hln⟩ ↦ ?_⟩
  let P := Finset.univ.filter fun i : Fin c.length ↦
    staircaseLeftCol c hS < i ∧ i < cols ⟨0, Nat.zero_lt_succ _⟩ ∧
    c.blocksFun i = u - 1 ∧ HasLeftNeighbour c i
  have hne : P.Nonempty := ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm₁, hm₂, hblk, hln⟩⟩
  let i' := P.max' hne; have hi' := (Finset.mem_filter.mp (Finset.max'_mem P hne)).2
  have hi'_blk : c.blocksFun i' = u - 1 := hi'.2.2.1
  have hu2 : 2 ≤ u := by have := c.one_le_blocksFun i'; omega
  refine hS.2.2.2.2.2.1 hu2 ⟨i', hi'.2.1, hi'_blk, hi'.2.2.2, fun j hj₁ hj₂ ↦ ?_⟩
  have hj_lt := blocksFun_lt_of_between_staircaseLeftCol c hS (lt_trans hi'.1 hj₁) hj₂
  by_contra hge; push Not at hge
  exact absurd (Finset.le_max' P j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans hi'.1 hj₁,
    hj₂, by omega, ⟨i', hj₁, by omega⟩⟩)) (not_le.mpr hj₁)

private lemma compTableauInf_propagate_const (c : Composition n) {r : ℕ} {e : Fin n}
    {j₁ j₂ : Fin c.length} (hj : j₁ ≤ j₂) (h₁ : compTableauInf c j₁ r = some e)
    (hstep : ∀ m : Fin c.length, j₁ < m → m ≤ j₂ →
      c.blocksFun m ≤ r ∧ ¬ (c.blocksFun m = r ∧ HasLeftNeighbour c m)) :
    compTableauInf c j₂ r = some e := by
  obtain ⟨k, hk⟩ : ∃ k, j₂.val = j₁.val + k := Nat.exists_eq_add_of_le hj
  induction k generalizing j₂ with
  | zero => exact (Fin.ext (by omega) : j₂ = j₁) ▸ h₁
  | succ k ih =>
    have hj₂ : j₂ = ⟨j₁.val + k + 1, by omega⟩ := Fin.ext (by omega)
    let jp : Fin c.length := ⟨j₁.val + k, by omega⟩
    have hprev := ih (j₂ := jp) (Fin.le_def.mpr (by dsimp [jp]; omega))
      (fun m hm₁ hm₂ ↦ hstep m hm₁ (le_trans hm₂ (Fin.le_def.mpr (by dsimp [jp]; omega)))) rfl
    have hm := hstep j₂ (Fin.lt_def.mpr (by omega)) le_rfl
    rw [hj₂, compTableauInf_succ_col]; rw [hj₂] at hm
    by_cases heq : r = c.blocksFun ⟨j₁.val + k + 1, by omega⟩
    · have hnln : ¬ HasLeftNeighbour c ⟨j₁.val + k + 1, by omega⟩ := fun h ↦ hm.2 ⟨heq.symm, h⟩
      simp only [heq, lt_irrefl, hnln, ↓reduceIte]
      exact (congrArg (compTableauInf c jp) heq.symm).trans hprev
    · simp only [not_lt.mpr hm.1, heq, ↓reduceIte]; exact hprev

private lemma compTableauInf_staircaseLeftBox_before_zero (c : Composition n) {u d : ℕ}
    {cols : Fin (d - u + 1) → Fin c.length} (hS : IsColumnStaircase c u d cols)
    {j : Fin c.length} (hj₁ : staircaseLeftCol c hS ≤ j)
    (hj₂ : j < cols ⟨0, Nat.zero_lt_succ _⟩) :
    compTableauInf c j (u - 1) = some (staircaseLeftBox c hS) := by
  have h0 : compTableauInf c (staircaseLeftCol c hS) (u - 1) = some (staircaseLeftBox c hS) := by
    have hc := staircaseLeftBox_coords c hS; rw [← hc.1, ← hc.2]
    exact compTableauInf_colOf_rowOf c _
  exact compTableauInf_propagate_const c hj₁ h0 fun m hm₁ hm₂ ↦
    staircase_no_drop_before_start c hS hm₁ (lt_of_le_of_lt hm₂ hj₂)

private lemma compTableauInf_staircaseLeftBox_at_step (c : Composition n) {u d : ℕ}
    {cols : Fin (d - u + 1) → Fin c.length} (hS : IsColumnStaircase c u d cols) :
    ∀ k : Fin (d - u + 1),
      compTableauInf c (cols k) (u + k.val) = some (staircaseLeftBox c hS) ∧
      ∃ _ : 0 < (cols k).val,
        compTableauInf c ⟨(cols k).val - 1, by omega⟩ (u + k.val - 1) =
          some (staircaseLeftBox c hS) := by
  have hstep : ∀ (j : Fin c.length) (r : ℕ), c.blocksFun j = r + 1 → HasLeftNeighbour c j →
      compTableauInf c ⟨j.val - 1, by omega⟩ r = some (staircaseLeftBox c hS) →
      compTableauInf c j (r + 1) = some (staircaseLeftBox c hS) := fun j r hblk hln hprev ↦ by
    have hpos : 0 < j.val := by obtain ⟨i, hi, _⟩ := hln; exact lt_of_le_of_lt (Nat.zero_le _) hi
    have hj : j = ⟨j.val - 1 + 1, by omega⟩ := Fin.ext (by change j.val = j.val - 1 + 1; omega)
    rw [hj, compTableauInf_succ_col]
    have hblk' : c.blocksFun ⟨j.val - 1 + 1, by omega⟩ = r + 1 := hj ▸ hblk
    have hln' : HasLeftNeighbour c ⟨j.val - 1 + 1, by omega⟩ := hj ▸ hln
    simp only [hblk', lt_irrefl, hln', ↓reduceIte, Nat.add_sub_cancel]; exact hprev
  intro ⟨kv, hkv⟩; induction kv with
  | zero =>
    have hu := hS.1; have hlt := staircaseLeftCol_lt c hS
    have hpos : 0 < (cols ⟨0, hkv⟩).val := lt_of_le_of_lt (Nat.zero_le _) hlt
    have hprev := compTableauInf_staircaseLeftBox_before_zero c hS (j := ⟨(cols ⟨0, hkv⟩).val - 1,
      by omega⟩) (Fin.le_def.mpr (by
        change (staircaseLeftCol c hS).val ≤ (cols ⟨0, hkv⟩).val - 1
        have : (staircaseLeftCol c hS).val < (cols ⟨0, hkv⟩).val := hlt; omega))
      (Fin.lt_def.mpr (by change (cols ⟨0, hkv⟩).val - 1 < (cols ⟨0, hkv⟩).val; omega))
    have h0 := hS.2.2.2.1 ⟨0, hkv⟩
    have hblk0 : c.blocksFun (cols ⟨0, hkv⟩) = u := by simpa using h0.1
    refine ⟨?_, hpos, hprev⟩
    have hs := hstep (cols ⟨0, hkv⟩) (u - 1) (by omega) h0.2 hprev
    rwa [Nat.sub_add_cancel hu] at hs
  | succ kv ih =>
    have hlt := hS.2.2.1 (show (⟨kv, Nat.lt_of_succ_lt hkv⟩ : Fin (d - u + 1)) < ⟨kv + 1, hkv⟩
      from Fin.lt_def.mpr (Nat.lt_succ_self kv))
    have hpos : 0 < (cols ⟨kv + 1, hkv⟩).val := lt_of_le_of_lt (Nat.zero_le _) hlt
    let prev : Fin c.length := ⟨(cols ⟨kv + 1, hkv⟩).val - 1, by omega⟩
    have hprev := compTableauInf_propagate_const c (j₂ := prev)
      (Fin.le_def.mpr (by dsimp [prev]; have : (cols ⟨kv, _⟩).val < _ := hlt; omega))
      (ih (Nat.lt_of_succ_lt hkv)).1 fun m hm₁ hm₂ ↦ by
        have hltm := hS.2.2.2.2.1 ⟨kv, by omega⟩ m hm₁
          (lt_of_le_of_lt hm₂ (Fin.lt_def.mpr (by dsimp [prev]; omega)))
        exact ⟨le_of_lt hltm, fun ⟨heq, _⟩ ↦ ne_of_lt hltm heq⟩
    have hk1 := hS.2.2.2.1 ⟨kv + 1, hkv⟩
    exact ⟨hstep _ (u + kv) hk1.1 hk1.2 hprev, hpos, by simpa [Nat.add_sub_cancel] using hprev⟩

private lemma compTableauInf_staircaseLeftBox_after (c : Composition n) {u d : ℕ}
    {cols : Fin (d - u + 1) → Fin c.length} (hS : IsColumnStaircase c u d cols)
    {j : Fin c.length} (hj₁ : cols ⟨d - u, Nat.lt_succ_self _⟩ ≤ j)
    (hshort : ∀ m : Fin c.length, cols ⟨d - u, Nat.lt_succ_self _⟩ < m → m ≤ j →
      c.blocksFun m < d) :
    compTableauInf c j d = some (staircaseLeftBox c hS) := by
  have hud := hS.2.1
  have hlast := (compTableauInf_staircaseLeftBox_at_step c hS ⟨d - u, Nat.lt_succ_self _⟩).1
  rw [show u + (d - u) = d by omega] at hlast
  exact compTableauInf_propagate_const c hj₁ hlast fun m hm₁ hm₂ ↦
    have hm := hshort m hm₁ hm₂; ⟨le_of_lt hm, fun ⟨heq, _⟩ ↦ ne_of_lt hm heq⟩

/-- Right-going $1$-line (or right-extremality) from the left-adjacent box $b(\mathscr{S}_u^d)$
of a maximal column staircase, determined by the first column of height $\ge d$ strictly to the
right of the staircase's final column. -/
theorem oneLine_from_staircaseLeftBox (c : Composition n) {u d : ℕ}
    {cols : Fin (d - u + 1) → Fin c.length} (hS : IsColumnStaircase c u d cols) :
    let b := staircaseLeftBox c hS
    let S_ge := Finset.univ.filter fun m : Fin c.length ↦
      cols ⟨d - u, Nat.lt_succ_self _⟩ < m ∧ d ≤ c.blocksFun m
    (∀ hne : S_ge.Nonempty,
      let m₀ := S_ge.min' hne
      (d < c.blocksFun m₀ →
        ∃ hlt : d < c.blocksFun m₀, oneLine c b (c.embedding m₀ ⟨d, hlt⟩)) ∧
      (c.blocksFun m₀ = d →
        ∃ hlt : d - 1 < c.blocksFun m₀, oneLine c b (c.embedding m₀ ⟨d - 1, hlt⟩))) ∧
    (S_ge = ∅ → IsRightExtremalBox c b) := by
  intro b S_ge; have hu := hS.1; have hud := hS.2.1
  refine ⟨fun hne ↦ ?_, fun hemp ↦ ?_⟩
  · intro m₀; have hm₀ := (Finset.mem_filter.mp (Finset.min'_mem S_ge hne)).2
    have hshort : ∀ m : Fin c.length, cols ⟨d - u, Nat.lt_succ_self _⟩ < m → m < m₀ →
        c.blocksFun m < d := fun m hm₁ hm₂ ↦ by_contra fun hge ↦
      absurd (Finset.min'_le S_ge m (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm₁, not_lt.mp hge⟩))
        (not_le.mpr hm₂)
    have hpos : 0 < m₀.val := lt_of_le_of_lt (Nat.zero_le _) hm₀.1
    let prev : Fin c.length := ⟨m₀.val - 1, by omega⟩
    have hplt : prev < m₀ := Fin.lt_def.mpr (by dsimp [prev]; omega)
    have hprev_tab := compTableauInf_staircaseLeftBox_after c hS
      (Fin.le_def.mpr (by dsimp [prev]; have : (cols ⟨d - u, _⟩).val < m₀.val := hm₀.1; omega))
      fun m hm₁ hm₂ ↦ hshort m hm₁ (lt_of_le_of_lt hm₂ hplt)
    have hm₀_eq : m₀ = ⟨prev.val + 1, by dsimp [prev]; omega⟩ :=
      Fin.ext (by change m₀.val = m₀.val - 1 + 1; omega)
    have hnot_m₀ : ∀ r', compTableauInf c m₀ r' ≠ some b := fun r' hr' ↦ by
      rw [hm₀_eq, compTableauInf_succ_col] at hr'
      have hblk_eq : c.blocksFun ⟨prev.val + 1, by dsimp [prev]; omega⟩ = c.blocksFun m₀ :=
        congrArg c.blocksFun hm₀_eq.symm
      split_ifs at hr' with hlt heq hln
      · rw [boxAt_eq_some_iff] at hr'
        have hcolb : colOf c b < m₀ := by
          rw [(staircaseLeftBox_coords c hS).1]
          exact lt_trans (lt_of_lt_of_le (staircaseLeftCol_lt c hS)
            (hS.2.2.1.monotone (Fin.le_def.mpr (Nat.zero_le _)))) hm₀.1
        rw [← hm₀_eq] at hr'; exact absurd (hr'.1 ▸ hcolb) (lt_irrefl _)
      · have hr_inj := compTableauInf_col_injective c prev hr' hprev_tab
        rw [hblk_eq] at hr_inj; have : d ≤ c.blocksFun m₀ := hm₀.2
        exact hS.2.2.2.2.2.2 ⟨m₀, hm₀.1, by omega, hm₀_eq.symm ▸ hln, hshort⟩
      · have hr_inj := compTableauInf_col_injective c prev hr' hprev_tab
        rw [hblk_eq] at hr_inj
        refine hln (hm₀_eq ▸ ⟨cols ⟨d - u, Nat.lt_succ_self _⟩, hm₀.1, ?_⟩)
        have hl := (hS.2.2.2.1 ⟨d - u, Nat.lt_succ_self _⟩).1; dsimp only at hl; omega
      · have hr_inj := compTableauInf_col_injective c prev hr' hprev_tab
        have : d ≤ c.blocksFun m₀ := hm₀.2; omega
    have hfc_eq : finColOf c b = prev := by
      have hge := le_finColOf_of_compTableauInf_eq_some hprev_tab
      have hlt_m₀ : finColOf c b < m₀ := by_contra fun hge' ↦ by
        obtain ⟨r', _, _, hr'⟩ := compTableauInf_lt_finColOf c
          (le_trans (compTableauInf_mem_implies_colOf_le c hprev_tab).1 (le_of_lt hplt))
          (not_lt.mp hge')
        exact hnot_m₀ r' hr'
      exact Fin.ext (by
        have h1 : prev.val ≤ (finColOf c b).val := hge
        have h2 : (finColOf c b).val < m₀.val := hlt_m₀; dsimp [prev] at h1 ⊢; omega)
    have hfr_eq : finRowOf c b = d :=
      ((compTableauInf_eq_some_finColOf_iff).mp (hfc_eq ▸ hprev_tab)).symm
    have hsucc : (finColOf c b).val + 1 < c.length := by
      rw [hfc_eq]; dsimp [prev]; have := m₀.isLt; omega
    have hcol_eq : (⟨(finColOf c b).val + 1, hsucc⟩ : Fin c.length) = m₀ :=
      Fin.ext (by change (finColOf c b).val + 1 = m₀.val; rw [hfc_eq]; dsimp [prev]; omega)
    refine ⟨fun hgt ↦ ⟨hgt, (oneLine_iff_coords c b _).mpr ⟨hsucc, by rw [colOf_embedding, hcol_eq],
      Or.inr ⟨by rw [hcol_eq, hfr_eq]; omega, by rw [rowOf_embedding, hfr_eq]⟩⟩⟩,
      fun heq ↦ ⟨by omega, (oneLine_iff_coords c b _).mpr ⟨hsucc, by rw [colOf_embedding, hcol_eq],
      Or.inl ⟨by rw [hcol_eq, hfr_eq, heq], by rw [rowOf_embedding, hfr_eq]; dsimp only; omega⟩⟩⟩⟩
  · have hshort : ∀ m : Fin c.length, cols ⟨d - u, Nat.lt_succ_self _⟩ < m → c.blocksFun m < d :=
      fun m hm ↦ by_contra fun hge ↦ Finset.notMem_empty m
        (hemp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm, not_lt.mp hge⟩)
    let last : Fin c.length := ⟨c.length - 1, Nat.sub_lt
      (lt_of_le_of_lt (Nat.zero_le _) (cols ⟨d - u, Nat.lt_succ_self _⟩).isLt) zero_lt_one⟩
    have htab := compTableauInf_staircaseLeftBox_after c hS (j := last)
      (Fin.le_def.mpr (by dsimp [last]; have := (cols ⟨d - u, Nat.lt_succ_self _⟩).isLt; omega))
      (fun m hm _ ↦ hshort m hm)
    rw [isRightExtremalBox_iff_finColOf]
    have h1 : last.val ≤ (finColOf c b).val := le_finColOf_of_compTableauInf_eq_some htab
    have h2 : (finColOf c b).val < c.length := (finColOf c b).isLt
    dsimp [last] at h1; omega

/-- The right-going $\ast$-lines from $b(\mathscr{S}_u^d)$ terminate precisely at the lowest boxes
of the $d - u + 1$ columns of the staircase $\mathscr{S}_u^d$, going down by $0, 1, \dots, d - u$
rows. -/
theorem starLine_from_staircaseLeftBox_iff (c : Composition n) {u d : ℕ}
    {cols : Fin (d - u + 1) → Fin c.length} (hS : IsColumnStaircase c u d cols) (y : Fin n) :
    starLine c (staircaseLeftBox c hS) y ↔
      ∃ k : Fin (d - u + 1),
        y = c.embedding (cols k) ⟨u + k.val - 1, by
          have := hS.1; have := (hS.2.2.2.1 k).1; omega⟩ := by
  have hu := hS.1; have hud := hS.2.1; refine ⟨fun hs ↦ ?_, fun ⟨k, hy⟩ ↦ ?_⟩
  · rcases (starLine_iff c _ y).mp hs with ⟨s, hsrc, rfl⟩
    have hcol_gt : staircaseLeftCol c hS < s.1 := by
      have h := starSource_col_lt_starTarget c s
      rwa [hsrc, ← colOf_def, (staircaseLeftBox_coords c hS).1, ← colOf_def, colOf_starTarget] at h
    have hpos := starIdxPos c s
    have hno : ∀ r, compTableauInf c ⟨s.1.val - 1, by omega⟩ r = some (staircaseLeftBox c hS) →
        compTableauInf c s.1 r = some (staircaseLeftBox c hS) → False := fun r h1 h2 ↦ by
      have h1' := compTableauInf_prev_starSource c s; rw [hsrc] at h1'
      have h2' := compTableauInf_self_starSource c s; rw [hsrc] at h2'
      have := compTableauInf_col_injective c ⟨s.1.val - 1, by omega⟩ h1 h1'
      have := compTableauInf_col_injective c s.1 h2 h2'
      have := c.one_le_blocksFun s.1; omega
    by_contra hnot; push Not at hnot
    have hs_ne : ∀ k : Fin (d - u + 1), s.1 ≠ cols k := fun k heq ↦ hnot k <|
      eq_of_colOf_eq_of_rowOf_eq c (by rw [colOf_starTarget, colOf_embedding, heq])
        (by rw [rowOf_starTarget, rowOf_embedding]; dsimp only; rw [heq, (hS.2.2.2.1 k).1])
    let prev : Fin c.length := ⟨s.1.val - 1, by omega⟩
    have hplt : prev < s.1 := Fin.lt_def.mpr (by dsimp [prev]; omega)
    by_cases hlt0 : s.1 < cols ⟨0, Nat.zero_lt_succ _⟩
    · exact hno (u - 1) (compTableauInf_staircaseLeftBox_before_zero c hS (Fin.le_def.mpr (by
          dsimp [prev]; have : (staircaseLeftCol c hS).val < s.1.val := hcol_gt; omega))
          (lt_trans hplt hlt0))
        (compTableauInf_staircaseLeftBox_before_zero c hS (le_of_lt hcol_gt) hlt0)
    · push Not at hlt0
      let K := Finset.univ.filter fun k : Fin (d - u + 1) ↦ cols k < s.1
      have hKne : K.Nonempty := ⟨⟨0, Nat.zero_lt_succ _⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne hlt0 (hs_ne _).symm⟩⟩
      let k := K.max' hKne
      have hk_lt : cols k < s.1 := (Finset.mem_filter.mp (Finset.max'_mem K hKne)).2
      have hprev_ge : cols k ≤ prev :=
        Fin.le_def.mpr (by dsimp [prev]; have : (cols k).val < s.1.val := hk_lt; omega)
      by_cases hk_last : k.val < d - u
      · have hs_lt_next : s.1 < cols ⟨k.val + 1, by omega⟩ := by_contra fun hge ↦ by
          have hle : k.val + 1 ≤ k.val := Finset.le_max' K ⟨k.val + 1, by omega⟩
            (Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, lt_of_le_of_ne (not_lt.mp hge) (hs_ne _).symm⟩)
          omega
        have hprop : ∀ j, cols k ≤ j → j ≤ s.1 →
            compTableauInf c j (u + k.val) = some (staircaseLeftBox c hS) := fun j hj₁ hj₂ ↦
          compTableauInf_propagate_const c hj₁
            (compTableauInf_staircaseLeftBox_at_step c hS k).1 fun m hm₁ hm₂ ↦ by
              have hltm := hS.2.2.2.2.1 ⟨k.val, hk_last⟩ m hm₁
                (lt_of_le_of_lt (le_trans hm₂ hj₂) hs_lt_next)
              exact ⟨le_of_lt hltm, fun ⟨heq, _⟩ ↦ ne_of_lt hltm heq⟩
        exact hno (u + k.val) (hprop prev hprev_ge (le_of_lt hplt))
          (hprop s.1 (le_of_lt hk_lt) le_rfl)
      · have hk_eq : k = ⟨d - u, Nat.lt_succ_self _⟩ := Fin.ext (by
          change k.val = d - u; have := k.isLt; omega)
        have hlt_last : cols ⟨d - u, Nat.lt_succ_self _⟩ < s.1 := hk_eq ▸ hk_lt
        have hge_last : cols ⟨d - u, Nat.lt_succ_self _⟩ ≤ prev := hk_eq ▸ hprev_ge
        have hshort : ∀ m : Fin c.length, cols ⟨d - u, Nat.lt_succ_self _⟩ < m → m ≤ s.1 →
            c.blocksFun m < d := fun m hm₁ hm₂ ↦ by
          by_contra hge; push Not at hge
          let S_ge := Finset.univ.filter fun m : Fin c.length ↦
            cols ⟨d - u, Nat.lt_succ_self _⟩ < m ∧ d ≤ c.blocksFun m
          have hne : S_ge.Nonempty := ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm₁, hge⟩⟩
          have hm₀_le := le_trans
            (Finset.min'_le S_ge m (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm₁, hge⟩)) hm₂
          have hm₀_mem := (Finset.mem_filter.mp (Finset.min'_mem S_ge hne)).2
          have hone := (oneLine_from_staircaseLeftBox c hS).1 hne
          have hfc_lt : finColOf c (staircaseLeftBox c hS) < S_ge.min' hne := by
            have hcol_of : ∀ {r : Fin (c.blocksFun (S_ge.min' hne))},
                oneLine c (staircaseLeftBox c hS) (c.embedding (S_ge.min' hne) r) →
                finColOf c (staircaseLeftBox c hS) < S_ge.min' hne := fun h1 ↦ by
              obtain ⟨_, hcol, _⟩ := (oneLine_iff_coords c _ _).mp h1
              rw [colOf_embedding] at hcol
              have : (S_ge.min' hne).val = (finColOf c (staircaseLeftBox c hS)).val + 1 :=
                congrArg Fin.val hcol
              exact Fin.lt_def.mpr (by omega)
            exact (lt_or_eq_of_le hm₀_mem.2).elim (fun h ↦ hcol_of (hone.1 h).2)
              (fun h ↦ hcol_of (hone.2 h.symm).2)
          have hle_fc : s.1 ≤ finColOf c (staircaseLeftBox c hS) :=
            hsrc ▸ le_finColOf_of_compTableauInf_eq_some (compTableauInf_self_starSource c s)
          exact absurd (lt_of_le_of_lt (le_trans hm₀_le hle_fc) hfc_lt) (lt_irrefl _)
        exact hno d
          (compTableauInf_staircaseLeftBox_after c hS hge_last
            fun m hm₁ hm₂ ↦ hshort m hm₁ (le_trans hm₂ (le_of_lt hplt)))
          (compTableauInf_staircaseLeftBox_after c hS (le_of_lt hlt_last) hshort)
  · obtain ⟨_, hprev⟩ := (compTableauInf_staircaseLeftBox_at_step c hS k).2
    have hk := hS.2.2.2.1 k; let s : StarIdx c := ⟨cols k, hk.2⟩
    refine ⟨s, Option.some.inj ((by
      simpa only [s, hk.1] using compTableauInf_prev_starSource c s :
        compTableauInf c ⟨(cols k).val - 1, by have := starIdxPos c s; omega⟩
          (u + k.val - 1) = some (starSource c s)).symm.trans hprev), ?_⟩
    rw [hy]; exact eq_of_colOf_eq_of_rowOf_eq c (by rw [colOf_starTarget, colOf_embedding])
      (by rw [rowOf_starTarget, rowOf_embedding]; dsimp [s]; rw [hk.1])

/-- A box $b$ has a right-going $\ast$-line if and only if it is the left-adjacent box
$b(\mathscr{S}_u^d)$ of some maximal column staircase $\mathscr{S}_u^d$. -/
theorem exists_right_starLine_iff_staircaseLeftBox (c : Composition n) (b : Fin n) :
    (∃ y : Fin n, starLine c b y) ↔
      ∃ (u d : ℕ) (cols : Fin (d - u + 1) → Fin c.length) (hS : IsColumnStaircase c u d cols),
        b = staircaseLeftBox c hS := by
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun ⟨u, d, cols, hS, hb⟩ ↦ ?_⟩
  · rcases (starLine_iff c b y).mp hy with ⟨s, rfl, rfl⟩
    obtain ⟨⟨⟨u, d⟩, cols⟩, ⟨hS, k, hk⟩, _⟩ :=
      existsUnique_columnStaircase_of_hasLeftNeighbour c s.2
    refine ⟨u, d, cols, hS, starLine_injective_source c ⟨s, rfl, rfl⟩ ?_⟩
    rw [starLine_from_staircaseLeftBox_iff c hS]
    refine ⟨k, eq_of_colOf_eq_of_rowOf_eq c (by rw [colOf_starTarget, colOf_embedding, hk]) ?_⟩
    rw [rowOf_starTarget, rowOf_embedding]; dsimp only; rw [← hk, (hS.2.2.2.1 k).1]
  · subst hb
    refine ⟨c.embedding (cols ⟨0, Nat.zero_lt_succ _⟩) ⟨u - 1, by
        have := hS.1; have := (hS.2.2.2.1 ⟨0, Nat.zero_lt_succ _⟩).1; omega⟩, ?_⟩
    rw [starLine_from_staircaseLeftBox_iff c hS]
    exact ⟨⟨0, Nat.zero_lt_succ _⟩, by simp⟩

/-- Adjacent column staircases: for $m > 0$ adjacent flat staircases of height $u$ followed by a
staircase $\mathscr{S}_u^d$ with no intervening columns of height $\ge u$, the row-$R_u$ boxes form
horizontal $\ast$-lines along consecutive positions, $d - u + 1$ $\ast$-lines from the last flat
column to $\mathscr{S}_u^d$, and $m$ horizontal hopping $1$-lines advancing by two steps in $R_u$.
-/
theorem adjacent_column_staircases_lines (c : Composition n) {m u d : ℕ} (hm : 0 < m)
    {cols_flat : Fin m → Fin c.length} {cols_last : Fin (d - u + 1) → Fin c.length}
    (hS_flat : ∀ i : Fin m, IsColumnStaircase c u u (fun _ ↦ cols_flat i))
    (hS_last : IsColumnStaircase c u d cols_last) (hmono : StrictMono cols_flat)
    (hgap_flat : ∀ (i : Fin m) (hi : i.val + 1 < m) (j : Fin c.length),
      cols_flat i < j → j < cols_flat ⟨i.val + 1, hi⟩ → c.blocksFun j < u)
    (hlast_gt : cols_flat ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ < cols_last ⟨0, Nat.zero_lt_succ _⟩)
    (hgap_last : ∀ j : Fin c.length,
      cols_flat ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ < j → j < cols_last ⟨0, Nat.zero_lt_succ _⟩ →
        c.blocksFun j < u) :
    let seq : Fin (m + 2) → Fin n := fun k ↦
      if hk0 : k.val = 0 then staircaseLeftBox c (hS_flat ⟨0, hm⟩)
      else if hkm : k.val ≤ m then
        c.embedding (cols_flat ⟨k.val - 1, by omega⟩) ⟨u - 1, by
          have hu := hS_last.1
          have hb := ((hS_flat ⟨k.val - 1, by omega⟩).2.2.2.1 ⟨0, Nat.zero_lt_succ _⟩).1
          dsimp only at hb; omega⟩
      else c.embedding (cols_last ⟨0, Nat.zero_lt_succ _⟩) ⟨u - 1, by
        have hu := hS_last.1; have hb := (hS_last.2.2.2.1 ⟨0, Nat.zero_lt_succ _⟩).1
        dsimp only at hb; omega⟩
    (∀ k : Fin (m + 2), rowOf c (seq k) = u - 1) ∧
    (∀ i : Fin m, starLine c (seq ⟨i.val, by omega⟩) (seq ⟨i.val + 1, by omega⟩)) ∧
    (∀ k : Fin (d - u + 1), starLine c (seq ⟨m, by omega⟩)
      (c.embedding (cols_last k) ⟨u + k.val - 1, by
        have := hS_last.1; have := (hS_last.2.2.2.1 k).1; omega⟩)) ∧
    (∀ i : Fin m, oneLine c (seq ⟨i.val, by omega⟩) (seq ⟨i.val + 2, by omega⟩)) := by
  intro seq; have hu := hS_last.1
  have hflat_blk : ∀ i : Fin m, c.blocksFun (cols_flat i) = u := fun i ↦ by
    simpa using ((hS_flat i).2.2.2.1 ⟨0, Nat.zero_lt_succ _⟩).1
  have hlast_blk : c.blocksFun (cols_last ⟨0, Nat.zero_lt_succ _⟩) = u := by
    simpa using (hS_last.2.2.2.1 ⟨0, Nat.zero_lt_succ _⟩).1
  have hleft_flat : ∀ i : Fin m, staircaseLeftBox c (hS_flat i) = seq ⟨i.val, by omega⟩ := by
    intro i; rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
    · have hi : i = ⟨0, hm⟩ := Fin.ext hi0; subst hi; simp [seq]
    · have hcol_eq : staircaseLeftCol c (hS_flat i) = cols_flat ⟨i.val - 1, by omega⟩ := by
        refine le_antisymm ?_ (Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hmono (Fin.lt_def.mpr (by dsimp only; omega)), le_of_eq (hflat_blk _).symm⟩))
        by_contra hgt; push Not at hgt
        have := hgap_flat ⟨i.val - 1, by omega⟩ (by dsimp only; omega) _ hgt (by
          convert staircaseLeftCol_lt c (hS_flat i) using 2; exact Fin.ext (by dsimp only; omega))
        have := le_blocksFun_staircaseLeftCol c (hS_flat i); omega
      dsimp only [seq]; simp only [show i.val ≠ 0 by omega, show i.val ≤ m by omega, ↓reduceDIte]
      exact eq_of_colOf_eq_of_rowOf_eq c
        (by rw [(staircaseLeftBox_coords c (hS_flat i)).1, colOf_embedding, hcol_eq])
        (by rw [(staircaseLeftBox_coords c (hS_flat i)).2, rowOf_embedding])
  have hleft_last : staircaseLeftBox c hS_last = seq ⟨m, by omega⟩ := by
    have hcol_eq : staircaseLeftCol c hS_last = cols_flat ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ := by
      refine le_antisymm ?_ (Finset.le_max' _ _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hlast_gt, le_of_eq (hflat_blk _).symm⟩))
      by_contra hgt; push Not at hgt
      have := hgap_last _ hgt (staircaseLeftCol_lt c hS_last)
      have := le_blocksFun_staircaseLeftCol c hS_last; omega
    dsimp only [seq]; simp only [show m ≠ 0 by omega, le_rfl, ↓reduceDIte]
    exact eq_of_colOf_eq_of_rowOf_eq c
      (by rw [(staircaseLeftBox_coords c hS_last).1, colOf_embedding, hcol_eq])
      (by rw [(staircaseLeftBox_coords c hS_last).2, rowOf_embedding])
  refine ⟨fun k ↦ ?_, fun i ↦ ?_, fun k ↦ ?_, fun i ↦ ?_⟩
  · dsimp only [seq]; split_ifs
    exacts [(staircaseLeftBox_coords c (hS_flat ⟨0, hm⟩)).2,
      rowOf_embedding c _ _, rowOf_embedding c _ _]
  · rw [← hleft_flat i, starLine_from_staircaseLeftBox_iff c (hS_flat i)]
    refine ⟨⟨0, Nat.zero_lt_succ _⟩, ?_⟩; dsimp only [seq]
    rw [dite_eq_right (Nat.add_one_ne_zero _), dite_eq_left (Nat.succ_le_of_lt i.isLt)]
    exact eq_of_colOf_eq_of_rowOf_eq c (by rw [colOf_embedding, colOf_embedding]; congr 1)
      (by rw [rowOf_embedding, rowOf_embedding]; simp)
  · rw [← hleft_last, starLine_from_staircaseLeftBox_iff c hS_last]; exact ⟨k, rfl⟩
  · rw [← hleft_flat i]
    let S_ge := Finset.univ.filter fun j : Fin c.length ↦ cols_flat i < j ∧ u ≤ c.blocksFun j
    have hone_step : ∀ (col_t : Fin c.length), cols_flat i < col_t → c.blocksFun col_t = u →
        (∀ j, cols_flat i < j → j < col_t → c.blocksFun j < u) →
        colOf c (seq ⟨i.val + 2, by omega⟩) = col_t ∧
          rowOf c (seq ⟨i.val + 2, by omega⟩) = u - 1 →
        oneLine c (staircaseLeftBox c (hS_flat i)) (seq ⟨i.val + 2, by omega⟩) := by
      intro col_t hlt hblk hgap hseq
      have hne : S_ge.Nonempty :=
        ⟨col_t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, le_of_eq hblk.symm⟩⟩
      have hmin : S_ge.min' hne = col_t := le_antisymm
        (Finset.min'_le S_ge _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, le_of_eq hblk.symm⟩))
        (by_contra fun hlt' ↦ by
          have hmem := (Finset.mem_filter.mp (Finset.min'_mem S_ge hne)).2
          have := hgap (S_ge.min' hne) hmem.1 (not_le.mp hlt'); have := hmem.2; omega)
      have hm_blk : c.blocksFun (S_ge.min' hne) = u := by rw [hmin, hblk]
      obtain ⟨w, h1⟩ := ((oneLine_from_staircaseLeftBox c (hS_flat i)).1 hne).2 hm_blk
      have heq : c.embedding (S_ge.min' hne) ⟨u - 1, w⟩ = seq ⟨i.val + 2, by omega⟩ :=
        eq_of_colOf_eq_of_rowOf_eq c (by rw [colOf_embedding, hmin, hseq.1])
          (by rw [rowOf_embedding, hseq.2])
      exact heq ▸ h1
    by_cases hi : i.val + 1 < m
    · exact hone_step (cols_flat ⟨i.val + 1, hi⟩) (hmono (Fin.lt_def.mpr (Nat.lt_succ_self _)))
        (hflat_blk _) (hgap_flat i hi)
        ⟨by dsimp only [seq]
            rw [dite_eq_right (by omega), dite_eq_left (by omega), colOf_embedding]
            exact congrArg cols_flat (Fin.ext (by simp)),
          by dsimp only [seq]
             rw [dite_eq_right (by omega), dite_eq_left (by omega), rowOf_embedding]⟩
    · have hi_eq : i = ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ := Fin.ext (by
        change i.val = m - 1; have := i.isLt; omega)
      exact hone_step (cols_last ⟨0, Nat.zero_lt_succ _⟩) (hi_eq ▸ hlast_gt) hlast_blk
        (fun j hj₁ hj₂ ↦ hgap_last j (hi_eq ▸ hj₁) hj₂)
        ⟨by dsimp only [seq]
            rw [dite_eq_right (by omega), dite_eq_right (by omega), colOf_embedding],
          by dsimp only [seq]
             rw [dite_eq_right (by omega), dite_eq_right (by omega), rowOf_embedding]⟩

end StarLinesStaircases

end Papers.arxiv_2211_06851
