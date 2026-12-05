module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Orgest Zaka, James F. Peters, "Progress in
   Invariant and Preserving Transforms for the Ratio of Co-Linear Points in the Desargues Affine
   Plane Skew Field", arXiv:2209.02636 (v1), https://arxiv.org/abs/2209.02636, DOI:
   https://doi.org/10.5269/bspm.68800. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_02636.DesarguesPlane

/-!
# Existence, Uniqueness, and Group Properties of Translations and Central Dilatations

Existence and uniqueness of translations (`translationBetween`) and central dilatations
(`centralDilatation`) in a Desargues affine plane `(P, L)`, together with transitivity and
commutativity of the translation group (`translationBetween_comm`).

## Main declarations

- `Papers.«arxiv-2209.02636».existsUnique_translation`,
  `Papers.«arxiv-2209.02636».translationBetween`:
  unique translation mapping a point `p` to a point `q` in a Desargues affine plane.
- `Papers.«arxiv-2209.02636».isTranslation_translationBetween`,
  `Papers.«arxiv-2209.02636».translationBetween_apply`,
  `Papers.«arxiv-2209.02636».translationBetween_self`,
  `Papers.«arxiv-2209.02636».translationBetween_mul`,
  `Papers.«arxiv-2209.02636».translationBetween_comm`:
  group composition and commutativity of translations in a Desargues affine plane.
- `Papers.«arxiv-2209.02636».existsUnique_centralDilatation`,
  `Papers.«arxiv-2209.02636».centralDilatation`,
  `Papers.«arxiv-2209.02636».isDilatation_centralDilatation`,
  `Papers.«arxiv-2209.02636».centralDilatation_apply_origin`,
  `Papers.«arxiv-2209.02636».centralDilatation_apply_unit`,
  `Papers.«arxiv-2209.02636».centralDilatation_unit_eq_one`:
  unique central dilatation fixing `O` and mapping `I` to `A` along `joinLine L hOI`.

## Source correspondence

- `ZakaPeters-ratio-transforms-R13-04Sept.2022.tex` (`arXiv:2209.02636v1`), Section 1:
  - Existence, uniqueness, transitivity, and commutativity of translations (lines 206–230):
    `existsUnique_translation`, `translationBetween`, `translationBetween_mul`,
    `translationBetween_comm`.
  - Existence and uniqueness of central dilatations (lines 206–230):
    `existsUnique_centralDilatation`, `centralDilatation`.
-/

@[expose] public section

namespace Papers.arxiv_2209_02636

open Configuration

section PrivateHelpers

variable {P L : Type*} [Membership P L] [AffinePlane P L]

omit [AffinePlane P L] in
private lemma not_parallel_of_mem_not_mem {l₁ l₂ : L} {p q : P}
    (hp₁ : p ∈ l₁) (hp₂ : p ∈ l₂) (hq₁ : q ∈ l₁) (hq₂ : q ∉ l₂) :
    ¬ Parallel P l₁ l₂ :=
  fun hpar ↦ hq₂ (hpar.eq_of_mem hp₁ hp₂ ▸ hq₁)

private lemma parallel_joinLine_parallelLineThrough {p q : P} {l : L}
    (hq : q ∈ parallelLineThrough p l) (hpq : p ≠ q) :
    Parallel P (joinLine L hpq) l :=
  (eq_joinLine_of_mem hpq (mem_parallelLineThrough p l) hq).symm ▸
    parallel_parallelLineThrough p l

private lemma parallel_symm_joinLine_of_parallel {e : P ≃ P}
    (hpar : ∀ {p q : P} (hpq : p ≠ q),
      Parallel P (joinLine L (e.injective.ne hpq)) (joinLine L hpq))
    {p q : P} (hpq : p ≠ q) :
    Parallel P (joinLine L (e.symm.injective.ne hpq)) (joinLine L hpq) := by
  have hpq' := e.symm.injective.ne hpq
  have hl : joinLine L (e.injective.ne hpq') = joinLine L hpq := by simp
  exact hl ▸ (hpar hpq').symm

private lemma mem_joinLine_of_parallel_joinLine {e : P ≃ P}
    (hpar : ∀ {p q : P} (hpq : p ≠ q),
      Parallel P (joinLine L (e.injective.ne hpq)) (joinLine L hpq))
    {p q x : P} (hpq : p ≠ q) (hx : x ∈ joinLine L hpq) :
    e x ∈ joinLine L (e.injective.ne hpq) := by
  by_cases hxp : x = p
  · subst hxp; exact left_mem_joinLine _
  · have hl : joinLine L hxp = joinLine L hpq :=
      eq_joinLine_of_mem hxp hx (left_mem_joinLine hpq)
    have hp_lines :
        Parallel P (joinLine L (e.injective.ne hxp)) (joinLine L (e.injective.ne hpq)) :=
      (hpar hxp).trans (hl ▸ (hpar hpq).symm)
    have heq := hp_lines.eq_of_mem (right_mem_joinLine _) (left_mem_joinLine _)
    exact heq ▸ left_mem_joinLine (e.injective.ne hxp)

private noncomputable def lineMapOfEquiv (e : P ≃ P) (l : L) : L :=
  let h := AffinePlane.exists_pair_mem_line (P := P) l
  joinLine L (e.injective.ne h.choose_spec.choose_spec.1)

private lemma mem_lineMapOfEquiv_iff {e : P ≃ P}
    (hpar : ∀ {p q : P} (hpq : p ≠ q),
      Parallel P (joinLine L (e.injective.ne hpq)) (joinLine L hpq))
    (x : P) (l : L) :
    e x ∈ lineMapOfEquiv e l ↔ x ∈ l := by
  let h := AffinePlane.exists_pair_mem_line (P := P) l
  have hpq : h.choose ≠ h.choose_spec.choose := h.choose_spec.choose_spec.1
  have hl : joinLine L hpq = l :=
    eq_joinLine_of_mem hpq h.choose_spec.choose_spec.2.1 h.choose_spec.choose_spec.2.2
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have hx' := mem_joinLine_of_parallel_joinLine
      (fun {a b} hab ↦ parallel_symm_joinLine_of_parallel hpar hab) (e.injective.ne hpq) hx
    have h1 : joinLine L (e.symm.injective.ne (e.injective.ne hpq)) = joinLine L hpq := by simp
    rw [h1, hl] at hx'
    exact e.symm_apply_apply x ▸ hx'
  · exact mem_joinLine_of_parallel_joinLine hpar hpq (by rwa [hl])

private noncomputable def dilatationOfPointEquiv (e : P ≃ P)
    (hpar : ∀ {p q : P} (hpq : p ≠ q),
      Parallel P (joinLine L (e.injective.ne hpq)) (joinLine L hpq)) :
    Collineation P L where
  pointEquiv := e
  lineEquiv :=
    { toFun := lineMapOfEquiv e
      invFun := lineMapOfEquiv e.symm
      left_inv := fun l ↦ by
        obtain ⟨a, b, hab, ha, hb⟩ := AffinePlane.exists_pair_mem_line (P := P) l
        have hpar_s : ∀ {p q : P} (hpq : p ≠ q),
            Parallel P (joinLine L (e.symm.injective.ne hpq)) (joinLine L hpq) :=
          fun hpq ↦ parallel_symm_joinLine_of_parallel hpar hpq
        have ha' : a ∈ lineMapOfEquiv e.symm (lineMapOfEquiv e l) := by
          have : e.symm (e a) ∈ lineMapOfEquiv e.symm (lineMapOfEquiv e l) := by
            rw [mem_lineMapOfEquiv_iff hpar_s, mem_lineMapOfEquiv_iff hpar]; exact ha
          simpa using this
        have hb' : b ∈ lineMapOfEquiv e.symm (lineMapOfEquiv e l) := by
          have : e.symm (e b) ∈ lineMapOfEquiv e.symm (lineMapOfEquiv e l) := by
            rw [mem_lineMapOfEquiv_iff hpar_s, mem_lineMapOfEquiv_iff hpar]; exact hb
          simpa using this
        exact PartialLinear.eq_of_ne_point hab ha' hb' ha hb
      right_inv := fun l ↦ by
        obtain ⟨a, b, hab, ha, hb⟩ := AffinePlane.exists_pair_mem_line (P := P) l
        have hpar_s : ∀ {p q : P} (hpq : p ≠ q),
            Parallel P (joinLine L (e.symm.injective.ne hpq)) (joinLine L hpq) :=
          fun hpq ↦ parallel_symm_joinLine_of_parallel hpar hpq
        have ha' : a ∈ lineMapOfEquiv e (lineMapOfEquiv e.symm l) := by
          have : e (e.symm a) ∈ lineMapOfEquiv e (lineMapOfEquiv e.symm l) := by
            rw [mem_lineMapOfEquiv_iff hpar, mem_lineMapOfEquiv_iff hpar_s]; exact ha
          simpa using this
        have hb' : b ∈ lineMapOfEquiv e (lineMapOfEquiv e.symm l) := by
          have : e (e.symm b) ∈ lineMapOfEquiv e (lineMapOfEquiv e.symm l) := by
            rw [mem_lineMapOfEquiv_iff hpar, mem_lineMapOfEquiv_iff hpar_s]; exact hb
          simpa using this
        exact PartialLinear.eq_of_ne_point hab ha' hb' ha hb }
  mem_iff' := fun {p l} ↦ mem_lineMapOfEquiv_iff hpar p l

private lemma dilatationOfPointEquiv_pointEquiv (e : P ≃ P)
    (hpar : ∀ {p q : P} (hpq : p ≠ q),
      Parallel P (joinLine L (e.injective.ne hpq)) (joinLine L hpq)) :
    (dilatationOfPointEquiv e hpar).pointEquiv = e := rfl

private lemma isDilatation_dilatationOfPointEquiv (e : P ≃ P)
    (hpar : ∀ {p q : P} (hpq : p ≠ q),
      Parallel P (joinLine L (e.injective.ne hpq)) (joinLine L hpq)) :
    IsDilatation (dilatationOfPointEquiv e hpar) := by
  intro l
  obtain ⟨a, b, hab, ha, hb⟩ := AffinePlane.exists_pair_mem_line (P := P) l
  have hl1 : joinLine L (e.injective.ne hab) = lineMapOfEquiv e l :=
    eq_joinLine_of_mem (e.injective.ne hab)
      ((mem_lineMapOfEquiv_iff hpar a l).mpr ha) ((mem_lineMapOfEquiv_iff hpar b l).mpr hb)
  have hl2 : joinLine L hab = l := eq_joinLine_of_mem hab ha hb
  change Parallel P (lineMapOfEquiv e l) l
  rw [← hl1, ← hl2]
  exact hpar hab

end PrivateHelpers

section TranslationExistence

variable {P L : Type*} [Membership P L] [IsDesarguesAffinePlane P L]

private lemma transOff_not_parallel {p q x : P} (hpq : p ≠ q) (hx : x ∉ joinLine L hpq) :
    ¬ Parallel P (parallelLineThrough x (joinLine L hpq))
      (parallelLineThrough q
        (joinLine L (show x ≠ p from fun e ↦ hx (by rw [e]; exact left_mem_joinLine hpq)))) := by
  have hxp : x ≠ p := fun e ↦ hx (by rw [e]; exact left_mem_joinLine hpq)
  exact not_parallel_parallelLineThrough
    (not_parallel_of_mem_not_mem (left_mem_joinLine hpq) (right_mem_joinLine hxp)
      (right_mem_joinLine hpq) fun hq ↦
        hx ((eq_joinLine_of_mem (L := L) hpq (right_mem_joinLine hxp) hq).symm ▸
          left_mem_joinLine hxp))
    x q

private noncomputable def transOffMap {p q : P} (hpq : p ≠ q) (x : P)
    (hx : x ∉ joinLine L hpq) : P :=
  interLine (transOff_not_parallel hpq hx)

private lemma transOffMap_mem_trace {p q x : P} (hpq : p ≠ q) (hx : x ∉ joinLine L hpq) :
    transOffMap hpq x hx ∈ parallelLineThrough x (joinLine L hpq) :=
  interLine_mem_left _

private lemma transOffMap_mem_side {p q x : P} (hpq : p ≠ q) (hx : x ∉ joinLine L hpq) :
    transOffMap hpq x hx ∈
      parallelLineThrough q
        (joinLine L (show x ≠ p from fun e ↦ hx (by rw [e]; exact left_mem_joinLine hpq))) :=
  interLine_mem_right _

private lemma transOffMap_not_mem {p q x : P} (hpq : p ≠ q) (hx : x ∉ joinLine L hpq) :
    transOffMap hpq x hx ∉ joinLine L hpq := by
  intro hm
  have heq := (parallel_parallelLineThrough x (joinLine L hpq)).eq_of_mem
    (transOffMap_mem_trace hpq hx) hm
  exact hx (heq ▸ mem_parallelLineThrough x (joinLine L hpq))

private lemma transOffMap_ne_self {p q x : P} (hpq : p ≠ q) (hx : x ∉ joinLine L hpq) :
    transOffMap hpq x hx ≠ x := by
  intro heq
  have hxp : x ≠ p := fun e ↦ hx (by rw [e]; exact left_mem_joinLine hpq)
  have hxm : x ∈ parallelLineThrough q (joinLine L hxp) := by
    have hm := transOffMap_mem_side hpq hx; rwa [heq] at hm
  have hl : parallelLineThrough q (joinLine L hxp) = joinLine L hxp :=
    (parallel_parallelLineThrough q (joinLine L hxp)).eq_of_mem hxm (left_mem_joinLine hxp)
  have hq : q ∈ joinLine L hxp := hl ▸ mem_parallelLineThrough q (joinLine L hxp)
  exact hx ((eq_joinLine_of_mem hpq (right_mem_joinLine hxp) hq).symm ▸ left_mem_joinLine hxp)

private lemma transOffMap_symm_apply {p q x : P} (hpq : p ≠ q) (hx : x ∉ joinLine L hpq) :
    transOffMap hpq.symm (transOffMap hpq x hx)
      (joinLine_symm (L := L) hpq ▸ transOffMap_not_mem hpq hx) = x := by
  set x' := transOffMap hpq x hx
  have hx' : x' ∉ joinLine L hpq.symm := joinLine_symm (L := L) hpq ▸ transOffMap_not_mem hpq hx
  have hxp : x ≠ p := fun e ↦ hx (by rw [e]; exact left_mem_joinLine hpq)
  have hx'q : x' ≠ q := fun e ↦ hx' (by rw [e]; exact left_mem_joinLine hpq.symm)
  have h1 : x ∈ parallelLineThrough x' (joinLine L hpq.symm) := by
    have heq :
        parallelLineThrough x (joinLine L hpq) = parallelLineThrough x' (joinLine L hpq.symm) :=
      parallelLineThrough_unique (transOffMap_mem_trace hpq hx)
        (joinLine_symm (L := L) hpq ▸ (parallel_parallelLineThrough x (joinLine L hpq)).symm)
    exact heq ▸ mem_parallelLineThrough x (joinLine L hpq)
  have h2 : x ∈ parallelLineThrough p (joinLine L hx'q) := by
    have hpar_side : Parallel P (joinLine L hx'q) (joinLine L hxp) :=
      joinLine_symm (L := L) hx'q ▸
        parallel_joinLine_parallelLineThrough (transOffMap_mem_side hpq hx) hx'q.symm
    have heq : parallelLineThrough p (joinLine L hx'q) = joinLine L hxp :=
      (parallelLineThrough_eq_of_parallel hpar_side).trans
        (parallelLineThrough_eq_self (right_mem_joinLine hxp))
    exact heq ▸ left_mem_joinLine hxp
  exact (interLine_unique (transOff_not_parallel hpq.symm hx') h1 h2).symm

private lemma transOffMap_eq_transOffMap {p q y x : P} (hpq : p ≠ q)
    (hy : y ∉ joinLine L hpq)
    (hx₀ : x ∉ joinLine L hpq)
    (hx₁ : x ∉ joinLine L (transOffMap_ne_self hpq hy).symm) :
    transOffMap hpq x hx₀ =
      transOffMap (transOffMap_ne_self hpq hy).symm x hx₁ := by
  set y' := transOffMap hpq y hy
  have hyy' : y ≠ y' := (transOffMap_ne_self hpq hy).symm
  set l₀ := joinLine L hpq
  set l₁ := joinLine L hyy'
  have hl₁_eq : l₁ = parallelLineThrough y l₀ :=
    eq_joinLine_of_mem hyy' (mem_parallelLineThrough y l₀) (transOffMap_mem_trace hpq hy)
  have hpar_l₁_l₀ : Parallel P l₁ l₀ := hl₁_eq ▸ parallel_parallelLineThrough y l₀
  set x₁ := transOffMap hpq x hx₀
  have hxx₁ : x ≠ x₁ := (transOffMap_ne_self hpq hx₀).symm
  set mx := joinLine L hxx₁
  have hmx_eq : mx = parallelLineThrough x l₀ :=
    eq_joinLine_of_mem hxx₁ (mem_parallelLineThrough x l₀) (transOffMap_mem_trace hpq hx₀)
  have hpar_mx_l₀ : Parallel P mx l₀ := hmx_eq ▸ parallel_parallelLineThrough x l₀
  have hxy : x ≠ y := fun e ↦ hx₁ (by rw [e]; exact left_mem_joinLine hyy')
  have hyx : y ≠ x := hxy.symm
  have hxp : x ≠ p := fun e ↦ hx₀ (by rw [e]; exact left_mem_joinLine hpq)
  have hyp : y ≠ p := fun e ↦ hy (by rw [e]; exact left_mem_joinLine hpq)
  have hpy : p ≠ y := hyp.symm
  have hpx : p ≠ x := hxp.symm
  have hy' : y' ∉ l₀ := transOffMap_not_mem hpq hy
  have hx₁_not_l₀ : x₁ ∉ l₀ := transOffMap_not_mem hpq hx₀
  have hqy' : q ≠ y' := fun e ↦ hy' (by rw [← e]; exact right_mem_joinLine hpq)
  have hqx₁ : q ≠ x₁ := fun e ↦ hx₁_not_l₀ (by rw [← e]; exact right_mem_joinLine hpq)
  have hy'x₁ : y' ≠ x₁ := by
    intro e
    have heq_m : mx = l₁ := (hpar_mx_l₀.trans hpar_l₁_l₀.symm).eq_of_mem
      (right_mem_joinLine hxx₁) (e ▸ right_mem_joinLine (L := L) hyy')
    exact hx₁ (heq_m ▸ left_mem_joinLine hxx₁)
  have hl₀_ne_l₁ : l₀ ≠ l₁ := fun e ↦ hy (by rw [e]; exact left_mem_joinLine hyy')
  have hl₁_ne_mx : l₁ ≠ mx := fun e ↦ hx₁ (by rw [e]; exact left_mem_joinLine hxx₁)
  have hl₀_ne_mx : l₀ ≠ mx := fun e ↦ hx₀ (by rw [e]; exact left_mem_joinLine hxx₁)
  have hpar_py : Parallel P (joinLine L hpy) (joinLine L hqy') :=
    joinLine_symm (L := L) hyp ▸
      (parallel_joinLine_parallelLineThrough (transOffMap_mem_side hpq hy) hqy').symm
  have hdist_py : joinLine L hpy ≠ joinLine L hqy' := fun e ↦ hy (by
    have hq : q ∈ joinLine L hpy := e ▸ left_mem_joinLine (L := L) hqy'
    have hl : joinLine L hpy = l₀ := (eq_joinLine_of_mem hpq (left_mem_joinLine hpy) hq).symm
    rw [← hl]; exact right_mem_joinLine hpy)
  have hpar_px : Parallel P (joinLine L hpx) (joinLine L hqx₁) :=
    joinLine_symm (L := L) hxp ▸
      (parallel_joinLine_parallelLineThrough (transOffMap_mem_side hpq hx₀) hqx₁).symm
  have hdist_px : joinLine L hpx ≠ joinLine L hqx₁ := fun e ↦ hx₀ (by
    have hq : q ∈ joinLine L hpx := e ▸ left_mem_joinLine (L := L) hqx₁
    have hl : joinLine L hpx = l₀ := (eq_joinLine_of_mem hpq (left_mem_joinLine hpx) hq).symm
    rw [← hl]; exact right_mem_joinLine hpx)
  have hdes : IsDesarguesian L y p x y' q x₁ :=
    { ab_ne := hyp, bc_ne := hpx, ac_ne := hyx,
      a'b'_ne := hqy'.symm, b'c'_ne := hqx₁, a'c'_ne := hy'x₁,
      aa'_ne := hyy', bb'_ne := hpq, cc'_ne := hxx₁,
      lines_distinct_ab := hl₀_ne_l₁.symm,
      lines_distinct_bc := hl₀_ne_mx,
      lines_distinct_ac := hl₁_ne_mx,
      perspective := Or.inl ⟨hpar_l₁_l₀, hpar_mx_l₀.symm⟩,
      parallel_ab := joinLine_symm (L := L) hpy ▸ joinLine_symm (L := L) hqy' ▸ hpar_py,
      distinct_ab := fun e ↦
        hdist_py ((joinLine_symm hpy).trans (e.trans (joinLine_symm hqy').symm)),
      parallel_bc := hpar_px, distinct_bc := hdist_px }
  have hpar_yx : Parallel P (joinLine L hyx) (joinLine L hy'x₁) :=
    IsDesarguesAffinePlane.desargues hdes
  have hm_tr : x₁ ∈ parallelLineThrough x l₁ := by
    rw [parallelLineThrough_eq_of_parallel hpar_l₁_l₀, ← hmx_eq]
    exact right_mem_joinLine hxx₁
  have hm_sd : x₁ ∈ parallelLineThrough y' (joinLine L hxy) := by
    have heq : joinLine L hy'x₁ = parallelLineThrough y' (joinLine L hxy) :=
      parallelLineThrough_unique (left_mem_joinLine hy'x₁)
        ((joinLine_symm (L := L) hxy ▸ hpar_yx).trans (Parallel.refl _))
    exact heq ▸ right_mem_joinLine hy'x₁
  exact interLine_unique (transOff_not_parallel hyy' hx₁) hm_tr hm_sd

private lemma transOffMap_parallel_trace {p q y : P} (hpq : p ≠ q) (hy : y ∉ joinLine L hpq) :
    Parallel P (joinLine L (transOffMap_ne_self hpq hy).symm) (joinLine L hpq) :=
  parallel_joinLine_parallelLineThrough (transOffMap_mem_trace hpq hy)
    (transOffMap_ne_self hpq hy).symm

private lemma transOffMap_not_mem_trace {p q y x : P} (hpq : p ≠ q) (hy : y ∉ joinLine L hpq)
    (hx : x ∈ joinLine L hpq) : x ∉ joinLine L (transOffMap_ne_self hpq hy).symm :=
  fun hxl ↦ hy ((transOffMap_parallel_trace hpq hy).eq_of_mem hxl hx ▸ left_mem_joinLine _)

private noncomputable def transPoint {p q y : P} (hpq : p ≠ q)
    (hy : y ∉ joinLine L hpq) (x : P) : P := by
  classical
  exact if hx : x ∈ joinLine L hpq then
    transOffMap (transOffMap_ne_self hpq hy).symm x (transOffMap_not_mem_trace hpq hy hx)
  else
    transOffMap hpq x hx

private lemma transPoint_eq_off_l₀ {p q y x : P} (hpq : p ≠ q)
    (hy : y ∉ joinLine L hpq) (hx : x ∉ joinLine L hpq) :
    transPoint hpq hy x = transOffMap hpq x hx := by
  rw [transPoint]; split_ifs; rfl

private lemma transPoint_eq_off_l₁ {p q y x : P} (hpq : p ≠ q)
    (hy : y ∉ joinLine L hpq)
    (hx₁ : x ∉ joinLine L (transOffMap_ne_self hpq hy).symm) :
    transPoint hpq hy x = transOffMap (transOffMap_ne_self hpq hy).symm x hx₁ := by
  by_cases hx₀ : x ∈ joinLine L hpq
  · simp [transPoint, hx₀]
  · simp [transPoint, hx₀, transOffMap_eq_transOffMap hpq hy hx₀ hx₁]

private lemma transPoint_apply_left {p q y : P} (hpq : p ≠ q)
    (hy : y ∉ joinLine L hpq) :
    transPoint hpq hy p = q := by
  have hp₀ : p ∈ joinLine L hpq := left_mem_joinLine hpq
  have hp₁ := transOffMap_not_mem_trace hpq hy hp₀
  rw [transPoint_eq_off_l₁ hpq hy hp₁]
  set y' := transOffMap hpq y hy
  have hyy' : y ≠ y' := (transOffMap_ne_self hpq hy).symm
  have h1 : q ∈ parallelLineThrough p (joinLine L hyy') := by
    have heq : parallelLineThrough p (joinLine L hyy') = joinLine L hpq :=
      (parallelLineThrough_eq_of_parallel (transOffMap_parallel_trace hpq hy)).trans
        (parallelLineThrough_eq_self hp₀)
    exact heq ▸ right_mem_joinLine hpq
  have h2 : q ∈ parallelLineThrough y'
      (joinLine L (show p ≠ y from fun e ↦ hy (e ▸ hp₀))) := by
    have hyp : y ≠ p := fun e ↦ hy (e ▸ hp₀)
    have heq : parallelLineThrough q (joinLine L hyp) =
        parallelLineThrough y' (joinLine L hyp.symm) :=
      parallelLineThrough_unique (transOffMap_mem_side hpq hy)
        (joinLine_symm (L := L) hyp ▸ (parallel_parallelLineThrough q (joinLine L hyp)).symm)
    exact heq ▸ mem_parallelLineThrough q (joinLine L hyp)
  exact (interLine_unique (transOff_not_parallel hyy' hp₁) h1 h2).symm

private lemma transPoint_symm_apply {p q y : P} (hpq : p ≠ q)
    (hy : y ∉ joinLine L hpq) (x : P) :
    transPoint hpq.symm (joinLine_symm (L := L) hpq ▸ transOffMap_not_mem hpq hy)
      (transPoint hpq hy x) = x := by
  set y' := transOffMap hpq y hy
  have hy' : y' ∉ joinLine L hpq.symm := joinLine_symm (L := L) hpq ▸ transOffMap_not_mem hpq hy
  have hyy' : y ≠ y' := (transOffMap_ne_self hpq hy).symm
  have hs : transOffMap hpq.symm y' hy' = y := transOffMap_symm_apply hpq hy
  have hy'y_eq :
      joinLine L (transOffMap_ne_self hpq.symm hy').symm = joinLine L hyy'.symm := by
    simp only [hs]
  by_cases hx₀ : x ∈ joinLine L hpq
  · have hx₁ : x ∉ joinLine L hyy' := transOffMap_not_mem_trace hpq hy hx₀
    rw [transPoint_eq_off_l₁ hpq hy hx₁]
    set x' := transOffMap hyy' x hx₁
    have hx'₁ : x' ∉ joinLine L (transOffMap_ne_self hpq.symm hy').symm := by
      rw [hy'y_eq]; exact joinLine_symm (L := L) hyy' ▸ transOffMap_not_mem hyy' hx₁
    rw [transPoint_eq_off_l₁ hpq.symm hy' hx'₁]
    have hgoal : transOffMap (transOffMap_ne_self hpq.symm hy').symm x' hx'₁ = x := by
      simp only [hs]; exact transOffMap_symm_apply hyy' hx₁
    exact hgoal
  · rw [transPoint_eq_off_l₀ hpq hy hx₀]
    have hx'₀ : transOffMap hpq x hx₀ ∉ joinLine L hpq.symm :=
      joinLine_symm (L := L) hpq ▸ transOffMap_not_mem hpq hx₀
    rw [transPoint_eq_off_l₀ hpq.symm hy' hx'₀]
    exact transOffMap_symm_apply hpq hx₀

private noncomputable def transEquiv {p q y : P} (hpq : p ≠ q)
    (hy : y ∉ joinLine L hpq) : P ≃ P where
  toFun := transPoint hpq hy
  invFun := transPoint hpq.symm (joinLine_symm (L := L) hpq ▸ transOffMap_not_mem hpq hy)
  left_inv := transPoint_symm_apply hpq hy
  right_inv := fun x ↦ by
    have hy' : transOffMap hpq y hy ∉ joinLine L hpq.symm :=
      joinLine_symm (L := L) hpq ▸ transOffMap_not_mem hpq hy
    have h := transPoint_symm_apply hpq.symm hy' x
    have hs : transOffMap hpq.symm (transOffMap hpq y hy) hy' = y := transOffMap_symm_apply hpq hy
    simpa [hs] using h

private lemma transPoint_mem_parallel_trace {p q y : P} (hpq : p ≠ q)
    (hy : y ∉ joinLine L hpq) (x : P) :
    transPoint hpq hy x ∈ parallelLineThrough x (joinLine L hpq) := by
  by_cases hx₀ : x ∈ joinLine L hpq
  · have hx₁ := transOffMap_not_mem_trace hpq hy hx₀
    rw [transPoint_eq_off_l₁ hpq hy hx₁,
      ← parallelLineThrough_eq_of_parallel (transOffMap_parallel_trace hpq hy)]
    exact transOffMap_mem_trace _ hx₁
  · rw [transPoint_eq_off_l₀ hpq hy hx₀]; exact transOffMap_mem_trace hpq hx₀

private lemma transPoint_ne_self {p q y : P} (hpq : p ≠ q)
    (hy : y ∉ joinLine L hpq) (x : P) :
    transPoint hpq hy x ≠ x := by
  by_cases hx₀ : x ∈ joinLine L hpq
  · have hx₁ := transOffMap_not_mem_trace hpq hy hx₀
    rw [transPoint_eq_off_l₁ hpq hy hx₁]; exact transOffMap_ne_self _ hx₁
  · rw [transPoint_eq_off_l₀ hpq hy hx₀]; exact transOffMap_ne_self hpq hx₀

private lemma transOffMap_parallel_joinLine {p q a b : P} (hpq : p ≠ q)
    (ha : a ∉ joinLine L hpq) (hb : b ∉ joinLine L hpq) (hab : a ≠ b)
    (ha'b' : transOffMap hpq a ha ≠ transOffMap hpq b hb) :
    Parallel P (joinLine L ha'b') (joinLine L hab) := by
  set a' := transOffMap hpq a ha
  set b' := transOffMap hpq b hb
  set l₀ := joinLine L hpq
  have haa' : a ≠ a' := (transOffMap_ne_self hpq ha).symm
  have hbb' : b ≠ b' := (transOffMap_ne_self hpq hb).symm
  have hpa : p ≠ a := fun e ↦ ha (e ▸ left_mem_joinLine hpq)
  have hpb : p ≠ b := fun e ↦ hb (e ▸ left_mem_joinLine hpq)
  have ha' : a' ∉ l₀ := transOffMap_not_mem hpq ha
  have hb' : b' ∉ l₀ := transOffMap_not_mem hpq hb
  have hqa' : q ≠ a' := fun e ↦ ha' (by rw [← e]; exact right_mem_joinLine hpq)
  have hqb' : q ≠ b' := fun e ↦ hb' (by rw [← e]; exact right_mem_joinLine hpq)
  have hpar_aa' : Parallel P (joinLine L haa') l₀ :=
    parallel_joinLine_parallelLineThrough (transOffMap_mem_trace hpq ha) haa'
  have hpar_bb' : Parallel P (joinLine L hbb') l₀ :=
    parallel_joinLine_parallelLineThrough (transOffMap_mem_trace hpq hb) hbb'
  by_cases hp_ab : p ∈ joinLine L hab
  · have hl_eq : joinLine L hab = joinLine L hpa :=
      (eq_joinLine_of_mem hpa hp_ab (left_mem_joinLine hab)).symm
    have hq_mem : q ∈ parallelLineThrough a' (joinLine L hab) := by
      have hm : a' ∈ parallelLineThrough q (joinLine L hpa.symm) := transOffMap_mem_side hpq ha
      have hpar1 : Parallel P (parallelLineThrough q (joinLine L hpa.symm)) (joinLine L hab) :=
        hl_eq ▸ joinLine_symm (L := L) hpa ▸ parallel_parallelLineThrough q (joinLine L hpa.symm)
      have heq : parallelLineThrough q (joinLine L hpa.symm) =
          parallelLineThrough a' (joinLine L hab) :=
        parallelLineThrough_unique hm hpar1.symm
      exact heq ▸ mem_parallelLineThrough q (joinLine L hpa.symm)
    have hb'_mem : b' ∈ parallelLineThrough a' (joinLine L hab) := by
      have hl_b : joinLine L hab = joinLine L hpb :=
        (eq_joinLine_of_mem hpb hp_ab (right_mem_joinLine hab)).symm
      have hl_b' : joinLine L hpb.symm = joinLine L hab := (joinLine_symm hpb).symm.trans hl_b.symm
      have hpar2 : Parallel P (joinLine L hpb.symm) (parallelLineThrough a' (joinLine L hab)) := by
        rw [hl_b']; exact (parallel_parallelLineThrough a' (joinLine L hab)).symm
      have heq : parallelLineThrough a' (joinLine L hab) =
          parallelLineThrough q (joinLine L hpb.symm) :=
        parallelLineThrough_unique hq_mem hpar2
      exact heq.symm ▸ transOffMap_mem_side hpq hb
    exact parallel_joinLine_parallelLineThrough hb'_mem ha'b'
  · by_cases hpar_ab_l₀ : Parallel P (joinLine L hab) l₀
    · have hl_aa' : joinLine L hab = joinLine L haa' :=
        (hpar_ab_l₀.trans hpar_aa'.symm).eq_of_mem
          (left_mem_joinLine hab) (left_mem_joinLine haa')
      have hl_bb' : joinLine L hab = joinLine L hbb' :=
        (hpar_ab_l₀.trans hpar_bb'.symm).eq_of_mem
          (right_mem_joinLine hab) (left_mem_joinLine hbb')
      rw [eq_joinLine_of_mem ha'b'
        (hl_aa' ▸ right_mem_joinLine haa') (hl_bb' ▸ right_mem_joinLine hbb')]
    · have hl₀_ne_aa' : l₀ ≠ joinLine L haa' := fun e ↦ ha (by rw [e]; exact left_mem_joinLine haa')
      have hl₀_ne_bb' : l₀ ≠ joinLine L hbb' := fun e ↦ hb (by rw [e]; exact left_mem_joinLine hbb')
      have haa'_ne_bb' : joinLine L haa' ≠ joinLine L hbb' := fun e ↦ hpar_ab_l₀ (by
        have h1 : joinLine L hab = joinLine L haa' :=
          eq_joinLine_of_mem hab (left_mem_joinLine haa') (e ▸ left_mem_joinLine (L := L) hbb')
        rw [h1]; exact hpar_aa')
      have hpar_pa : Parallel P (joinLine L hpa) (joinLine L hqa') :=
        joinLine_symm (L := L) hpa.symm ▸
          (parallel_joinLine_parallelLineThrough (transOffMap_mem_side hpq ha) hqa').symm
      have hdist_pa : joinLine L hpa ≠ joinLine L hqa' := fun e ↦ ha (by
        have hq : q ∈ joinLine L hpa := e ▸ left_mem_joinLine (L := L) hqa'
        have hl : joinLine L hpa = l₀ := (eq_joinLine_of_mem hpq (left_mem_joinLine hpa) hq).symm
        rw [← hl]; exact right_mem_joinLine hpa)
      have hpar_pb : Parallel P (joinLine L hpb) (joinLine L hqb') :=
        joinLine_symm (L := L) hpb.symm ▸
          (parallel_joinLine_parallelLineThrough (transOffMap_mem_side hpq hb) hqb').symm
      have hdist_pb : joinLine L hpb ≠ joinLine L hqb' := fun e ↦ hb (by
        have hq : q ∈ joinLine L hpb := e ▸ left_mem_joinLine (L := L) hqb'
        have hl : joinLine L hpb = l₀ := (eq_joinLine_of_mem hpq (left_mem_joinLine hpb) hq).symm
        rw [← hl]; exact right_mem_joinLine hpb)
      have hdes : IsDesarguesian L a p b a' q b' :=
        { ab_ne := hpa.symm, bc_ne := hpb, ac_ne := hab,
          a'b'_ne := hqa'.symm, b'c'_ne := hqb', a'c'_ne := ha'b',
          aa'_ne := haa', bb'_ne := hpq, cc'_ne := hbb',
          lines_distinct_ab := hl₀_ne_aa'.symm,
          lines_distinct_bc := hl₀_ne_bb',
          lines_distinct_ac := haa'_ne_bb',
          perspective := Or.inl ⟨hpar_aa', hpar_bb'.symm⟩,
          parallel_ab := joinLine_symm (L := L) hpa ▸ joinLine_symm (L := L) hqa' ▸ hpar_pa,
          distinct_ab := fun e ↦
            hdist_pa ((joinLine_symm hpa).trans (e.trans (joinLine_symm hqa').symm)),
          parallel_bc := hpar_pb, distinct_bc := hdist_pb }
      exact (IsDesarguesAffinePlane.desargues hdes).symm

private lemma transPoint_parallel_joinLine_of_mem_l₀_l₁ {p q y a b : P} (hpq : p ≠ q)
    (hy : y ∉ joinLine L hpq) (ha₀ : a ∈ joinLine L hpq)
    (hb₀ : b ∉ joinLine L hpq)
    (hb₁ : b ∈ joinLine L (transOffMap_ne_self hpq hy).symm)
    (hab : a ≠ b)
    (ha'b' : transPoint hpq hy a ≠ transPoint hpq hy b) :
    Parallel P (joinLine L ha'b') (joinLine L hab) := by
  set e := transEquiv hpq hy
  set l₀ := joinLine L hpq
  set y' := transOffMap hpq y hy
  have hyy' : y ≠ y' := (transOffMap_ne_self hpq hy).symm
  set l₁ := joinLine L hyy'
  have hpar_l₁_l₀ : Parallel P l₁ l₀ :=
    parallel_joinLine_parallelLineThrough (transOffMap_mem_trace hpq hy) hyy'
  have ha₁ : a ∉ l₁ := fun h ↦ hy (hpar_l₁_l₀.eq_of_mem h ha₀ ▸ left_mem_joinLine _)
  have hea : e a = transOffMap hyy' a ha₁ := transPoint_eq_off_l₁ hpq hy ha₁
  have heb : e b = transOffMap hpq b hb₀ := transPoint_eq_off_l₀ hpq hy hb₀
  by_cases hex_x : ∃ x : P, x ∉ l₀ ∧ x ∉ l₁
  · obtain ⟨x, hx₀, hx₁⟩ := hex_x
    have hxa : x ≠ a := fun h ↦ hx₀ (h ▸ ha₀)
    have hxb : x ≠ b := fun h ↦ hx₁ (h ▸ hb₁)
    have hex_a : e x ≠ e a := e.injective.ne hxa
    have hex_b : e x ≠ e b := e.injective.ne hxb
    have hxx' : x ≠ e x := (transPoint_ne_self hpq hy x).symm
    have haa' : a ≠ e a := (transPoint_ne_self hpq hy a).symm
    have hbb' : b ≠ e b := (transPoint_ne_self hpq hy b).symm
    have hex_off₁ : e x = transOffMap hyy' x hx₁ := transPoint_eq_off_l₁ hpq hy hx₁
    have hex_off₀ : e x = transOffMap hpq x hx₀ := transPoint_eq_off_l₀ hpq hy hx₀
    have hpar_xa : Parallel P (joinLine L hex_a) (joinLine L hxa) := by
      have h1 := transOffMap_parallel_joinLine hyy' hx₁ ha₁ hxa
        (by rw [← hex_off₁, ← hea]; exact hex_a)
      simpa only [hex_off₁, hea] using h1
    have hpar_xb : Parallel P (joinLine L hex_b) (joinLine L hxb) := by
      have h1 := transOffMap_parallel_joinLine hpq hx₀ hb₀ hxb
        (by rw [← hex_off₀, ← heb]; exact hex_b)
      simpa only [hex_off₀, heb] using h1
    have htr_x : Parallel P (joinLine L hxx') l₀ :=
      parallel_joinLine_parallelLineThrough (transPoint_mem_parallel_trace hpq hy x) hxx'
    have htr_a : joinLine L haa' = l₀ :=
      eq_joinLine_of_mem haa' ha₀
        (parallelLineThrough_eq_self ha₀ ▸ transPoint_mem_parallel_trace hpq hy a)
    have htr_b : joinLine L hbb' = l₁ :=
      eq_joinLine_of_mem hbb' hb₁
        (parallelLineThrough_eq_self hb₁ ▸
          parallelLineThrough_eq_of_parallel hpar_l₁_l₀.symm ▸
            transPoint_mem_parallel_trace hpq hy b)
    have hdes : IsDesarguesian L a x b (e a) (e x) (e b) :=
      { ab_ne := hxa.symm, bc_ne := hxb, ac_ne := hab,
        a'b'_ne := hex_a.symm, b'c'_ne := hex_b, a'c'_ne := ha'b',
        aa'_ne := haa', bb'_ne := hxx', cc'_ne := hbb',
        lines_distinct_ab := fun h ↦ hx₀ (by
          rw [htr_a] at h; exact h ▸ left_mem_joinLine (L := L) hxx'),
        lines_distinct_bc := fun h ↦ hx₁ (by
          rw [htr_b] at h; rw [← h]; exact left_mem_joinLine hxx'),
        lines_distinct_ac := fun h ↦ hy (by
          rw [htr_a, htr_b] at h
          exact hpar_l₁_l₀.eq_of_mem (by rw [← h]; exact right_mem_joinLine hpq)
            (right_mem_joinLine hpq) ▸ left_mem_joinLine hyy'),
        perspective := Or.inl
          ⟨by rw [htr_a]; exact htr_x.symm,
           by rw [htr_b]; exact htr_x.trans hpar_l₁_l₀.symm⟩,
        parallel_ab := joinLine_symm (L := L) hxa ▸ joinLine_symm (L := L) hex_a ▸ hpar_xa.symm,
        distinct_ab := fun h ↦ hx₀ (by
          have ha'_mem : e a ∈ joinLine L hxa := by
            rw [joinLine_symm hxa, h]; exact left_mem_joinLine hex_a.symm
          have hl : joinLine L hxa = l₀ :=
            (eq_joinLine_of_mem haa' (right_mem_joinLine hxa) ha'_mem).symm.trans htr_a
          rw [← hl]; exact left_mem_joinLine hxa),
        parallel_bc := hpar_xb.symm,
        distinct_bc := fun h ↦ hx₁ (by
          have hb'_mem : e b ∈ joinLine L hxb := by rw [h]; exact right_mem_joinLine hex_b
          have hl : joinLine L hxb = l₁ :=
            (eq_joinLine_of_mem hbb' (right_mem_joinLine hxb) hb'_mem).symm.trans htr_b
          rw [← hl]; exact left_mem_joinLine hxb) }
    exact (IsDesarguesAffinePlane.desargues hdes).symm
  · have ha'₀ : e a ∈ l₀ :=
      parallelLineThrough_eq_self ha₀ ▸ transPoint_mem_parallel_trace hpq hy a
    have hb'₁ : e b ∈ l₁ :=
      parallelLineThrough_eq_self hb₁ ▸
        parallelLineThrough_eq_of_parallel hpar_l₁_l₀.symm ▸
          transPoint_mem_parallel_trace hpq hy b
    have hb'₀ : e b ∉ l₀ := fun h ↦
      hy (hpar_l₁_l₀.eq_of_mem hb'₁ h ▸ left_mem_joinLine hyy')
    refine Or.inr fun w ⟨hw', hw⟩ ↦ ?_
    by_cases hw₀ : w ∈ l₀
    · have hne' : joinLine L ha'b' ≠ l₀ := fun h ↦ hb'₀ (h ▸ right_mem_joinLine ha'b')
      have hne : joinLine L hab ≠ l₀ := fun h ↦ hb₀ (h ▸ right_mem_joinLine hab)
      have hw_ea : w = e a :=
        PartialLinear.eq_of_ne_line hne' hw' (left_mem_joinLine ha'b') hw₀ ha'₀
      have hw_a : w = a :=
        PartialLinear.eq_of_ne_line hne hw (left_mem_joinLine hab) hw₀ ha₀
      exact transPoint_ne_self hpq hy a (hw_ea.symm.trans hw_a)
    · have hw₁ : w ∈ l₁ := Classical.byContradiction fun hw₁ ↦ hex_x ⟨w, hw₀, hw₁⟩
      have ha'₁ : e a ∉ l₁ := fun h ↦ hy (hpar_l₁_l₀.eq_of_mem h ha'₀ ▸ left_mem_joinLine _)
      have hne' : joinLine L ha'b' ≠ l₁ := fun h ↦ ha'₁ (by
        change transPoint hpq hy a ∈ l₁; rw [← h]; exact left_mem_joinLine ha'b')
      have hne : joinLine L hab ≠ l₁ := fun h ↦ ha₁ (h ▸ left_mem_joinLine (L := L) hab)
      have hw_eb : w = e b :=
        PartialLinear.eq_of_ne_line hne' hw' (right_mem_joinLine ha'b') hw₁ hb'₁
      have hw_b : w = b :=
        PartialLinear.eq_of_ne_line hne hw (right_mem_joinLine hab) hw₁ hb₁
      exact transPoint_ne_self hpq hy b (hw_eb.symm.trans hw_b)

private lemma transPoint_parallel_joinLine {p q y : P} (hpq : p ≠ q)
    (hy : y ∉ joinLine L hpq) {a b : P} (hab : a ≠ b) :
    Parallel P (joinLine L ((transEquiv hpq hy).injective.ne hab)) (joinLine L hab) := by
  set e := transEquiv hpq hy
  set l₀ := joinLine L hpq
  set y' := transOffMap hpq y hy
  have hyy' : y ≠ y' := (transOffMap_ne_self hpq hy).symm
  set l₁ := joinLine L hyy'
  by_cases ha₀ : a ∈ l₀
  · by_cases hb₀ : b ∈ l₀
    · have ha'₀ : e a ∈ l₀ :=
        parallelLineThrough_eq_self ha₀ ▸ transPoint_mem_parallel_trace hpq hy a
      have hb'₀ : e b ∈ l₀ :=
        parallelLineThrough_eq_self hb₀ ▸ transPoint_mem_parallel_trace hpq hy b
      rw [eq_joinLine_of_mem (e.injective.ne hab) ha'₀ hb'₀, eq_joinLine_of_mem hab ha₀ hb₀]
    · by_cases hb₁ : b ∈ l₁
      · exact transPoint_parallel_joinLine_of_mem_l₀_l₁ hpq hy ha₀ hb₀ hb₁ hab (e.injective.ne hab)
      · have ha₁ : a ∉ l₁ := transOffMap_not_mem_trace hpq hy ha₀
        have hea : e a = transOffMap hyy' a ha₁ := transPoint_eq_off_l₁ hpq hy ha₁
        have heb : e b = transOffMap hyy' b hb₁ := transPoint_eq_off_l₁ hpq hy hb₁
        simpa only [hea, heb] using transOffMap_parallel_joinLine hyy' ha₁ hb₁ hab
          (by rw [← hea, ← heb]; exact e.injective.ne hab)
  · by_cases hb₀ : b ∈ l₀
    · rw [joinLine_symm (e.injective.ne hab), joinLine_symm hab]
      by_cases ha₁ : a ∈ l₁
      · exact transPoint_parallel_joinLine_of_mem_l₀_l₁ hpq hy hb₀ ha₀ ha₁ hab.symm
          (e.injective.ne hab).symm
      · have hb₁ : b ∉ l₁ := transOffMap_not_mem_trace hpq hy hb₀
        have heb : e b = transOffMap hyy' b hb₁ := transPoint_eq_off_l₁ hpq hy hb₁
        have hea : e a = transOffMap hyy' a ha₁ := transPoint_eq_off_l₁ hpq hy ha₁
        simpa only [heb, hea] using transOffMap_parallel_joinLine hyy' hb₁ ha₁ hab.symm
          (by rw [← heb, ← hea]; exact (e.injective.ne hab).symm)
    · have hea : e a = transOffMap hpq a ha₀ := transPoint_eq_off_l₀ hpq hy ha₀
      have heb : e b = transOffMap hpq b hb₀ := transPoint_eq_off_l₀ hpq hy hb₀
      simpa only [hea, heb] using transOffMap_parallel_joinLine hpq ha₀ hb₀ hab
        (by rw [← hea, ← heb]; exact e.injective.ne hab)

private theorem exists_translation_of_ne {p q : P} (hpq : p ≠ q) :
    ∃ φ : Collineation P L, IsTranslation φ ∧ φ.pointEquiv p = q := by
  obtain ⟨y, hy⟩ := exists_point_not_mem (joinLine L hpq)
  let e := transEquiv hpq hy
  let φ := dilatationOfPointEquiv e (transPoint_parallel_joinLine hpq hy)
  refine ⟨φ, ⟨isDilatation_dilatationOfPointEquiv e _, Or.inr fun x ↦ ?_⟩, ?_⟩
  · exact transPoint_ne_self hpq hy x
  · exact transPoint_apply_left hpq hy

/-- In a Desargues affine plane, for any two points `p` and `q` there exists a unique translation
mapping `p` to `q`. -/
theorem existsUnique_translation (p q : P) :
    ∃! φ : Collineation P L, IsTranslation φ ∧ φ.pointEquiv p = q := by
  by_cases hpq : p = q
  · subst hpq
    exact ⟨1, ⟨isTranslation_one, rfl⟩, fun φ ⟨hφ, hfp⟩ ↦
      hφ.eq_of_apply_eq isTranslation_one hfp⟩
  · obtain ⟨φ, hφ, hp⟩ := exists_translation_of_ne (L := L) hpq
    exact ⟨φ, ⟨hφ, hp⟩, fun ψ ⟨hψ, hψp⟩ ↦ hψ.eq_of_apply_eq hφ (hψp.trans hp.symm)⟩

end TranslationExistence

section TranslationAPI

variable {P L : Type*} [Membership P L] [IsDesarguesAffinePlane P L]

/-- The unique translation of a Desargues affine plane mapping `p` to `q`. -/
noncomputable def translationBetween (p q : P) : Collineation P L :=
  (existsUnique_translation p q).choose

/-- Definitional unfolding of `translationBetween`. -/
lemma translationBetween_def (p q : P) :
    translationBetween (L := L) p q = (existsUnique_translation p q).choose := rfl

/-- `translationBetween p q` is a translation. -/
theorem isTranslation_translationBetween (p q : P) :
    IsTranslation (translationBetween (L := L) p q) :=
  (existsUnique_translation p q).choose_spec.1.1

/-- `translationBetween p q` maps `p` to `q`. -/
@[simp] theorem translationBetween_apply (p q : P) :
    (translationBetween (L := L) p q).pointEquiv p = q :=
  (existsUnique_translation p q).choose_spec.1.2

/-- The translation from `p` to itself is the identity collineation. -/
@[simp] theorem translationBetween_self (p : P) :
    translationBetween (L := L) p p = 1 :=
  ((existsUnique_translation p p).unique
    (existsUnique_translation p p).choose_spec.1 ⟨isTranslation_one, rfl⟩)

/-- Composing `translationBetween p q` followed by `translationBetween q r` yields
`translationBetween p r`. -/
@[simp] theorem translationBetween_mul (p q r : P) :
    translationBetween (L := L) q r * translationBetween p q = translationBetween p r := by
  refine ((existsUnique_translation p r).unique ⟨?_, ?_⟩
    (existsUnique_translation p r).choose_spec.1)
  · exact (isTranslation_translationBetween q r).mul (isTranslation_translationBetween p q)
  · simp

/-- The inverse of `translationBetween p q` is `translationBetween q p`. -/
@[simp] theorem translationBetween_inv (p q : P) :
    (translationBetween (L := L) p q)⁻¹ = translationBetween q p :=
  inv_eq_of_mul_eq_one_left (by simp)

private theorem translationBetween_comm_of_not_parallel {p₁ q₁ p₂ q₂ : P}
    (h1 : translationBetween (L := L) p₁ q₁ ≠ 1)
    (h2 : translationBetween (L := L) p₂ q₂ ≠ 1)
    (hnp : ∀ A : P,
      ¬ Parallel P
        (joinLine L (((isTranslation_translationBetween (L := L) p₁ q₁).2.resolve_left h1) A))
        (joinLine L (((isTranslation_translationBetween (L := L) p₂ q₂).2.resolve_left h2) A))) :
    translationBetween (L := L) p₁ q₁ * translationBetween p₂ q₂ =
      translationBetween p₂ q₂ * translationBetween p₁ q₁ := by
  set τ₁ := translationBetween (L := L) p₁ q₁
  set τ₂ := translationBetween (L := L) p₂ q₂
  have hτ₁ : IsTranslation τ₁ := isTranslation_translationBetween p₁ q₁
  have hτ₂ : IsTranslation τ₂ := isTranslation_translationBetween p₂ q₂
  obtain ⟨A, -, -⟩ := AffinePlane.nontrivial_points (P := P) (L := L)
  set B := τ₁.pointEquiv A
  set C := τ₂.pointEquiv A
  set D := τ₁.pointEquiv C
  set E := τ₂.pointEquiv B
  have hBA : B ≠ A := (hτ₁.2.resolve_left h1) A
  have hCA : C ≠ A := (hτ₂.2.resolve_left h2) A
  have hDC : D ≠ C := (hτ₁.2.resolve_left h1) C
  have hEB : E ≠ B := (hτ₂.2.resolve_left h2) B
  have hDB : D ≠ B := τ₁.pointEquiv.injective.ne hCA
  have hEC : E ≠ C := τ₂.pointEquiv.injective.ne hBA
  have hpar_DB_CA : Parallel P (joinLine L hDB) (joinLine L hCA) := by
    have hl : τ₁.lineEquiv (joinLine L hCA) = joinLine L hDB :=
      Collineation.lineEquiv_joinLine τ₁ hCA
    exact hl ▸ hτ₁.1 (joinLine L hCA)
  have hpar_EB_DB : Parallel P (joinLine L hEB) (joinLine L hDB) :=
    (hτ₂.parallel_trace h2 B A).trans hpar_DB_CA.symm
  have hl_EB_DB : joinLine L hEB = joinLine L hDB :=
    hpar_EB_DB.eq_of_mem (right_mem_joinLine hEB) (right_mem_joinLine hDB)
  have hpar_EC_BA : Parallel P (joinLine L hEC) (joinLine L hBA) := by
    have hl : τ₂.lineEquiv (joinLine L hBA) = joinLine L hEC :=
      Collineation.lineEquiv_joinLine τ₂ hBA
    exact hl ▸ hτ₂.1 (joinLine L hBA)
  have hpar_EC_DC : Parallel P (joinLine L hEC) (joinLine L hDC) :=
    hpar_EC_BA.trans (hτ₁.parallel_trace h1 A C)
  have hl_EC_DC : joinLine L hEC = joinLine L hDC :=
    hpar_EC_DC.eq_of_mem (right_mem_joinLine hEC) (right_mem_joinLine hDC)
  have hnp_DB_DC : ¬ Parallel P (joinLine L hDB) (joinLine L hDC) := fun hpar ↦
    hnp A ((hτ₁.parallel_trace h1 A C).trans (hpar.symm.trans hpar_DB_CA))
  have hne_lines : joinLine L hDB ≠ joinLine L hDC := fun e ↦ hnp_DB_DC (e ▸ Parallel.refl _)
  have hDE : D = E :=
    PartialLinear.eq_of_ne_line hne_lines
      (left_mem_joinLine hDB) (hl_EB_DB ▸ left_mem_joinLine hEB)
      (left_mem_joinLine hDC) (hl_EC_DC ▸ left_mem_joinLine hEC)
  exact (hτ₁.mul hτ₂).eq_of_apply_eq (hτ₂.mul hτ₁) (p := A) hDE

/-- **Commutativity of translations** (Artin's theorem): any two translations of a Desargues
affine plane commute. -/
theorem translationBetween_comm (p₁ q₁ p₂ q₂ : P) :
    translationBetween (L := L) p₁ q₁ * translationBetween p₂ q₂ =
      translationBetween p₂ q₂ * translationBetween p₁ q₁ := by
  set τ₁ := translationBetween (L := L) p₁ q₁
  set τ₂ := translationBetween (L := L) p₂ q₂
  by_cases h1 : τ₁ = 1
  · simp [h1]
  by_cases h2 : τ₂ = 1
  · simp [h2]
  have hτ₁ : IsTranslation τ₁ := isTranslation_translationBetween p₁ q₁
  have hτ₂ : IsTranslation τ₂ := isTranslation_translationBetween p₂ q₂
  obtain ⟨A, -, -⟩ := AffinePlane.nontrivial_points (P := P) (L := L)
  set l := joinLine L ((hτ₁.2.resolve_left h1) A)
  by_cases hpar : Parallel P l (joinLine L ((hτ₂.2.resolve_left h2) A))
  · obtain ⟨B, hB⟩ := exists_point_not_mem l
    set σ := translationBetween (L := L) A B
    have hAB : A ≠ B := fun e ↦ hB (e ▸ right_mem_joinLine _)
    have hσ_ne : σ ≠ 1 := fun e ↦ hAB (by
      have h := translationBetween_apply (L := L) A B
      simp only [σ, e, Collineation.one_pointEquiv, Equiv.refl_apply] at h
      exact h)
    have hσ : IsTranslation σ := isTranslation_translationBetween A B
    have hnp_σ_l : ∀ X : P,
        ¬ Parallel P l (joinLine L ((hσ.2.resolve_left hσ_ne) X)) := by
      intro X hp
      have hp' : Parallel P l (joinLine L ((hσ.2.resolve_left hσ_ne) A)) :=
        hp.trans (hσ.parallel_trace hσ_ne X A)
      have hBA_eq : joinLine L ((hσ.2.resolve_left hσ_ne) A) = joinLine L hAB.symm := by
        simp only [σ, translationBetween_apply]
      rw [hBA_eq] at hp'
      exact hB (hp'.eq_of_mem (right_mem_joinLine _) (right_mem_joinLine hAB.symm) ▸
        left_mem_joinLine hAB.symm)
    have hcomm₁ : τ₁ * σ = σ * τ₁ :=
      translationBetween_comm_of_not_parallel h1 hσ_ne fun X ↦ fun hp ↦
        hnp_σ_l X ((hτ₁.parallel_trace h1 A X).trans hp)
    have hcomm₂ : τ₂ * σ = σ * τ₂ :=
      translationBetween_comm_of_not_parallel h2 hσ_ne fun X ↦ fun hp ↦
        hnp_σ_l X (hpar.trans ((hτ₂.parallel_trace h2 A X).trans hp))
    have hτ₂σ : IsTranslation (τ₂ * σ) := hτ₂.mul hσ
    have hB_l : τ₂.lineEquiv l = l :=
      (hτ₂.1 l).eq_of_mem
        (τ₂.mem_iff.mpr (right_mem_joinLine _))
        (by
          have hpar_A : joinLine L ((hτ₂.2.resolve_left h2) A) = l :=
            hpar.symm.eq_of_mem (right_mem_joinLine _) (right_mem_joinLine _)
          rw [← hpar_A]
          exact left_mem_joinLine (L := L) ((hτ₂.2.resolve_left h2) A))
    have hτ₂B : τ₂.pointEquiv B ∉ l := fun hm ↦
      hB (τ₂.mem_iff.mp (hB_l.symm ▸ hm))
    have hτ₂σ_ne : τ₂ * σ ≠ 1 := fun e ↦ hτ₂B (by
      have hp : (τ₂ * σ).pointEquiv A = A := by simp [e]
      simp only [Collineation.mul_pointEquiv, Equiv.Perm.coe_mul, Function.comp_apply,
        σ, translationBetween_apply] at hp
      exact hp ▸ right_mem_joinLine _)
    have hτ₂σ_eq : τ₂ * σ = translationBetween (L := L) A ((τ₂ * σ).pointEquiv A) :=
      ((existsUnique_translation A ((τ₂ * σ).pointEquiv A)).unique
        ⟨hτ₂σ, rfl⟩ (existsUnique_translation A _).choose_spec.1)
    have hcomm₃ : τ₁ * (τ₂ * σ) = (τ₂ * σ) * τ₁ := by
      rw [hτ₂σ_eq]
      refine translationBetween_comm_of_not_parallel h1 ?_ fun X ↦ fun hp ↦ ?_
      · rw [← hτ₂σ_eq]; exact hτ₂σ_ne
      · have hp' : Parallel P l (joinLine L ((hτ₂σ.2.resolve_left hτ₂σ_ne) A)) := by
          have h1' := (hτ₁.parallel_trace h1 A X).trans hp
          have h2' := ((isTranslation_translationBetween (L := L) A _).parallel_trace
            (by rw [← hτ₂σ_eq]; exact hτ₂σ_ne) X A)
          have hl_eq : joinLine L ((hτ₂σ.2.resolve_left hτ₂σ_ne) A) =
              joinLine L (((isTranslation_translationBetween (L := L) A _).2.resolve_left
                (by rw [← hτ₂σ_eq]; exact hτ₂σ_ne)) A) := by
            simp only [translationBetween_apply]
          exact h1'.trans (hl_eq ▸ h2')
        have hpt : (τ₂ * σ).pointEquiv A = τ₂.pointEquiv B := by
          simp [σ]
        have hl_A : joinLine L ((hτ₂σ.2.resolve_left hτ₂σ_ne) A) =
            joinLine L (show τ₂.pointEquiv B ≠ A from fun e ↦ hτ₂B (e ▸ right_mem_joinLine _)) := by
          simp only [hpt]
        rw [hl_A] at hp'
        exact hτ₂B (hp'.eq_of_mem (right_mem_joinLine _) (right_mem_joinLine _) ▸
          left_mem_joinLine _)
    have hcalc : (τ₁ * τ₂) * σ = (τ₂ * τ₁) * σ := by
      calc
        (τ₁ * τ₂) * σ = τ₁ * (τ₂ * σ) := mul_assoc τ₁ τ₂ σ
        _ = (τ₂ * σ) * τ₁ := hcomm₃
        _ = τ₂ * (σ * τ₁) := mul_assoc τ₂ σ τ₁
        _ = τ₂ * (τ₁ * σ) := by rw [hcomm₁]
        _ = (τ₂ * τ₁) * σ := (mul_assoc τ₂ τ₁ σ).symm
    exact mul_right_cancel hcalc
  · exact translationBetween_comm_of_not_parallel h1 h2 fun X ↦ fun hp ↦
      hpar ((hτ₁.parallel_trace h1 A X).trans (hp.trans (hτ₂.parallel_trace h2 X A)))

end TranslationAPI

section CentralDilatationExistenceAndAPI

variable {P L : Type*} [Membership P L] [IsDesarguesAffinePlane P L]

private lemma dilOff_not_parallel {O I x : P} (A : P) (hOI : O ≠ I) (hx : x ∉ joinLine L hOI) :
    ¬ Parallel P
      (joinLine L (show x ≠ O from fun e ↦ hx (by rw [e]; exact left_mem_joinLine hOI)))
      (parallelLineThrough A
        (joinLine L (show x ≠ I from fun e ↦ hx (by rw [e]; exact right_mem_joinLine hOI)))) := by
  have hxO : x ≠ O := fun e ↦ hx (by rw [e]; exact left_mem_joinLine hOI)
  have hxI : x ≠ I := fun e ↦ hx (by rw [e]; exact right_mem_joinLine hOI)
  intro hpar
  have hpar' : Parallel P (joinLine L hxO) (joinLine L hxI) :=
    hpar.trans (parallel_parallelLineThrough A (joinLine L hxI))
  have heq : joinLine L hxO = joinLine L hxI :=
    hpar'.eq_of_mem (left_mem_joinLine hxO) (left_mem_joinLine hxI)
  have hI_mem : I ∈ joinLine L hxO := heq ▸ right_mem_joinLine hxI
  exact hx (eq_joinLine_of_mem hOI (right_mem_joinLine hxO) hI_mem ▸ left_mem_joinLine hxO)

private noncomputable def dilOffMap {O I x : P} (A : P) (hOI : O ≠ I)
    (hx : x ∉ joinLine L hOI) : P :=
  interLine (dilOff_not_parallel A hOI hx)

private lemma dilOffMap_mem_ray {O I x : P} (A : P) (hOI : O ≠ I) (hx : x ∉ joinLine L hOI) :
    dilOffMap A hOI hx ∈
      joinLine L (show x ≠ O from fun e ↦ hx (by rw [e]; exact left_mem_joinLine hOI)) :=
  interLine_mem_left _

private lemma dilOffMap_mem_side {O I x : P} (A : P) (hOI : O ≠ I) (hx : x ∉ joinLine L hOI) :
    dilOffMap A hOI hx ∈
      parallelLineThrough A
        (joinLine L (show x ≠ I from fun e ↦ hx (by rw [e]; exact right_mem_joinLine hOI))) :=
  interLine_mem_right _

private lemma dilOffMap_ne_origin {O I A x : P} (hOI : O ≠ I) (hOA : O ≠ A)
    (hA : A ∈ joinLine L hOI) (hx : x ∉ joinLine L hOI) :
    dilOffMap A hOI hx ≠ O := by
  intro heq
  have hxI : x ≠ I := fun e ↦ hx (by rw [e]; exact right_mem_joinLine hOI)
  have hO_mem : O ∈ parallelLineThrough A (joinLine L hxI) := by
    have hm := dilOffMap_mem_side A hOI hx
    rwa [heq] at hm
  have hl_eq : parallelLineThrough A (joinLine L hxI) = joinLine L hOI :=
    (eq_joinLine_of_mem hOA hO_mem (mem_parallelLineThrough A (joinLine L hxI))).symm.trans
      (eq_joinLine_of_mem hOA (left_mem_joinLine hOI) hA)
  have hpar : Parallel P (joinLine L hOI) (joinLine L hxI) :=
    hl_eq ▸ parallel_parallelLineThrough A (joinLine L hxI)
  have heq_l : joinLine L hOI = joinLine L hxI :=
    hpar.eq_of_mem (right_mem_joinLine hOI) (right_mem_joinLine hxI)
  exact hx (heq_l ▸ left_mem_joinLine hxI)

private lemma dilOffMap_not_mem {O I A x : P} (hOI : O ≠ I) (hOA : O ≠ A)
    (hA : A ∈ joinLine L hOI) (hx : x ∉ joinLine L hOI) :
    dilOffMap A hOI hx ∉ joinLine L hOI := by
  intro hm
  have hxO : x ≠ O := fun e ↦ hx (by rw [e]; exact left_mem_joinLine hOI)
  have hx'O : dilOffMap A hOI hx ≠ O := dilOffMap_ne_origin hOI hOA hA hx
  have hl : joinLine L hxO = joinLine L hOI :=
    (eq_joinLine_of_mem hx'O (dilOffMap_mem_ray A hOI hx) (right_mem_joinLine hxO)).symm.trans
      (eq_joinLine_of_mem hx'O hm (left_mem_joinLine hOI))
  exact hx (hl ▸ left_mem_joinLine hxO)

private lemma dilOffMap_ne_self {O I A x : P} (hOI : O ≠ I) (hIA : I ≠ A)
    (hA : A ∈ joinLine L hOI) (hx : x ∉ joinLine L hOI) :
    dilOffMap A hOI hx ≠ x := by
  intro heq
  have hxI : x ≠ I := fun e ↦ hx (by rw [e]; exact right_mem_joinLine hOI)
  have hxm : x ∈ parallelLineThrough A (joinLine L hxI) := by
    have hm := dilOffMap_mem_side A hOI hx
    rwa [heq] at hm
  have hl : parallelLineThrough A (joinLine L hxI) = joinLine L hxI :=
    (parallel_parallelLineThrough A (joinLine L hxI)).eq_of_mem hxm (left_mem_joinLine hxI)
  have hA_mem : A ∈ joinLine L hxI := hl ▸ mem_parallelLineThrough A (joinLine L hxI)
  have hl_eq : joinLine L hxI = joinLine L hOI :=
    (eq_joinLine_of_mem hIA (right_mem_joinLine hxI) hA_mem).symm.trans
      (eq_joinLine_of_mem hIA (right_mem_joinLine hOI) hA)
  exact hx (hl_eq ▸ left_mem_joinLine hxI)

private lemma dilOffMap_symm_apply {O I A x : P} (hOI : O ≠ I) (hOA : O ≠ A)
    (hA : A ∈ joinLine L hOI) (hx : x ∉ joinLine L hOI) :
    dilOffMap I hOA
      (show dilOffMap A hOI hx ∉ joinLine L hOA from by
        rw [eq_joinLine_of_mem hOA (left_mem_joinLine hOI) hA]
        exact dilOffMap_not_mem hOI hOA hA hx) = x := by
  set x' := dilOffMap A hOI hx
  have hl_eq : joinLine L hOA = joinLine L hOI :=
    eq_joinLine_of_mem hOA (left_mem_joinLine hOI) hA
  have hx' : x' ∉ joinLine L hOA := by rw [hl_eq]; exact dilOffMap_not_mem hOI hOA hA hx
  have hxO : x ≠ O := fun e ↦ hx (by rw [e]; exact left_mem_joinLine hOI)
  have hxI : x ≠ I := fun e ↦ hx (by rw [e]; exact right_mem_joinLine hOI)
  have hx'O : x' ≠ O := dilOffMap_ne_origin hOI hOA hA hx
  have hx'A : x' ≠ A := fun e ↦ hx' (by rw [e]; exact right_mem_joinLine hOA)
  have h1 : x ∈ joinLine L hx'O := by
    have hl : joinLine L hx'O = joinLine L hxO :=
      eq_joinLine_of_mem hx'O (dilOffMap_mem_ray A hOI hx) (right_mem_joinLine hxO)
    rw [hl]; exact left_mem_joinLine hxO
  have h2 : x ∈ parallelLineThrough I (joinLine L hx'A) := by
    have hpar_side : Parallel P (joinLine L hx'A) (joinLine L hxI) :=
      joinLine_symm (L := L) hx'A ▸
        parallel_joinLine_parallelLineThrough (dilOffMap_mem_side A hOI hx) hx'A.symm
    have heq : parallelLineThrough I (joinLine L hx'A) = joinLine L hxI :=
      (parallelLineThrough_eq_of_parallel hpar_side).trans
        (parallelLineThrough_eq_self (right_mem_joinLine hxI))
    rw [heq]; exact left_mem_joinLine hxI
  exact (interLine_unique (dilOff_not_parallel I hOA hx') h1 h2).symm

private lemma dilOffMap_eq_dilOffMap {O I A B x : P} (hOI : O ≠ I) (hOA : O ≠ A) (hIA : I ≠ A)
    (hA : A ∈ joinLine L hOI) (hB : B ∉ joinLine L hOI)
    (hx₀ : x ∉ joinLine L hOI)
    (hxB : x ∉ joinLine L (show O ≠ B from fun e ↦ hB (by rw [← e]; exact left_mem_joinLine hOI))) :
    dilOffMap A hOI hx₀ =
      dilOffMap (dilOffMap A hOI hB)
        (show O ≠ B from fun e ↦ hB (by rw [← e]; exact left_mem_joinLine hOI)) hxB := by
  set B' := dilOffMap A hOI hB
  set x₁ := dilOffMap A hOI hx₀
  set l₀ := joinLine L hOI
  have hOB : O ≠ B := fun e ↦ hB (by rw [← e]; exact left_mem_joinLine hOI)
  have hOB' : O ≠ B' := (dilOffMap_ne_origin hOI hOA hA hB).symm
  have hB'O : B' ≠ O := hOB'.symm
  have hxO : x ≠ O := fun e ↦ hx₀ (by rw [e]; exact left_mem_joinLine hOI)
  set lB := joinLine L hOB
  set rx := joinLine L hxO
  have hB'_lB : B' ∈ lB := by
    dsimp only [lB]; rw [joinLine_symm hOB]; exact dilOffMap_mem_ray A hOI hB
  have hx₁_rx : x₁ ∈ rx := dilOffMap_mem_ray A hOI hx₀
  have hB'_not_l₀ : B' ∉ l₀ := dilOffMap_not_mem hOI hOA hA hB
  have hx₁_not_l₀ : x₁ ∉ l₀ := dilOffMap_not_mem hOI hOA hA hx₀
  have hIB : I ≠ B := fun e ↦ hB (by rw [← e]; exact right_mem_joinLine hOI)
  have hBx : B ≠ x := fun e ↦ hxB (by rw [← e]; exact right_mem_joinLine hOB)
  have hIx : I ≠ x := fun e ↦ hx₀ (by rw [← e]; exact right_mem_joinLine hOI)
  have hAB' : A ≠ B' := fun e ↦ hB'_not_l₀ (by rw [← e]; exact hA)
  have hAx₁ : A ≠ x₁ := fun e ↦ hx₁_not_l₀ (by rw [← e]; exact hA)
  have hB'x₁ : B' ≠ x₁ := by
    intro e
    have hl : rx = lB :=
      (eq_joinLine_of_mem hB'O (by rw [e]; exact hx₁_rx) (right_mem_joinLine hxO)).symm.trans
        (eq_joinLine_of_mem hB'O hB'_lB (left_mem_joinLine hOB))
    exact hxB (by rw [← hl]; exact left_mem_joinLine hxO)
  have hBB' : B ≠ B' := (dilOffMap_ne_self hOI hIA hA hB).symm
  have hxx₁ : x ≠ x₁ := (dilOffMap_ne_self hOI hIA hA hx₀).symm
  have hl_BB' : joinLine L hBB' = lB := eq_joinLine_of_mem hBB' (right_mem_joinLine hOB) hB'_lB
  have hl_xx₁ : joinLine L hxx₁ = rx := eq_joinLine_of_mem hxx₁ (left_mem_joinLine hxO) hx₁_rx
  have hl₀_ne_lB : l₀ ≠ lB := fun e ↦ hB (by rw [e]; exact right_mem_joinLine hOB)
  have hlB_ne_rx : lB ≠ rx := fun e ↦ hxB (by rw [e]; exact left_mem_joinLine hxO)
  have hl₀_ne_rx : l₀ ≠ rx := fun e ↦ hx₀ (by rw [e]; exact left_mem_joinLine hxO)
  have hpar_IB : Parallel P (joinLine L hIB) (joinLine L hAB') :=
    joinLine_symm (L := L) hIB.symm ▸
      (parallel_joinLine_parallelLineThrough (dilOffMap_mem_side A hOI hB) hAB').symm
  have hdist_IB : joinLine L hIB ≠ joinLine L hAB' := fun e ↦ hB (by
    have hA' : A ∈ joinLine L hIB := by rw [e]; exact left_mem_joinLine hAB'
    have hl : joinLine L hIB = l₀ :=
      (eq_joinLine_of_mem hIA (left_mem_joinLine hIB) hA').symm.trans
        (eq_joinLine_of_mem hIA (right_mem_joinLine hOI) hA)
    rw [← hl]; exact right_mem_joinLine hIB)
  have hpar_Ix : Parallel P (joinLine L hIx) (joinLine L hAx₁) :=
    joinLine_symm (L := L) hIx.symm ▸
      (parallel_joinLine_parallelLineThrough (dilOffMap_mem_side A hOI hx₀) hAx₁).symm
  have hdist_Ix : joinLine L hIx ≠ joinLine L hAx₁ := fun e ↦ hx₀ (by
    have hA' : A ∈ joinLine L hIx := by rw [e]; exact left_mem_joinLine hAx₁
    have hl : joinLine L hIx = l₀ :=
      (eq_joinLine_of_mem hIA (left_mem_joinLine hIx) hA').symm.trans
        (eq_joinLine_of_mem hIA (right_mem_joinLine hOI) hA)
    rw [← hl]; exact right_mem_joinLine hIx)
  have hl_IA : joinLine L hIA = l₀ := eq_joinLine_of_mem hIA (right_mem_joinLine hOI) hA
  have hdes : IsDesarguesian L B I x B' A x₁ :=
    { ab_ne := hIB.symm, bc_ne := hIx, ac_ne := hBx,
      a'b'_ne := hAB'.symm, b'c'_ne := hAx₁, a'c'_ne := hB'x₁,
      aa'_ne := hBB', bb'_ne := hIA, cc'_ne := hxx₁,
      lines_distinct_ab := by rw [hl_BB', hl_IA]; exact hl₀_ne_lB.symm,
      lines_distinct_bc := by rw [hl_IA, hl_xx₁]; exact hl₀_ne_rx,
      lines_distinct_ac := by rw [hl_BB', hl_xx₁]; exact hlB_ne_rx,
      perspective := Or.inr ⟨O,
        by rw [hl_BB']; exact left_mem_joinLine hOB,
        by rw [hl_IA]; exact left_mem_joinLine hOI,
        by rw [hl_xx₁]; exact right_mem_joinLine hxO⟩,
      parallel_ab := joinLine_symm (L := L) hIB ▸ joinLine_symm (L := L) hAB' ▸ hpar_IB,
      distinct_ab := fun e ↦
        hdist_IB ((joinLine_symm hIB).trans (e.trans (joinLine_symm hAB').symm)),
      parallel_bc := hpar_Ix, distinct_bc := hdist_Ix }
  have hpar_Bx : Parallel P (joinLine L hBx) (joinLine L hB'x₁) :=
    IsDesarguesAffinePlane.desargues hdes
  have hm_side : x₁ ∈ parallelLineThrough B' (joinLine L hBx.symm) := by
    have heq : joinLine L hB'x₁ = parallelLineThrough B' (joinLine L hBx.symm) :=
      parallelLineThrough_unique (left_mem_joinLine hB'x₁)
        ((joinLine_symm (L := L) hBx.symm ▸ hpar_Bx).trans (Parallel.refl _))
    rw [← heq]; exact right_mem_joinLine hB'x₁
  exact interLine_unique (dilOff_not_parallel B' hOB hxB) hx₁_rx hm_side

private noncomputable def dilPoint {O I : P} (A B : P) (hOI : O ≠ I)
    (hB : B ∉ joinLine L hOI) (x : P) : P := by
  classical
  have hOB : O ≠ B := fun e ↦ hB (by rw [← e]; exact left_mem_joinLine hOI)
  have hne_l : joinLine L hOI ≠ joinLine L hOB :=
    fun e ↦ hB (by rw [e]; exact right_mem_joinLine hOB)
  exact if hxO : x = O then O
  else if hx₀ : x ∈ joinLine L hOI then
    dilOffMap (dilOffMap A hOI hB) hOB
      fun hxB ↦ hxO (PartialLinear.eq_of_ne_line hne_l
        hx₀ (left_mem_joinLine hOI) hxB (left_mem_joinLine hOB))
  else
    dilOffMap A hOI hx₀

private lemma dilPoint_origin {O I : P} (A B : P) (hOI : O ≠ I)
    (hB : B ∉ joinLine L hOI) :
    dilPoint A B hOI hB O = O := by
  simp [dilPoint]

private lemma dilPoint_eq_off_l₀ {O I x : P} (A B : P) (hOI : O ≠ I)
    (hB : B ∉ joinLine L hOI) (hx₀ : x ∉ joinLine L hOI) :
    dilPoint A B hOI hB x = dilOffMap A hOI hx₀ := by
  have hxO : x ≠ O := fun e ↦ hx₀ (by rw [e]; exact left_mem_joinLine hOI)
  by_cases h1 : x = O
  · exact absurd h1 hxO
  · simp [dilPoint, h1, hx₀]

private lemma dilPoint_eq_off_lB {O I A B x : P} (hOI : O ≠ I) (hOA : O ≠ A) (hIA : I ≠ A)
    (hA : A ∈ joinLine L hOI) (hB : B ∉ joinLine L hOI) (hxO : x ≠ O)
    (hxB : x ∉ joinLine L (show O ≠ B from fun e ↦ hB (by rw [← e]; exact left_mem_joinLine hOI))) :
    dilPoint A B hOI hB x =
      dilOffMap (dilOffMap A hOI hB)
        (show O ≠ B from fun e ↦ hB (by rw [← e]; exact left_mem_joinLine hOI)) hxB := by
  rw [dilPoint]
  split_ifs with h1 hx₀
  · exact absurd h1 hxO
  · rfl
  · exact dilOffMap_eq_dilOffMap hOI hOA hIA hA hB hx₀ hxB

private lemma dilPoint_unit {O I A B : P} (hOI : O ≠ I) (hOA : O ≠ A) (hIA : I ≠ A)
    (hA : A ∈ joinLine L hOI) (hB : B ∉ joinLine L hOI) :
    dilPoint A B hOI hB I = A := by
  have hOB : O ≠ B := fun e ↦ hB (by rw [← e]; exact left_mem_joinLine hOI)
  have hIB : I ∉ joinLine L hOB := fun hm ↦ hB (by
    have hl : joinLine L hOB = joinLine L hOI :=
      (eq_joinLine_of_mem hOI.symm hm (left_mem_joinLine hOB)).symm.trans (joinLine_symm hOI.symm)
    rw [← hl]; exact right_mem_joinLine hOB)
  rw [dilPoint_eq_off_lB hOI hOA hIA hA hB hOI.symm hIB]
  set B' := dilOffMap A hOI hB
  have h1 : A ∈ joinLine L (show I ≠ O from hOI.symm) := joinLine_symm (L := L) hOI ▸ hA
  have h2 : A ∈ parallelLineThrough B'
      (joinLine L (show I ≠ B from fun e ↦ hIB (by rw [e]; exact right_mem_joinLine hOB))) := by
    have hIB' : I ≠ B := fun e ↦ hIB (by rw [e]; exact right_mem_joinLine hOB)
    have hpar_side : Parallel P (joinLine L hIB') (parallelLineThrough A (joinLine L hIB'.symm)) :=
      joinLine_symm (L := L) hIB' ▸ (parallel_parallelLineThrough A (joinLine L hIB'.symm)).symm
    have heq : parallelLineThrough A (joinLine L hIB'.symm) =
        parallelLineThrough B' (joinLine L hIB') :=
      parallelLineThrough_unique (dilOffMap_mem_side A hOI hB) hpar_side
    rw [← heq]; exact mem_parallelLineThrough A (joinLine L hIB'.symm)
  exact (interLine_unique (dilOff_not_parallel B' hOB hIB) h1 h2).symm

private lemma dilPoint_symm_apply {O I A B : P} (hOI : O ≠ I) (hOA : O ≠ A) (hIA : I ≠ A)
    (hA : A ∈ joinLine L hOI) (hB : B ∉ joinLine L hOI) (x : P) :
    dilPoint I (dilOffMap A hOI hB) hOA
      (show dilOffMap A hOI hB ∉ joinLine L hOA from by
        rw [eq_joinLine_of_mem hOA (left_mem_joinLine hOI) hA]
        exact dilOffMap_not_mem hOI hOA hA hB)
      (dilPoint A B hOI hB x) = x := by
  have hl_eq : joinLine L hOA = joinLine L hOI :=
    eq_joinLine_of_mem hOA (left_mem_joinLine hOI) hA
  set B' := dilOffMap A hOI hB
  have hB' : B' ∉ joinLine L hOA := by rw [hl_eq]; exact dilOffMap_not_mem hOI hOA hA hB
  have hOB : O ≠ B := fun e ↦ hB (by rw [← e]; exact left_mem_joinLine hOI)
  have hOB' : O ≠ B' := (dilOffMap_ne_origin hOI hOA hA hB).symm
  have hlB_eq : joinLine L hOB' = joinLine L hOB :=
    (joinLine_symm hOB').trans
      ((eq_joinLine_of_mem hOB'.symm (dilOffMap_mem_ray A hOI hB)
        (right_mem_joinLine (L := L) hOB.symm)).trans (joinLine_symm hOB.symm))
  by_cases hxO : x = O
  · subst hxO; simp [dilPoint_origin]
  have hne_l : joinLine L hOI ≠ joinLine L hOB :=
    fun e ↦ hB (by rw [e]; exact right_mem_joinLine hOB)
  by_cases hx₀ : x ∈ joinLine L hOI
  · have hxB : x ∉ joinLine L hOB := fun hm ↦ hxO (PartialLinear.eq_of_ne_line hne_l
      hx₀ (left_mem_joinLine hOI) hm (left_mem_joinLine hOB))
    rw [dilPoint_eq_off_lB hOI hOA hIA hA hB hxO hxB]
    set x' := dilOffMap B' hOB hxB
    have hB'_lB : B' ∈ joinLine L hOB := joinLine_symm (L := L) hOB ▸ dilOffMap_mem_ray A hOI hB
    have hx'O : x' ≠ O := dilOffMap_ne_origin hOB hOB' hB'_lB hxB
    have hx'B' : x' ∉ joinLine L hOB' := by rw [hlB_eq]; exact dilOffMap_not_mem hOB hOB' hB'_lB hxB
    have hI_lOA : I ∈ joinLine L hOA := by rw [hl_eq]; exact right_mem_joinLine hOI
    rw [dilPoint_eq_off_lB hOA hOI hIA.symm hI_lOA hB' hx'O hx'B']
    have hs : dilOffMap I hOA hB' = B := dilOffMap_symm_apply hOI hOA hA hB
    have hfun : ∀ (h : O ≠ B') (hx' : x' ∉ joinLine L h), dilOffMap B h hx' = x :=
      fun _ _ ↦ dilOffMap_symm_apply hOB hOB' hB'_lB hxB
    rw [hs]; exact hfun _ hx'B'
  · rw [dilPoint_eq_off_l₀ A B hOI hB hx₀]
    have hx'₀ : dilOffMap A hOI hx₀ ∉ joinLine L hOA := by
      rw [hl_eq]; exact dilOffMap_not_mem hOI hOA hA hx₀
    rw [dilPoint_eq_off_l₀ I B' hOA hB' hx'₀]
    exact dilOffMap_symm_apply hOI hOA hA hx₀

private noncomputable def dilEquiv {O I A B : P} (hOI : O ≠ I) (hOA : O ≠ A) (hIA : I ≠ A)
    (hA : A ∈ joinLine L hOI) (hB : B ∉ joinLine L hOI) : P ≃ P where
  toFun := dilPoint A B hOI hB
  invFun := dilPoint I (dilOffMap A hOI hB) hOA
    (show dilOffMap A hOI hB ∉ joinLine L hOA from by
      rw [eq_joinLine_of_mem hOA (left_mem_joinLine hOI) hA]
      exact dilOffMap_not_mem hOI hOA hA hB)
  left_inv := dilPoint_symm_apply hOI hOA hIA hA hB
  right_inv := fun x ↦ by
    have hl_eq : joinLine L hOA = joinLine L hOI :=
      eq_joinLine_of_mem hOA (left_mem_joinLine hOI) hA
    have hB' : dilOffMap A hOI hB ∉ joinLine L hOA := by
      rw [hl_eq]; exact dilOffMap_not_mem hOI hOA hA hB
    have hI : I ∈ joinLine L hOA := by rw [hl_eq]; exact right_mem_joinLine hOI
    have h := dilPoint_symm_apply hOA hOI hIA.symm hI hB' x
    have hs : dilOffMap I hOA hB' = B := dilOffMap_symm_apply hOI hOA hA hB
    simpa [hs] using h

private lemma dilOffMap_parallel_joinLine {O I A a b : P} (hOI : O ≠ I) (hOA : O ≠ A)
    (hIA : I ≠ A) (hA : A ∈ joinLine L hOI)
    (ha : a ∉ joinLine L hOI) (hb : b ∉ joinLine L hOI) (hab : a ≠ b)
    (hO_ab : O ∉ joinLine L hab)
    (ha'b' : dilOffMap A hOI ha ≠ dilOffMap A hOI hb) :
    Parallel P (joinLine L ha'b') (joinLine L hab) := by
  set a' := dilOffMap A hOI ha
  set b' := dilOffMap A hOI hb
  set l₀ := joinLine L hOI
  have haO : a ≠ O := fun e ↦ ha (by rw [e]; exact left_mem_joinLine hOI)
  have hbO : b ≠ O := fun e ↦ hb (by rw [e]; exact left_mem_joinLine hOI)
  have haI : a ≠ I := fun e ↦ ha (by rw [e]; exact right_mem_joinLine hOI)
  have hbI : b ≠ I := fun e ↦ hb (by rw [e]; exact right_mem_joinLine hOI)
  have ha' : a' ∉ l₀ := dilOffMap_not_mem hOI hOA hA ha
  have hb' : b' ∉ l₀ := dilOffMap_not_mem hOI hOA hA hb
  have hAa' : A ≠ a' := fun e ↦ ha' (by rw [← e]; exact hA)
  have hAb' : A ≠ b' := fun e ↦ hb' (by rw [← e]; exact hA)
  have haa' : a ≠ a' := (dilOffMap_ne_self hOI hIA hA ha).symm
  have hbb' : b ≠ b' := (dilOffMap_ne_self hOI hIA hA hb).symm
  have hl_aa' : joinLine L haa' = joinLine L haO :=
    eq_joinLine_of_mem haa' (left_mem_joinLine haO) (dilOffMap_mem_ray A hOI ha)
  have hl_bb' : joinLine L hbb' = joinLine L hbO :=
    eq_joinLine_of_mem hbb' (left_mem_joinLine hbO) (dilOffMap_mem_ray A hOI hb)
  have hl₀_ne_aO : l₀ ≠ joinLine L haO := fun e ↦ ha (by rw [e]; exact left_mem_joinLine haO)
  have hl₀_ne_bO : l₀ ≠ joinLine L hbO := fun e ↦ hb (by rw [e]; exact left_mem_joinLine hbO)
  have haO_ne_bO : joinLine L haO ≠ joinLine L hbO := fun e ↦ hO_ab (by
    have hl : joinLine L hab = joinLine L haO :=
      eq_joinLine_of_mem hab (left_mem_joinLine haO) (by rw [e]; exact left_mem_joinLine hbO)
    rw [hl]; exact right_mem_joinLine haO)
  have hpar_Ia : Parallel P (joinLine L haI.symm) (joinLine L hAa') :=
    joinLine_symm (L := L) haI ▸
      (parallel_joinLine_parallelLineThrough (dilOffMap_mem_side A hOI ha) hAa').symm
  have hdist_Ia : joinLine L haI.symm ≠ joinLine L hAa' := fun e ↦ ha (by
    have hA' : A ∈ joinLine L haI.symm := by rw [e]; exact left_mem_joinLine (L := L) hAa'
    have hl : joinLine L haI.symm = l₀ :=
      (eq_joinLine_of_mem hIA (left_mem_joinLine haI.symm) hA').symm.trans
        (eq_joinLine_of_mem hIA (right_mem_joinLine hOI) hA)
    rw [← hl]; exact right_mem_joinLine haI.symm)
  have hpar_Ib : Parallel P (joinLine L hbI.symm) (joinLine L hAb') :=
    joinLine_symm (L := L) hbI ▸
      (parallel_joinLine_parallelLineThrough (dilOffMap_mem_side A hOI hb) hAb').symm
  have hdist_Ib : joinLine L hbI.symm ≠ joinLine L hAb' := fun e ↦ hb (by
    have hA' : A ∈ joinLine L hbI.symm := by rw [e]; exact left_mem_joinLine (L := L) hAb'
    have hl : joinLine L hbI.symm = l₀ :=
      (eq_joinLine_of_mem hIA (left_mem_joinLine hbI.symm) hA').symm.trans
        (eq_joinLine_of_mem hIA (right_mem_joinLine hOI) hA)
    rw [← hl]; exact right_mem_joinLine hbI.symm)
  have hl_IA : joinLine L hIA = l₀ := eq_joinLine_of_mem hIA (right_mem_joinLine hOI) hA
  have hdes : IsDesarguesian L a I b a' A b' :=
    { ab_ne := haI, bc_ne := hbI.symm, ac_ne := hab,
      a'b'_ne := hAa'.symm, b'c'_ne := hAb', a'c'_ne := ha'b',
      aa'_ne := haa', bb'_ne := hIA, cc'_ne := hbb',
      lines_distinct_ab := by rw [hl_aa', hl_IA]; exact hl₀_ne_aO.symm,
      lines_distinct_bc := by rw [hl_IA, hl_bb']; exact hl₀_ne_bO,
      lines_distinct_ac := by rw [hl_aa', hl_bb']; exact haO_ne_bO,
      perspective := Or.inr ⟨O,
        by rw [hl_aa']; exact right_mem_joinLine haO,
        by rw [hl_IA]; exact left_mem_joinLine hOI,
        by rw [hl_bb']; exact right_mem_joinLine hbO⟩,
      parallel_ab := joinLine_symm (L := L) haI.symm ▸ joinLine_symm (L := L) hAa' ▸ hpar_Ia,
      distinct_ab := fun e ↦
        hdist_Ia ((joinLine_symm haI.symm).trans (e.trans (joinLine_symm hAa').symm)),
      parallel_bc := hpar_Ib, distinct_bc := hdist_Ib }
  exact (IsDesarguesAffinePlane.desargues hdes).symm

private lemma dilPoint_parallel_of_not_mem_ray {O I A B C a b : P} (hOI : O ≠ I) (hOA : O ≠ A)
    (hIA : I ≠ A) (hA : A ∈ joinLine L hOI) (hB : B ∉ joinLine L hOI)
    (hC₀ : C ∉ joinLine L hOI)
    (hCB : C ∉ joinLine L (show O ≠ B from fun e ↦ hB (by rw [← e]; exact left_mem_joinLine hOI)))
    (haO : a ≠ O) (hbO : b ≠ O)
    (haC : a ∉ joinLine L (show O ≠ C from fun e ↦ hC₀ (by rw [← e]; exact left_mem_joinLine hOI)))
    (hbC : b ∉ joinLine L (show O ≠ C from fun e ↦ hC₀ (by rw [← e]; exact left_mem_joinLine hOI)))
    (hab : a ≠ b) (hO_ab : O ∉ joinLine L hab) :
    Parallel P (joinLine L ((dilEquiv hOI hOA hIA hA hB).injective.ne hab)) (joinLine L hab) := by
  set e := dilEquiv hOI hOA hIA hA hB
  have hOB : O ≠ B := fun e' ↦ hB (by rw [← e']; exact left_mem_joinLine hOI)
  have hOC : O ≠ C := fun e' ↦ hC₀ (by rw [← e']; exact left_mem_joinLine hOI)
  set B' := dilOffMap A hOI hB
  set C' := dilOffMap A hOI hC₀
  have hOC' : O ≠ C' := (dilOffMap_ne_origin hOI hOA hA hC₀).symm
  have hCC' : C ≠ C' := (dilOffMap_ne_self hOI hIA hA hC₀).symm
  have hC'_lC : C' ∈ joinLine L hOC := joinLine_symm (L := L) hOC ▸ dilOffMap_mem_ray A hOI hC₀
  have hagree : ∀ (x : P) (hxO : x ≠ O) (hxC : x ∉ joinLine L hOC),
      e x = dilOffMap C' hOC hxC := by
    intro x hxO hxC
    by_cases hx₀ : x ∈ joinLine L hOI
    · have hne_l : joinLine L hOI ≠ joinLine L hOB :=
        fun e' ↦ hB (by rw [e']; exact right_mem_joinLine hOB)
      have hxB : x ∉ joinLine L hOB := fun hm ↦ hxO (PartialLinear.eq_of_ne_line hne_l
        hx₀ (left_mem_joinLine hOI) hm (left_mem_joinLine hOB))
      change dilPoint A B hOI hB x = _
      rw [dilPoint_eq_off_lB hOI hOA hIA hA hB hxO hxB]
      have hOB' : O ≠ B' := (dilOffMap_ne_origin hOI hOA hA hB).symm
      have hBB' : B ≠ B' := (dilOffMap_ne_self hOI hIA hA hB).symm
      have hB'_lB : B' ∈ joinLine L hOB := joinLine_symm (L := L) hOB ▸ dilOffMap_mem_ray A hOI hB
      have hC'_eq : C' = dilOffMap B' hOB hCB := dilOffMap_eq_dilOffMap hOI hOA hIA hA hB hC₀ hCB
      simpa only [hC'_eq] using dilOffMap_eq_dilOffMap hOB hOB' hBB' hB'_lB hCB hxB hxC
    · change dilPoint A B hOI hB x = _
      rw [dilPoint_eq_off_l₀ A B hOI hB hx₀]
      exact dilOffMap_eq_dilOffMap hOI hOA hIA hA hC₀ hx₀ hxC
  have hea : e a = dilOffMap C' hOC haC := hagree a haO haC
  have heb : e b = dilOffMap C' hOC hbC := hagree b hbO hbC
  simpa only [hea, heb] using dilOffMap_parallel_joinLine hOC hOC' hCC' hC'_lC haC hbC hab hO_ab
    (by rw [← hea, ← heb]; exact e.injective.ne hab)

private lemma dilPoint_parallel_of_mem_l₀ {O I A B a b : P} (hOI : O ≠ I) (hOA : O ≠ A)
    (hIA : I ≠ A) (hA : A ∈ joinLine L hOI) (hB : B ∉ joinLine L hOI)
    (ha₀ : a ∈ joinLine L hOI) (hb₀ : b ∉ joinLine L hOI) (hab : a ≠ b)
    (hO_ab : O ∉ joinLine L hab) :
    Parallel P (joinLine L ((dilEquiv hOI hOA hIA hA hB).injective.ne hab)) (joinLine L hab) := by
  set e := dilEquiv hOI hOA hIA hA hB
  set l₀ := joinLine L hOI
  have hOB : O ≠ B := fun e' ↦ hB (by rw [← e']; exact left_mem_joinLine hOI)
  set lB := joinLine L hOB
  have haO : a ≠ O := fun h ↦ hO_ab (by rw [← h]; exact left_mem_joinLine hab)
  have hbO : b ≠ O := fun h ↦ hO_ab (by rw [← h]; exact right_mem_joinLine hab)
  have hne_l₀_lB : l₀ ≠ lB := fun h ↦ hB (by rw [h]; exact right_mem_joinLine hOB)
  have haB : a ∉ lB := fun haB ↦ haO (PartialLinear.eq_of_ne_line hne_l₀_lB
    ha₀ (left_mem_joinLine hOI) haB (left_mem_joinLine hOB))
  by_cases hbB : b ∈ lB
  · have hnp_l₀_lB : ¬ Parallel P l₀ lB :=
      not_parallel_of_mem_not_mem (left_mem_joinLine hOI) (left_mem_joinLine hOB)
        (right_mem_joinLine hOI) fun hI ↦ hB (by
          have hl : lB = l₀ :=
            (eq_joinLine_of_mem hOI.symm hI (left_mem_joinLine hOB)).symm.trans
              (joinLine_symm hOI.symm)
          rw [← hl]; exact right_mem_joinLine hOB)
    obtain ⟨C, hC₀, hCB⟩ := exists_point_not_mem_union_of_not_parallel hnp_l₀_lB
    have hOC : O ≠ C := fun h ↦ hC₀ (by rw [← h]; exact left_mem_joinLine hOI)
    have hne_l₀_lC : l₀ ≠ joinLine L hOC := fun h ↦ hC₀ (by rw [h]; exact right_mem_joinLine hOC)
    have hne_lB_lC : lB ≠ joinLine L hOC := fun h ↦ hCB (by rw [h]; exact right_mem_joinLine hOC)
    have haC : a ∉ joinLine L hOC := fun haC ↦ haO (PartialLinear.eq_of_ne_line hne_l₀_lC
      ha₀ (left_mem_joinLine hOI) haC (left_mem_joinLine hOC))
    have hbC : b ∉ joinLine L hOC := fun hbC ↦ hbO (PartialLinear.eq_of_ne_line hne_lB_lC
      hbB (left_mem_joinLine hOB) hbC (left_mem_joinLine hOC))
    exact dilPoint_parallel_of_not_mem_ray hOI hOA hIA hA hB hC₀ hCB haO hbO haC hbC hab hO_ab
  · set B' := dilOffMap A hOI hB
    have hOB' : O ≠ B' := (dilOffMap_ne_origin hOI hOA hA hB).symm
    have hBB' : B ≠ B' := (dilOffMap_ne_self hOI hIA hA hB).symm
    have hB'_lB : B' ∈ joinLine L hOB := joinLine_symm (L := L) hOB ▸ dilOffMap_mem_ray A hOI hB
    have hea : e a = dilOffMap B' hOB haB := dilPoint_eq_off_lB hOI hOA hIA hA hB haO haB
    have heb : e b = dilOffMap B' hOB hbB := by
      change dilPoint A B hOI hB b = _
      rw [dilPoint_eq_off_l₀ A B hOI hB hb₀]
      exact dilOffMap_eq_dilOffMap hOI hOA hIA hA hB hb₀ hbB
    simpa only [hea, heb] using dilOffMap_parallel_joinLine hOB hOB' hBB' hB'_lB haB hbB hab hO_ab
      (by rw [← hea, ← heb]; exact e.injective.ne hab)

private lemma dilPoint_parallel_joinLine {O I A B : P} (hOI : O ≠ I) (hOA : O ≠ A) (hIA : I ≠ A)
    (hA : A ∈ joinLine L hOI) (hB : B ∉ joinLine L hOI) {a b : P} (hab : a ≠ b) :
    Parallel P (joinLine L ((dilEquiv hOI hOA hIA hA hB).injective.ne hab)) (joinLine L hab) := by
  set e := dilEquiv hOI hOA hIA hA hB
  set l₀ := joinLine L hOI
  have hOB : O ≠ B := fun e' ↦ hB (by rw [← e']; exact left_mem_joinLine hOI)
  set lB := joinLine L hOB
  have hne_l₀_lB : l₀ ≠ lB := fun h ↦ hB (by rw [h]; exact right_mem_joinLine hOB)
  by_cases hO_ab : (O : P) ∈ joinLine L hab
  · have hmem_image : ∀ x : P, x ∈ joinLine L hab → e x ∈ joinLine L hab := by
      intro x hx
      by_cases hxO : x = O
      · rw [hxO]; change dilPoint A B hOI hB O ∈ joinLine L hab; rw [dilPoint_origin]; exact hO_ab
      · by_cases hx₀ : x ∈ l₀
        · have hl_eq : joinLine L hab = l₀ :=
            (eq_joinLine_of_mem hxO hx hO_ab).symm.trans
              (eq_joinLine_of_mem hxO hx₀ (left_mem_joinLine hOI))
          have hxB : x ∉ lB := fun hxB ↦ hxO (PartialLinear.eq_of_ne_line hne_l₀_lB
            hx₀ (left_mem_joinLine hOI) hxB (left_mem_joinLine hOB))
          have hex : e x = dilOffMap (dilOffMap A hOI hB) hOB hxB :=
            dilPoint_eq_off_lB hOI hOA hIA hA hB hxO hxB
          rw [hl_eq, hex]
          have hray : joinLine L (show x ≠ O from hxO) = l₀ :=
            eq_joinLine_of_mem hxO hx₀ (left_mem_joinLine hOI)
          rw [← hray]; exact dilOffMap_mem_ray (dilOffMap A hOI hB) hOB hxB
        · have hl_eq : joinLine L hab = joinLine L hxO := (eq_joinLine_of_mem hxO hx hO_ab).symm
          have hex : e x = dilOffMap A hOI hx₀ := dilPoint_eq_off_l₀ A B hOI hB hx₀
          rw [hl_eq, hex]; exact dilOffMap_mem_ray A hOI hx₀
    rw [eq_joinLine_of_mem (e.injective.ne hab)
      (hmem_image a (left_mem_joinLine hab)) (hmem_image b (right_mem_joinLine hab))]
  · by_cases ha₀ : a ∈ l₀
    · have hb₀ : b ∉ l₀ := fun hb₀ ↦ hO_ab
        (by rw [eq_joinLine_of_mem hab ha₀ hb₀]; exact left_mem_joinLine hOI)
      exact dilPoint_parallel_of_mem_l₀ hOI hOA hIA hA hB ha₀ hb₀ hab hO_ab
    · by_cases hb₀ : b ∈ l₀
      · rw [joinLine_symm (e.injective.ne hab), joinLine_symm hab]
        exact dilPoint_parallel_of_mem_l₀ hOI hOA hIA hA hB hb₀ ha₀ hab.symm
          fun hO_ba ↦ hO_ab (joinLine_symm (L := L) hab ▸ hO_ba)
      · have hea : e a = dilOffMap A hOI ha₀ := dilPoint_eq_off_l₀ A B hOI hB ha₀
        have heb : e b = dilOffMap A hOI hb₀ := dilPoint_eq_off_l₀ A B hOI hB hb₀
        simpa only [hea, heb] using dilOffMap_parallel_joinLine hOI hOA hIA hA ha₀ hb₀ hab hO_ab
          (by rw [← hea, ← heb]; exact e.injective.ne hab)

private theorem exists_centralDilatation_of_ne {O I A : P} (hOI : O ≠ I) (hOA : O ≠ A)
    (hIA : I ≠ A) (hA : A ∈ joinLine L hOI) :
    ∃ δ : Collineation P L, IsDilatation δ ∧ δ.pointEquiv O = O ∧ δ.pointEquiv I = A := by
  obtain ⟨B, hB⟩ := exists_point_not_mem (joinLine L hOI)
  let e := dilEquiv hOI hOA hIA hA hB
  exact ⟨dilatationOfPointEquiv e (dilPoint_parallel_joinLine hOI hOA hIA hA hB),
    isDilatation_dilatationOfPointEquiv e _,
    dilPoint_origin A B hOI hB, dilPoint_unit hOI hOA hIA hA hB⟩

/-- In a Desargues affine plane, for any point `O` and two points `I, A ≠ O` collinear with `O`,
there exists a unique dilatation fixing `O` and mapping `I` to `A`. -/
theorem existsUnique_centralDilatation {O I A : P} (hOI : O ≠ I) (hOA : O ≠ A)
    (hA : A ∈ joinLine L hOI) :
    ∃! δ : Collineation P L,
      IsDilatation δ ∧ δ.pointEquiv O = O ∧ δ.pointEquiv I = A := by
  by_cases hIA : I = A
  · subst hIA
    refine ⟨1, ⟨isDilatation_one, rfl, rfl⟩, fun δ ⟨hδ, hO, hI⟩ ↦ hδ.eq_one_of_fix_two hOI hO hI⟩
  · obtain ⟨δ, hδ, hO, hI⟩ := exists_centralDilatation_of_ne hOI hOA hIA hA
    refine ⟨δ, ⟨hδ, hO, hI⟩, fun δ' ⟨hδ', hO', hI'⟩ ↦ ?_⟩
    have hinv : δ⁻¹ * δ' = 1 :=
      (hδ.inv.mul hδ').eq_one_of_fix_two hOI
        (by change δ.pointEquiv.symm (δ'.pointEquiv O) = O; rw [hO', Equiv.symm_apply_eq, hO])
        (by change δ.pointEquiv.symm (δ'.pointEquiv I) = I; rw [hI', Equiv.symm_apply_eq, hI])
    exact (inv_mul_eq_one.mp hinv).symm

/-- The unique central dilatation of a Desargues affine plane fixing `O` and mapping `I` to `A`. -/
noncomputable def centralDilatation {O I A : P} (hOI : O ≠ I) (hOA : O ≠ A)
    (hA : A ∈ joinLine L hOI) : Collineation P L :=
  (existsUnique_centralDilatation hOI hOA hA).choose

/-- Definitional unfolding of `centralDilatation`. -/
lemma centralDilatation_def {O I A : P} (hOI : O ≠ I) (hOA : O ≠ A)
    (hA : A ∈ joinLine L hOI) :
    centralDilatation hOI hOA hA = (existsUnique_centralDilatation hOI hOA hA).choose := rfl

/-- `centralDilatation hOI hOA hA` is a dilatation. -/
theorem isDilatation_centralDilatation {O I A : P} (hOI : O ≠ I) (hOA : O ≠ A)
    (hA : A ∈ joinLine L hOI) :
    IsDilatation (centralDilatation hOI hOA hA) :=
  (existsUnique_centralDilatation hOI hOA hA).choose_spec.1.1

/-- `centralDilatation hOI hOA hA` fixes the center `O`. -/
@[simp] theorem centralDilatation_apply_origin {O I A : P} (hOI : O ≠ I) (hOA : O ≠ A)
    (hA : A ∈ joinLine L hOI) :
    (centralDilatation hOI hOA hA).pointEquiv O = O :=
  (existsUnique_centralDilatation hOI hOA hA).choose_spec.1.2.1

/-- `centralDilatation hOI hOA hA` maps `I` to `A`. -/
@[simp] theorem centralDilatation_apply_unit {O I A : P} (hOI : O ≠ I) (hOA : O ≠ A)
    (hA : A ∈ joinLine L hOI) :
    (centralDilatation hOI hOA hA).pointEquiv I = A :=
  (existsUnique_centralDilatation hOI hOA hA).choose_spec.1.2.2

/-- The central dilatation fixing `O` and `I` is the identity collineation. -/
@[simp] theorem centralDilatation_unit_eq_one {O I : P} (hOI : O ≠ I) :
    centralDilatation hOI hOI (right_mem_joinLine (L := L) hOI) = 1 :=
  ((existsUnique_centralDilatation hOI hOI (right_mem_joinLine (L := L) hOI)).unique
    (existsUnique_centralDilatation hOI hOI (right_mem_joinLine (L := L) hOI)).choose_spec.1
    ⟨isDilatation_one, rfl, rfl⟩)

end CentralDilatationExistenceAndAPI

end Papers.arxiv_2209_02636

end
