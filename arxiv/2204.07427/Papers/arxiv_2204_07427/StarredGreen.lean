module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. M. Zubairu, A. Umar, J. A. Aliyu, "On
   certain Semigroup of Order-decreasing Full Contraction Mappings of a Finite Chain",
   arXiv:2204.07427 (v1), https://arxiv.org/abs/2204.07427. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Semigroup.LeftAmple
public import Papers.arxiv_2204_07427.Defs

/-!
# Starred Green's Relations and Abundance on $\mathcal{ODCT}_n$

This module formalizes Section 3 of M. M. Zubairu, A. Umar, and J. A. Aliyu, *On certain Semigroup
of Order-decreasing Full Contraction Mappings of a Finite Chain* (`arXiv:2204.07427v1`), under
standard Lean axioms:

1. **Starred Green's relations on a general semigroup**: `GreenLStar`, its oversemigroup
   characterization `GreenLStarOver` (`greenLStar_iff_greenLStarOver`), `GreenHStar`, `GreenDStar`,
   lattice characterizations `greenHStarSetoid_eq_inf` and `greenDStarSetoid_eq_sup`, and starred
   equivalence classes `greenLStarClass` and `greenRStarClass`.
2. **Starred ideals, $J^*(a)$, and Green's $\mathcal{J}^*$ relation**: `Semigroup.IsTwoSidedIdeal`,
   `IsStarIdeal`, `jStarIdeal`, `GreenJStar`, `mulWithOneTwoSided`, and Fountain's chain
   characterization `mem_jStarIdeal_iff_exists_dStar_chain`.
3. **Abundance and adequacy hierarchy**: `IsRightAbundant`, `IsLeftAbundant`, `IsAbundant`,
   `IsSubsemigroupIdempotents`, `IsCommIdempotents`, `IsRightQuasiAdequate`,
   `IsLeftQuasiAdequate`, `IsQuasiAdequate`, `IsRightAdequate`, `IsLeftAdequate`, and `IsAdequate`.
4. **Starred Green's relations on `ODCT n`**: `odct_greenLStar_iff_im_eq`,
   `odct_greenRStar_iff_eq`, `odct_greenHStar_eq_greenRStar`, `odct_greenDStar_eq_greenLStar`,
   `odctIm_subset_of_mem_jStarIdeal`, and `odct_greenDStar_eq_greenJStar`.
5. **Right abundance vs. left abundance on `ODCT n`**: `isRightAbundant_odct` for all `n : ℕ`,
   the explicit `ODCT 3` counterexample `remark11Map`, `not_isLeftAbundant_odct_of_three_le`,
   `isLeftAbundant_odct_iff_le_two`, and `isAbundant_odct_iff_le_two`.

## Main declarations

- `Papers.arxiv_2204_07427.GreenLStar`, `Papers.arxiv_2204_07427.GreenLStarOver`,
  `Papers.arxiv_2204_07427.greenLStar_iff_greenLStarOver`,
  `Papers.arxiv_2204_07427.GreenHStar`, `Papers.arxiv_2204_07427.GreenDStar`,
  `Papers.arxiv_2204_07427.greenDStarSetoid_eq_sup`,
  `Papers.arxiv_2204_07427.greenLStarClass`, `Papers.arxiv_2204_07427.greenRStarClass`.
- `Papers.arxiv_2204_07427.IsStarIdeal`,
  `Papers.arxiv_2204_07427.jStarIdeal`, `Papers.arxiv_2204_07427.GreenJStar`,
  `Papers.arxiv_2204_07427.mulWithOneTwoSided`,
  `Papers.arxiv_2204_07427.mem_jStarIdeal_iff_exists_dStar_chain`.
- `Papers.arxiv_2204_07427.IsRightAbundant`, `Papers.arxiv_2204_07427.IsLeftAbundant`,
  `Papers.arxiv_2204_07427.IsAbundant`, `Papers.arxiv_2204_07427.IsQuasiAdequate`,
  `Papers.arxiv_2204_07427.IsRightAdequate`, `Papers.arxiv_2204_07427.IsLeftAdequate`,
  `Papers.arxiv_2204_07427.IsAdequate`.
- `Papers.arxiv_2204_07427.odct_greenLStar_iff_im_eq`,
  `Papers.arxiv_2204_07427.odct_greenRStar_iff_eq`,
  `Papers.arxiv_2204_07427.odct_greenHStar_eq_greenRStar`,
  `Papers.arxiv_2204_07427.odct_greenDStar_eq_greenLStar`,
  `Papers.arxiv_2204_07427.odctIm_subset_of_mem_jStarIdeal`,
  `Papers.arxiv_2204_07427.odct_greenDStar_eq_greenJStar`.
- `Papers.arxiv_2204_07427.odct_exists_idempotent_mem_greenLStarClass`,
  `Papers.arxiv_2204_07427.isRightAbundant_odct`, `Papers.arxiv_2204_07427.odctStepMap`,
  `Papers.arxiv_2204_07427.remark11Map`,
  `Papers.arxiv_2204_07427.not_isLeftAbundant_odct_of_three_le`,
  `Papers.arxiv_2204_07427.isLeftAbundant_odct_iff_le_two`,
  `Papers.arxiv_2204_07427.isAbundant_odct_iff_le_two`.

## Source correspondence

- `main.tex`, Section 3 (lines 142–244):
  - Line 143 and Equations (6)–(7) (, , lines 144–147): `GreenLStar`,
    `GreenLStarOver`, `greenLStar_iff_greenLStarOver`, `Semigroup.GreenRStar` (from `LeftAmple`),
    `GreenHStar`, `GreenDStar`, `greenHStarSetoid_eq_inf`, `greenDStarSetoid_eq_sup`,
    `IsRightAbundant`, `IsLeftAbundant`, `IsAbundant`, `IsQuasiAdequate`, `IsAdequate`.
  - Theorem 6 (, lines 150–189): `odct_greenLStar_iff_im_eq`,
    `odct_greenLStar_iff_odctRank_eq`, `odct_greenRStar_iff_eq`, `odct_greenHStar_iff_eq`,
    `odct_greenHStar_eq_greenRStar`, `odct_greenDStar_iff_greenLStar`,
    `odct_greenDStar_iff_im_eq`, `odct_greenDStar_eq_greenLStar`.
  - Lemma 7 (, lines 192–194): `IsStarIdeal`, `jStarIdeal`, `GreenJStar`,
    `mem_jStarIdeal_iff_exists_dStar_chain`.
  - Lemma 8 (, lines 198–203): `odctIm_subset_of_mem_jStarIdeal`.
  - Lemma 9 (, lines 205–211): `odct_greenJStar_iff_im_eq`,
    `odct_greenDStar_eq_greenJStar`.
  - Lemma 10 (, lines 220–227): `odct_exists_idempotent_mem_greenLStarClass`,
    `isRightAbundant_odct`.
  - Remark 11 (lines 230–243): `remark11Map`, `not_isIdempotentElem_remark11Map`,
    `greenRStarClass_remark11Map`, `not_exists_idempotent_mem_greenRStarClass_remark11Map`,
    `not_isLeftAbundant_odct_of_three_le`, `odct_forall_isIdempotentElem_of_le_two`,
    `isLeftAbundant_odct_iff_le_two`, `isAbundant_odct_iff_le_two`.

## Formalization Notes

- **Left vs. right abundance terminology in Lemma 10 and Remark 11 (`main.tex`, lines 143 and
  220–243, `arXiv:2204.07427v1`)**: Line 143 defines a semigroup $S$ to be *right abundant* if each
  $\mathcal{L}^*$-class
  contains an idempotent and *left abundant* if each $\mathcal{R}^*$-class contains an idempotent.
  Lemma 10 (, line 220) states that $\mathcal{ODCT}_n$ is "left abundant", while its
  proof constructs an idempotent $\epsilon \in L^*_\alpha$ in every $\mathcal{L}^*$-class; under
  the paper's definition on line 143, this establishes *right abundance* (`isRightAbundant_odct`).
  Conversely, Remark 11 (lines 230–243) states that $\mathcal{ODCT}_n$ is "not right abundant for
  $n \ge 3$" and "right abundant for $1 \le n \le 2$" by exhibiting $\alpha \in \mathcal{ODCT}_3$
  whose $\mathcal{R}^*$-class $R^*_\alpha = \{\alpha\}$ contains no idempotent; under line 143's
  definition, this shows that $\mathcal{ODCT}_n$ fails *left abundance* for $n \ge 3$
  (`not_isLeftAbundant_odct_of_three_le`) and satisfies *left abundance* iff $n \le 2$
  (`isLeftAbundant_odct_iff_le_two`). Note also that the proof of Theorem 6(ii) on lines 173–185
  multiplies on the left by constant transformations $\binom{[n]}{x}$, which do not lie in
  $\mathcal{ODCT}_n$ when $x > 1$; Theorem 6(ii) itself holds for all $n$ and is proved
  intrinsically inside `ODCT n` in `odct_greenRStar_iff_eq`.
-/

@[expose] public section

universe u

namespace Papers.arxiv_2204_07427

/-! ### 1. Starred Green's Relations on a General Semigroup -/

private def mapWithOneMulHom {S T : Type*} [Mul S] [Mul T] (f : S →ₙ* T) :
    WithOne S →* WithOne T where
  toFun := WithOne.recOneCoe 1 fun s ↦ (f s : WithOne T)
  map_one' := rfl
  map_mul' u v := WithOne.cases_on u (by rw [one_mul]; exact (one_mul _).symm) fun x ↦
    WithOne.cases_on v (by rw [mul_one]; exact (mul_one _).symm) fun y ↦ by
      rw [← WithOne.coe_mul]; exact (congrArg _ (map_mul f x y)).trans (WithOne.coe_mul _ _)

private lemma mapWithOneMulHom_coe {S T : Type*} [Mul S] [Mul T] (f : S →ₙ* T) (s : S) :
    mapWithOneMulHom f ↑s = ↑(f s) := rfl

private lemma mapWithOneMulHom_injective {S T : Type*} [Mul S] [Mul T] {f : S →ₙ* T}
    (hf : Function.Injective f) : Function.Injective (mapWithOneMulHom f) := fun u v huv ↦ by
  cases u <;> cases v
  · rfl
  · exact False.elim (WithOne.one_ne_coe huv)
  · exact False.elim (WithOne.coe_ne_one huv)
  · exact congrArg WithOne.coe (hf (WithOne.coe_inj.mp huv))

private def foldWithOneHom {M : Type*} [Monoid M] : WithOne M →* M where
  toFun := WithOne.recOneCoe 1 id
  map_one' := rfl
  map_mul' u v := WithOne.cases_on u (by rw [one_mul]; exact (one_mul _).symm) fun x ↦
    WithOne.cases_on v (by rw [mul_one]; exact (mul_one x).symm) fun _ ↦ by
      rw [← WithOne.coe_mul]; rfl

private lemma coe_mul_eq_coe_mul_foldWithOneHom {M : Type*} [Monoid M] (a : M) (u : WithOne M) :
    (a : WithOne M) * u = ((a * foldWithOneHom u : M) : WithOne M) := by
  cases u with
  | one => rw [mul_one, map_one, mul_one]
  | coe _ => rw [← WithOne.coe_mul]; rfl

/-- Green's starred left relation $a \mathrel{\mathcal{L}^*} b$ on a semigroup `S`: for all
`μ, l : WithOne S`, `↑a * μ = ↑a * l ↔ ↑b * μ = ↑b * l`. -/
def GreenLStar {S : Type*} [Semigroup S] (a b : S) : Prop :=
  ∀ μ l : WithOne S, (a : WithOne S) * μ = ↑a * l ↔ (b : WithOne S) * μ = ↑b * l
lemma greenLStar_def {S : Type*} [Semigroup S] (a b : S) :
    GreenLStar a b =
      (∀ μ l : WithOne S, (a : WithOne S) * μ = ↑a * l ↔ (b : WithOne S) * μ = ↑b * l) := rfl
@[simp, grind =] theorem greenLStar_iff {S : Type*} [Semigroup S] {a b : S} :
    GreenLStar a b ↔
      ∀ μ l : WithOne S, (a : WithOne S) * μ = ↑a * l ↔ (b : WithOne S) * μ = ↑b * l := Iff.rfl
/-- Reflexivity of `GreenLStar`. -/
@[refl] theorem GreenLStar.refl {S : Type*} [Semigroup S] (a : S) : GreenLStar a a :=
  fun _ _ ↦ Iff.rfl
/-- Symmetry of `GreenLStar`. -/
@[symm] theorem GreenLStar.symm {S : Type*} [Semigroup S] {a b : S} (h : GreenLStar a b) :
    GreenLStar b a := fun μ l ↦ (h μ l).symm
/-- Transitivity of `GreenLStar`. -/
theorem GreenLStar.trans {S : Type*} [Semigroup S] {a b c : S} (hab : GreenLStar a b)
    (hbc : GreenLStar b c) : GreenLStar a c := fun μ l ↦ (hab μ l).trans (hbc μ l)
/-- `GreenLStar` is an equivalence relation on `S`. -/
theorem greenLStar_equivalence {S : Type*} [Semigroup S] : Equivalence (GreenLStar (S := S)) :=
  ⟨.refl, .symm, .trans⟩
/-- `GreenLStar` is a right congruence on `S`. -/
theorem GreenLStar.mul_right {S : Type*} [Semigroup S] {a b : S} (h : GreenLStar a b) (c : S) :
    GreenLStar (a * c) (b * c) := fun μ l ↦ by
  simp only [WithOne.coe_mul, mul_assoc]; exact h ((c : WithOne S) * μ) ((c : WithOne S) * l)

/-- Green's $\mathcal{L}$-relation is contained in `GreenLStar`. -/
theorem GreenL.greenLStar {S : Type*} [Semigroup S] {a b : S} (h : Semigroup.GreenL a b) :
    GreenLStar a b := by
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := Semigroup.greenL_iff.mp h
  exact fun μ l ↦ ⟨fun hμl ↦ by rw [← hv, mul_assoc, hμl, ← mul_assoc],
    fun hμl ↦ by rw [← hu, mul_assoc, hμl, ← mul_assoc]⟩

/-- On a monoid `M`, `GreenLStar a b` holds iff `∀ μ l : M, a * μ = a * l ↔ b * μ = b * l`. -/
theorem greenLStar_monoid_iff {M : Type*} [Monoid M] {a b : M} :
    GreenLStar a b ↔ ∀ μ l : M, a * μ = a * l ↔ b * μ = b * l := by
  refine ⟨fun h μ l ↦ ?_, fun h u v ↦ ?_⟩
  · simpa only [← WithOne.coe_mul, WithOne.coe_inj] using h (μ : WithOne M) (l : WithOne M)
  · simp only [coe_mul_eq_coe_mul_foldWithOneHom, WithOne.coe_inj]
    exact h (foldWithOneHom u) (foldWithOneHom v)

private lemma greenLStar_of_injective_map {S T : Type*} [Semigroup S] [Semigroup T]
    {f : S →ₙ* T} (hf : Function.Injective f) {a b : S} (h : GreenLStar (f a) (f b)) :
    GreenLStar a b := fun μ l ↦ by
  have hinj := mapWithOneMulHom_injective hf
  simpa only [← hinj.eq_iff, map_mul, mapWithOneMulHom_coe] using
    h (mapWithOneMulHom f μ) (mapWithOneMulHom f l)

/-- Oversemigroup characterization of $\mathcal{L}^*$: `a` and `b` are $\mathcal{L}$-related in
some oversemigroup `T` of `S`. -/
def GreenLStarOver {S : Type u} [Semigroup S] (a b : S) : Prop :=
  ∃ (T : Type u) (_ : Semigroup T) (f : S →ₙ* T),
    Function.Injective f ∧ Semigroup.GreenL (f a) (f b)
lemma greenLStarOver_def {S : Type u} [Semigroup S] (a b : S) :
    GreenLStarOver a b = ∃ (T : Type u) (_ : Semigroup T) (f : S →ₙ* T),
      Function.Injective f ∧ Semigroup.GreenL (f a) (f b) := rfl
@[simp, grind =] theorem greenLStarOver_iff {S : Type u} [Semigroup S] {a b : S} :
    GreenLStarOver a b ↔ ∃ (T : Type u) (_ : Semigroup T) (f : S →ₙ* T),
      Function.Injective f ∧ Semigroup.GreenL (f a) (f b) := Iff.rfl

private def leftRegRep {S : Type u} [Semigroup S] : S →ₙ* Function.End (WithOne S) where
  toFun s := fun x : WithOne S ↦ (s : WithOne S) * x
  map_mul' s t := funext fun x ↦ by
    change ((s * t : S) : WithOne S) * x = (s : WithOne S) * ((t : WithOne S) * x)
    rw [WithOne.coe_mul, mul_assoc]

private lemma leftRegRep_injective {S : Type u} [Semigroup S] :
    Function.Injective (leftRegRep (S := S)) := fun s t h ↦ by
  have h1 := congrFun h (1 : WithOne S)
  change (s : WithOne S) * 1 = (t : WithOne S) * 1 at h1
  rw [mul_one, mul_one] at h1; exact WithOne.coe_inj.mp h1

private lemma exists_left_factor_of_greenLStar {S : Type u} [Semigroup S] {a b : S}
    (h : GreenLStar a b) :
    ∃ u : Function.End (WithOne S), u * leftRegRep b = leftRegRep a := by
  classical
  let g : WithOne S → WithOne S := fun z ↦
    if hz : ∃ x : WithOne S, (b : WithOne S) * x = z then
      (a : WithOne S) * Classical.choose hz
    else z
  refine ⟨g, funext fun x ↦ ?_⟩
  change g ((b : WithOne S) * x) = (a : WithOne S) * x
  have hx : ∃ x' : WithOne S, (b : WithOne S) * x' = (b : WithOne S) * x := ⟨x, rfl⟩
  simp only [g, hx, ↓reduceDIte]
  exact (h (Classical.choose hx) x).mpr (Classical.choose_spec hx)

/-- `GreenLStar a b` holds in `S` if and only if `a` and `b` are $\mathcal{L}$-related in some
oversemigroup `T` of `S`. -/
theorem greenLStar_iff_greenLStarOver {S : Type u} [Semigroup S] {a b : S} :
    GreenLStar a b ↔ GreenLStarOver a b :=
  ⟨fun h ↦ ⟨Function.End (WithOne S), inferInstance, leftRegRep, leftRegRep_injective,
      Semigroup.greenL_monoid_iff.mpr
        ⟨exists_left_factor_of_greenLStar h, exists_left_factor_of_greenLStar h.symm⟩⟩,
    fun ⟨_, _, _, hf, hL⟩ ↦ greenLStar_of_injective_map hf (GreenL.greenLStar hL)⟩

/-- Green's starred $\mathcal{H}^*$-relation `GreenLStar a b ∧ Semigroup.GreenRStar a b`. -/
def GreenHStar {S : Type*} [Semigroup S] (a b : S) : Prop :=
  GreenLStar a b ∧ Semigroup.GreenRStar a b
lemma greenHStar_def {S : Type*} [Semigroup S] (a b : S) :
    GreenHStar a b = (GreenLStar a b ∧ Semigroup.GreenRStar a b) := rfl
@[simp, grind =] theorem greenHStar_iff {S : Type*} [Semigroup S] {a b : S} :
    GreenHStar a b ↔ GreenLStar a b ∧ Semigroup.GreenRStar a b := Iff.rfl
/-- Reflexivity of `GreenHStar`. -/
@[refl] theorem GreenHStar.refl {S : Type*} [Semigroup S] (a : S) : GreenHStar a a :=
  ⟨GreenLStar.refl a, Semigroup.GreenRStar.refl a⟩
/-- Symmetry of `GreenHStar`. -/
@[symm] theorem GreenHStar.symm {S : Type*} [Semigroup S] {a b : S} (h : GreenHStar a b) :
    GreenHStar b a := ⟨h.1.symm, h.2.symm⟩
/-- Transitivity of `GreenHStar`. -/
theorem GreenHStar.trans {S : Type*} [Semigroup S] {a b c : S} (hab : GreenHStar a b)
    (hbc : GreenHStar b c) : GreenHStar a c := ⟨hab.1.trans hbc.1, hab.2.trans hbc.2⟩
/-- `GreenHStar` is an equivalence relation on `S`. -/
theorem greenHStar_equivalence {S : Type*} [Semigroup S] : Equivalence (GreenHStar (S := S)) :=
  ⟨.refl, .symm, .trans⟩
/-- `GreenHStar` implies `GreenLStar`. -/
theorem GreenHStar.greenLStar {S : Type*} [Semigroup S] {a b : S} (h : GreenHStar a b) :
    GreenLStar a b := h.1
/-- `GreenHStar` implies `Semigroup.GreenRStar`. -/
theorem GreenHStar.greenRStar {S : Type*} [Semigroup S] {a b : S} (h : GreenHStar a b) :
    Semigroup.GreenRStar a b := h.2

/-- Green's starred $\mathcal{D}^*$-relation, defined as the equivalence relation generated by
`GreenLStar` and `Semigroup.GreenRStar`. -/
def GreenDStar {S : Type*} [Semigroup S] (a b : S) : Prop :=
  Relation.EqvGen (fun x y ↦ GreenLStar x y ∨ Semigroup.GreenRStar x y) a b
lemma greenDStar_def {S : Type*} [Semigroup S] (a b : S) :
    GreenDStar a b = Relation.EqvGen (fun x y ↦ GreenLStar x y ∨ Semigroup.GreenRStar x y) a b :=
  rfl
/-- Reflexivity of `GreenDStar`. -/
@[refl] theorem GreenDStar.refl {S : Type*} [Semigroup S] (a : S) : GreenDStar a a :=
  Relation.EqvGen.refl a
/-- Symmetry of `GreenDStar`. -/
@[symm] theorem GreenDStar.symm {S : Type*} [Semigroup S] {a b : S} (h : GreenDStar a b) :
    GreenDStar b a := Relation.EqvGen.symm a b h
/-- Transitivity of `GreenDStar`. -/
theorem GreenDStar.trans {S : Type*} [Semigroup S] {a b c : S} (hab : GreenDStar a b)
    (hbc : GreenDStar b c) : GreenDStar a c := Relation.EqvGen.trans a b c hab hbc
/-- `GreenDStar` is an equivalence relation on `S`. -/
theorem greenDStar_equivalence {S : Type*} [Semigroup S] : Equivalence (GreenDStar (S := S)) :=
  Relation.EqvGen.is_equivalence _
/-- `GreenLStar` is contained in `GreenDStar`. -/
theorem GreenLStar.greenDStar {S : Type*} [Semigroup S] {a b : S} (h : GreenLStar a b) :
    GreenDStar a b := Relation.EqvGen.rel a b (Or.inl h)
/-- `Semigroup.GreenRStar` is contained in `GreenDStar`. -/
theorem GreenRStar.greenDStar {S : Type*} [Semigroup S] {a b : S} (h : Semigroup.GreenRStar a b) :
    GreenDStar a b := Relation.EqvGen.rel a b (Or.inr h)
/-- `GreenHStar` is contained in `GreenDStar`. -/
theorem GreenHStar.greenDStar {S : Type*} [Semigroup S] {a b : S} (h : GreenHStar a b) :
    GreenDStar a b := h.1.greenDStar

/-- Setoid on `S` induced by `GreenLStar`. -/
def greenLStarSetoid (S : Type*) [Semigroup S] : Setoid S := ⟨GreenLStar, greenLStar_equivalence⟩
/-- Setoid on `S` induced by `Semigroup.GreenRStar`. -/
def greenRStarSetoid (S : Type*) [Semigroup S] : Setoid S :=
  ⟨Semigroup.GreenRStar, Semigroup.greenRStar_equivalence⟩
/-- Setoid on `S` induced by `GreenHStar`. -/
def greenHStarSetoid (S : Type*) [Semigroup S] : Setoid S := ⟨GreenHStar, greenHStar_equivalence⟩
/-- Setoid on `S` induced by `GreenDStar`. -/
def greenDStarSetoid (S : Type*) [Semigroup S] : Setoid S := ⟨GreenDStar, greenDStar_equivalence⟩

/-- The setoid of `GreenHStar` is the meet `greenLStarSetoid S ⊓ greenRStarSetoid S`. -/
theorem greenHStarSetoid_eq_inf (S : Type*) [Semigroup S] :
    greenHStarSetoid S = greenLStarSetoid S ⊓ greenRStarSetoid S :=
  Setoid.ext fun _ _ ↦ Iff.rfl

/-- The setoid of `GreenDStar` is the join `greenLStarSetoid S ⊔ greenRStarSetoid S` in the
complete lattice of equivalence relations on `S`. -/
theorem greenDStarSetoid_eq_sup (S : Type*) [Semigroup S] :
    greenDStarSetoid S = greenLStarSetoid S ⊔ greenRStarSetoid S := by
  refine le_antisymm (fun x y h ↦ ?_)
    (sup_le (fun _ _ hL ↦ hL.greenDStar) (fun _ _ hR ↦ GreenRStar.greenDStar hR))
  let supS : Setoid S := greenLStarSetoid S ⊔ greenRStarSetoid S
  change supS x y
  induction h with
  | rel u v huv =>
    exact huv.elim (fun hL ↦ (le_sup_left : greenLStarSetoid S ≤ supS) hL)
      (fun hR ↦ (le_sup_right : greenRStarSetoid S ≤ supS) hR)
  | refl u => exact supS.refl u
  | symm _ _ _ ih => exact supS.symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact supS.trans ih₁ ih₂

/-- Starred left equivalence class $L^*_a = \{x \in S \mid x \mathrel{\mathcal{L}^*} a\}$. -/
def greenLStarClass {S : Type*} [Semigroup S] (a : S) : Set S := {x | GreenLStar x a}
lemma greenLStarClass_def {S : Type*} [Semigroup S] (a : S) :
    greenLStarClass a = {x | GreenLStar x a} := rfl
@[simp, grind =] theorem mem_greenLStarClass_iff {S : Type*} [Semigroup S] {a x : S} :
    x ∈ greenLStarClass a ↔ GreenLStar x a := Iff.rfl
/-- Every element belongs to its own $\mathcal{L}^*$-class. -/
theorem mem_greenLStarClass_self {S : Type*} [Semigroup S] (a : S) : a ∈ greenLStarClass a :=
  GreenLStar.refl a

/-- Starred right equivalence class $R^*_a = \{x \in S \mid x \mathrel{\mathcal{R}^*} a\}$. -/
def greenRStarClass {S : Type*} [Semigroup S] (a : S) : Set S := {x | Semigroup.GreenRStar x a}
lemma greenRStarClass_def {S : Type*} [Semigroup S] (a : S) :
    greenRStarClass a = {x | Semigroup.GreenRStar x a} := rfl
@[simp, grind =] theorem mem_greenRStarClass_iff {S : Type*} [Semigroup S] {a x : S} :
    x ∈ greenRStarClass a ↔ Semigroup.GreenRStar x a := Iff.rfl
/-- Every element belongs to its own $\mathcal{R}^*$-class. -/
theorem mem_greenRStarClass_self {S : Type*} [Semigroup S] (a : S) : a ∈ greenRStarClass a :=
  Semigroup.GreenRStar.refl a

/-! ### 2. Starred Ideals, $J^*(a)$, Green's $\mathcal{J}^*$ Relation, and Fountain's Chain Lemma -/

/-- A subset `I ⊆ S` is a *starred ideal* ($*$-ideal) of `S` if `I` is a two-sided ideal
(`Semigroup.IsTwoSidedIdeal I`) closed under both `GreenLStar` and `Semigroup.GreenRStar`
(saturated by $\mathcal{L}^*$-classes and $\mathcal{R}^*$-classes). -/
def IsStarIdeal {S : Type*} [Semigroup S] (I : Set S) : Prop :=
  Semigroup.IsTwoSidedIdeal I ∧ (∀ ⦃a b : S⦄, a ∈ I → GreenLStar a b → b ∈ I) ∧
    (∀ ⦃a b : S⦄, a ∈ I → Semigroup.GreenRStar a b → b ∈ I)
lemma isStarIdeal_def {S : Type*} [Semigroup S] (I : Set S) :
    IsStarIdeal I = (Semigroup.IsTwoSidedIdeal I ∧ (∀ ⦃a b : S⦄, a ∈ I → GreenLStar a b → b ∈ I) ∧
      (∀ ⦃a b : S⦄, a ∈ I → Semigroup.GreenRStar a b → b ∈ I)) := rfl
@[simp, grind =] theorem isStarIdeal_iff {S : Type*} [Semigroup S] {I : Set S} :
    IsStarIdeal I ↔ Semigroup.IsTwoSidedIdeal I ∧ (∀ ⦃a b : S⦄, a ∈ I → GreenLStar a b → b ∈ I) ∧
      (∀ ⦃a b : S⦄, a ∈ I → Semigroup.GreenRStar a b → b ∈ I) := Iff.rfl

/-- Every $*$-ideal of `S` is saturated with respect to `GreenDStar`. -/
theorem IsStarIdeal.mem_of_greenDStar {S : Type*} [Semigroup S] {I : Set S} (hI : IsStarIdeal I)
    {a b : S} (ha : a ∈ I) (hab : GreenDStar a b) : b ∈ I := by
  suffices ∀ x y : S, GreenDStar x y → (x ∈ I ↔ y ∈ I) from (this a b hab).mp ha
  intro x y hxy
  induction hxy with
  | rel u v huv =>
    exact huv.elim (fun hL ↦ ⟨fun hu ↦ hI.2.1 hu hL, fun hv ↦ hI.2.1 hv hL.symm⟩)
      (fun hR ↦ ⟨fun hu ↦ hI.2.2 hu hR, fun hv ↦ hI.2.2 hv hR.symm⟩)
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The principal $*$-ideal $J^*(a)$ generated by `a : S`, defined as the intersection of all
$*$-ideals of `S` containing `a`. -/
def jStarIdeal {S : Type*} [Semigroup S] (a : S) : Set S :=
  ⋂₀ {I : Set S | IsStarIdeal I ∧ a ∈ I}
lemma jStarIdeal_def {S : Type*} [Semigroup S] (a : S) :
    jStarIdeal a = ⋂₀ {I : Set S | IsStarIdeal I ∧ a ∈ I} := rfl

/-- The principal $*$-ideal `jStarIdeal a` is itself a $*$-ideal of `S`. -/
theorem isStarIdeal_jStarIdeal {S : Type*} [Semigroup S] (a : S) : IsStarIdeal (jStarIdeal a) :=
  ⟨⟨fun s _ hx _ ⟨hI, ha⟩ ↦ hI.1.mul_left s (hx _ ⟨hI, ha⟩),
      fun _ s hx _ ⟨hI, ha⟩ ↦ hI.1.mul_right (hx _ ⟨hI, ha⟩) s⟩,
    fun _ _ hx hL _ ⟨hI, ha⟩ ↦ hI.2.1 (hx _ ⟨hI, ha⟩) hL,
    fun _ _ hx hR _ ⟨hI, ha⟩ ↦ hI.2.2 (hx _ ⟨hI, ha⟩) hR⟩

/-- Every element `a : S` belongs to `jStarIdeal a`. -/
theorem mem_jStarIdeal_self {S : Type*} [Semigroup S] (a : S) : a ∈ jStarIdeal a :=
  fun _ ⟨_, ha⟩ ↦ ha

/-- Minimality of `jStarIdeal a`: every $*$-ideal `I` containing `a` satisfies `jStarIdeal a ⊆ I`.
-/
theorem jStarIdeal_minimal {S : Type*} [Semigroup S] {a : S} {I : Set S} (hI : IsStarIdeal I)
    (ha : a ∈ I) : jStarIdeal a ⊆ I := fun _ hx ↦ hx I ⟨hI, ha⟩

/-- Inclusion characterization `jStarIdeal a ⊆ jStarIdeal b ↔ a ∈ jStarIdeal b`. -/
theorem jStarIdeal_subset_iff {S : Type*} [Semigroup S] {a b : S} :
    jStarIdeal a ⊆ jStarIdeal b ↔ a ∈ jStarIdeal b :=
  ⟨fun h ↦ h (mem_jStarIdeal_self a), jStarIdeal_minimal (isStarIdeal_jStarIdeal b)⟩

/-- Green's starred $\mathcal{J}^*$-relation `jStarIdeal a = jStarIdeal b`. -/
def GreenJStar {S : Type*} [Semigroup S] (a b : S) : Prop := jStarIdeal a = jStarIdeal b
lemma greenJStar_def {S : Type*} [Semigroup S] (a b : S) :
    GreenJStar a b = (jStarIdeal a = jStarIdeal b) := rfl

/-- Mutual $*$-ideal membership characterization of `GreenJStar`. -/
theorem greenJStar_iff_mem {S : Type*} [Semigroup S] {a b : S} :
    GreenJStar a b ↔ a ∈ jStarIdeal b ∧ b ∈ jStarIdeal a := by
  rw [greenJStar_def, Set.Subset.antisymm_iff, jStarIdeal_subset_iff, jStarIdeal_subset_iff]

/-- Reflexivity of `GreenJStar`. -/
@[refl] theorem GreenJStar.refl {S : Type*} [Semigroup S] (a : S) : GreenJStar a a := rfl
/-- Symmetry of `GreenJStar`. -/
@[symm] theorem GreenJStar.symm {S : Type*} [Semigroup S] {a b : S} (h : GreenJStar a b) :
    GreenJStar b a := Eq.symm h
/-- Transitivity of `GreenJStar`. -/
theorem GreenJStar.trans {S : Type*} [Semigroup S] {a b c : S} (hab : GreenJStar a b)
    (hbc : GreenJStar b c) : GreenJStar a c := Eq.trans hab hbc
/-- `GreenJStar` is an equivalence relation on `S`. -/
theorem greenJStar_equivalence {S : Type*} [Semigroup S] : Equivalence (GreenJStar (S := S)) :=
  ⟨.refl, .symm, .trans⟩
/-- Setoid on `S` induced by `GreenJStar`. -/
def greenJStarSetoid (S : Type*) [Semigroup S] : Setoid S := ⟨GreenJStar, greenJStar_equivalence⟩

/-- `GreenDStar` is contained in `GreenJStar`. -/
theorem GreenDStar.greenJStar {S : Type*} [Semigroup S] {a b : S} (h : GreenDStar a b) :
    GreenJStar a b :=
  greenJStar_iff_mem.mpr
    ⟨(isStarIdeal_jStarIdeal b).mem_of_greenDStar (mem_jStarIdeal_self b) h.symm,
      (isStarIdeal_jStarIdeal a).mem_of_greenDStar (mem_jStarIdeal_self a) h⟩

/-- Two-sided action `(x, a, y) ↦ x a y` of `WithOne S` on `S`, characterized in `WithOne S` by
`↑(mulWithOneTwoSided x a y) = x * ↑a * y`. -/
def mulWithOneTwoSided {S : Type*} [Semigroup S] (x : WithOne S) (a : S) (y : WithOne S) : S :=
  Semigroup.mulWithOneRight (Semigroup.mulWithOneLeft x a) y
lemma mulWithOneTwoSided_def {S : Type*} [Semigroup S] (x : WithOne S) (a : S) (y : WithOne S) :
    mulWithOneTwoSided x a y = Semigroup.mulWithOneRight (Semigroup.mulWithOneLeft x a) y := rfl
@[simp, grind =] theorem coe_mulWithOneTwoSided {S : Type*} [Semigroup S] (x : WithOne S) (a : S)
    (y : WithOne S) :
    WithOne.coe (mulWithOneTwoSided x a y) = x * WithOne.coe a * y :=
  (Semigroup.coe_mulWithOneRight (Semigroup.mulWithOneLeft x a) y).trans
    (congrArg (· * y) (Semigroup.coe_mulWithOneLeft x a))
@[simp] theorem mulWithOneTwoSided_one_one {S : Type*} [Semigroup S] (a : S) :
    mulWithOneTwoSided 1 a 1 = a := rfl

/-- Two-sided ideals of `S` are closed under `mulWithOneTwoSided`. -/
theorem mulWithOneTwoSided_mem_of_isTwoSidedIdeal {S : Type*} [Semigroup S] {I : Set S}
    (hI : Semigroup.IsTwoSidedIdeal I) (x : WithOne S) {a : S} (ha : a ∈ I) (y : WithOne S) :
    mulWithOneTwoSided x a y ∈ I := by
  have hx : Semigroup.mulWithOneLeft x a ∈ I :=
    WithOne.cases_on x ha fun s ↦ hI.mul_left s ha
  exact WithOne.cases_on y hx fun t ↦ hI.mul_right hx t

/-- Fountain's $\mathcal{D}^*$-chain characterization of the principal $*$-ideal $J^*(a)$:
`b ∈ jStarIdeal a` iff there exist `m ≥ 1`, `a₀, ..., aₘ ∈ S`, and `x₁, ..., xₘ, y₁, ..., yₘ ∈ S¹`
with `a₀ = a`, `aₘ = b`, and `aᵢ` $\mathcal{D}^*$-related to `xᵢ aᵢ₋₁ yᵢ` for `1 ≤ i ≤ m`. -/
theorem mem_jStarIdeal_iff_exists_dStar_chain {S : Type*} [Semigroup S] {a b : S} :
    b ∈ jStarIdeal a ↔
      ∃ (m : ℕ) (seq : ℕ → S) (x y : ℕ → WithOne S),
        1 ≤ m ∧ seq 0 = a ∧ seq m = b ∧
          ∀ i ∈ Set.Icc 1 m, GreenDStar (seq i) (mulWithOneTwoSided (x i) (seq (i - 1)) (y i)) := by
  let chainSet : Set S :=
    {z : S | ∃ (m : ℕ) (seq : ℕ → S) (x y : ℕ → WithOne S),
      1 ≤ m ∧ seq 0 = a ∧ seq m = z ∧
        ∀ i ∈ Set.Icc 1 m, GreenDStar (seq i) (mulWithOneTwoSided (x i) (seq (i - 1)) (y i))}
  have hstep : ∀ {z w : S} (u v : WithOne S), z ∈ chainSet →
      GreenDStar w (mulWithOneTwoSided u z v) → w ∈ chainSet := by
    rintro z w u v ⟨m, seq, x, y, hm, h0, hm_eq, hrel⟩ hw
    refine ⟨m + 1, fun k ↦ if k ≤ m then seq k else w,
      fun k ↦ if k ≤ m then x k else u, fun k ↦ if k ≤ m then y k else v,
      by omega, by simp [h0], by simp, fun i hi ↦ ?_⟩
    by_cases him : i ≤ m
    · have hi1 : i - 1 ≤ m := by omega
      simp only [him, hi1, ↓reduceIte]; exact hrel i ⟨hi.1, him⟩
    · have hi_eq : i = m + 1 := by have := hi.2; omega
      subst hi_eq
      have hnot : ¬ (m + 1 ≤ m) := by omega
      simp only [hnot, Nat.add_sub_cancel, le_rfl, ↓reduceIte, hm_eq]; exact hw
  have hStar : IsStarIdeal chainSet :=
    ⟨⟨fun s z hz ↦ hstep (s : WithOne S) 1 hz (GreenDStar.refl (s * z)),
        fun z s hz ↦ hstep 1 (s : WithOne S) hz (GreenDStar.refl (z * s))⟩,
      fun z w hz hL ↦ hstep 1 1 hz hL.symm.greenDStar,
      fun z w hz hR ↦ hstep 1 1 hz (GreenRStar.greenDStar hR.symm)⟩
  have ha_mem : a ∈ chainSet :=
    ⟨1, fun _ ↦ a, fun _ ↦ 1, fun _ ↦ 1, le_rfl, rfl, rfl, fun _ _ ↦ GreenDStar.refl a⟩
  refine ⟨fun hb ↦ jStarIdeal_minimal hStar ha_mem hb, ?_⟩
  rintro ⟨m, seq, x, y, _, h0, hm_eq, hrel⟩ I ⟨hI, haI⟩
  suffices ∀ k : ℕ, k ≤ m → seq k ∈ I from hm_eq ▸ this m le_rfl
  intro k
  induction k with
  | zero => intro _; exact h0 ▸ haI
  | succ k ih =>
    intro hkm
    have hk_mem : mulWithOneTwoSided (x (k + 1)) (seq k) (y (k + 1)) ∈ I :=
      mulWithOneTwoSided_mem_of_isTwoSidedIdeal hI.1 _ (ih (by omega)) _
    exact hI.mem_of_greenDStar hk_mem (hrel (k + 1) ⟨by omega, hkm⟩).symm

/-! ### 3. Abundance and Adequacy Predicates -/

/-- A semigroup `S` is *right abundant* if every $\mathcal{L}^*$-class of `S` contains an
idempotent. -/
def IsRightAbundant (S : Type*) [Semigroup S] : Prop :=
  ∀ a : S, ∃ e : S, IsIdempotentElem e ∧ e ∈ greenLStarClass a
lemma isRightAbundant_def (S : Type*) [Semigroup S] :
    IsRightAbundant S = ∀ a : S, ∃ e : S, IsIdempotentElem e ∧ e ∈ greenLStarClass a := rfl
@[simp, grind =] theorem isRightAbundant_iff {S : Type*} [Semigroup S] :
    IsRightAbundant S ↔ ∀ a : S, ∃ e : S, IsIdempotentElem e ∧ e ∈ greenLStarClass a := Iff.rfl
/-- A semigroup `S` is *left abundant* if every $\mathcal{R}^*$-class of `S` contains an
idempotent. -/
def IsLeftAbundant (S : Type*) [Semigroup S] : Prop :=
  ∀ a : S, ∃ e : S, IsIdempotentElem e ∧ e ∈ greenRStarClass a
lemma isLeftAbundant_def (S : Type*) [Semigroup S] :
    IsLeftAbundant S = ∀ a : S, ∃ e : S, IsIdempotentElem e ∧ e ∈ greenRStarClass a := rfl
@[simp, grind =] theorem isLeftAbundant_iff {S : Type*} [Semigroup S] :
    IsLeftAbundant S ↔ ∀ a : S, ∃ e : S, IsIdempotentElem e ∧ e ∈ greenRStarClass a := Iff.rfl
/-- A semigroup `S` is *abundant* if every $\mathcal{L}^*$-class and every $\mathcal{R}^*$-class of
`S` contains an idempotent. -/
def IsAbundant (S : Type*) [Semigroup S] : Prop := IsRightAbundant S ∧ IsLeftAbundant S
lemma isAbundant_def (S : Type*) [Semigroup S] :
    IsAbundant S = (IsRightAbundant S ∧ IsLeftAbundant S) := rfl
@[simp, grind =] theorem isAbundant_iff {S : Type*} [Semigroup S] :
    IsAbundant S ↔ IsRightAbundant S ∧ IsLeftAbundant S := Iff.rfl
/-- Predicate that the idempotents $E(S)$ form a subsemigroup of `S`. -/
def IsSubsemigroupIdempotents (S : Type*) [Semigroup S] : Prop :=
  ∀ ⦃e f : S⦄, IsIdempotentElem e → IsIdempotentElem f → IsIdempotentElem (e * f)
lemma isSubsemigroupIdempotents_def (S : Type*) [Semigroup S] :
    IsSubsemigroupIdempotents S =
      ∀ ⦃e f : S⦄, IsIdempotentElem e → IsIdempotentElem f → IsIdempotentElem (e * f) := rfl
@[simp, grind =] theorem isSubsemigroupIdempotents_iff {S : Type*} [Semigroup S] :
    IsSubsemigroupIdempotents S ↔
      ∀ ⦃e f : S⦄, IsIdempotentElem e → IsIdempotentElem f → IsIdempotentElem (e * f) := Iff.rfl
/-- Predicate that all idempotents of `S` commute with one another ($E(S)$ is a semilattice). -/
def IsCommIdempotents (S : Type*) [Semigroup S] : Prop :=
  ∀ ⦃e f : S⦄, IsIdempotentElem e → IsIdempotentElem f → e * f = f * e
lemma isCommIdempotents_def (S : Type*) [Semigroup S] :
    IsCommIdempotents S =
      ∀ ⦃e f : S⦄, IsIdempotentElem e → IsIdempotentElem f → e * f = f * e := rfl
@[simp, grind =] theorem isCommIdempotents_iff {S : Type*} [Semigroup S] :
    IsCommIdempotents S ↔
      ∀ ⦃e f : S⦄, IsIdempotentElem e → IsIdempotentElem f → e * f = f * e := Iff.rfl
/-- If the idempotents of `S` commute, then $E(S)$ is closed under multiplication. -/
theorem IsCommIdempotents.isSubsemigroupIdempotents {S : Type*} [Semigroup S]
    (h : IsCommIdempotents S) : IsSubsemigroupIdempotents S := fun e f he hf ↦ by
  change (e * f) * (e * f) = e * f
  calc (e * f) * (e * f) = e * (f * e) * f := by simp only [mul_assoc]
    _ = (e * e) * (f * f) := by rw [h hf he]; simp only [mul_assoc]
    _ = e * f := by rw [he.eq, hf.eq]
/-- A semigroup `S` is *right quasi-adequate* if `IsRightAbundant S` holds and $E(S)$ is closed
under multiplication. -/
def IsRightQuasiAdequate (S : Type*) [Semigroup S] : Prop :=
  IsRightAbundant S ∧ IsSubsemigroupIdempotents S
lemma isRightQuasiAdequate_def (S : Type*) [Semigroup S] :
    IsRightQuasiAdequate S = (IsRightAbundant S ∧ IsSubsemigroupIdempotents S) := rfl
@[simp, grind =] theorem isRightQuasiAdequate_iff {S : Type*} [Semigroup S] :
    IsRightQuasiAdequate S ↔ IsRightAbundant S ∧ IsSubsemigroupIdempotents S := Iff.rfl
/-- A semigroup `S` is *left quasi-adequate* if `IsLeftAbundant S` holds and $E(S)$ is closed under
multiplication. -/
def IsLeftQuasiAdequate (S : Type*) [Semigroup S] : Prop :=
  IsLeftAbundant S ∧ IsSubsemigroupIdempotents S
lemma isLeftQuasiAdequate_def (S : Type*) [Semigroup S] :
    IsLeftQuasiAdequate S = (IsLeftAbundant S ∧ IsSubsemigroupIdempotents S) := rfl
@[simp, grind =] theorem isLeftQuasiAdequate_iff {S : Type*} [Semigroup S] :
    IsLeftQuasiAdequate S ↔ IsLeftAbundant S ∧ IsSubsemigroupIdempotents S := Iff.rfl
/-- A semigroup `S` is *quasi-adequate* if `S` is abundant and $E(S)$ is closed under
multiplication. -/
def IsQuasiAdequate (S : Type*) [Semigroup S] : Prop :=
  IsAbundant S ∧ IsSubsemigroupIdempotents S
lemma isQuasiAdequate_def (S : Type*) [Semigroup S] :
    IsQuasiAdequate S = (IsAbundant S ∧ IsSubsemigroupIdempotents S) := rfl
@[simp, grind =] theorem isQuasiAdequate_iff {S : Type*} [Semigroup S] :
    IsQuasiAdequate S ↔ IsAbundant S ∧ IsSubsemigroupIdempotents S := Iff.rfl
/-- A semigroup `S` is *right adequate* if `IsRightAbundant S` holds and idempotents commute. -/
def IsRightAdequate (S : Type*) [Semigroup S] : Prop := IsRightAbundant S ∧ IsCommIdempotents S
lemma isRightAdequate_def (S : Type*) [Semigroup S] :
    IsRightAdequate S = (IsRightAbundant S ∧ IsCommIdempotents S) := rfl
@[simp, grind =] theorem isRightAdequate_iff {S : Type*} [Semigroup S] :
    IsRightAdequate S ↔ IsRightAbundant S ∧ IsCommIdempotents S := Iff.rfl
/-- Every right adequate semigroup is right quasi-adequate. -/
theorem IsRightAdequate.isRightQuasiAdequate {S : Type*} [Semigroup S] (h : IsRightAdequate S) :
    IsRightQuasiAdequate S := ⟨h.1, h.2.isSubsemigroupIdempotents⟩
/-- A semigroup `S` is *left adequate* if `IsLeftAbundant S` holds and idempotents commute. -/
def IsLeftAdequate (S : Type*) [Semigroup S] : Prop := IsLeftAbundant S ∧ IsCommIdempotents S
lemma isLeftAdequate_def (S : Type*) [Semigroup S] :
    IsLeftAdequate S = (IsLeftAbundant S ∧ IsCommIdempotents S) := rfl
@[simp, grind =] theorem isLeftAdequate_iff {S : Type*} [Semigroup S] :
    IsLeftAdequate S ↔ IsLeftAbundant S ∧ IsCommIdempotents S := Iff.rfl
/-- Every left adequate semigroup is left quasi-adequate. -/
theorem IsLeftAdequate.isLeftQuasiAdequate {S : Type*} [Semigroup S] (h : IsLeftAdequate S) :
    IsLeftQuasiAdequate S := ⟨h.1, h.2.isSubsemigroupIdempotents⟩
/-- A semigroup `S` is *adequate* if `S` is abundant and idempotents commute. -/
def IsAdequate (S : Type*) [Semigroup S] : Prop := IsAbundant S ∧ IsCommIdempotents S
lemma isAdequate_def (S : Type*) [Semigroup S] :
    IsAdequate S = (IsAbundant S ∧ IsCommIdempotents S) := rfl
@[simp, grind =] theorem isAdequate_iff {S : Type*} [Semigroup S] :
    IsAdequate S ↔ IsAbundant S ∧ IsCommIdempotents S := Iff.rfl
/-- Every adequate semigroup is quasi-adequate. -/
theorem IsAdequate.isQuasiAdequate {S : Type*} [Semigroup S] (h : IsAdequate S) :
    IsQuasiAdequate S := ⟨h.1, h.2.isSubsemigroupIdempotents⟩

/-! ### 4. Starred Green's Relations on `\mathcal{ODCT}_n` -/

private lemma odct_mul_eq_iff_forall_mem_odctIm {n : ℕ} (γ μ l : ODCT n) :
    γ * μ = γ * l ↔ ∀ y ∈ odctIm γ, odctEval μ y = odctEval l y :=
  ⟨fun h _ ⟨x, hx⟩ ↦ hx ▸ congrArg (fun δ : ODCT n ↦ odctEval δ x) h,
    fun h ↦ odct_ext fun x ↦ h (odctEval γ x) ⟨x, rfl⟩⟩

private lemma odctIm_subset_of_greenLStar {n : ℕ} {α β : ODCT n} (h : GreenLStar α β) :
    odctIm β ⊆ odctIm α := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro x; exact isEmpty_chain_zero.elim x
  · let b : Chain n := mkChain (odctRank α) (one_le_odctRank hn α) (odctRank_le α)
    have hα : α * odctCap b = α * 1 := odct_ext fun x ↦ by
      have hx : odctEval α x ≤ b := mem_odctIm_iff_val_le_odctRank.mp ⟨x, rfl⟩
      simp only [odctEval_mul, odctEval_odctCap, odctEval_one, min_eq_left hx]
    have hβ : β * odctCap b = β * 1 := (greenLStar_monoid_iff.mp h (odctCap b) 1).mp hα
    rintro _ ⟨x, rfl⟩
    have hmin : min (odctEval β x) b = odctEval β x :=
      congrArg (fun δ : ODCT n ↦ odctEval δ x) hβ
    have hle : odctEval β x ≤ b := hmin ▸ min_le_right _ _
    exact mem_odctIm_iff_val_le_odctRank.mpr hle

/-- On `ODCT n`, two transformations are $\mathcal{L}^*$-related if and only if they have the same
image: `GreenLStar α β ↔ odctIm α = odctIm β`. -/
theorem odct_greenLStar_iff_im_eq {n : ℕ} {α β : ODCT n} :
    GreenLStar α β ↔ odctIm α = odctIm β := by
  refine ⟨fun h ↦ Set.Subset.antisymm (odctIm_subset_of_greenLStar h.symm)
    (odctIm_subset_of_greenLStar h), fun him ↦ greenLStar_monoid_iff.mpr fun μ l ↦ ?_⟩
  rw [odct_mul_eq_iff_forall_mem_odctIm, odct_mul_eq_iff_forall_mem_odctIm, him]

/-- On `ODCT n`, `GreenLStar α β` holds if and only if `odctRank α = odctRank β`. -/
theorem odct_greenLStar_iff_odctRank_eq {n : ℕ} {α β : ODCT n} :
    GreenLStar α β ↔ odctRank α = odctRank β :=
  odct_greenLStar_iff_im_eq.trans odctIm_eq_iff_odctRank_eq

private def odctTopBump {n : ℕ} (hn : 1 ≤ n) (k' k : Chain n) (hk_step : (k : ℕ) = (k' : ℕ) + 1) :
    ODCT n :=
  let f : Chain n → Chain n := fun x ↦ if x = chainTop hn then k else min x k'
  have hCM : IsContractionMap f ∧ Monotone f := by
    rw [isContractionMap_and_monotone_iff_step]
    intro u v huv
    have hu_lt : (u : ℕ) < n := by have := val_le v; omega
    have hu_ne : u ≠ chainTop hn := fun h ↦ by rw [h, coe_chainTop] at hu_lt; omega
    have hfu : (f u : ℕ) = min (u : ℕ) (k' : ℕ) := by simp only [f, hu_ne, ↓reduceIte]; rfl
    by_cases hv : v = chainTop hn
    · have hfv : (f v : ℕ) = (k : ℕ) := by simp only [f, hv, ↓reduceIte]
      have hvn : (v : ℕ) = n := by rw [hv, coe_chainTop]
      have := val_le k
      rw [hfu, hfv]; omega
    · have hfv : (f v : ℕ) = min (v : ℕ) (k' : ℕ) := by simp only [f, hv, ↓reduceIte]; rfl
      rw [hfu, hfv]; omega
  have hD : IsOrderDecreasingMap f := fun x ↦ by
    dsimp only [f]; split_ifs with hx
    · exact hx ▸ le_chainTop hn k
    · exact min_le_left x k'
  mkODCT f hCM.1 hCM.2 hD

private lemma odctEval_odctTopBump {n : ℕ} (hn : 1 ≤ n) (k' k : Chain n)
    (hk_step : (k : ℕ) = (k' : ℕ) + 1) (x : Chain n) :
    odctEval (odctTopBump hn k' k hk_step) x = if x = chainTop hn then k else min x k' := rfl

private lemma not_greenRStar_of_step_split {n : ℕ} {γ δ : ODCT n} {k' k : Chain n}
    (hk_step : (k : ℕ) = (k' : ℕ) + 1) (hγ : odctEval γ k = odctEval γ k')
    (hδ : odctEval δ k ≠ odctEval δ k') : ¬ Semigroup.GreenRStar γ δ := fun hR ↦ by
  have hn : 1 ≤ n := (one_le_val k).trans (val_le k)
  let μ : ODCT n := odctCap k'
  let l : ODCT n := odctTopBump hn k' k hk_step
  have hμγ : μ * γ = l * γ := odct_ext fun x ↦ by
    simp only [μ, l, odctEval_mul, odctEval_odctCap, odctEval_odctTopBump]
    split_ifs with hx
    · rw [hx, min_eq_right (le_chainTop hn k'), hγ]
    · rfl
  have hμδ : μ * δ = l * δ := (Semigroup.greenRStar_monoid_iff.mp hR μ l).mp hμγ
  have htop := congrArg (fun η : ODCT n ↦ odctEval η (chainTop hn)) hμδ
  simp only [μ, l, odctEval_mul, odctEval_odctCap, odctEval_odctTopBump, ↓reduceIte,
    min_eq_right (le_chainTop hn k')] at htop
  exact hδ htop.symm

/-- The semigroup `ODCT n` is $\mathcal{R}^*$-trivial: `Semigroup.GreenRStar α β ↔ α = β`. -/
@[grind =] theorem odct_greenRStar_iff_eq {n : ℕ} {α β : ODCT n} :
    Semigroup.GreenRStar α β ↔ α = β := by
  refine ⟨fun hR ↦ ?_, fun h ↦ h ▸ Semigroup.GreenRStar.refl α⟩
  by_contra hne
  let diff : Finset (Chain n) := Finset.univ.filter fun x ↦ odctEval α x ≠ odctEval β x
  have hdiff : diff.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    refine hne (odct_ext fun x ↦ ?_)
    by_contra hx
    have hx_mem : x ∈ diff := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
    rw [hemp] at hx_mem; exact Finset.notMem_empty x hx_mem
  let k : Chain n := diff.min' hdiff
  have hk_ne : odctEval α k ≠ odctEval β k := (Finset.mem_filter.mp (Finset.min'_mem diff hdiff)).2
  have hn1 : 1 ≤ n := (one_le_val k).trans (val_le k)
  have hk2 : 2 ≤ (k : ℕ) := by
    have hk1 := one_le_val k
    by_contra hlt
    have hk_eq : k = chainBot hn1 := Subtype.ext (by change (k : ℕ) = 1; omega)
    exact hk_ne (by rw [hk_eq, odctEval_chainBot, odctEval_chainBot])
  let k' : Chain n := mkChain ((k : ℕ) - 1) (by omega) (by have := val_le k; omega)
  have hk'_eq : odctEval α k' = odctEval β k' := by
    by_contra hk'_ne
    have hk'_le : k ≤ k' :=
      Finset.min'_le diff k' (Finset.mem_filter.mpr ⟨Finset.mem_univ k', hk'_ne⟩)
    change (k : ℕ) ≤ (k : ℕ) - 1 at hk'_le; omega
  have hk_step : (k : ℕ) = (k' : ℕ) + 1 := by change (k : ℕ) = ((k : ℕ) - 1) + 1; omega
  obtain ⟨hα1, hα2⟩ := (isContractionMap_and_monotone_iff_step.mp
    ⟨odctEval_isContraction α, odctEval_monotone α⟩) k' k hk_step
  obtain ⟨hβ1, hβ2⟩ := (isContractionMap_and_monotone_iff_step.mp
    ⟨odctEval_isContraction β, odctEval_monotone β⟩) k' k hk_step
  have hk_val_ne : (odctEval α k : ℕ) ≠ (odctEval β k : ℕ) := fun hv ↦ hk_ne (Subtype.ext hv)
  have hk'_val_eq : (odctEval α k' : ℕ) = (odctEval β k' : ℕ) := congrArg Subtype.val hk'_eq
  by_cases hα_eq : (odctEval α k : ℕ) = (odctEval α k' : ℕ)
  · exact not_greenRStar_of_step_split hk_step (Subtype.ext hα_eq)
      (fun hβ_eq ↦ hk_val_ne (by have := congrArg Subtype.val hβ_eq; omega)) hR
  · have hβ_eq : (odctEval β k : ℕ) = (odctEval β k' : ℕ) := by omega
    exact not_greenRStar_of_step_split hk_step (Subtype.ext hβ_eq)
      (fun hα_eq' ↦ hα_eq (congrArg Subtype.val hα_eq')) hR.symm

/-- On `ODCT n`, `GreenHStar α β` holds if and only if `α = β`. -/
@[grind =] theorem odct_greenHStar_iff_eq {n : ℕ} {α β : ODCT n} : GreenHStar α β ↔ α = β :=
  ⟨fun h ↦ odct_greenRStar_iff_eq.mp h.2, fun h ↦ h ▸ GreenHStar.refl α⟩

/-- On `ODCT n`, the starred relations $\mathcal{H}^*$ and $\mathcal{R}^*$ coincide. -/
theorem odct_greenHStar_eq_greenRStar (n : ℕ) :
    GreenHStar (S := ODCT n) = Semigroup.GreenRStar :=
  funext fun _ ↦ funext fun _ ↦ propext (odct_greenHStar_iff_eq.trans odct_greenRStar_iff_eq.symm)

/-- On `ODCT n`, `GreenDStar α β` holds if and only if `GreenLStar α β`. -/
theorem odct_greenDStar_iff_greenLStar {n : ℕ} {α β : ODCT n} :
    GreenDStar α β ↔ GreenLStar α β := by
  refine ⟨fun h ↦ ?_, GreenLStar.greenDStar⟩
  induction h with
  | rel u v huv => exact huv.elim id fun hR ↦ (odct_greenRStar_iff_eq.mp hR) ▸ GreenLStar.refl u
  | refl u => exact GreenLStar.refl u
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
/-- On `ODCT n`, `GreenDStar α β` holds if and only if `odctIm α = odctIm β`. -/
theorem odct_greenDStar_iff_im_eq {n : ℕ} {α β : ODCT n} :
    GreenDStar α β ↔ odctIm α = odctIm β :=
  odct_greenDStar_iff_greenLStar.trans odct_greenLStar_iff_im_eq
/-- On `ODCT n`, the starred relations $\mathcal{D}^*$ and $\mathcal{L}^*$ coincide. -/
theorem odct_greenDStar_eq_greenLStar (n : ℕ) : GreenDStar (S := ODCT n) = GreenLStar :=
  funext fun _ ↦ funext fun _ ↦ propext odct_greenDStar_iff_greenLStar

/-! ### 5. Starred Ideals, $\mathcal{D}^* = \mathcal{J}^*$, and Abundance on `\mathcal{ODCT}_n` -/

private lemma odctRank_mulWithOneTwoSided_le {n : ℕ} (x : WithOne (ODCT n)) (γ : ODCT n)
    (y : WithOne (ODCT n)) : odctRank (mulWithOneTwoSided x γ y) ≤ odctRank γ := by
  have hx : odctRank (Semigroup.mulWithOneLeft x γ) ≤ odctRank γ :=
    WithOne.cases_on x le_rfl fun s ↦ odctRank_mul_le_right s γ
  have hy : odctRank (mulWithOneTwoSided x γ y) ≤ odctRank (Semigroup.mulWithOneLeft x γ) :=
    WithOne.cases_on y le_rfl fun t ↦ odctRank_mul_le_left _ t
  exact hy.trans hx

/-- If `α ∈ jStarIdeal β` in `ODCT n`, then `odctIm α ⊆ odctIm β`. -/
theorem odctIm_subset_of_mem_jStarIdeal {n : ℕ} {α β : ODCT n} (h : α ∈ jStarIdeal β) :
    odctIm α ⊆ odctIm β := by
  rw [odctIm_subset_iff_odctRank_le]
  obtain ⟨m, seq, x, y, _, h0, hm, hrel⟩ := mem_jStarIdeal_iff_exists_dStar_chain.mp h
  suffices ∀ k : ℕ, k ≤ m → odctRank (seq k) ≤ odctRank (seq 0) from h0 ▸ hm ▸ this m le_rfl
  intro k
  induction k with
  | zero => intro _; exact le_rfl
  | succ k ih =>
    intro hkm
    have hD := hrel (k + 1) ⟨by omega, hkm⟩
    have hEq := odct_greenLStar_iff_odctRank_eq.mp (odct_greenDStar_iff_greenLStar.mp hD)
    exact (hEq.trans_le (odctRank_mulWithOneTwoSided_le _ _ _)).trans (ih (by omega))

/-- On `ODCT n`, `GreenJStar α β` holds if and only if `odctIm α = odctIm β`. -/
theorem odct_greenJStar_iff_im_eq {n : ℕ} {α β : ODCT n} :
    GreenJStar α β ↔ odctIm α = odctIm β :=
  ⟨fun h ↦ Set.Subset.antisymm (odctIm_subset_of_mem_jStarIdeal (greenJStar_iff_mem.mp h).1)
      (odctIm_subset_of_mem_jStarIdeal (greenJStar_iff_mem.mp h).2),
    fun him ↦ (odct_greenDStar_iff_im_eq.mpr him).greenJStar⟩
/-- On `ODCT n`, `GreenJStar α β` holds if and only if `GreenDStar α β`. -/
theorem odct_greenJStar_iff_greenDStar {n : ℕ} {α β : ODCT n} :
    GreenJStar α β ↔ GreenDStar α β :=
  odct_greenJStar_iff_im_eq.trans odct_greenDStar_iff_im_eq.symm
/-- On `ODCT n`, the starred relations $\mathcal{D}^*$ and $\mathcal{J}^*$ coincide. -/
theorem odct_greenDStar_eq_greenJStar (n : ℕ) : GreenDStar (S := ODCT n) = GreenJStar :=
  funext fun _ ↦ funext fun _ ↦ propext odct_greenJStar_iff_greenDStar.symm

/-- The image of `odctCap b` consists of all elements `y : Chain n` with `y ≤ b`. -/
theorem mem_odctIm_odctCap_iff {n : ℕ} {b y : Chain n} :
    y ∈ odctIm (odctCap b) ↔ y ≤ b :=
  ⟨fun ⟨x, hx⟩ ↦ hx ▸ min_le_right x b, fun hy ↦ ⟨y, min_eq_left hy⟩⟩

/-- The rank of `odctCap b` equals `(b : ℕ)`. -/
@[simp, grind =] theorem odctRank_odctCap {n : ℕ} (b : Chain n) :
    odctRank (odctCap b) = (b : ℕ) := by
  have hn : 1 ≤ n := (one_le_val b).trans (val_le b)
  have hb_le : (b : ℕ) ≤ odctRank (odctCap b) :=
    mem_odctIm_iff_val_le_odctRank.mp (mem_odctIm_odctCap_iff.mpr le_rfl)
  let topIm : Chain n := mkChain (odctRank (odctCap b)) (one_le_odctRank hn _) (odctRank_le _)
  have hle_b : (topIm : ℕ) ≤ (b : ℕ) :=
    mem_odctIm_odctCap_iff.mp (mem_odctIm_iff_val_le_odctRank.mpr le_rfl)
  exact le_antisymm hle_b hb_le

/-- Every $\mathcal{L}^*$-class `greenLStarClass α` in `ODCT n` contains an idempotent. -/
theorem odct_exists_idempotent_mem_greenLStarClass {n : ℕ} (α : ODCT n) :
    ∃ ε : ODCT n, IsIdempotentElem ε ∧ ε ∈ greenLStarClass α := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨α, odct_ext fun x ↦ isEmpty_chain_zero.elim x, GreenLStar.refl α⟩
  · let b : Chain n := mkChain (odctRank α) (one_le_odctRank hn α) (odctRank_le α)
    exact ⟨odctCap b, isIdempotentElem_odctCap b,
      odct_greenLStar_iff_odctRank_eq.mpr (odctRank_odctCap b)⟩

/-- For every `n : ℕ`, `ODCT n` satisfies `IsRightAbundant` (every $\mathcal{L}^*$-class contains
an idempotent). -/
theorem isRightAbundant_odct (n : ℕ) : IsRightAbundant (ODCT n) :=
  odct_exists_idempotent_mem_greenLStarClass

/-! ### 6. Counterexample to Left Abundance for `n ≥ 3` and Small-`n` Characterization -/

private lemma odctStepFun_contraction_monotone {n : ℕ} (hn : 3 ≤ n) :
    let h1 : 1 ≤ n := (Nat.le_succ 1).trans ((Nat.le_succ 2).trans hn)
    let h2 : 2 ≤ n := (Nat.le_succ 2).trans hn
    IsContractionMap
      (fun x : Chain n ↦ if (x : ℕ) ≤ 2 then mkChain 1 le_rfl h1 else mkChain 2 (Nat.le_succ 1) h2)
    ∧ Monotone
      (fun x : Chain n ↦ if (x : ℕ) ≤ 2 then mkChain 1 le_rfl h1 else mkChain 2 (Nat.le_succ 1) h2)
    := isContractionMap_and_monotone_iff_step.mpr fun _ _ _ ↦ by
  split_ifs <;> simp only [coe_mkChain] <;> omega

private lemma odctStepFun_orderDecreasing {n : ℕ} (hn : 3 ≤ n) :
    IsOrderDecreasingMap (fun x : Chain n ↦
      if (x : ℕ) ≤ 2 then mkChain 1 le_rfl ((Nat.le_succ 1).trans ((Nat.le_succ 2).trans hn))
      else mkChain 2 (Nat.le_succ 1) ((Nat.le_succ 2).trans hn)) := fun x ↦ by
  dsimp only; split_ifs with hx
  · exact one_le_val x
  · change 2 ≤ (x : ℕ); omega

/-- Non-idempotent transformation in `ODCT n` (`3 ≤ n`) sending `{1, 2} ↦ 1` and `{3, ..., n} ↦ 2`.
-/
def odctStepMap {n : ℕ} (hn : 3 ≤ n) : ODCT n :=
  mkODCT
    (fun x ↦ if (x : ℕ) ≤ 2 then
        mkChain 1 le_rfl ((Nat.le_succ 1).trans ((Nat.le_succ 2).trans hn))
      else mkChain 2 (Nat.le_succ 1) ((Nat.le_succ 2).trans hn))
    (by exact (odctStepFun_contraction_monotone hn).1)
    (by exact (odctStepFun_contraction_monotone hn).2)
    (by exact odctStepFun_orderDecreasing hn)

private lemma odctEval_odctStepMap_eq {n : ℕ} (hn : 3 ≤ n) (x : Chain n) :
    odctEval (odctStepMap hn) x =
      if (x : ℕ) ≤ 2 then mkChain 1 le_rfl ((Nat.le_succ 1).trans ((Nat.le_succ 2).trans hn))
      else mkChain 2 (Nat.le_succ 1) ((Nat.le_succ 2).trans hn) := rfl

@[simp, grind =] theorem coe_odctEval_odctStepMap {n : ℕ} (hn : 3 ≤ n) (x : Chain n) :
    (odctEval (odctStepMap hn) x : ℕ) = if (x : ℕ) ≤ 2 then 1 else 2 := by
  rw [odctEval_odctStepMap_eq]; split_ifs <;> rfl

/-- For `3 ≤ n`, `odctStepMap hn` is not idempotent in `ODCT n`. -/
theorem not_isIdempotentElem_odctStepMap {n : ℕ} (hn : 3 ≤ n) :
    ¬ IsIdempotentElem (odctStepMap hn) := fun hidem ↦ by
  let x₃ : Chain n := mkChain 3 (by omega) hn
  have hval := congrArg (fun γ : ODCT n ↦ (odctEval γ x₃ : ℕ)) hidem.eq
  simp only [odctEval_mul, coe_odctEval_odctStepMap, coe_mkChain, x₃] at hval; norm_num at hval

/-- Explicit transformation $\alpha = \binom{\{1, 2\}\; 3}{1\; 2} \in \mathcal{ODCT}_3$ sending
`1 ↦ 1`, `2 ↦ 1`, and `3 ↦ 2`. -/
def remark11Map : ODCT 3 := odctStepMap (n := 3) le_rfl
lemma remark11Map_def : remark11Map = odctStepMap (n := 3) le_rfl := rfl
@[simp, grind =] theorem coe_odctEval_remark11Map (x : Chain 3) :
    (odctEval remark11Map x : ℕ) = if (x : ℕ) ≤ 2 then 1 else 2 :=
  coe_odctEval_odctStepMap (n := 3) le_rfl x
/-- `remark11Map` is not an idempotent in `ODCT 3`. -/
theorem not_isIdempotentElem_remark11Map : ¬ IsIdempotentElem remark11Map :=
  not_isIdempotentElem_odctStepMap (n := 3) le_rfl
/-- Every $\mathcal{R}^*$-class in `ODCT n` is a singleton: `greenRStarClass α = {α}`. -/
theorem greenRStarClass_odct_eq_singleton {n : ℕ} (α : ODCT n) : greenRStarClass α = {α} := by
  ext x; simp only [mem_greenRStarClass_iff, Set.mem_singleton_iff, odct_greenRStar_iff_eq]
/-- The $\mathcal{R}^*$-class of `remark11Map` in `ODCT 3` is `{remark11Map}`. -/
theorem greenRStarClass_remark11Map : greenRStarClass remark11Map = {remark11Map} :=
  greenRStarClass_odct_eq_singleton remark11Map

/-- The $\mathcal{R}^*$-class of `remark11Map` in `ODCT 3` contains no idempotent. -/
theorem not_exists_idempotent_mem_greenRStarClass_remark11Map :
    ¬ ∃ ε : ODCT 3, IsIdempotentElem ε ∧ ε ∈ greenRStarClass remark11Map := by
  rintro ⟨ε, hε, hmem⟩
  rw [greenRStarClass_remark11Map, Set.mem_singleton_iff] at hmem
  exact not_isIdempotentElem_remark11Map (hmem ▸ hε)

/-- For every `n ≥ 3`, `ODCT n` is not left abundant (its $\mathcal{R}^*$-classes do not all
contain idempotents). -/
theorem not_isLeftAbundant_odct_of_three_le {n : ℕ} (hn : 3 ≤ n) : ¬ IsLeftAbundant (ODCT n) := by
  intro hL
  obtain ⟨ε, hε, hmem⟩ := hL (odctStepMap hn)
  rw [greenRStarClass_odct_eq_singleton, Set.mem_singleton_iff] at hmem
  exact not_isIdempotentElem_odctStepMap hn (hmem ▸ hε)

/-- When `n ≤ 2`, every element of `ODCT n` is idempotent. -/
theorem odct_forall_isIdempotentElem_of_le_two {n : ℕ} (hn : n ≤ 2) (α : ODCT n) :
    IsIdempotentElem α := by
  refine odct_ext fun x ↦ ?_
  have hn1 : 1 ≤ n := (one_le_val x).trans (val_le x)
  have hx1 := one_le_val x; have hx2 : (x : ℕ) ≤ 2 := (val_le x).trans hn
  have hfx1 := one_le_val (odctEval α x)
  have hfx_le : (odctEval α x : ℕ) ≤ (x : ℕ) := odctEval_le α x
  simp only [odctEval_mul]
  by_cases hfx_eq1 : (odctEval α x : ℕ) = 1
  · have hbot : odctEval α x = chainBot hn1 := Subtype.ext hfx_eq1
    rw [hbot, odctEval_chainBot]
  · exact congrArg (odctEval α) (Subtype.ext (by omega))

/-- When `n ≤ 2`, `ODCT n` satisfies `IsLeftAbundant`. -/
theorem isLeftAbundant_odct_of_le_two {n : ℕ} (hn : n ≤ 2) : IsLeftAbundant (ODCT n) :=
  fun α ↦ ⟨α, odct_forall_isIdempotentElem_of_le_two hn α, Semigroup.GreenRStar.refl α⟩
/-- `ODCT n` is left abundant if and only if `n ≤ 2`. -/
theorem isLeftAbundant_odct_iff_le_two {n : ℕ} : IsLeftAbundant (ODCT n) ↔ n ≤ 2 :=
  ⟨fun h ↦ le_of_not_gt fun hgt ↦ not_isLeftAbundant_odct_of_three_le hgt h,
    isLeftAbundant_odct_of_le_two⟩
/-- `ODCT n` is abundant if and only if `n ≤ 2`. -/
theorem isAbundant_odct_iff_le_two {n : ℕ} : IsAbundant (ODCT n) ↔ n ≤ 2 :=
  ⟨fun h ↦ isLeftAbundant_odct_iff_le_two.mp h.2,
    fun hn ↦ ⟨isRightAbundant_odct n, isLeftAbundant_odct_of_le_two hn⟩⟩

/-- `ODCT n` is a regular semigroup if and only if `n ≤ 2`. -/
theorem isRegular_odct_iff_le_two {n : ℕ} : Semigroup.IsRegular (ODCT n) ↔ n ≤ 2 := by
  rw [Semigroup.isRegular_iff]
  refine ⟨fun h ↦ isLeftAbundant_odct_iff_le_two.mp fun α ↦ ?_, fun hn α ↦
    ((isJTrivial_odct n).isRTrivial.isVonNeumannRegularElem_iff_isIdempotentElem).mpr
      (odct_forall_isIdempotentElem_of_le_two hn α)⟩
  exact ⟨α,
    ((isJTrivial_odct n).isRTrivial.isVonNeumannRegularElem_iff_isIdempotentElem).mp (h α),
    Semigroup.GreenRStar.refl α⟩

end Papers.arxiv_2204_07427
