module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victoria Gould, Georgia Schneider,
   "Semigroups of straight left inverse quotients", arXiv:2205.01405,
   https://arxiv.org/abs/2205.01405. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Semigroup.Regular
public import Papers.arxiv_2205_01405.LeftIOrder

/-!
# Quotient Inverse Semigroup Construction for Straight Left I-Orders

Formalization of Section 3 (Part 1) of Victoria Gould and Georgia Schneider,
*"Semigroups of straight left inverse quotients"* (`arXiv:2205.01405`), proved under standard Lean
axioms:

- **$\mathcal{L}$-class meet semilattice of an inverse semigroup** (Lemma `\label{Invmeet}`):
  `greenLMk_inf_eq_iff` on `Semigroup.GreenLPoset` and
  `Semigroup.IsRUnipotent.greenLPosetSemilatticeInf`.
- **Internalized equality and product criteria** (Lemmas `\label{GhrodaGould1}`, and
  `\label{ORE}`): `ghrodaGould1`, `ghrodaGould1_hom`,
  `greenR_star_iff_greenR_mul_and_greenL`, `erDefn`, `erDefn_conseq`, `ghrodaGould2`, and `ore_iff`.
- **Inverse semigroup $P = \Sigma / {\sim}$** (Roadmap `\label{roadmap}` and Lemmas
  `\label{secprops}`): `StraightLeftIOrderContext`, `QuotSigma`, `quotRel`,
  `quotRel_equivalence`, `QuotP`, `quotPMk`, `quotPMul_eq_of_witness`,
  `StraightLeftIOrderContext.instSemigroupQuotP`,
  `StraightLeftIOrderContext.instInverseSemigroupQuotP`, and
  `StraightLeftIOrderContext.quotP_isIdempotentElem_iff`.
-/

@[expose] public section

universe u

namespace Papers.arxiv_2205_01405

/-! ### 1. Meet Semilattice of $\mathcal{L}$-Classes (Lemma `\label{Invmeet}`) -/

section GreenLPosetMeet

/-- **Lemma `\label{Invmeet}`**: In an inverse semigroup $Q$, $Q / \mathcal{L}$ is a meet
semilattice with $L_a \wedge L_b = L_c$ if and only if $c^{-1} c = a^{-1} a b^{-1} b$. -/
theorem greenLMk_inf_eq_iff {Q : Type*} [InverseSemigroup Q] {a b c : Q} :
    @Min.min (Semigroup.GreenLPoset Q)
        (InverseSemigroup.hasUniqueInverses Q).isRUnipotent.greenLPosetSemilatticeInf.toMin
        (Semigroup.GreenLPoset.mk a) (Semigroup.GreenLPoset.mk b) =
      Semigroup.GreenLPoset.mk c ↔
      star c * c = (star a * a) * (star b * b) := by
  have haL : Semigroup.GreenLPoset.mk a = Semigroup.GreenLPoset.mk (star a * a) :=
    Semigroup.GreenLPoset.mk_eq_mk_iff.mpr (InverseSemigroup.greenL_star_mul_self a)
  have hbL : Semigroup.GreenLPoset.mk b = Semigroup.GreenLPoset.mk (star b * b) :=
    Semigroup.GreenLPoset.mk_eq_mk_iff.mpr (InverseSemigroup.greenL_star_mul_self b)
  rw [haL, hbL, Semigroup.IsRUnipotent.greenLPosetSemilatticeInf_inf_mk
    (InverseSemigroup.hasUniqueInverses Q).isRUnipotent
    (InverseSemigroup.star_mul_self_mem_idempotents a)
    (InverseSemigroup.star_mul_self_mem_idempotents b),
    Semigroup.GreenLPoset.mk_eq_mk_iff, InverseSemigroup.greenL_iff_star_mul_eq]
  have hab : IsIdempotentElem ((star a * a) * (star b * b)) :=
    InverseSemigroup.mul_mem_idempotents
      (InverseSemigroup.star_mul_self_mem_idempotents a)
      (InverseSemigroup.star_mul_self_mem_idempotents b)
  rw [InverseSemigroup.star_eq_self_of_mem_idempotents hab,
    InverseSemigroup.mem_idempotents_iff.mp hab, eq_comm]

end GreenLPosetMeet

/-! ### 2. Internalized Equality and Product Criteria (`\label{GhrodaGould1}`–`\label{ORE}`) -/

section EqualityAndProductLemmas

/-- **Lemma `\label{GhrodaGould1}` (Homomorphism form)**: For a straight left I-order embedding
`φ : S →ₙ* Q` and $a, b, c, d \in S$ with $\varphi(a) \mathrel{\mathcal{R}^Q} \varphi(b)$ and
$\varphi(c) \mathrel{\mathcal{R}^Q} \varphi(d)$, we have $\varphi(a)^{-1}\varphi(b) =
\varphi(c)^{-1}\varphi(d)$ iff there exist $x, y \in S$ with $x a = y c$, $x b = y d$,
$\varphi(x) \mathrel{\mathcal{R}^Q} \varphi(y)$,
$\varphi(x)^{-1} \mathrel{\mathcal{R}^Q} \varphi(a)$, and
$\varphi(y)^{-1} \mathrel{\mathcal{R}^Q} \varphi(c)$. -/
theorem ghrodaGould1_hom {S Q : Type*} [Semigroup S] [InverseSemigroup Q] {φ : S →ₙ* Q}
    (hinj : Function.Injective φ) (hφ : IsStraightLeftIOrderHom φ) {a b c d : S}
    (hab : Semigroup.GreenR (φ a) (φ b)) (hcd : Semigroup.GreenR (φ c) (φ d)) :
    star (φ a) * φ b = star (φ c) * φ d ↔
      ∃ x y : S, x * a = y * c ∧ x * b = y * d ∧
        Semigroup.GreenR (φ x) (φ y) ∧
        Semigroup.GreenR (star (φ x)) (φ a) ∧
        Semigroup.GreenR (star (φ y)) (φ c) := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · have haa : φ a * star (φ a) = φ b * star (φ b) :=
      InverseSemigroup.greenR_iff_mul_star_eq.mp hab
    have hcc : φ c * star (φ c) = φ d * star (φ d) :=
      InverseSemigroup.greenR_iff_mul_star_eq.mp hcd
    have hastar : star (φ a) * φ a = star (φ c) * φ c := by
      calc star (φ a) * φ a = star (φ a) * ((φ a * star (φ a)) * φ a) := by
            rw [InverseSemigroup.mul_star_mul_self]
        _ = star (φ a) * (φ b * star (φ b)) * φ a := by rw [haa]; simp only [mul_assoc]
        _ = (star (φ a) * φ b) * star (star (φ a) * φ b) := by
            simp only [star_mul, star_star, mul_assoc]
        _ = (star (φ c) * φ d) * star (star (φ c) * φ d) := by rw [heq]
        _ = star (φ c) * ((φ d * star (φ d)) * φ c) := by
            simp only [star_mul, star_star, mul_assoc]
        _ = star (φ c) * ((φ c * star (φ c)) * φ c) := by rw [← hcc]
        _ = star (φ c) * φ c := by rw [InverseSemigroup.mul_star_mul_self]
    obtain ⟨x, y, hRxy, hxy⟩ := hφ (φ a * star (φ c))
    have hx_star : Semigroup.GreenR (star (φ x)) (φ a) := by
      rw [InverseSemigroup.greenR_iff_mul_star_eq, star_star]
      calc star (φ x) * φ x = star (φ x) * ((φ x * star (φ x)) * φ x) := by
            rw [InverseSemigroup.mul_star_mul_self]
        _ = star (φ x) * (φ y * star (φ y)) * φ x := by
            rw [InverseSemigroup.greenR_iff_mul_star_eq.mp hRxy]; simp only [mul_assoc]
        _ = (star (φ x) * φ y) * star (star (φ x) * φ y) := by
            simp only [star_mul, star_star, mul_assoc]
        _ = (φ a * star (φ c)) * star (φ a * star (φ c)) := by rw [← hxy]
        _ = φ a * (star (φ c) * φ c) * star (φ a) := by
            simp only [star_mul, star_star, mul_assoc]
        _ = (φ a * (star (φ a) * φ a)) * star (φ a) := by rw [hastar]
        _ = φ a * star (φ a) := by
            rw [← mul_assoc (φ a), InverseSemigroup.mul_star_mul_self]
    have hy_star : Semigroup.GreenR (star (φ y)) (φ c) := by
      rw [InverseSemigroup.greenR_iff_mul_star_eq, star_star]
      calc star (φ y) * φ y = star (φ y) * ((φ y * star (φ y)) * φ y) := by
            rw [InverseSemigroup.mul_star_mul_self]
        _ = star (φ y) * (φ x * star (φ x)) * φ y := by
            rw [InverseSemigroup.greenR_iff_mul_star_eq.mp hRxy]; simp only [mul_assoc]
        _ = star (star (φ x) * φ y) * (star (φ x) * φ y) := by
            simp only [star_mul, star_star, mul_assoc]
        _ = star (φ a * star (φ c)) * (φ a * star (φ c)) := by rw [← hxy]
        _ = φ c * (star (φ a) * φ a) * star (φ c) := by
            simp only [star_mul, star_star, mul_assoc]
        _ = (φ c * (star (φ c) * φ c)) * star (φ c) := by rw [← hastar]
        _ = φ c * star (φ c) := by
            rw [← mul_assoc (φ c), InverseSemigroup.mul_star_mul_self]
    have hxayc_phi : φ (x * a) = φ (y * c) := by
      rw [map_mul, map_mul]
      have hx1 : φ x * (φ a * star (φ a)) = φ x := by
        have h1 := InverseSemigroup.greenR_iff_mul_star_eq.mp hx_star
        rw [star_star] at h1
        rw [← h1, ← mul_assoc, InverseSemigroup.mul_star_mul_self]
      calc φ x * φ a = (φ x * (φ a * star (φ a))) * φ a := by rw [hx1]
        _ = φ x * φ a * (star (φ a) * φ a) := by simp only [mul_assoc]
        _ = φ x * (φ a * star (φ c)) * φ c := by rw [hastar]; simp only [mul_assoc]
        _ = (φ x * star (φ x)) * φ y * φ c := by rw [hxy]; simp only [mul_assoc]
        _ = (φ y * star (φ y)) * φ y * φ c := by
            rw [InverseSemigroup.greenR_iff_mul_star_eq.mp hRxy]
        _ = φ y * φ c := by rw [InverseSemigroup.mul_star_mul_self]
    have hxbyd_phi : φ (x * b) = φ (y * d) := by
      rw [map_mul, map_mul]
      have hxb1 : φ x * (φ b * star (φ b)) = φ x := by
        have h1 := InverseSemigroup.greenR_iff_mul_star_eq.mp hx_star
        rw [star_star] at h1
        rw [← haa, ← h1, ← mul_assoc, InverseSemigroup.mul_star_mul_self]
      have hyd1 : φ y * (φ d * star (φ d)) = φ y := by
        have h1 := InverseSemigroup.greenR_iff_mul_star_eq.mp hy_star
        rw [star_star] at h1
        rw [← hcc, ← h1, ← mul_assoc, InverseSemigroup.mul_star_mul_self]
      calc φ x * φ b = (φ x * (φ b * star (φ b))) * φ b := by rw [hxb1]
        _ = φ x * (φ a * star (φ a)) * φ b := by rw [haa]
        _ = (φ x * φ a) * (star (φ a) * φ b) := by simp only [mul_assoc]
        _ = (φ y * φ c) * (star (φ c) * φ d) := by rw [← map_mul, hxayc_phi, map_mul, heq]
        _ = (φ y * (φ c * star (φ c))) * φ d := by simp only [mul_assoc]
        _ = (φ y * (φ d * star (φ d))) * φ d := by rw [hcc]
        _ = φ y * φ d := by rw [hyd1]
    exact ⟨x, y, hinj hxayc_phi, hinj hxbyd_phi, hRxy, hx_star, hy_star⟩
  · rintro ⟨x, y, hxayc, hxbyd, _, hx, hy⟩
    have hx' : star (φ x) * φ x = φ a * star (φ a) := by
      simpa only [star_star] using InverseSemigroup.greenR_iff_mul_star_eq.mp hx
    have hy' : star (φ y) * φ y = φ c * star (φ c) := by
      simpa only [star_star] using InverseSemigroup.greenR_iff_mul_star_eq.mp hy
    have haa : φ a * star (φ a) = φ b * star (φ b) :=
      InverseSemigroup.greenR_iff_mul_star_eq.mp hab
    calc star (φ a) * φ b = star (φ a) * ((φ b * star (φ b)) * φ b) := by
          rw [InverseSemigroup.mul_star_mul_self]
      _ = star (φ a) * ((φ a * star (φ a)) * φ b) := by rw [haa]
      _ = star (φ a) * (star (φ x) * φ x) * φ b := by rw [hx']; simp only [mul_assoc]
      _ = star (φ (x * a)) * φ (x * b) := by
          rw [map_mul, map_mul]; simp only [star_mul, mul_assoc]
      _ = star (φ (y * c)) * φ (y * d) := by rw [hxayc, hxbyd]
      _ = (star (φ c) * (star (φ y) * φ y)) * φ d := by
          rw [map_mul, map_mul]; simp only [star_mul, mul_assoc]
      _ = ((star (φ c) * φ c) * star (φ c)) * φ d := by rw [hy']; simp only [mul_assoc]
      _ = star (φ c) * φ d := by rw [InverseSemigroup.star_mul_self_mul_star]

/-- **Lemma `\label{GhrodaGould1}`**: Subsemigroup form for a straight left I-order $S \subseteq Q$.
-/
theorem ghrodaGould1 {Q : Type*} [InverseSemigroup Q] {S : Subsemigroup Q}
    (hS : IsStraightLeftIOrder S) {a b c d : Q}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hab : Semigroup.GreenR a b) (hcd : Semigroup.GreenR c d) :
    star a * b = star c * d ↔
      ∃ x ∈ S, ∃ y ∈ S, x * a = y * c ∧ x * b = y * d ∧
        Semigroup.GreenR x y ∧ Semigroup.GreenR (star x) a ∧ Semigroup.GreenR (star y) c := by
  let φ : S →ₙ* Q := MulMemClass.subtype S
  have hφ : IsStraightLeftIOrderHom φ := fun q ↦
    let ⟨u, hu, v, hv, hr, hq⟩ := hS q
    ⟨⟨u, hu⟩, ⟨v, hv⟩, hr, hq⟩
  have hiff := ghrodaGould1_hom Subtype.coe_injective hφ
    (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) (c := ⟨c, hc⟩) (d := ⟨d, hd⟩) hab hcd
  refine hiff.trans ⟨?_, ?_⟩
  · rintro ⟨x, y, h1, h2, h3, h4, h5⟩
    exact ⟨x.1, x.2, y.1, y.2, congrArg Subtype.val h1, congrArg Subtype.val h2, h3, h4, h5⟩
  · rintro ⟨x, hx, y, hy, h1, h2, h3, h4, h5⟩
    exact ⟨⟨x, hx⟩, ⟨y, hy⟩, Subtype.ext h1, Subtype.ext h2, h3, h4, h5⟩

/-- **Lemma `\label{box}`**: In an inverse semigroup $Q$, $x^{-1} \mathrel{\mathcal{R}^Q} a$
if and only if $x \mathrel{\mathcal{R}^Q} x a \mathrel{\mathcal{L}^Q} a$. -/
theorem greenR_star_iff_greenR_mul_and_greenL {Q : Type*} [InverseSemigroup Q] (x a : Q) :
    Semigroup.GreenR (star x) a ↔ Semigroup.GreenR x (x * a) ∧ Semigroup.GreenL (x * a) a := by
  rw [InverseSemigroup.greenR_iff_mul_star_eq, InverseSemigroup.greenR_iff_mul_star_eq,
    InverseSemigroup.greenL_iff_star_mul_eq, star_star]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hR, hL⟩ ↦ ?_⟩
  · calc x * star x = (x * star x * x) * star x := by rw [InverseSemigroup.mul_star_mul_self]
      _ = x * (a * star a) * star x := by rw [← h]; simp only [mul_assoc]
      _ = (x * a) * star (x * a) := by simp only [star_mul, mul_assoc]
  · calc star (x * a) * (x * a) = star a * (star x * x) * a := by simp only [star_mul, mul_assoc]
      _ = (star a * a * star a) * a := by rw [h]; simp only [mul_assoc]
      _ = star a * a := by rw [InverseSemigroup.star_mul_self_mul_star]
  · have hx_idem : IsIdempotentElem (star x * x) :=
      InverseSemigroup.star_mul_self_mem_idempotents x
    have ha_idem : IsIdempotentElem (a * star a) :=
      InverseSemigroup.mul_star_self_mem_idempotents a
    have h1 : star x * x = (star x * x) * (a * star a) := by
      calc star x * x = star x * ((x * star x) * x) := by rw [InverseSemigroup.mul_star_mul_self]
        _ = star x * ((x * a) * star (x * a)) * x := by rw [hR]; simp only [mul_assoc]
        _ = (star x * x) * (a * star a) * (star x * x) := by simp only [star_mul, mul_assoc]
        _ = (star x * x) * (a * star a) := by
            rw [mul_assoc (star x * x), InverseSemigroup.comm_of_idempotent ha_idem hx_idem,
              ← mul_assoc, hx_idem.eq]
    have h2 : a * star a = (a * star a) * (star x * x) := by
      calc a * star a = a * (star a * a) * star a := by
            rw [← mul_assoc, InverseSemigroup.mul_star_mul_self]
        _ = a * (star (x * a) * (x * a)) * star a := by rw [← hL]
        _ = (a * star a) * (star x * x) * (a * star a) := by simp only [star_mul, mul_assoc]
        _ = (a * star a) * (star x * x) := by
            rw [mul_assoc (a * star a), InverseSemigroup.comm_of_idempotent hx_idem ha_idem,
              ← mul_assoc, ha_idem.eq]
    exact h1.trans ((InverseSemigroup.comm_of_idempotent hx_idem ha_idem).trans h2.symm)

/-- **Lemma `\label{ERdefn}` (Consequence)**: If $x a = y c$, $x \mathrel{\mathcal{R}^Q} x a
\mathrel{\mathcal{L}^Q} a$, and $y \mathrel{\mathcal{R}^Q} y c \mathrel{\mathcal{L}^Q} c$, then
$x \mathrel{\mathcal{R}^Q} y$ and $a \mathrel{\mathcal{L}^Q} c$. -/
theorem erDefn_conseq {Q : Type*} [InverseSemigroup Q] {x a y c : Q}
    (heq : x * a = y * c)
    (hRx : Semigroup.GreenR x (x * a)) (hLa : Semigroup.GreenL (x * a) a)
    (hRy : Semigroup.GreenR y (y * c)) (hLc : Semigroup.GreenL (y * c) c) :
    Semigroup.GreenR x y ∧ Semigroup.GreenL a c :=
  ⟨hRx.trans (heq ▸ hRy.symm), hLa.symm.trans (heq ▸ hLc)⟩

/-- **Lemma `\label{ERdefn}` (Homomorphism form)**: Internalized equivalence condition in terms
of $x \mathrel{\mathcal{R}^Q} x a \mathrel{\mathcal{L}^Q} a$ and
$y \mathrel{\mathcal{R}^Q} y c \mathrel{\mathcal{L}^Q} c$. -/
theorem erDefn_hom {S Q : Type*} [Semigroup S] [InverseSemigroup Q] {φ : S →ₙ* Q}
    (hinj : Function.Injective φ) (hφ : IsStraightLeftIOrderHom φ) {a b c d : S}
    (hab : Semigroup.GreenR (φ a) (φ b)) (hcd : Semigroup.GreenR (φ c) (φ d)) :
    star (φ a) * φ b = star (φ c) * φ d ↔
      ∃ x y : S, x * a = y * c ∧ x * b = y * d ∧
        Semigroup.GreenR (φ x) (φ (x * a)) ∧ Semigroup.GreenL (φ (x * a)) (φ a) ∧
        Semigroup.GreenR (φ y) (φ (y * c)) ∧ Semigroup.GreenL (φ (y * c)) (φ c) := by
  rw [ghrodaGould1_hom hinj hφ hab hcd]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, y, h1, h2, _, h4, h5⟩
    obtain ⟨hRx, hLa⟩ := (greenR_star_iff_greenR_mul_and_greenL (φ x) (φ a)).mp h4
    obtain ⟨hRy, hLc⟩ := (greenR_star_iff_greenR_mul_and_greenL (φ y) (φ c)).mp h5
    exact ⟨x, y, h1, h2, by rwa [map_mul], by rwa [map_mul], by rwa [map_mul], by rwa [map_mul]⟩
  · rintro ⟨x, y, h1, h2, hRx, hLa, hRy, hLc⟩
    rw [map_mul] at hRx hLa hRy hLc
    have h4 := (greenR_star_iff_greenR_mul_and_greenL (φ x) (φ a)).mpr ⟨hRx, hLa⟩
    have h5 := (greenR_star_iff_greenR_mul_and_greenL (φ y) (φ c)).mpr ⟨hRy, hLc⟩
    have hRxy : Semigroup.GreenR (φ x) (φ y) :=
      (erDefn_conseq (by rw [← map_mul, ← map_mul, h1]) hRx hLa hRy hLc).1
    exact ⟨x, y, h1, h2, hRxy, h4, h5⟩

/-- **Lemma `\label{ERdefn}`**: Subsemigroup form. -/
theorem erDefn {Q : Type*} [InverseSemigroup Q] {S : Subsemigroup Q}
    (hS : IsStraightLeftIOrder S) {a b c d : Q}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hab : Semigroup.GreenR a b) (hcd : Semigroup.GreenR c d) :
    star a * b = star c * d ↔
      ∃ x ∈ S, ∃ y ∈ S, x * a = y * c ∧ x * b = y * d ∧
        Semigroup.GreenR x (x * a) ∧ Semigroup.GreenL (x * a) a ∧
        Semigroup.GreenR y (y * c) ∧ Semigroup.GreenL (y * c) c := by
  rw [ghrodaGould1 hS ha hb hc hd hab hcd]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx, y, hy, h1, h2, _, h4, h5⟩
    obtain ⟨hRx, hLa⟩ := (greenR_star_iff_greenR_mul_and_greenL x a).mp h4
    obtain ⟨hRy, hLc⟩ := (greenR_star_iff_greenR_mul_and_greenL y c).mp h5
    exact ⟨x, hx, y, hy, h1, h2, hRx, hLa, hRy, hLc⟩
  · rintro ⟨x, hx, y, hy, h1, h2, hRx, hLa, hRy, hLc⟩
    have h4 := (greenR_star_iff_greenR_mul_and_greenL x a).mpr ⟨hRx, hLa⟩
    have h5 := (greenR_star_iff_greenR_mul_and_greenL y c).mpr ⟨hRy, hLc⟩
    exact ⟨x, hx, y, hy, h1, h2, (erDefn_conseq h1 hRx hLa hRy hLc).1, h4, h5⟩

/-- **Lemma `\label{GhrodaGould2}`**: In an inverse semigroup $Q$, if $u \mathrel{\mathcal{R}^Q} v$
and $b c^{-1} = u^{-1} v$, then $u b = v c$. -/
theorem ghrodaGould2 {Q : Type*} [InverseSemigroup Q] {b c u v : Q}
    (huv : Semigroup.GreenR u v) (heq : b * star c = star u * v) : u * b = v * c := by
  have huu : u * star u = v * star v := InverseSemigroup.greenR_iff_mul_star_eq.mp huv
  have hstar_u : star u * u = b * (star c * c) * star b := by
    calc star u * u = star u * ((u * star u) * u) := by rw [InverseSemigroup.mul_star_mul_self]
      _ = star u * (v * star v) * u := by rw [huu]; simp only [mul_assoc]
      _ = (star u * v) * star (star u * v) := by simp only [star_mul, star_star, mul_assoc]
      _ = (b * star c) * star (b * star c) := by rw [heq]
      _ = b * (star c * c) * star b := by simp only [star_mul, star_star, mul_assoc]
  calc u * b = (u * (star u * u)) * b := by
        rw [← mul_assoc, InverseSemigroup.mul_star_mul_self]
    _ = u * b * ((star c * c) * (star b * b)) := by rw [hstar_u]; simp only [mul_assoc]
    _ = u * b * ((star b * b) * (star c * c)) := by
        rw [InverseSemigroup.comm_of_idempotent
          (InverseSemigroup.star_mul_self_mem_idempotents c)
          (InverseSemigroup.star_mul_self_mem_idempotents b)]
    _ = u * (b * star b * b) * (star c * c) := by simp only [mul_assoc]
    _ = u * (b * star c) * c := by
        rw [InverseSemigroup.mul_star_mul_self]; simp only [mul_assoc]
    _ = (u * star u) * v * c := by rw [heq]; simp only [mul_assoc]
    _ = (v * star v) * v * c := by rw [huu]
    _ = v * c := by rw [InverseSemigroup.mul_star_mul_self]

/-- **Lemma `\label{ORE}`**: In an inverse semigroup $Q$, for $u \mathrel{\mathcal{R}^Q} v$, we
have $b c^{-1} = u^{-1} v$ if and only if $u b = v c$, $v \mathrel{\mathcal{R}^Q} v c$, and
$L^Q_b \wedge L^Q_c = L^Q_{u b}$. -/
theorem ore_iff {Q : Type*} [InverseSemigroup Q] {b c u v : Q}
    (huv : Semigroup.GreenR u v) :
    b * star c = star u * v ↔
      u * b = v * c ∧ Semigroup.GreenR v (v * c) ∧
        @Min.min (Semigroup.GreenLPoset Q)
          (InverseSemigroup.hasUniqueInverses Q).isRUnipotent.greenLPosetSemilatticeInf.toMin
          (Semigroup.GreenLPoset.mk b) (Semigroup.GreenLPoset.mk c) =
          Semigroup.GreenLPoset.mk (u * b) := by
  have huu : u * star u = v * star v := InverseSemigroup.greenR_iff_mul_star_eq.mp huv
  refine ⟨fun heq ↦ ?_, ?_⟩
  · have hubvc : u * b = v * c := ghrodaGould2 huv heq
    refine ⟨hubvc, InverseSemigroup.greenR_iff_mul_star_eq.mpr ?_,
      greenLMk_inf_eq_iff.mpr ?_⟩
    · calc v * star v = (v * star v) * v * star v := by
            rw [InverseSemigroup.mul_star_mul_self]
        _ = (u * star u) * v * star v := by rw [huu]
        _ = u * (star u * v) * star v := by simp only [mul_assoc]
        _ = (u * b) * star c * star v := by rw [← heq]; simp only [mul_assoc]
        _ = (v * c) * star c * star v := by rw [hubvc]
        _ = (v * c) * star (v * c) := by simp only [star_mul, mul_assoc]
    · calc star (u * b) * (u * b) = star b * (star u * u) * b := by
            simp only [star_mul, mul_assoc]
        _ = star b * (star u * (u * b)) := by simp only [mul_assoc]
        _ = star b * (star u * (v * c)) := by rw [hubvc]
        _ = star b * (star u * v) * c := by simp only [mul_assoc]
        _ = (star b * b) * (star c * c) := by rw [← heq]; simp only [mul_assoc]
  · rintro ⟨hubvc, hRv, hmeet⟩
    have hv_eq : v = v * (c * star c) := by
      have h1 := InverseSemigroup.greenR_iff_mul_star_eq.mp hRv
      calc v = (v * star v) * v := by rw [InverseSemigroup.mul_star_mul_self]
        _ = ((v * c) * star (v * c)) * v := by rw [h1]
        _ = v * (c * star c) * (star v * v) := by simp only [star_mul, mul_assoc]
        _ = (v * (star v * v)) * (c * star c) := by
            rw [mul_assoc v, InverseSemigroup.comm_of_idempotent
              (InverseSemigroup.mul_star_self_mem_idempotents c)
              (InverseSemigroup.star_mul_self_mem_idempotents v), ← mul_assoc]
        _ = v * (c * star c) := by
            rw [← mul_assoc v (star v) v, InverseSemigroup.mul_star_mul_self]
    have hmeet' : star (u * b) * (u * b) = (star b * b) * (star c * c) :=
      greenLMk_inf_eq_iff.mp hmeet
    calc b * star c
        = (b * star b * b) * (star c * c * star c) := by
          rw [InverseSemigroup.mul_star_mul_self b,
            InverseSemigroup.star_mul_self_mul_star c]
      _ = b * ((star b * b) * (star c * c)) * star c := by simp only [mul_assoc]
      _ = b * (star (u * b) * (u * b)) * star c := by rw [← hmeet']
      _ = (b * star b) * (star u * u) * b * star c := by simp only [star_mul, mul_assoc]
      _ = (star u * u) * (b * star b) * b * star c := by
          rw [InverseSemigroup.comm_of_idempotent
            (InverseSemigroup.mul_star_self_mem_idempotents b)
            (InverseSemigroup.star_mul_self_mem_idempotents u)]
      _ = star u * u * (b * star b * b) * star c := by simp only [mul_assoc]
      _ = star u * (u * b) * star c := by
          rw [InverseSemigroup.mul_star_mul_self b]; simp only [mul_assoc]
      _ = star u * (v * c) * star c := by rw [hubvc]
      _ = star u * (v * (c * star c)) := by simp only [mul_assoc]
      _ = star u * v := by rw [← hv_eq]

end EqualityAndProductLemmas

/-! ### 3. Quotient Inverse Semigroup $P = \Sigma / {\sim}$ (`\label{roadmap}`–`\label{Inv}`) -/

section QuotientInverseSemigroup

/-- Bundled relational data `(R', leL)` on a semigroup `S` satisfying the hypotheses of Theorem
`\label{main}` (Roadmap `\label{roadmap}`). -/
structure StraightLeftIOrderContext (S : Type u) [Semigroup S] where
  /-- Left-compatible equivalence relation $\mathcal{R}'$ on `S`. -/
  R' : S → S → Prop
  /-- Preorder $\le_l$ on `S`. -/
  leL : S → S → Prop
  /-- $\mathcal{R}'$ is an equivalence relation. -/
  R'_equiv : Equivalence R'
  /-- $\mathcal{R}'$ is left compatible with multiplication. -/
  R'_left_compat : ∀ ⦃a b c : S⦄, R' a b → R' (c * a) (c * b)
  /-- Reflexivity of $\le_l$. -/
  leL_refl : ∀ a : S, leL a a
  /-- Transitivity of $\le_l$. -/
  leL_trans : ∀ ⦃a b c : S⦄, leL a b → leL b c → leL a c
  /-- Every pair of $\mathcal{L}'$-classes has a greatest lower bound in $S / \mathcal{L}'$. -/
  meet_exists : ∀ x y : PreorderQuot leL leL_refl leL_trans,
    ∃ z, IsGLB ({x, y} : Set (PreorderQuot leL leL_refl leL_trans)) z
  /-- Condition (M1). -/
  m1 : ∀ α β : S, ∃ γ δ : S,
    R' γ δ ∧ R' δ (δ * β) ∧ δ * β = γ * α ∧
      IsGLB ({preorderQuotMk leL leL_refl leL_trans α,
        preorderQuotMk leL leL_refl leL_trans β} :
        Set (PreorderQuot leL leL_refl leL_trans))
        (preorderQuotMk leL leL_refl leL_trans (γ * α))
  /-- Condition (M2): right multiplication distributes over meet. -/
  m2 : ∀ α β γ δ : S,
    IsGLB ({preorderQuotMk leL leL_refl leL_trans α,
      preorderQuotMk leL leL_refl leL_trans β} :
      Set (PreorderQuot leL leL_refl leL_trans))
      (preorderQuotMk leL leL_refl leL_trans γ) →
    IsGLB ({preorderQuotMk leL leL_refl leL_trans (α * δ),
      preorderQuotMk leL leL_refl leL_trans (β * δ)} :
      Set (PreorderQuot leL leL_refl leL_trans))
      (preorderQuotMk leL leL_refl leL_trans (γ * δ))
  /-- Condition (M3): $\alpha \beta \le_l \beta$. -/
  m3 : ∀ α β : S, leL (α * β) β
  /-- Condition (M4): $\mathcal{R}' \subseteq \mathcal{R}^*$. -/
  m4 : ∀ ⦃α β : S⦄, R' α β → Semigroup.GreenRStar α β
  /-- Condition (M5). -/
  m5 : ∀ α β γ δ : S,
    R' γ (γ * α) → (leL (γ * α) α ∧ leL α (γ * α)) →
    R' δ (δ * β) → (leL (δ * β) β ∧ leL β (δ * β)) →
    ((leL γ δ ∧ leL δ γ) ↔ R' α β)
  /-- Condition (M6). -/
  m6 : ∀ α β γ : S,
    (leL α β ∧ leL β α) → (leL β (γ * α) ∧ leL (γ * α) β) → γ * α = γ * β → α = β

namespace StraightLeftIOrderContext

section Helpers

variable {S : Type u} [Semigroup S] (ctx : StraightLeftIOrderContext S)

/-- Reflexivity of `ctx.R'`. -/
lemma R'_refl (a : S) : ctx.R' a a := ctx.R'_equiv.refl a

/-- Symmetry of `ctx.R'`. -/
lemma R'_symm {a b : S} (h : ctx.R' a b) : ctx.R' b a := ctx.R'_equiv.symm h

/-- Transitivity of `ctx.R'`. -/
lemma R'_trans {a b c : S} (h1 : ctx.R' a b) (h2 : ctx.R' b c) : ctx.R' a c :=
  ctx.R'_equiv.trans h1 h2

/-- Equivalence relation $\mathcal{L}'$ associated with `ctx.leL`. -/
def L' (a b : S) : Prop := ctx.leL a b ∧ ctx.leL b a

lemma L'_def (a b : S) : ctx.L' a b = (ctx.leL a b ∧ ctx.leL b a) := rfl

@[simp, grind =]
theorem L'_iff {a b : S} : ctx.L' a b ↔ ctx.leL a b ∧ ctx.leL b a := Iff.rfl

private lemma L'_refl (a : S) : ctx.L' a a := ⟨ctx.leL_refl a, ctx.leL_refl a⟩

/-- Symmetry of `ctx.L'`. -/
lemma L'_symm {a b : S} (h : ctx.L' a b) : ctx.L' b a := ⟨h.2, h.1⟩

/-- Transitivity of `ctx.L'`. -/
lemma L'_trans {a b c : S} (h1 : ctx.L' a b) (h2 : ctx.L' b c) : ctx.L' a c :=
  ⟨ctx.leL_trans h1.1 h2.1, ctx.leL_trans h2.2 h1.2⟩

/-- Quotient poset $S / \mathcal{L}'$. -/
abbrev LPoset : Type u := PreorderQuot ctx.leL ctx.leL_refl ctx.leL_trans

/-- Canonical projection $a \mapsto L'_a$ onto `ctx.LPoset`. -/
def mkL (a : S) : ctx.LPoset :=
  preorderQuotMk ctx.leL ctx.leL_refl ctx.leL_trans a

/-- Order characterization on `ctx.LPoset` in terms of `ctx.leL`. -/
lemma mkL_le_iff {a b : S} : ctx.mkL a ≤ ctx.mkL b ↔ ctx.leL a b := Iff.rfl

/-- Equality characterization on `ctx.LPoset` in terms of `ctx.L'`. -/
lemma mkL_eq_iff {a b : S} : ctx.mkL a = ctx.mkL b ↔ ctx.L' a b :=
  preorderQuotMk_eq_iff

/-- Meet-semilattice structure on $S / \mathcal{L}'$. -/
@[instance_reducible]
noncomputable def semilatticeInf : SemilatticeInf ctx.LPoset :=
  semilatticeInfOfExistsGLB ctx.meet_exists

/-- Meet operation on $S / \mathcal{L}'$. -/
noncomputable def infL (x y : ctx.LPoset) : ctx.LPoset :=
  @Min.min ctx.LPoset ctx.semilatticeInf.toMin x y

private lemma infL_comm (x y : ctx.LPoset) : ctx.infL x y = ctx.infL y x :=
  @inf_comm ctx.LPoset ctx.semilatticeInf x y

private lemma infL_assoc (x y z : ctx.LPoset) :
    ctx.infL (ctx.infL x y) z = ctx.infL x (ctx.infL y z) :=
  @inf_assoc ctx.LPoset ctx.semilatticeInf x y z

/-- Idempotence of `ctx.infL`. -/
lemma infL_idem (x : ctx.LPoset) : ctx.infL x x = x :=
  @inf_idem ctx.LPoset ctx.semilatticeInf x

/-- Meet absorption `ctx.infL x y = x` when `x ≤ y`. -/
lemma infL_eq_left_of_le {x y : ctx.LPoset} (h : x ≤ y) : ctx.infL x y = x :=
  @inf_of_le_left ctx.LPoset ctx.semilatticeInf x y h

/-- Characterization of meets in `ctx.LPoset` via `IsGLB`. -/
lemma infL_mkL_eq_iff {a b c : S} :
    ctx.infL (ctx.mkL a) (ctx.mkL b) = ctx.mkL c ↔
      IsGLB ({ctx.mkL a, ctx.mkL b} : Set ctx.LPoset) (ctx.mkL c) :=
  @inf_eq_iff_isGLB ctx.LPoset ctx.semilatticeInf (ctx.mkL a) (ctx.mkL b) (ctx.mkL c)

/-- Right-multiplication distributivity (`m2`) stated in terms of `ctx.infL`. -/
lemma m2_infL {α β γ : S} (h : ctx.infL (ctx.mkL α) (ctx.mkL β) = ctx.mkL γ) (δ : S) :
    ctx.infL (ctx.mkL (α * δ)) (ctx.mkL (β * δ)) = ctx.mkL (γ * δ) :=
  ctx.infL_mkL_eq_iff.mpr (ctx.m2 α β γ δ (ctx.infL_mkL_eq_iff.mp h))

private lemma leL_right_compat {a b : S} (h : ctx.leL a b) (c : S) : ctx.leL (a * c) (b * c) := by
  have hinf : ctx.infL (ctx.mkL a) (ctx.mkL b) = ctx.mkL a :=
    ctx.infL_eq_left_of_le (ctx.mkL_le_iff.mpr h)
  have hinfc := ctx.m2_infL hinf c
  rw [← ctx.mkL_le_iff, ← hinfc]
  exact @inf_le_right ctx.LPoset ctx.semilatticeInf (ctx.mkL (a * c)) (ctx.mkL (b * c))

/-- Right compatibility of `ctx.L'` with multiplication in `S`. -/
lemma L'_right_compat {a b : S} (h : ctx.L' a b) (c : S) : ctx.L' (a * c) (b * c) :=
  ⟨ctx.leL_right_compat h.1 c, ctx.leL_right_compat h.2 c⟩

/-- Left-factor cancellation consequence of `m4` (`ctx.R' a b`). -/
lemma m4_mul {a b x y : S} (hab : ctx.R' a b) (hxy : x * a = y * a) : x * b = y * b := by
  have h1 : (x : WithOne S) * (a : WithOne S) = (y : WithOne S) * (a : WithOne S) := by
    rw [← WithOne.coe_mul, ← WithOne.coe_mul, hxy]
  exact WithOne.coe_inj.mp (by
    rw [WithOne.coe_mul, WithOne.coe_mul]
    exact (ctx.m4 hab ↑x ↑y).mp h1)

/-! #### Lemma `\label{secprops}` -/

/-- **Lemma `\label{secprops}` (i)**: For all $a \in S$, there exists $x \in S$ such that
$x \mathrel{\mathcal{R}'} x a \mathrel{\mathcal{L}'} a$. -/
theorem secprops_one (a : S) : ∃ x : S, ctx.R' x (x * a) ∧ ctx.L' (x * a) a := by
  obtain ⟨x, y, hxy, hy, hyx, hglb⟩ := ctx.m1 a a
  refine ⟨x, ctx.R'_trans hxy (hyx ▸ hy), ?_⟩
  have hinf : ctx.infL (ctx.mkL a) (ctx.mkL a) = ctx.mkL (x * a) :=
    ctx.infL_mkL_eq_iff.mpr hglb
  rw [ctx.infL_idem] at hinf
  exact ctx.mkL_eq_iff.mp hinf.symm

/-- **Lemma `\label{secprops}` (ii)**: For all $a, b, x \in S$,
$x \mathrel{\mathcal{R}'} x a \mathrel{\mathcal{L}'} a$ and $a \mathrel{\mathcal{R}'} b$ imply
$x \mathrel{\mathcal{R}'} x b \mathrel{\mathcal{L}'} b$. -/
theorem secprops_two {a b x : S} (hx : ctx.R' x (x * a) ∧ ctx.L' (x * a) a)
    (hab : ctx.R' a b) : ctx.R' x (x * b) ∧ ctx.L' (x * b) b := by
  refine ⟨ctx.R'_trans hx.1 (ctx.R'_left_compat hab), ?_⟩
  obtain ⟨y, hyR, hyL⟩ := ctx.secprops_one b
  have hLxy : ctx.L' x y := (ctx.m5 a b x y hx.1 hx.2 hyR hyL).mpr hab
  exact ctx.L'_trans (ctx.L'_right_compat hLxy b) hyL

/-- **Lemma `\label{secprops}` (iii)**: For all $x, a \in S$,
$L'_{x a} \wedge L'_a = L'_{x a}$. -/
theorem secprops_three (x a : S) :
    ctx.infL (ctx.mkL (x * a)) (ctx.mkL a) = ctx.mkL (x * a) :=
  ctx.infL_eq_left_of_le (ctx.mkL_le_iff.mpr (ctx.m3 x a))

/-- **Lemma `\label{secprops}` (iv)**: For all $a, b, x, y \in S$,
$a \mathrel{\mathcal{R}'} b$ and $x a \mathrel{\mathcal{L}'} y a$ imply
$x b \mathrel{\mathcal{L}'} y b$. -/
theorem secprops_four {a b x y : S} (hab : ctx.R' a b) (hL : ctx.L' (x * a) (y * a)) :
    ctx.L' (x * b) (y * b) := by
  obtain ⟨w, z, hwz, hz, hzyx, hglb⟩ := ctx.m1 (x * a) (y * a)
  have hLw : ctx.L' (w * (x * a)) (x * a) := by
    have h1 : ctx.infL (ctx.mkL (x * a)) (ctx.mkL (y * a)) = ctx.mkL (w * (x * a)) :=
      ctx.infL_mkL_eq_iff.mpr hglb
    rw [← ctx.mkL_eq_iff.mpr hL, ctx.infL_idem] at h1
    exact ctx.mkL_eq_iff.mp h1.symm
  have hRw : ctx.R' w (w * (x * a)) := ctx.R'_trans hwz (hzyx ▸ hz)
  have hLz : ctx.L' (z * (y * a)) (y * a) :=
    ctx.L'_trans (hzyx ▸ ctx.L'_refl _) (ctx.L'_trans hLw hL)
  have hLwb : ctx.L' (w * (x * b)) (x * b) :=
    (ctx.secprops_two ⟨hRw, hLw⟩ (ctx.R'_left_compat hab)).2
  have hLzb : ctx.L' (z * (y * b)) (y * b) :=
    (ctx.secprops_two ⟨hz, hLz⟩ (ctx.R'_left_compat hab)).2
  have hmul : (w * x) * b = (z * y) * b :=
    ctx.m4_mul hab ((mul_assoc w x a).trans (hzyx.symm.trans (mul_assoc z y a).symm))
  have hmul' : w * (x * b) = z * (y * b) :=
    (mul_assoc w x b).symm.trans (hmul.trans (mul_assoc z y b))
  exact ctx.L'_trans (ctx.L'_symm hLwb) (hmul' ▸ hLzb)

end Helpers

/-! #### Equivalence Relation $\sim$ and Quotient $P = \Sigma / {\sim}$ -/

section QuotientType

variable {S : Type u} [Semigroup S] (ctx : StraightLeftIOrderContext S)

/-- The set $\Sigma = \{(a, b) \in S \times S \mid a \mathrel{\mathcal{R}'} b\}$
(Roadmap `\label{roadmap}`). -/
def QuotSigma : Type u := {p : S × S // ctx.R' p.1 p.2}

/-- The relation $(a, b) \sim (c, d)$ on $\Sigma$ (Roadmap `\label{roadmap}`). -/
def quotRel (p q : ctx.QuotSigma) : Prop :=
  ∃ x y : S, x * p.1.1 = y * q.1.1 ∧ x * p.1.2 = y * q.1.2 ∧
    ctx.R' x (x * p.1.1) ∧ ctx.L' (x * p.1.1) p.1.1 ∧
    ctx.R' y (y * q.1.1) ∧ ctx.L' (y * q.1.1) q.1.1

private lemma quotRel_conseq {a c x y : S} (hxayc : x * a = y * c)
    (hxR : ctx.R' x (x * a)) (hxL : ctx.L' (x * a) a)
    (hyR : ctx.R' y (y * c)) (hyL : ctx.L' (y * c) c) :
    ctx.R' x y ∧ ctx.L' a c :=
  ⟨ctx.R'_trans hxR (hxayc ▸ ctx.R'_symm hyR),
    ctx.L'_trans (ctx.L'_symm hxL) (hxayc ▸ hyL)⟩

/-- **Lemma `\label{ER}`**: The relation $\sim$ is an equivalence relation on $\Sigma$. -/
theorem quotRel_equivalence : Equivalence ctx.quotRel := by
  refine ⟨fun p ↦ ?_, fun {p q} h ↦ ?_, fun {p q r} hpq hqr ↦ ?_⟩
  · obtain ⟨x, hxR, hxL⟩ := ctx.secprops_one p.1.1
    exact ⟨x, x, rfl, rfl, hxR, hxL, hxR, hxL⟩
  · obtain ⟨x, y, h1, h2, h3, h4, h5, h6⟩ := h
    exact ⟨y, x, h1.symm, h2.symm, h5, h6, h3, h4⟩
  · obtain ⟨x, y, hxayc, hxbyd, hxR, hxL, hyR, hyL⟩ := hpq
    obtain ⟨w, z, hwcze, hwdzf, hwR, hwL, hzR, hzL⟩ := hqr
    obtain ⟨h, k, hhk, hkR, hkwhy, hglb⟩ := ctx.m1 y w
    refine ⟨h * x, k * z, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · calc (h * x) * p.1.1 = h * (x * p.1.1) := mul_assoc _ _ _
        _ = h * (y * q.1.1) := by rw [hxayc]
        _ = (k * w) * q.1.1 := by rw [← mul_assoc, ← hkwhy, mul_assoc]
        _ = k * (w * q.1.1) := mul_assoc _ _ _
        _ = (k * z) * r.1.1 := by rw [hwcze, mul_assoc]
    · calc (h * x) * p.1.2 = h * (x * p.1.2) := mul_assoc _ _ _
        _ = h * (y * q.1.2) := by rw [hxbyd]
        _ = (k * w) * q.1.2 := by rw [← mul_assoc, ← hkwhy, mul_assoc]
        _ = k * (w * q.1.2) := mul_assoc _ _ _
        _ = (k * z) * r.1.2 := by rw [hwdzf, mul_assoc]
    · rw [mul_assoc]
      exact ctx.R'_left_compat hxR
    · have hLyw : ctx.infL (ctx.mkL y) (ctx.mkL w) = ctx.mkL (h * y) :=
        ctx.infL_mkL_eq_iff.mpr hglb
      have hLycwc : ctx.infL (ctx.mkL (y * q.1.1)) (ctx.mkL (w * q.1.1)) =
          ctx.mkL ((h * y) * q.1.1) :=
        ctx.m2_infL hLyw q.1.1
      have hLq1 : ctx.L' q.1.1 p.1.1 :=
        ctx.L'_trans (ctx.L'_symm hyL) (hxayc ▸ hxL)
      have hLwcq : ctx.L' (w * q.1.1) q.1.1 := hwL
      have hLmk : ctx.mkL ((h * x) * p.1.1) = ctx.mkL p.1.1 := by
        calc ctx.mkL ((h * x) * p.1.1) = ctx.mkL ((h * y) * q.1.1) := by
              rw [mul_assoc h x, hxayc, mul_assoc h y]
          _ = ctx.infL (ctx.mkL (y * q.1.1)) (ctx.mkL (w * q.1.1)) := hLycwc.symm
          _ = ctx.infL (ctx.mkL (x * p.1.1)) (ctx.mkL q.1.1) := by
              rw [hxayc, ctx.mkL_eq_iff.mpr hLwcq]
          _ = ctx.infL (ctx.mkL p.1.1) (ctx.mkL p.1.1) := by
              rw [ctx.mkL_eq_iff.mpr hxL, ctx.mkL_eq_iff.mpr hLq1]
          _ = ctx.mkL p.1.1 := ctx.infL_idem _
      exact ctx.mkL_eq_iff.mp hLmk
    · rw [mul_assoc]
      exact ctx.R'_left_compat hzR
    · have hXaYe : (h * x) * p.1.1 = (k * z) * r.1.1 := by
        calc (h * x) * p.1.1 = h * (x * p.1.1) := mul_assoc _ _ _
          _ = h * (y * q.1.1) := by rw [hxayc]
          _ = (k * w) * q.1.1 := by rw [← mul_assoc, ← hkwhy, mul_assoc]
          _ = k * (w * q.1.1) := mul_assoc _ _ _
          _ = (k * z) * r.1.1 := by rw [hwcze, mul_assoc]
      have hLa : ctx.L' ((h * x) * p.1.1) p.1.1 := by
        have hLyw : ctx.infL (ctx.mkL y) (ctx.mkL w) = ctx.mkL (h * y) :=
          ctx.infL_mkL_eq_iff.mpr hglb
        have hLycwc := ctx.m2_infL hLyw q.1.1
        have hLq1 := ctx.L'_trans (ctx.L'_symm hyL) (hxayc ▸ hxL)
        have hLmk : ctx.mkL ((h * x) * p.1.1) = ctx.mkL p.1.1 := by
          calc ctx.mkL ((h * x) * p.1.1) = ctx.mkL ((h * y) * q.1.1) := by
                rw [mul_assoc h x, hxayc, mul_assoc h y]
            _ = ctx.infL (ctx.mkL (y * q.1.1)) (ctx.mkL (w * q.1.1)) := hLycwc.symm
            _ = ctx.infL (ctx.mkL (x * p.1.1)) (ctx.mkL q.1.1) := by
                rw [hxayc, ctx.mkL_eq_iff.mpr hwL]
            _ = ctx.infL (ctx.mkL p.1.1) (ctx.mkL p.1.1) := by
                rw [ctx.mkL_eq_iff.mpr hxL, ctx.mkL_eq_iff.mpr hLq1]
            _ = ctx.mkL p.1.1 := ctx.infL_idem _
        exact ctx.mkL_eq_iff.mp hLmk
      have hLpq : ctx.L' p.1.1 q.1.1 := ctx.L'_trans (ctx.L'_symm hxL) (hxayc ▸ hyL)
      have hLqr : ctx.L' q.1.1 r.1.1 := ctx.L'_trans (ctx.L'_symm hwL) (hwcze ▸ hzL)
      exact ctx.L'_trans (hXaYe ▸ hLa) (ctx.L'_trans hLpq hLqr)

/-- Setoid on $\Sigma$ induced by `ctx.quotRel`. -/
def quotSetoid : Setoid ctx.QuotSigma := ⟨ctx.quotRel, ctx.quotRel_equivalence⟩

/-- The quotient inverse semigroup $P = \Sigma / {\sim}$ (Roadmap `\label{roadmap}`). -/
def QuotP : Type u := Quotient ctx.quotSetoid

/-- Canonical class $[a, b] \in P$ of a pair $(a, b) \in \Sigma$. -/
def quotPMk (a b : S) (hab : ctx.R' a b) : ctx.QuotP :=
  Quotient.mk ctx.quotSetoid ⟨(a, b), hab⟩

/-- Equality criterion for classes $[a, b] = [c, d]$ in `ctx.QuotP`. -/
lemma quotPMk_eq_iff {a b c d : S} {hab : ctx.R' a b} {hcd : ctx.R' c d} :
    ctx.quotPMk a b hab = ctx.quotPMk c d hcd ↔
      ctx.quotRel ⟨(a, b), hab⟩ ⟨(c, d), hcd⟩ :=
  Quotient.eq (r := ctx.quotSetoid)

/-- Surjectivity of `ctx.quotPMk` onto `ctx.QuotP`. -/
theorem quotPMk_surjective (x : ctx.QuotP) :
    ∃ a b : S, ∃ hab : ctx.R' a b, x = ctx.quotPMk a b hab :=
  Quotient.inductionOn x fun ⟨⟨a, b⟩, hab⟩ ↦ ⟨a, b, hab, rfl⟩

/-! #### Well-Definedness and Associativity of Multiplication (`\label{WD}` and `\label{Ass}`) -/

/-- Representative multiplication on $\Sigma$ induced by Condition `(M1)`. -/
noncomputable def quotRawMul (p q : ctx.QuotSigma) : ctx.QuotSigma :=
  let u := Classical.choose (ctx.m1 p.1.2 q.1.1)
  let v := Classical.choose (Classical.choose_spec (ctx.m1 p.1.2 q.1.1))
  let h := Classical.choose_spec (Classical.choose_spec (ctx.m1 p.1.2 q.1.1))
  ⟨(u * p.1.1, v * q.1.2),
    ctx.R'_trans (ctx.R'_left_compat p.2)
      (h.2.2.1 ▸ ctx.R'_left_compat q.2)⟩

private lemma quotRawMul_well_defined_witness (p q : ctx.QuotSigma) {u v : S}
    (hvcub : v * q.1.1 = u * p.1.2)
    (hmeet : ctx.infL (ctx.mkL p.1.2) (ctx.mkL q.1.1) = ctx.mkL (u * p.1.2))
    (hmem : ctx.R' (u * p.1.1) (v * q.1.2)) :
    ctx.quotRel (ctx.quotRawMul p q) ⟨(u * p.1.1, v * q.1.2), hmem⟩ := by
  rcases p with ⟨⟨a, b⟩, hab⟩
  rcases q with ⟨⟨c, d⟩, hcd⟩
  dsimp only [quotRawMul]
  set s := Classical.choose (ctx.m1 b c)
  set t := Classical.choose (Classical.choose_spec (ctx.m1 b c))
  obtain ⟨_, _, htcsb, hglb⟩ := Classical.choose_spec (Classical.choose_spec (ctx.m1 b c))
  have hmeet_s : ctx.infL (ctx.mkL b) (ctx.mkL c) = ctx.mkL (s * b) :=
    ctx.infL_mkL_eq_iff.mpr hglb
  obtain ⟨w, z, hwz, hz, hzua, hglb_wz⟩ := ctx.m1 (s * a) (u * a)
  refine ⟨w, z, hzua.symm, ?_, ctx.R'_trans hwz (hzua ▸ hz), ?_, hz, ?_⟩
  · have h1 : (w * s) * a = (z * u) * a :=
      (mul_assoc w s a).trans (hzua.symm.trans (mul_assoc z u a).symm)
    have h2 : (w * s) * b = (z * u) * b := ctx.m4_mul hab h1
    have h3 : (w * t) * c = (z * v) * c := by
      calc (w * t) * c = w * (t * c) := mul_assoc _ _ _
        _ = w * (s * b) := by rw [htcsb]
        _ = (w * s) * b := (mul_assoc w s b).symm
        _ = (z * u) * b := h2
        _ = z * (u * b) := mul_assoc _ _ _
        _ = (z * v) * c := by rw [← hvcub, mul_assoc]
    have h4 : (w * t) * d = (z * v) * d := ctx.m4_mul hcd h3
    exact (mul_assoc w t d).symm.trans (h4.trans (mul_assoc z v d))
  · have hLsb_ub : ctx.L' (s * b) (u * b) :=
      ctx.mkL_eq_iff.mp (hmeet_s.symm.trans hmeet)
    have hLsa_ua : ctx.L' (s * a) (u * a) :=
      ctx.secprops_four (ctx.R'_symm hab) hLsb_ub
    have h1 : ctx.infL (ctx.mkL (s * a)) (ctx.mkL (u * a)) = ctx.mkL (w * (s * a)) :=
      ctx.infL_mkL_eq_iff.mpr hglb_wz
    rw [← ctx.mkL_eq_iff.mpr hLsa_ua, ctx.infL_idem] at h1
    exact ctx.mkL_eq_iff.mp h1.symm
  · have hLsb_ub : ctx.L' (s * b) (u * b) :=
      ctx.mkL_eq_iff.mp (hmeet_s.symm.trans hmeet)
    have hLsa_ua : ctx.L' (s * a) (u * a) :=
      ctx.secprops_four (ctx.R'_symm hab) hLsb_ub
    have h1 : ctx.infL (ctx.mkL (s * a)) (ctx.mkL (u * a)) = ctx.mkL (w * (s * a)) :=
      ctx.infL_mkL_eq_iff.mpr hglb_wz
    rw [← ctx.mkL_eq_iff.mpr hLsa_ua, ctx.infL_idem] at h1
    have hLw : ctx.L' (w * (s * a)) (s * a) := ctx.mkL_eq_iff.mp h1.symm
    exact ctx.L'_trans (hzua ▸ hLw) hLsa_ua

private lemma quotRawMul_respects_left {p p' q : ctx.QuotSigma} (hp : ctx.quotRel p p') :
    ctx.quotRel (ctx.quotRawMul p q) (ctx.quotRawMul p' q) := by
  rcases p with ⟨⟨a, b⟩, hab⟩
  rcases p' with ⟨⟨a', b'⟩, ha'b'⟩
  rcases q with ⟨⟨c, d⟩, hcd⟩
  obtain ⟨x, y, hxaya', hxbyb', hxR, hxL, hyR, hyL⟩ := hp
  dsimp only [quotRawMul]
  set u := Classical.choose (ctx.m1 b c)
  set v := Classical.choose (Classical.choose_spec (ctx.m1 b c))
  obtain ⟨_, _, hvcub, hglb_bc⟩ :=
    Classical.choose_spec (Classical.choose_spec (ctx.m1 b c))
  have hmeet_bc : ctx.infL (ctx.mkL b) (ctx.mkL c) = ctx.mkL (u * b) :=
    ctx.infL_mkL_eq_iff.mpr hglb_bc
  obtain ⟨s, t, _, _, htusx, hglb_xu⟩ := ctx.m1 x u
  have hmeet_xu : ctx.infL (ctx.mkL x) (ctx.mkL u) = ctx.mkL (s * x) :=
    ctx.infL_mkL_eq_iff.mpr hglb_xu
  have htvc_syb' : (t * v) * c = (s * y) * b' := by
    calc (t * v) * c = t * (v * c) := mul_assoc _ _ _
      _ = t * (u * b) := by rw [hvcub]
      _ = (t * u) * b := (mul_assoc _ _ _).symm
      _ = (s * x) * b := by rw [htusx]
      _ = s * (x * b) := mul_assoc _ _ _
      _ = (s * y) * b' := by rw [hxbyb', mul_assoc]
  have hLxb_b : ctx.L' (x * b) b := (ctx.secprops_two ⟨hxR, hxL⟩ hab).2
  have hLyb'_b' : ctx.L' (y * b') b' := (ctx.secprops_two ⟨hyR, hyL⟩ ha'b').2
  have hLbb' : ctx.L' b b' :=
    ctx.L'_trans (ctx.L'_symm hLxb_b) (hxbyb' ▸ hLyb'_b')
  have hmeet_b'c : ctx.infL (ctx.mkL b') (ctx.mkL c) = ctx.mkL ((s * y) * b') := by
    have h1 := ctx.m2_infL hmeet_xu b
    have h2 : (s * x) * b = (s * y) * b' :=
      (mul_assoc s x b).trans (hxbyb'.symm ▸ (mul_assoc s y b').symm)
    rw [h2, ctx.mkL_eq_iff.mpr hLxb_b] at h1
    calc ctx.infL (ctx.mkL b') (ctx.mkL c)
        = ctx.infL (ctx.mkL b) (ctx.mkL c) := by rw [ctx.mkL_eq_iff.mpr hLbb']
      _ = ctx.mkL (u * b) := hmeet_bc
      _ = ctx.infL (ctx.mkL b) (ctx.mkL c) := hmeet_bc.symm
      _ = ctx.infL (ctx.infL (ctx.mkL b) (ctx.mkL b)) (ctx.mkL c) := by rw [ctx.infL_idem]
      _ = ctx.infL (ctx.mkL b) (ctx.infL (ctx.mkL b) (ctx.mkL c)) := ctx.infL_assoc _ _ _
      _ = ctx.infL (ctx.mkL b) (ctx.mkL (u * b)) := by rw [hmeet_bc]
      _ = ctx.mkL ((s * y) * b') := h1
  have hmem_sy : ctx.R' ((s * y) * a') ((t * v) * d) :=
    ctx.R'_trans (ctx.R'_left_compat ha'b')
      (htvc_syb' ▸ ctx.R'_left_compat hcd)
  have hwd2 := ctx.quotRawMul_well_defined_witness ⟨(a', b'), ha'b'⟩ ⟨(c, d), hcd⟩
    htvc_syb' hmeet_b'c hmem_sy
  refine ctx.quotRel_equivalence.trans ?_ (ctx.quotRel_equivalence.symm hwd2)
  have hsxa_sya' : (s * x) * a = (s * y) * a' :=
    (mul_assoc s x a).trans (hxaya'.symm ▸ (mul_assoc s y a').symm)
  obtain ⟨w, z, hwz, hz, hzsxa, hglb_wz⟩ := ctx.m1 (u * a) ((s * x) * a)
  have hzr : ctx.R' z (z * ((s * y) * a')) := hsxa_sya' ▸ hz
  refine ⟨w, z, hzsxa.symm.trans (congrArg (z * ·) hsxa_sya'), ?_,
    ctx.R'_trans hwz (hzsxa ▸ hz), ?_, hzr, ?_⟩
  · have h1 : (w * u) * a = ((z * s) * x) * a := by
      calc (w * u) * a = w * (u * a) := mul_assoc _ _ _
        _ = z * ((s * x) * a) := hzsxa.symm
        _ = ((z * s) * x) * a := by simp only [mul_assoc]
    have h2 : (w * u) * b = ((z * s) * x) * b := ctx.m4_mul hab h1
    have h3 : (w * v) * c = (z * (t * v)) * c := by
      calc (w * v) * c = w * (v * c) := mul_assoc _ _ _
        _ = (w * u) * b := by rw [hvcub, mul_assoc]
        _ = ((z * s) * x) * b := h2
        _ = z * ((s * x) * b) := by simp only [mul_assoc]
        _ = z * ((t * u) * b) := by rw [htusx]
        _ = z * (t * (u * b)) := by simp only [mul_assoc]
        _ = z * (t * (v * c)) := by rw [hvcub]
        _ = (z * (t * v)) * c := by simp only [mul_assoc]
    have h4 : (w * v) * d = (z * (t * v)) * d := ctx.m4_mul hcd h3
    exact (mul_assoc w v d).symm.trans (h4.trans (mul_assoc z (t * v) d))
  · have h1 := ctx.m2_infL hmeet_xu a
    have h2 : ctx.mkL (u * a) = ctx.mkL ((s * x) * a) := by
      calc ctx.mkL (u * a) = ctx.infL (ctx.mkL (u * a)) (ctx.mkL a) :=
            (ctx.secprops_three u a).symm
        _ = ctx.infL (ctx.mkL (x * a)) (ctx.mkL (u * a)) := by
            rw [ctx.mkL_eq_iff.mpr hxL, ctx.infL_comm]
        _ = ctx.mkL ((s * x) * a) := h1
    have h3 : ctx.infL (ctx.mkL (u * a)) (ctx.mkL ((s * x) * a)) = ctx.mkL (w * (u * a)) :=
      ctx.infL_mkL_eq_iff.mpr hglb_wz
    rw [← h2, ctx.infL_idem] at h3
    exact ctx.mkL_eq_iff.mp h3.symm
  · have h1 := ctx.m2_infL hmeet_xu a
    have h2 : ctx.mkL (u * a) = ctx.mkL ((s * x) * a) := by
      calc ctx.mkL (u * a) = ctx.infL (ctx.mkL (u * a)) (ctx.mkL a) :=
            (ctx.secprops_three u a).symm
        _ = ctx.infL (ctx.mkL (x * a)) (ctx.mkL (u * a)) := by
            rw [ctx.mkL_eq_iff.mpr hxL, ctx.infL_comm]
        _ = ctx.mkL ((s * x) * a) := h1
    have h3 : ctx.infL (ctx.mkL (u * a)) (ctx.mkL ((s * x) * a)) = ctx.mkL (w * (u * a)) :=
      ctx.infL_mkL_eq_iff.mpr hglb_wz
    rw [← h2, ctx.infL_idem] at h3
    have hLw : ctx.L' (w * (u * a)) (u * a) := ctx.mkL_eq_iff.mp h3.symm
    have hLua_sxa : ctx.L' (u * a) ((s * x) * a) := ctx.mkL_eq_iff.mp h2
    have hLua_sya' : ctx.L' (u * a) ((s * y) * a') := hsxa_sya' ▸ hLua_sxa
    have hzw : z * ((s * y) * a') = w * (u * a) := (congrArg (z * ·) hsxa_sya'.symm).trans hzsxa
    exact ctx.L'_trans (hzw ▸ hLw) hLua_sya'

private lemma quotRawMul_respects_right {p q q' : ctx.QuotSigma} (hq : ctx.quotRel q q') :
    ctx.quotRel (ctx.quotRawMul p q) (ctx.quotRawMul p q') := by
  rcases p with ⟨⟨a, b⟩, hab⟩
  rcases q with ⟨⟨c, d⟩, hcd⟩
  rcases q' with ⟨⟨c', d'⟩, hc'd'⟩
  obtain ⟨x, y, hxcyc', hxdyd', hxR, hxL, hyR, hyL⟩ := hq
  obtain ⟨_, hLcc'⟩ := ctx.quotRel_conseq hxcyc' hxR hxL hyR hyL
  dsimp only [quotRawMul]
  set u := Classical.choose (ctx.m1 b c)
  set v := Classical.choose (Classical.choose_spec (ctx.m1 b c))
  obtain ⟨_, _, hvcub, hglb_bc⟩ :=
    Classical.choose_spec (Classical.choose_spec (ctx.m1 b c))
  have hvcub' : v * c = u * b := hvcub
  have hmeet_bc : ctx.infL (ctx.mkL b) (ctx.mkL c) = ctx.mkL (u * b) :=
    ctx.infL_mkL_eq_iff.mpr hglb_bc
  obtain ⟨m, n, _, _, hnxmv, hglb_vx⟩ := ctx.m1 v x
  have hmeet_vx : ctx.infL (ctx.mkL v) (ctx.mkL x) = ctx.mkL (m * v) :=
    ctx.infL_mkL_eq_iff.mpr hglb_vx
  have hnyc'_mub : (n * y) * c' = (m * u) * b := by
    calc (n * y) * c' = n * (y * c') := mul_assoc _ _ _
      _ = (n * x) * c := by rw [← hxcyc', mul_assoc]
      _ = (m * v) * c := by rw [hnxmv]
      _ = m * (v * c) := mul_assoc _ _ _
      _ = (m * u) * b := by rw [hvcub', mul_assoc]
  have h1_vx := ctx.m2_infL hmeet_vx c
  have hmv_mu : (m * v) * c = (m * u) * b :=
    (mul_assoc m v c).trans (hvcub'.symm ▸ (mul_assoc m u b).symm)
  have hmeet_bc' : ctx.infL (ctx.mkL b) (ctx.mkL c') = ctx.mkL ((m * u) * b) := by
    rw [hmv_mu, ctx.mkL_eq_iff.mpr hxL] at h1_vx
    calc ctx.infL (ctx.mkL b) (ctx.mkL c')
        = ctx.infL (ctx.mkL b) (ctx.mkL c) := by rw [ctx.mkL_eq_iff.mpr hLcc']
      _ = ctx.infL (ctx.mkL b) (ctx.infL (ctx.mkL c) (ctx.mkL c)) := by rw [ctx.infL_idem]
      _ = ctx.infL (ctx.infL (ctx.mkL b) (ctx.mkL c)) (ctx.mkL c) := (ctx.infL_assoc _ _ _).symm
      _ = ctx.infL (ctx.mkL (v * c)) (ctx.mkL c) := by rw [hmeet_bc, hvcub']
      _ = ctx.mkL ((m * u) * b) := h1_vx
  have hmem_mu : ctx.R' ((m * u) * a) ((n * y) * d') :=
    ctx.R'_trans (ctx.R'_left_compat hab)
      (hnyc'_mub ▸ ctx.R'_left_compat hc'd')
  have hwd2 := ctx.quotRawMul_well_defined_witness ⟨(a, b), hab⟩ ⟨(c', d'), hc'd'⟩
    hnyc'_mub hmeet_bc' hmem_mu
  refine ctx.quotRel_equivalence.trans ?_ (ctx.quotRel_equivalence.symm hwd2)
  have hnyd'_nxd : (n * y) * d' = (n * x) * d :=
    (mul_assoc n y d').trans (hxdyd'.symm ▸ (mul_assoc n x d).symm)
  obtain ⟨w, z, hwz, hz, hzpua, hglb_wz⟩ := ctx.m1 (u * a) ((m * u) * a)
  have hLub_mub : ctx.L' (u * b) ((m * u) * b) := by
    have h := h1_vx
    rw [hmv_mu, ctx.mkL_eq_iff.mpr hxL, ctx.secprops_three v c, hvcub'] at h
    exact ctx.mkL_eq_iff.mp h
  have hLua_mua : ctx.L' (u * a) ((m * u) * a) :=
    ctx.secprops_four (ctx.R'_symm hab) hLub_mub
  have hLw : ctx.L' (w * (u * a)) (u * a) := by
    have h3 : ctx.infL (ctx.mkL (u * a)) (ctx.mkL ((m * u) * a)) = ctx.mkL (w * (u * a)) :=
      ctx.infL_mkL_eq_iff.mpr hglb_wz
    rw [← ctx.mkL_eq_iff.mpr hLua_mua, ctx.infL_idem] at h3
    exact ctx.mkL_eq_iff.mp h3.symm
  refine ⟨w, z, hzpua.symm, ?_, ctx.R'_trans hwz (hzpua ▸ hz), hLw, hz,
    ctx.L'_trans (hzpua ▸ hLw) hLua_mua⟩
  have h1 : (w * u) * a = ((z * m) * u) * a := by
    calc (w * u) * a = w * (u * a) := mul_assoc _ _ _
      _ = z * ((m * u) * a) := hzpua.symm
      _ = ((z * m) * u) * a := by simp only [mul_assoc]
  have h2 : (w * u) * b = ((z * m) * u) * b := ctx.m4_mul hab h1
  have h3 : (w * v) * c = ((z * n) * x) * c := by
    calc (w * v) * c = w * (v * c) := mul_assoc _ _ _
      _ = (w * u) * b := by rw [hvcub', mul_assoc]
      _ = ((z * m) * u) * b := h2
      _ = z * (m * (u * b)) := by simp only [mul_assoc]
      _ = z * ((m * v) * c) := by rw [← hvcub', mul_assoc]
      _ = ((z * n) * x) * c := by rw [← hnxmv]; simp only [mul_assoc]
  have h4 : (w * v) * d = ((z * n) * x) * d := ctx.m4_mul hcd h3
  calc w * (v * d) = (w * v) * d := (mul_assoc _ _ _).symm
    _ = ((z * n) * x) * d := h4
    _ = z * ((n * x) * d) := by simp only [mul_assoc]
    _ = z * ((n * y) * d') := by rw [hnyd'_nxd]

/-- **Lemma `\label{WD}`**: Multiplication on $P = \Sigma / {\sim}$ is well-defined. -/
noncomputable instance instMulQuotP : Mul ctx.QuotP where
  mul := Quotient.lift₂ (fun p q ↦ Quotient.mk ctx.quotSetoid (ctx.quotRawMul p q))
    fun _ _ _ _ hp hq ↦ by
      exact Quotient.sound
        (ctx.quotRel_equivalence.trans (quotRawMul_respects_left ctx hp)
          (quotRawMul_respects_right ctx hq))

/-- Witness formula for multiplication in $P$: if $v c = u b$, $L'_b \wedge L'_c = L'_{u b}$, and
$u a \mathrel{\mathcal{R}'} v d$, then $[a, b] [c, d] = [u a, v d]$. -/
theorem quotPMul_eq_of_witness {a b c d u v : S}
    (hab : ctx.R' a b) (hcd : ctx.R' c d) (hvcub : v * c = u * b)
    (hmeet : ctx.infL (ctx.mkL b) (ctx.mkL c) = ctx.mkL (u * b))
    (hmem : ctx.R' (u * a) (v * d)) :
    ctx.quotPMk a b hab * ctx.quotPMk c d hcd = ctx.quotPMk (u * a) (v * d) hmem :=
  Quotient.sound (ctx.quotRawMul_well_defined_witness ⟨(a, b), hab⟩ ⟨(c, d), hcd⟩
    hvcub hmeet hmem)

private lemma quotP_mul_assoc (x y z : ctx.QuotP) : (x * y) * z = x * (y * z) := by
  refine Quotient.inductionOn₃ x y z fun p q r ↦ ?_
  let a := p.1.1
  let b := p.1.2
  have hab : ctx.R' a b := p.2
  let c := q.1.1
  let d := q.1.2
  have hcd : ctx.R' c d := q.2
  let e := r.1.1
  let f := r.1.2
  have hef : ctx.R' e f := r.2
  obtain ⟨u, v, _, _, hvcub, hglb_bc⟩ := ctx.m1 b c
  obtain ⟨m, n, _, _, hne_md, hglb_de⟩ := ctx.m1 d e
  obtain ⟨i, j, _, _, hjp_iv, hglb_vm⟩ := ctx.m1 v m
  have hmeet_bc : ctx.infL (ctx.mkL b) (ctx.mkL c) = ctx.mkL (u * b) :=
    ctx.infL_mkL_eq_iff.mpr hglb_bc
  have hmeet_de : ctx.infL (ctx.mkL d) (ctx.mkL e) = ctx.mkL (m * d) :=
    ctx.infL_mkL_eq_iff.mpr hglb_de
  have hmeet_vm : ctx.infL (ctx.mkL v) (ctx.mkL m) = ctx.mkL (i * v) :=
    ctx.infL_mkL_eq_iff.mpr hglb_vm
  have huavd : ctx.R' (u * a) (v * d) :=
    ctx.R'_trans (ctx.R'_left_compat hab) (hvcub ▸ ctx.R'_left_compat hcd)
  have hmc_nf : ctx.R' (m * c) (n * f) :=
    ctx.R'_trans (ctx.R'_left_compat hcd) (hne_md ▸ ctx.R'_left_compat hef)
  have hjne_ivd : (j * n) * e = i * (v * d) := by
    calc (j * n) * e = j * (n * e) := mul_assoc _ _ _
      _ = (j * m) * d := by rw [hne_md, mul_assoc]
      _ = i * (v * d) := by rw [hjp_iv, mul_assoc]
  have hmeet_vde : ctx.infL (ctx.mkL (v * d)) (ctx.mkL e) = ctx.mkL (i * (v * d)) := by
    have h1 := ctx.m2_infL hmeet_vm d
    rw [← hmeet_de, ← ctx.infL_assoc, ctx.secprops_three v d, mul_assoc] at h1
    exact h1
  have hjmc_iub : j * (m * c) = (i * u) * b := by
    calc j * (m * c) = (j * m) * c := (mul_assoc _ _ _).symm
      _ = i * (v * c) := by rw [hjp_iv, mul_assoc]
      _ = (i * u) * b := by rw [hvcub, mul_assoc]
  have hmeet_bmc : ctx.infL (ctx.mkL b) (ctx.mkL (m * c)) = ctx.mkL ((i * u) * b) := by
    have h1 := ctx.m2_infL hmeet_vm c
    rw [hvcub, ← hmeet_bc, ctx.infL_assoc, ctx.infL_comm (ctx.mkL c),
      ctx.secprops_three m c, mul_assoc, hvcub, ← mul_assoc] at h1
    exact h1
  have hiua_jnf : ctx.R' (i * (u * a)) ((j * n) * f) :=
    ctx.R'_trans (ctx.R'_left_compat huavd) (hjne_ivd ▸ ctx.R'_left_compat hef)
  have hiua_jnf' : ctx.R' ((i * u) * a) (j * (n * f)) := by
    simpa only [mul_assoc] using hiua_jnf
  change (ctx.quotPMk a b hab * ctx.quotPMk c d hcd) * ctx.quotPMk e f hef =
    ctx.quotPMk a b hab * (ctx.quotPMk c d hcd * ctx.quotPMk e f hef)
  rw [ctx.quotPMul_eq_of_witness hab hcd hvcub hmeet_bc huavd,
    ctx.quotPMul_eq_of_witness huavd hef hjne_ivd hmeet_vde hiua_jnf,
    ctx.quotPMul_eq_of_witness hcd hef hne_md hmeet_de hmc_nf,
    ctx.quotPMul_eq_of_witness hab hmc_nf hjmc_iub hmeet_bmc hiua_jnf']
  congr 1
  · exact (mul_assoc i u a).symm
  · exact mul_assoc j n f

/-- **Lemma `\label{Ass}`**: Multiplication on $P$ is associative. -/
noncomputable instance instSemigroupQuotP : Semigroup ctx.QuotP where
  mul_assoc x y z := by exact quotP_mul_assoc ctx x y z

/-! #### Shortcuts, Regularity, and Inverse Semigroup Structure (`\label{extras}`–`\label{Inv}`) -/

/-- **Lemma `\label{extras}` (i)**: $[a, a] = [b, b]$ in $P$ if and only if
$a \mathrel{\mathcal{L}'} b$. -/
theorem quotPMk_diag_eq_iff {a b : S} :
    ctx.quotPMk a a (ctx.R'_refl a) = ctx.quotPMk b b (ctx.R'_refl b) ↔ ctx.L' a b := by
  rw [quotPMk_eq_iff]
  refine ⟨?_, fun hab ↦ ?_⟩
  · rintro ⟨w, z, hwazb, _, _, hwL, _, hzL⟩
    exact ctx.L'_trans (ctx.L'_symm hwL) (hwazb ▸ hzL)
  · obtain ⟨w, z, hwz, hz, hzwa, hglb⟩ := ctx.m1 a b
    refine ⟨w, z, hzwa.symm, hzwa.symm, ctx.R'_trans hwz (hzwa ▸ hz), ?_, hz, ?_⟩
    · have h1 : ctx.infL (ctx.mkL a) (ctx.mkL b) = ctx.mkL (w * a) :=
        ctx.infL_mkL_eq_iff.mpr hglb
      rw [← ctx.mkL_eq_iff.mpr hab, ctx.infL_idem] at h1
      exact ctx.mkL_eq_iff.mp h1.symm
    · have h1 : ctx.infL (ctx.mkL a) (ctx.mkL b) = ctx.mkL (w * a) :=
        ctx.infL_mkL_eq_iff.mpr hglb
      rw [← ctx.mkL_eq_iff.mpr hab, ctx.infL_idem] at h1
      exact ctx.L'_trans (hzwa ▸ ctx.mkL_eq_iff.mp h1.symm) hab

/-- **Lemma `\label{extras}` (ii)**: $[a, b] [b, a] = [a, a]$ in $P$. -/
theorem quotPMk_mul_symm {a b : S} (hab : ctx.R' a b) :
    ctx.quotPMk a b hab * ctx.quotPMk b a (ctx.R'_symm hab) =
      ctx.quotPMk a a (ctx.R'_refl a) := by
  obtain ⟨y, hyR, hyL⟩ := ctx.secprops_one b
  have hyya : ctx.R' (y * a) (y * a) := ctx.R'_refl (y * a)
  rw [ctx.quotPMul_eq_of_witness hab (ctx.R'_symm hab) rfl
    (by rw [ctx.infL_idem, ctx.mkL_eq_iff.mpr hyL]) hyya]
  obtain ⟨_, hyLa⟩ := ctx.secprops_two ⟨hyR, hyL⟩ (ctx.R'_symm hab)
  exact ctx.quotPMk_diag_eq_iff.mpr hyLa

/-- **Lemma `\label{regular}`**: For every $[a, b] \in P$, $[a, b] [b, a] [a, b] = [a, b]$. -/
theorem quotPMk_mul_symm_mul {a b : S} (hab : ctx.R' a b) :
    ctx.quotPMk a b hab * ctx.quotPMk b a (ctx.R'_symm hab) * ctx.quotPMk a b hab =
      ctx.quotPMk a b hab := by
  rw [ctx.quotPMk_mul_symm hab]
  obtain ⟨y, _, hyL⟩ := ctx.secprops_one a
  have hyayb : ctx.R' (y * a) (y * b) := ctx.R'_left_compat hab
  rw [ctx.quotPMul_eq_of_witness (ctx.R'_refl a) hab rfl
    (by rw [ctx.infL_idem, ctx.mkL_eq_iff.mpr hyL]) hyayb]
  obtain ⟨w, z, hwz, hz, hzya, hglb⟩ := ctx.m1 a (y * a)
  symm
  refine Quotient.sound ⟨w, z, hzya.symm, ?_, ctx.R'_trans hwz (hzya ▸ hz), ?_, hz, ?_⟩
  · exact (ctx.m4_mul hab (hzya.symm.trans (mul_assoc z y a).symm)).trans (mul_assoc z y b)
  · have h1 : ctx.infL (ctx.mkL a) (ctx.mkL (y * a)) = ctx.mkL (w * a) :=
      ctx.infL_mkL_eq_iff.mpr hglb
    rw [ctx.mkL_eq_iff.mpr hyL, ctx.infL_idem] at h1
    exact ctx.mkL_eq_iff.mp h1.symm
  · have h1 : ctx.infL (ctx.mkL a) (ctx.mkL (y * a)) = ctx.mkL (w * a) :=
      ctx.infL_mkL_eq_iff.mpr hglb
    rw [ctx.mkL_eq_iff.mpr hyL, ctx.infL_idem] at h1
    exact ctx.L'_trans (hzya ▸ ctx.mkL_eq_iff.mp h1.symm) (ctx.L'_symm hyL)

/-- **Lemma `\label{Inv}` (Idempotents)**: An element of $P$ is idempotent if and only if it
has the form $[a, a]$ for some $a \in S$. -/
theorem quotP_isIdempotentElem_iff {x : ctx.QuotP} :
    IsIdempotentElem x ↔ ∃ a : S, x = ctx.quotPMk a a (ctx.R'_refl a) := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · obtain ⟨p, rfl⟩ := Quotient.exists_rep x
    let a := p.1.1
    let b := p.1.2
    have hab : ctx.R' a b := p.2
    obtain ⟨u, v, _, _, hvaub, hglb⟩ := ctx.m1 b a
    have hmeet : ctx.infL (ctx.mkL b) (ctx.mkL a) = ctx.mkL (u * b) :=
      ctx.infL_mkL_eq_iff.mpr hglb
    have huavb : ctx.R' (u * a) (v * b) :=
      ctx.R'_trans (ctx.R'_left_compat hab) (hvaub ▸ ctx.R'_left_compat hab)
    have hmul : ctx.quotPMk a b hab * ctx.quotPMk a b hab =
        ctx.quotPMk (u * a) (v * b) huavb :=
      ctx.quotPMul_eq_of_witness hab hab hvaub hmeet huavb
    have hsim : ctx.quotRel ⟨(a, b), hab⟩ ⟨(u * a, v * b), huavb⟩ :=
      Quotient.exact (hx.symm.trans hmul)
    obtain ⟨w, z, hwazua, hwbzvb, hwR, hwL, _, _⟩ := hsim
    obtain ⟨_, hwbL⟩ := ctx.secprops_two ⟨hwR, hwL⟩ hab
    have hwa_wb : w * a = w * b := by
      have h1 : w * a = z * (v * a) :=
        (ctx.m4_mul (ctx.R'_symm hab) (hwbzvb.trans (mul_assoc z v b).symm)).trans
          (mul_assoc z v a)
      have h2 : w * b = z * (u * b) :=
        (ctx.m4_mul hab (hwazua.trans (mul_assoc z u a).symm)).trans
          (mul_assoc z u b)
      exact h1.trans ((congrArg (z * ·) hvaub).trans h2.symm)
    have hLab : ctx.L' a b :=
      ctx.L'_trans (ctx.L'_symm hwL) (hwa_wb ▸ hwbL)
    have hLba : ctx.L' b (w * a) := ctx.L'_trans (ctx.L'_symm hLab) (ctx.L'_symm hwL)
    have hab_eq : a = b := ctx.m6 a b w hLab hLba hwa_wb
    have hpair : (⟨(a, b), hab⟩ : ctx.QuotSigma) = ⟨(a, a), ctx.R'_refl a⟩ :=
      Subtype.ext (Prod.ext rfl hab_eq.symm)
    exact ⟨a, congrArg (Quotient.mk ctx.quotSetoid) hpair⟩
  · rintro ⟨a, rfl⟩
    exact ctx.quotPMk_mul_symm (ctx.R'_refl a)

/-- **Lemma `\label{Inv}` (Commutativity of idempotents)**: Any two idempotents of $P$ commute. -/
theorem quotP_comm_of_idempotent {e f : ctx.QuotP} (he : e * e = e) (hf : f * f = f) :
    e * f = f * e := by
  obtain ⟨a, rfl⟩ := ctx.quotP_isIdempotentElem_iff.mp he
  obtain ⟨b, rfl⟩ := ctx.quotP_isIdempotentElem_iff.mp hf
  obtain ⟨u, v, _, _, hvbu_a, hglb⟩ := ctx.m1 a b
  have hmeet_ab : ctx.infL (ctx.mkL a) (ctx.mkL b) = ctx.mkL (u * a) :=
    ctx.infL_mkL_eq_iff.mpr hglb
  have hmeet_ba : ctx.infL (ctx.mkL b) (ctx.mkL a) = ctx.mkL (v * b) := by
    rw [ctx.infL_comm, hmeet_ab, hvbu_a]
  have huavb : ctx.R' (u * a) (v * b) := hvbu_a ▸ ctx.R'_refl (v * b)
  have hvbu_a_R : ctx.R' (v * b) (u * a) := ctx.R'_symm huavb
  rw [ctx.quotPMul_eq_of_witness (ctx.R'_refl a) (ctx.R'_refl b) hvbu_a hmeet_ab huavb,
    ctx.quotPMul_eq_of_witness (ctx.R'_refl b) (ctx.R'_refl a) hvbu_a.symm hmeet_ba hvbu_a_R]
  congr 1
  exact hvbu_a.symm

/-- Representative involution $(a, b) \mapsto (b, a)$ on $\Sigma$. -/
def quotRawStar (p : ctx.QuotSigma) : ctx.QuotSigma :=
  ⟨(p.1.2, p.1.1), ctx.R'_symm p.2⟩

private lemma quotRawStar_respects {p q : ctx.QuotSigma} (h : ctx.quotRel p q) :
    ctx.quotRel (ctx.quotRawStar p) (ctx.quotRawStar q) := by
  obtain ⟨x, y, h1, h2, hxR, hxL, hyR, hyL⟩ := h
  obtain ⟨hxR', hxL'⟩ := ctx.secprops_two ⟨hxR, hxL⟩ p.2
  obtain ⟨hyR', hyL'⟩ := ctx.secprops_two ⟨hyR, hyL⟩ q.2
  exact ⟨x, y, h2, h1, hxR', hxL', hyR', hyL'⟩

/-- Involution $[a, b]^* = [b, a]$ on $P$. -/
noncomputable instance instStarQuotP : Star ctx.QuotP where
  star := Quotient.lift (fun p ↦ Quotient.mk ctx.quotSetoid (ctx.quotRawStar p))
    fun _ _ h ↦ by exact Quotient.sound (quotRawStar_respects ctx h)

/-- Action of `star` on quotient classes in `ctx.QuotP`: `[a, b]^* = [b, a]`. -/
@[simp]
theorem quotPMk_star (a b : S) (hab : ctx.R' a b) :
    star (ctx.quotPMk a b hab) = ctx.quotPMk b a (ctx.R'_symm hab) := rfl

private lemma quotP_star_involutive (x : ctx.QuotP) : star (star x) = x :=
  Quotient.inductionOn x fun ⟨⟨_, _⟩, _⟩ ↦ rfl

private lemma quotP_mul_star_mul_self (x : ctx.QuotP) : x * star x * x = x :=
  Quotient.inductionOn x fun ⟨⟨_, _⟩, hab⟩ ↦ ctx.quotPMk_mul_symm_mul hab

private lemma quotP_isSemigroupInverse_unique {s t₁ t₂ : ctx.QuotP}
    (h1 : IsSemigroupInverse s t₁) (h2 : IsSemigroupInverse s t₂) : t₁ = t₂ := by
  have hcomm1 : (t₁ * s) * (t₂ * s) = (t₂ * s) * (t₁ * s) :=
    ctx.quotP_comm_of_idempotent h1.mul_left_idempotent h2.mul_left_idempotent
  have hcomm2 : (s * t₂) * (s * t₁) = (s * t₁) * (s * t₂) :=
    ctx.quotP_comm_of_idempotent h2.mul_right_idempotent h1.mul_right_idempotent
  calc t₁ = t₁ * s * t₁ := h1.2.symm
    _ = t₁ * (s * t₂ * s) * t₁ := by rw [h2.1]
    _ = (t₁ * s) * (t₂ * s) * t₁ := by simp only [mul_assoc]
    _ = (t₂ * s) * (t₁ * s) * t₁ := by rw [hcomm1]
    _ = t₂ * (s * t₁ * s) * t₁ := by simp only [mul_assoc]
    _ = t₂ * s * t₁ := by rw [h1.1]
    _ = t₂ * (s * t₂ * s) * t₁ := by rw [h2.1]
    _ = t₂ * ((s * t₂) * (s * t₁)) := by simp only [mul_assoc]
    _ = t₂ * ((s * t₁) * (s * t₂)) := by rw [hcomm2]
    _ = t₂ * (s * t₁ * s) * t₂ := by simp only [mul_assoc]
    _ = t₂ * s * t₂ := by rw [h1.1]
    _ = t₂ := h2.2

/-- Involutive anti-automorphism structure on $P$. -/
noncomputable instance instStarMulQuotP : StarMul ctx.QuotP where
  star_involutive x := by exact quotP_star_involutive ctx x
  star_mul x y := by
    have h1 : IsSemigroupInverse (x * y) (star (x * y)) := by
      rw [isSemigroupInverse_iff]
      refine ⟨ctx.quotP_mul_star_mul_self (x * y), ?_⟩
      simpa only [ctx.quotP_star_involutive] using ctx.quotP_mul_star_mul_self (star (x * y))
    have hcomm : (y * star y) * (star x * x) = (star x * x) * (y * star y) := by
      have hx := ctx.quotP_mul_star_mul_self (star x)
      rw [ctx.quotP_star_involutive] at hx
      apply ctx.quotP_comm_of_idempotent
      · rw [← mul_assoc, ctx.quotP_mul_star_mul_self y]
      · exact (mul_assoc (star x * x) (star x) x).symm.trans (by rw [hx])
    have h2 : IsSemigroupInverse (x * y) (star y * star x) := by
      rw [isSemigroupInverse_iff]
      refine ⟨?_, ?_⟩
      · calc (x * y) * (star y * star x) * (x * y)
            = x * ((y * star y) * (star x * x)) * y := by simp only [mul_assoc]
          _ = x * ((star x * x) * (y * star y)) * y := by rw [hcomm]
          _ = (x * star x * x) * (y * star y * y) := by simp only [mul_assoc]
          _ = x * y := by
              rw [ctx.quotP_mul_star_mul_self x, ctx.quotP_mul_star_mul_self y]
      · calc (star y * star x) * (x * y) * (star y * star x)
            = star y * ((star x * x) * (y * star y)) * star x := by simp only [mul_assoc]
          _ = star y * ((y * star y) * (star x * x)) * star x := by rw [← hcomm]
          _ = (star y * y * star y) * (star x * x * star x) := by simp only [mul_assoc]
          _ = star y * star x := by
              have hx := ctx.quotP_mul_star_mul_self (star x)
              have hy := ctx.quotP_mul_star_mul_self (star y)
              rw [ctx.quotP_star_involutive] at hx hy
              rw [hy, hx]
    exact ctx.quotP_isSemigroupInverse_unique h1 h2

/-- **Lemma `\label{Inv}`**: $P = \Sigma / {\sim}$ is an inverse semigroup with $[a, b]^{-1} =
[b, a]$. -/
noncomputable instance instInverseSemigroupQuotP : InverseSemigroup ctx.QuotP where
  mul_star_mul_self x := by exact quotP_mul_star_mul_self ctx x
  comm_of_idempotent := ctx.quotP_comm_of_idempotent

/-- Green's $\mathcal{R}$-relation on $P$: $[a, b] \mathrel{\mathcal{R}^P} [c, d] \iff
a \mathrel{\mathcal{L}'} c$. -/
theorem quotP_greenR_iff {a b c d : S} (hab : ctx.R' a b) (hcd : ctx.R' c d) :
    Semigroup.GreenR (ctx.quotPMk a b hab) (ctx.quotPMk c d hcd) ↔ ctx.L' a c := by
  rw [@InverseSemigroup.greenR_iff_mul_star_eq _ ctx.instInverseSemigroupQuotP,
    quotPMk_star, quotPMk_star, ctx.quotPMk_mul_symm hab, ctx.quotPMk_mul_symm hcd,
    ctx.quotPMk_diag_eq_iff]

/-- Green's $\mathcal{L}$-relation on $P$: $[a, b] \mathrel{\mathcal{L}^P} [c, d] \iff
b \mathrel{\mathcal{L}'} d$. -/
theorem quotP_greenL_iff {a b c d : S} (hab : ctx.R' a b) (hcd : ctx.R' c d) :
    Semigroup.GreenL (ctx.quotPMk a b hab) (ctx.quotPMk c d hcd) ↔ ctx.L' b d := by
  rw [@InverseSemigroup.greenL_iff_star_mul_eq _ ctx.instInverseSemigroupQuotP,
    quotPMk_star, quotPMk_star, ctx.quotPMk_mul_symm (ctx.R'_symm hab),
    ctx.quotPMk_mul_symm (ctx.R'_symm hcd), ctx.quotPMk_diag_eq_iff]

end QuotientType

end StraightLeftIOrderContext

end QuotientInverseSemigroup

end Papers.arxiv_2205_01405
