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

public import Papers.arxiv_2205_01405.QuotientConstruction

/-!
# Canonical Embedding and Main Characterization of Straight Left I-Orders

Formalization of Section 3 (Part 2) of Victoria Gould and Georgia Schneider,
*"Semigroups of straight left inverse quotients"* (`arXiv:2205.01405`), proved under standard Lean
axioms:

- **Canonical embedding $\phi : S \to P$** (Lemma `\label{EB}`): `StraightLeftIOrderContext.phiFun`,
  `StraightLeftIOrderContext.phiFun_eq_of_witness`, `StraightLeftIOrderContext.phiFun_mul`,
  `StraightLeftIOrderContext.phiHom`, `StraightLeftIOrderContext.phiHom_apply_eq_of_witness`, and
  `StraightLeftIOrderContext.phiHom_injective`.
- **Restriction of Green's relations and straightness of $S \phi \subseteq P$** (Lemmas
  `\label{Rproof}`, and `\label{ssliq}`):
  `StraightLeftIOrderContext.phiHom_greenR_iff`,
  `StraightLeftIOrderContext.phiHom_greenLLE_iff`,
  `StraightLeftIOrderContext.phiHom_greenL_iff`,
  `StraightLeftIOrderContext.phiHom_isStraightLeftIOrderHom`, and
  `StraightLeftIOrderContext.phiHom_srange_isStraightLeftIOrder`.
- **Main characterization theorem** (Theorem `\label{main}`):
  `straightLeftIOrderHom_conditions` and `exists_straightLeftIQuotients_iff`.
- **Non-degenerate intended-domain witness**: `bicyclicUpperSubsemigroup`,
  `bicyclicUpperSubsemigroup_isStraightLeftIOrder`, and `bicyclicUpperSubsemigroup_satisfies_main`.
-/

@[expose] public section

universe u v

namespace Papers.arxiv_2205_01405

/-! ### 1. Canonical Embedding $\phi : S \to P$ (`\label{EB}`–`\label{ssliq}`) -/

namespace StraightLeftIOrderContext

section EmbeddingPhi

variable {S : Type u} [Semigroup S] (ctx : StraightLeftIOrderContext S)

/-- Canonical map $\phi : S \to P$ sending $a \in S$ to $[x, x a]$ for any witness $x \in S$
satisfying $x \mathrel{\mathcal{R}'} x a \mathrel{\mathcal{L}'} a$. -/
noncomputable def phiFun (a : S) : ctx.QuotP :=
  let x := Classical.choose (ctx.secprops_one a)
  ctx.quotPMk x (x * a) (Classical.choose_spec (ctx.secprops_one a)).1

/-- **Lemma `\label{EB}` (Well-definedness)**: For every $a \in S$ and every witness $x \in S$ with
$x \mathrel{\mathcal{R}'} x a \mathrel{\mathcal{L}'} a$, we have $\phi(a) = [x, x a]$. -/
theorem phiFun_eq_of_witness {a x : S} (hxR : ctx.R' x (x * a)) (hxL : ctx.L' (x * a) a) :
    ctx.phiFun a = ctx.quotPMk x (x * a) hxR := by
  dsimp only [phiFun]
  set y := Classical.choose (ctx.secprops_one a)
  obtain ⟨hyR, hyL⟩ := Classical.choose_spec (ctx.secprops_one a)
  rw [ctx.quotPMk_eq_iff]
  obtain ⟨w, z, hwz, hz, hzw, hglb⟩ := ctx.m1 y x
  have hLyx : ctx.L' y x :=
    ctx.L'_iff.mpr ((ctx.m5 a a y x hyR (ctx.L'_iff.mp hyL) hxR (ctx.L'_iff.mp hxL)).mpr
      (ctx.R'_refl a))
  have hLwy : ctx.L' (w * y) y := by
    have h1 : ctx.infL (ctx.mkL y) (ctx.mkL x) = ctx.mkL (w * y) :=
      ctx.infL_mkL_eq_iff.mpr hglb
    rw [← ctx.mkL_eq_iff.mpr hLyx, ctx.infL_idem] at h1
    exact ctx.mkL_eq_iff.mp h1.symm
  refine ⟨w, z, hzw.symm, (mul_assoc w y a).symm.trans (hzw ▸ mul_assoc z x a),
    ctx.R'_trans hwz (hzw ▸ hz), hLwy, hz, ctx.L'_trans (hzw ▸ hLwy) hLyx⟩

/-- **Lemma `\label{EB}` (Homomorphism)**: For all $a, b \in S$,
$\phi(a b) = \phi(a) \phi(b)$. -/
theorem phiFun_mul (a b : S) : ctx.phiFun (a * b) = ctx.phiFun a * ctx.phiFun b := by
  obtain ⟨x, hxR, hxL⟩ := ctx.secprops_one a
  obtain ⟨y, hyR, hyL⟩ := ctx.secprops_one b
  rw [ctx.phiFun_eq_of_witness hxR hxL, ctx.phiFun_eq_of_witness hyR hyL]
  obtain ⟨u, v, _, _, hvyuxa, hglb⟩ := ctx.m1 (x * a) y
  have hmeet : ctx.infL (ctx.mkL (x * a)) (ctx.mkL y) = ctx.mkL (u * (x * a)) :=
    ctx.infL_mkL_eq_iff.mpr hglb
  have huxab_vyb : (u * x) * (a * b) = v * (y * b) :=
    (mul_assoc u x (a * b)).trans
      ((congrArg (u * ·) (mul_assoc x a b).symm).trans
        ((mul_assoc u (x * a) b).symm.trans
          ((congrArg (· * b) hvyuxa.symm).trans (mul_assoc v y b))))
  have huxR : ctx.R' (u * x) ((u * x) * (a * b)) := by
    have h1 : ctx.R' (u * x) (u * (x * a)) := ctx.R'_left_compat hxR
    have h2 : ctx.R' (v * y) (v * (y * b)) := ctx.R'_left_compat hyR
    exact ctx.R'_trans h1 (hvyuxa ▸ (huxab_vyb ▸ h2))
  have huxL : ctx.L' ((u * x) * (a * b)) (a * b) := by
    have h1 : ctx.infL (ctx.mkL a) (ctx.mkL y) = ctx.mkL (u * (x * a)) := by
      rw [← ctx.mkL_eq_iff.mpr hxL]
      exact hmeet
    have h2 : ctx.infL (ctx.mkL (a * b)) (ctx.mkL b) = ctx.mkL ((u * (x * a)) * b) := by
      have h3 := ctx.m2_infL h1 b
      rwa [ctx.mkL_eq_iff.mpr hyL] at h3
    rw [ctx.secprops_three a b] at h2
    have hL : ctx.L' ((u * (x * a)) * b) (a * b) := ctx.mkL_eq_iff.mp h2.symm
    have hassoc : (u * x) * (a * b) = (u * (x * a)) * b :=
      (mul_assoc u x (a * b)).trans
        ((congrArg (u * ·) (mul_assoc x a b).symm).trans (mul_assoc u (x * a) b).symm)
    exact hassoc ▸ hL
  have hmem : ctx.R' (u * x) (v * (y * b)) := huxab_vyb ▸ huxR
  rw [ctx.phiFun_eq_of_witness huxR huxL,
    ctx.quotPMul_eq_of_witness hxR hyR hvyuxa hmeet hmem]
  congr 1

/-- Canonical semigroup embedding $\phi : S \to_{\mathrm{n}*} P$. -/
noncomputable def phiHom : S →ₙ* ctx.QuotP where
  toFun := ctx.phiFun
  map_mul' := ctx.phiFun_mul

lemma phiHom_def : ctx.phiHom = ⟨ctx.phiFun, ctx.phiFun_mul⟩ := rfl

/-- Evaluation of `ctx.phiHom` on any witness
$x \mathrel{\mathcal{R}'} x a \mathrel{\mathcal{L}'} a$. -/
theorem phiHom_apply_eq_of_witness {a x : S} (hxR : ctx.R' x (x * a)) (hxL : ctx.L' (x * a) a) :
    ctx.phiHom a = ctx.quotPMk x (x * a) hxR :=
  ctx.phiFun_eq_of_witness hxR hxL

/-- **Lemma `\label{EB}` (Injectivity)**: The homomorphism $\phi : S \to P$ is injective. -/
theorem phiHom_injective : Function.Injective ctx.phiHom := by
  intro a b hab
  obtain ⟨x, hxR, hxL⟩ := ctx.secprops_one a
  obtain ⟨y, hyR, hyL⟩ := ctx.secprops_one b
  rw [ctx.phiHom_apply_eq_of_witness hxR hxL, ctx.phiHom_apply_eq_of_witness hyR hyL,
    ctx.quotPMk_eq_iff] at hab
  obtain ⟨w, z, hwxzy, hwxazyb, _, hwL, _, hzL⟩ := hab
  have hLa : ctx.L' ((w * x) * a) a :=
    ctx.L'_trans (ctx.L'_right_compat hwL a) hxL
  have hLb : ctx.L' ((z * y) * b) b :=
    ctx.L'_trans (ctx.L'_right_compat hzL b) hyL
  have hwx_eq : (w * x) * a = (w * x) * b := by
    calc (w * x) * a = w * (x * a) := mul_assoc w x a
      _ = z * (y * b) := hwxazyb
      _ = (z * y) * b := (mul_assoc z y b).symm
      _ = (w * x) * b := by rw [hwxzy]
  have hLab : ctx.L' a b :=
    ctx.L'_trans (ctx.L'_symm hLa) (hwx_eq ▸ (hwxzy ▸ hLb))
  have hLb_wxa : ctx.L' b ((w * x) * a) :=
    ctx.L'_trans (ctx.L'_symm hLab) (ctx.L'_symm hLa)
  exact ctx.m6 a b (w * x) (ctx.L'_iff.mp hLab) (ctx.L'_iff.mp hLb_wxa) hwx_eq

/-- **Lemma `\label{Rproof}`**: For all $a, b \in S$,
$\phi(a) \mathrel{\mathcal{R}^P} \phi(b) \iff a \mathrel{\mathcal{R}'} b$. -/
theorem phiHom_greenR_iff {a b : S} :
    Semigroup.GreenR (ctx.phiHom a) (ctx.phiHom b) ↔ ctx.R' a b := by
  obtain ⟨x, hxR, hxL⟩ := ctx.secprops_one a
  obtain ⟨y, hyR, hyL⟩ := ctx.secprops_one b
  rw [ctx.phiHom_apply_eq_of_witness hxR hxL, ctx.phiHom_apply_eq_of_witness hyR hyL,
    ctx.quotP_greenR_iff hxR hyR, ctx.L'_iff]
  exact ctx.m5 a b x y hxR (ctx.L'_iff.mp hxL) hyR (ctx.L'_iff.mp hyL)

private lemma greenLLE_iff_mul_star_mul_eq {Q : Type*} [InverseSemigroup Q] {p q : Q} :
    Semigroup.GreenLLE p q ↔ p * (star q * q) = p := by
  refine ⟨fun h ↦ ?_, fun h ↦
    ⟨((p * star q : Q) : WithOne Q), by rw [← WithOne.coe_mul, mul_assoc, h]⟩⟩
  exact IsIdempotentElem.mul_eq_left_of_greenLLE
    (InverseSemigroup.star_mul_self_mem_idempotents q)
    (h.trans (InverseSemigroup.greenL_star_mul_self q).1)

/-- **Lemma `\label{Lproof}`**: For all $a, b \in S$,
$\phi(a) \le_{\mathcal{L}^P} \phi(b) \iff a \le_l b$. -/
theorem phiHom_greenLLE_iff {a b : S} :
    Semigroup.GreenLLE (ctx.phiHom a) (ctx.phiHom b) ↔ ctx.leL a b := by
  obtain ⟨x, hxR, hxL⟩ := ctx.secprops_one a
  obtain ⟨y, hyR, hyL⟩ := ctx.secprops_one b
  rw [ctx.phiHom_apply_eq_of_witness hxR hxL, ctx.phiHom_apply_eq_of_witness hyR hyL,
    greenLLE_iff_mul_star_mul_eq]
  have hbb : star (ctx.quotPMk y (y * b) hyR) * ctx.quotPMk y (y * b) hyR =
      ctx.quotPMk b b (ctx.R'_refl b) := by
    rw [ctx.quotPMk_star, ctx.quotPMk_mul_symm (ctx.R'_symm hyR), ctx.quotPMk_diag_eq_iff]
    exact hyL
  obtain ⟨u, v, _, _, hvbuxa, hglb⟩ := ctx.m1 (x * a) b
  have hmeet : ctx.infL (ctx.mkL (x * a)) (ctx.mkL b) = ctx.mkL (u * (x * a)) :=
    ctx.infL_mkL_eq_iff.mpr hglb
  have hmeet_ab : ctx.infL (ctx.mkL a) (ctx.mkL b) = ctx.mkL (u * (x * a)) := by
    rw [← ctx.mkL_eq_iff.mpr hxL]
    exact hmeet
  have hmem : ctx.R' (u * x) (v * b) :=
    ctx.R'_trans (ctx.R'_left_compat hxR) (hvbuxa ▸ ctx.R'_refl (v * b))
  have huxR : ctx.R' (u * x) (u * (x * a)) := ctx.R'_left_compat hxR
  have hprod : ctx.quotPMk x (x * a) hxR *
      (star (ctx.quotPMk y (y * b) hyR) * ctx.quotPMk y (y * b) hyR) =
      ctx.quotPMk (u * x) (u * (x * a)) huxR := by
    rw [hbb, ctx.quotPMul_eq_of_witness hxR (ctx.R'_refl b) hvbuxa hmeet hmem]
    congr 1
  rw [hprod, ctx.quotPMk_eq_iff]
  refine ⟨?_, fun hab ↦ ?_⟩
  · rintro ⟨w, z, _, hwuxa_zxa, hwR, hwL, hzR, hzL⟩
    obtain ⟨_, hwLa⟩ := ctx.secprops_two ⟨hwR, hwL⟩ (ctx.R'_left_compat hxR)
    obtain ⟨_, hzLa⟩ := ctx.secprops_two ⟨hzR, hzL⟩ hxR
    have hLuxa_a : ctx.L' (u * (x * a)) a :=
      ctx.L'_trans (ctx.L'_symm hwLa) (hwuxa_zxa ▸ ctx.L'_trans hzLa hxL)
    have hinf_eq : ctx.infL (ctx.mkL a) (ctx.mkL b) = ctx.mkL a :=
      hmeet_ab.trans (ctx.mkL_eq_iff.mpr hLuxa_a)
    rw [← ctx.mkL_le_iff, ← hinf_eq]
    exact @inf_le_right ctx.LPoset ctx.semilatticeInf (ctx.mkL a) (ctx.mkL b)
  · have hLuxa_xa : ctx.L' (u * (x * a)) (x * a) := by
      have hinf_eq : ctx.infL (ctx.mkL a) (ctx.mkL b) = ctx.mkL a :=
        ctx.infL_eq_left_of_le (ctx.mkL_le_iff.mpr hab)
      exact ctx.mkL_eq_iff.mp (hmeet_ab.symm.trans (hinf_eq.trans (ctx.mkL_eq_iff.mpr hxL).symm))
    obtain ⟨w, z, hwz, hz, hzw, hglb_wz⟩ := ctx.m1 (u * (x * a)) (x * a)
    have hLw_uxa : ctx.L' (w * (u * (x * a))) (u * (x * a)) := by
      have h1 : ctx.infL (ctx.mkL (u * (x * a))) (ctx.mkL (x * a)) =
          ctx.mkL (w * (u * (x * a))) := ctx.infL_mkL_eq_iff.mpr hglb_wz
      rw [← ctx.mkL_eq_iff.mpr hLuxa_xa, ctx.infL_idem] at h1
      exact ctx.mkL_eq_iff.mp h1.symm
    have hRw_uxa : ctx.R' w (w * (u * (x * a))) := ctx.R'_trans hwz (hzw ▸ hz)
    have hRux : ctx.R' (u * (x * a)) (u * x) := ctx.R'_left_compat (ctx.R'_symm hxR)
    obtain ⟨hwR, hwL⟩ := ctx.secprops_two ⟨hRw_uxa, hLw_uxa⟩ hRux
    obtain ⟨hzR, hzL⟩ := ctx.secprops_two ⟨hz, ctx.L'_trans (hzw ▸ hLw_uxa) hLuxa_xa⟩
      (ctx.R'_symm hxR)
    have hwxzx : w * (u * x) = z * x := by
      have h1 : z * (x * a) = (w * u) * (x * a) := hzw.trans (mul_assoc w u (x * a)).symm
      have h2 : z * x = (w * u) * x := ctx.m4_mul (ctx.R'_symm hxR) h1
      exact (mul_assoc w u x).symm.trans h2.symm
    exact ⟨w, z, hwxzx, hzw.symm, hwR, hwL, hzR, hzL⟩

/-- For all $a, b \in S$, $\phi(a) \mathrel{\mathcal{L}^P} \phi(b) \iff a \mathrel{\mathcal{L}'} b$.
-/
theorem phiHom_greenL_iff {a b : S} :
    Semigroup.GreenL (ctx.phiHom a) (ctx.phiHom b) ↔ ctx.L' a b := by
  rw [Semigroup.greenL_iff, ctx.phiHom_greenLLE_iff, ctx.phiHom_greenLLE_iff, ctx.L'_iff]

/-- **Lemma `\label{ssliq}` (Homomorphism form)**: `ctx.phiHom` is a straight left I-order
embedding into `ctx.QuotP`. -/
theorem phiHom_isStraightLeftIOrderHom : IsStraightLeftIOrderHom ctx.phiHom := by
  intro q
  obtain ⟨a, b, hab, rfl⟩ := ctx.quotPMk_surjective q
  obtain ⟨x, hxR, hxL⟩ := ctx.secprops_one a
  obtain ⟨y, hyR, hyL⟩ := ctx.secprops_one b
  refine ⟨a, b, ctx.phiHom_greenR_iff.mpr hab, ?_⟩
  rw [ctx.phiHom_apply_eq_of_witness hxR hxL, ctx.phiHom_apply_eq_of_witness hyR hyL,
    ctx.quotPMk_star]
  obtain ⟨u, v, _, _, hvyux, hglb⟩ := ctx.m1 x y
  have hmeet : ctx.infL (ctx.mkL x) (ctx.mkL y) = ctx.mkL (u * x) :=
    ctx.infL_mkL_eq_iff.mpr hglb
  have hmem : ctx.R' (u * (x * a)) (v * (y * b)) := by
    have h1 : ctx.R' (u * (x * a)) (u * (x * b)) :=
      ctx.R'_left_compat (ctx.R'_left_compat hab)
    have h2 : (u * x) * b = (v * y) * b := congrArg (· * b) hvyux.symm
    have h3 : u * (x * b) = v * (y * b) :=
      (mul_assoc u x b).symm.trans (h2.trans (mul_assoc v y b))
    exact h3 ▸ h1
  rw [ctx.quotPMul_eq_of_witness (ctx.R'_symm hxR) hyR hvyux hmeet hmem,
    ctx.quotPMk_eq_iff]
  obtain ⟨w, z, hwz, hz, hzw, hglb_wz⟩ := ctx.m1 a (u * (x * a))
  have hLxy : ctx.L' x y :=
    ctx.L'_iff.mpr ((ctx.m5 a b x y hxR (ctx.L'_iff.mp hxL) hyR (ctx.L'_iff.mp hyL)).mpr hab)
  have hLux_x : ctx.L' (u * x) x := by
    have h1 := hmeet
    rw [← ctx.mkL_eq_iff.mpr hLxy, ctx.infL_idem] at h1
    exact ctx.mkL_eq_iff.mp h1.symm
  have hLuxa_a : ctx.L' (u * (x * a)) a := by
    have h1 : ctx.L' ((u * x) * a) (x * a) := ctx.L'_right_compat hLux_x a
    exact ctx.L'_trans ((mul_assoc u x a).symm ▸ h1) hxL
  have hLwa : ctx.L' (w * a) a := by
    have h1 : ctx.infL (ctx.mkL a) (ctx.mkL (u * (x * a))) = ctx.mkL (w * a) :=
      ctx.infL_mkL_eq_iff.mpr hglb_wz
    rw [ctx.mkL_eq_iff.mpr hLuxa_a, ctx.infL_idem] at h1
    exact ctx.mkL_eq_iff.mp h1.symm
  have hwb_zvyb : w * b = z * (v * (y * b)) := by
    have h1 : w * a = (z * u * x) * a := by
      calc w * a = z * (u * (x * a)) := hzw.symm
        _ = (z * u * x) * a := by simp only [mul_assoc]
    have h2 : w * b = (z * u * x) * b := ctx.m4_mul hab h1
    calc w * b = (z * u * x) * b := h2
      _ = z * ((u * x) * b) := by simp only [mul_assoc]
      _ = z * (v * (y * b)) := by rw [← hvyux]; simp only [mul_assoc]
  exact ⟨w, z, hzw.symm, hwb_zvyb, ctx.R'_trans hwz (hzw ▸ hz), hLwa, hz,
    ctx.L'_trans (hzw ▸ hLwa) (ctx.L'_symm hLuxa_a)⟩

/-- **Lemma `\label{ssliq}`**: The image $S \phi$ is a straight left I-order in `ctx.QuotP`. -/
theorem phiHom_srange_isStraightLeftIOrder : IsStraightLeftIOrder ctx.phiHom.srange :=
  (isStraightLeftIOrderHom_iff_srange ctx.phiHom).mp ctx.phiHom_isStraightLeftIOrderHom

end EmbeddingPhi

end StraightLeftIOrderContext

/-! ### 2. Main Characterization Theorem (Theorem `\label{main}`) -/

section MainTheorem

private lemma greenLLE_iff_mul_star_mul_eq_of_inv {Q : Type*} [InverseSemigroup Q] {p q : Q} :
    Semigroup.GreenLLE p q ↔ p * (star q * q) = p := by
  refine ⟨fun h ↦ ?_, fun h ↦
    ⟨((p * star q : Q) : WithOne Q), by rw [← WithOne.coe_mul, mul_assoc, h]⟩⟩
  exact IsIdempotentElem.mul_eq_left_of_greenLLE
    (InverseSemigroup.star_mul_self_mem_idempotents q)
    (h.trans (InverseSemigroup.greenL_star_mul_self q).1)

private lemma isLeftIOrderHom_of_isStraight {S Q : Type*} [Semigroup S] [InverseSemigroup Q]
    {φ : S →ₙ* Q} (hφ : IsStraightLeftIOrderHom φ) : IsLeftIOrderHom φ :=
  fun q ↦ let ⟨a, b, _, hq⟩ := hφ q; ⟨a, b, hq⟩

private lemma isGLB_preorderQuotMk_greenLLE_iff {S : Type u} {Q : Type v}
    [Semigroup S] [InverseSemigroup Q] {φ : S →ₙ* Q} (hφ : IsStraightLeftIOrderHom φ)
    {hRefl : ∀ a : S, Semigroup.GreenLLE (φ a) (φ a)}
    {hTrans : ∀ ⦃a b c : S⦄,
      Semigroup.GreenLLE (φ a) (φ b) → Semigroup.GreenLLE (φ b) (φ c) →
      Semigroup.GreenLLE (φ a) (φ c)}
    {α β γ : S} :
    IsGLB ({(preorderQuotMk
        (fun a b : S ↦ Semigroup.GreenLLE (φ a) (φ b)) hRefl hTrans α),
      (preorderQuotMk
        (fun a b : S ↦ Semigroup.GreenLLE (φ a) (φ b)) hRefl hTrans β)} :
      Set (PreorderQuot
        (fun a b : S ↦ Semigroup.GreenLLE (φ a) (φ b)) hRefl hTrans))
      (preorderQuotMk
        (fun a b : S ↦ Semigroup.GreenLLE (φ a) (φ b)) hRefl hTrans γ) ↔
      star (φ γ) * φ γ = (star (φ α) * φ α) * (star (φ β) * φ β) := by
  rw [isGLB_preorderQuotMk_iff]
  let eA := star (φ α) * φ α
  let eB := star (φ β) * φ β
  have ha : IsIdempotentElem eA := InverseSemigroup.star_mul_self_mem_idempotents (φ α)
  have hb : IsIdempotentElem eB := InverseSemigroup.star_mul_self_mem_idempotents (φ β)
  have hc : IsIdempotentElem (star (φ γ) * φ γ) :=
    InverseSemigroup.star_mul_self_mem_idempotents (φ γ)
  have hab : IsIdempotentElem (eA * eB) := InverseSemigroup.mul_mem_idempotents ha hb
  have hcomm : eB * eA = eA * eB := InverseSemigroup.comm_of_idempotent hb ha
  refine ⟨fun ⟨hca, hcb, hglb⟩ ↦ ?_, fun h ↦ ⟨?_, ?_, fun x hxa hxb ↦ ?_⟩⟩
  · obtain ⟨z, hLz⟩ := (intersectLClass_hom (isLeftIOrderHom_of_isStraight hφ)).mp hφ (eA * eB)
    have hz_eq : star (φ z) * φ z = eA * eB := by
      rw [InverseSemigroup.greenL_iff_star_mul_eq.mp hLz,
        InverseSemigroup.star_eq_self_of_mem_idempotents hab,
        InverseSemigroup.mem_idempotents_iff.mp hab]
    have hze : φ z * (star (φ z) * φ z) = φ z :=
      (mul_assoc (φ z) (star (φ z)) (φ z)).symm.trans (InverseSemigroup.mul_star_mul_self (φ z))
    have hza : Semigroup.GreenLLE (φ z) (φ α) :=
      greenLLE_iff_mul_star_mul_eq_of_inv.mpr <| by
        calc φ z * eA
            = (φ z * (star (φ z) * φ z)) * eA := by rw [hze]
          _ = φ z * (eA * eB) * eA := by rw [hz_eq]
          _ = φ z * (eA * (eB * eA)) := by rw [mul_assoc (φ z), mul_assoc eA]
          _ = φ z * (eA * (eA * eB)) := by rw [hcomm]
          _ = φ z * ((eA * eA) * eB) := by rw [← mul_assoc eA]
          _ = φ z * (eA * eB) := by rw [ha.eq]
          _ = φ z * (star (φ z) * φ z) := by rw [← hz_eq]
          _ = φ z := hze
    have hzb : Semigroup.GreenLLE (φ z) (φ β) :=
      greenLLE_iff_mul_star_mul_eq_of_inv.mpr <| by
        calc φ z * eB
            = (φ z * (star (φ z) * φ z)) * eB := by rw [hze]
          _ = φ z * (eA * eB) * eB := by rw [hz_eq]
          _ = φ z * (eA * (eB * eB)) := by rw [mul_assoc (φ z), mul_assoc eA]
          _ = φ z * (eA * eB) := by rw [hb.eq]
          _ = φ z * (star (φ z) * φ z) := by rw [← hz_eq]
          _ = φ z := hze
    have hzc : φ z * (star (φ γ) * φ γ) = φ z :=
      greenLLE_iff_mul_star_mul_eq_of_inv.mp (hglb z hza hzb)
    have hca' : φ γ * eA = φ γ := greenLLE_iff_mul_star_mul_eq_of_inv.mp hca
    have hcb' : φ γ * eB = φ γ := greenLLE_iff_mul_star_mul_eq_of_inv.mp hcb
    have hcz : (star (φ γ) * φ γ) * (star (φ z) * φ z) = star (φ γ) * φ γ := by
      calc (star (φ γ) * φ γ) * (star (φ z) * φ z)
          = star (φ γ) * (φ γ * (eA * eB)) := by rw [hz_eq, mul_assoc (star (φ γ))]
        _ = star (φ γ) * ((φ γ * eA) * eB) := by rw [mul_assoc (φ γ)]
        _ = star (φ γ) * φ γ := by rw [hca', hcb']
    have hzc' : (star (φ z) * φ z) * (star (φ γ) * φ γ) = star (φ z) * φ z := by
      rw [mul_assoc (star (φ z)), hzc]
    calc star (φ γ) * φ γ
        = (star (φ γ) * φ γ) * (star (φ z) * φ z) := hcz.symm
      _ = (star (φ z) * φ z) * (star (φ γ) * φ γ) :=
          InverseSemigroup.comm_of_idempotent hc (InverseSemigroup.star_mul_self_mem_idempotents _)
      _ = star (φ z) * φ z := hzc'
      _ = eA * eB := hz_eq
  · have hge : φ γ * (star (φ γ) * φ γ) = φ γ :=
      (mul_assoc (φ γ) (star (φ γ)) (φ γ)).symm.trans (InverseSemigroup.mul_star_mul_self (φ γ))
    refine greenLLE_iff_mul_star_mul_eq_of_inv.mpr ?_
    calc φ γ * eA
        = (φ γ * (star (φ γ) * φ γ)) * eA := by rw [hge]
      _ = φ γ * (eA * eB) * eA := by rw [h]
      _ = φ γ * (eA * (eB * eA)) := by rw [mul_assoc (φ γ), mul_assoc eA]
      _ = φ γ * (eA * (eA * eB)) := by rw [hcomm]
      _ = φ γ * ((eA * eA) * eB) := by rw [← mul_assoc eA]
      _ = φ γ * (eA * eB) := by rw [ha.eq]
      _ = φ γ * (star (φ γ) * φ γ) := by rw [← h]
      _ = φ γ := hge
  · have hge : φ γ * (star (φ γ) * φ γ) = φ γ :=
      (mul_assoc (φ γ) (star (φ γ)) (φ γ)).symm.trans (InverseSemigroup.mul_star_mul_self (φ γ))
    refine greenLLE_iff_mul_star_mul_eq_of_inv.mpr ?_
    calc φ γ * eB
        = (φ γ * (star (φ γ) * φ γ)) * eB := by rw [hge]
      _ = φ γ * (eA * eB) * eB := by rw [h]
      _ = φ γ * (eA * (eB * eB)) := by rw [mul_assoc (φ γ), mul_assoc eA]
      _ = φ γ * (eA * eB) := by rw [hb.eq]
      _ = φ γ * (star (φ γ) * φ γ) := by rw [← h]
      _ = φ γ := hge
  · refine greenLLE_iff_mul_star_mul_eq_of_inv.mpr ?_
    rw [h, ← mul_assoc, greenLLE_iff_mul_star_mul_eq_of_inv.mp hxa,
      greenLLE_iff_mul_star_mul_eq_of_inv.mp hxb]

/-- An injective semigroup homomorphism reflects $\mathcal{R}$ into $\mathcal{R}^*$. -/
lemma greenRStar_of_injective_greenR {S : Type u} {Q : Type v}
    [Semigroup S] [Semigroup Q] {φ : S →ₙ* Q} (hinj : Function.Injective φ)
    {a b : S} (h : Semigroup.GreenR (φ a) (φ b)) : Semigroup.GreenRStar a b := by
  let f : WithOne S → WithOne Q := WithOne.recOneCoe 1 fun s ↦ (φ s : WithOne Q)
  have hf_inj : Function.Injective f := fun x y hxy ↦ by
    cases x <;> cases y
    · rfl
    · exact False.elim (WithOne.one_ne_coe hxy)
    · exact False.elim (WithOne.coe_ne_one hxy)
    · exact congrArg WithOne.coe (hinj (WithOne.coe_inj.mp hxy))
  have hf_mul : ∀ (x : WithOne S) (s : S),
      f (x * (s : WithOne S)) = f x * (φ s : WithOne Q) := fun x s ↦
    WithOne.cases_on x (by rw [one_mul]; exact (one_mul _).symm) fun t ↦ by
      rw [← WithOne.coe_mul]
      exact (congrArg _ (map_mul φ t s)).trans (WithOne.coe_mul _ _)
  intro x y
  rw [← hf_inj.eq_iff, ← hf_inj.eq_iff, hf_mul, hf_mul, hf_mul, hf_mul]
  exact h.greenRStar (f x) (f y)

private lemma eq_star_mul_self_mul_of_greenL {Q : Type*} [InverseSemigroup Q] {u v : Q}
    (hL : Semigroup.GreenL u (v * u)) : (star v * v) * u = u := by
  have h1 : star u * u = star u * (star v * v) * u := by
    have h := InverseSemigroup.greenL_iff_star_mul_eq.mp hL
    simpa only [star_mul, mul_assoc] using h
  calc (star v * v) * u
      = (star v * v) * (u * star u * u) := by rw [InverseSemigroup.mul_star_mul_self u]
    _ = ((star v * v) * (u * star u)) * u := by simp only [mul_assoc]
    _ = (u * star u) * (star v * v) * u := by
        rw [InverseSemigroup.comm_of_idempotent
          (InverseSemigroup.star_mul_self_mem_idempotents v)
          (InverseSemigroup.mul_star_self_mem_idempotents u)]
    _ = u * (star u * (star v * v) * u) := by simp only [mul_assoc]
    _ = u * (star u * u) := by rw [← h1]
    _ = u := by rw [← mul_assoc, InverseSemigroup.mul_star_mul_self u]

/-- **Theorem `\label{main}` (Forward implication)**: If `φ : S →ₙ* Q` is an injective straight
left I-order homomorphism into an inverse semigroup `Q`, then the pulled-back relations
`R' a b := Semigroup.GreenR (φ a) (φ b)` and `leL a b := Semigroup.GreenLLE (φ a) (φ b)` satisfy
all conditions of the main characterization theorem. -/
theorem straightLeftIOrderHom_conditions {S : Type u} {Q : Type v}
    [Semigroup S] [InverseSemigroup Q] {φ : S →ₙ* Q}
    (hinj : Function.Injective φ) (hφ : IsStraightLeftIOrderHom φ) :
    (Equivalence (fun a b : S ↦ Semigroup.GreenR (φ a) (φ b)) ∧
      (∀ ⦃a b c : S⦄, Semigroup.GreenR (φ a) (φ b) →
        Semigroup.GreenR (φ (c * a)) (φ (c * b)))) ∧
    (∃ (hRefl : ∀ a : S, Semigroup.GreenLLE (φ a) (φ a))
      (hTrans : ∀ ⦃a b c : S⦄,
        Semigroup.GreenLLE (φ a) (φ b) → Semigroup.GreenLLE (φ b) (φ c) →
        Semigroup.GreenLLE (φ a) (φ c)),
      (∀ x y : PreorderQuot
          (fun a b : S ↦ Semigroup.GreenLLE (φ a) (φ b)) hRefl hTrans,
        ∃ z, IsGLB ({x, y} : Set (PreorderQuot
          (fun a b : S ↦ Semigroup.GreenLLE (φ a) (φ b)) hRefl hTrans)) z) ∧
      (∀ α β : S, ∃ γ δ : S,
        Semigroup.GreenR (φ γ) (φ δ) ∧ Semigroup.GreenR (φ δ) (φ (δ * β)) ∧
          δ * β = γ * α ∧
          IsGLB ({(preorderQuotMk
              (fun a b : S ↦ Semigroup.GreenLLE (φ a) (φ b)) hRefl hTrans α),
            (preorderQuotMk
              (fun a b : S ↦ Semigroup.GreenLLE (φ a) (φ b)) hRefl hTrans β)} :
            Set (PreorderQuot
              (fun a b : S ↦ Semigroup.GreenLLE (φ a) (φ b)) hRefl hTrans))
            (preorderQuotMk
              (fun a b : S ↦ Semigroup.GreenLLE (φ a) (φ b)) hRefl hTrans (γ * α))) ∧
      (∀ α β γ δ : S,
        IsGLB ({(preorderQuotMk
            (fun a b : S ↦ Semigroup.GreenLLE (φ a) (φ b)) hRefl hTrans α),
          (preorderQuotMk
            (fun a b : S ↦ Semigroup.GreenLLE (φ a) (φ b)) hRefl hTrans β)} :
          Set (PreorderQuot
            (fun a b : S ↦ Semigroup.GreenLLE (φ a) (φ b)) hRefl hTrans))
          (preorderQuotMk
            (fun a b : S ↦ Semigroup.GreenLLE (φ a) (φ b)) hRefl hTrans γ) →
        IsGLB ({(preorderQuotMk
            (fun a b : S ↦ Semigroup.GreenLLE (φ a) (φ b)) hRefl hTrans (α * δ)),
          (preorderQuotMk
            (fun a b : S ↦ Semigroup.GreenLLE (φ a) (φ b)) hRefl hTrans (β * δ))} :
          Set (PreorderQuot
            (fun a b : S ↦ Semigroup.GreenLLE (φ a) (φ b)) hRefl hTrans))
          (preorderQuotMk
            (fun a b : S ↦ Semigroup.GreenLLE (φ a) (φ b)) hRefl hTrans (γ * δ))) ∧
      (∀ α β : S, Semigroup.GreenLLE (φ (α * β)) (φ β)) ∧
      (∀ ⦃α β : S⦄, Semigroup.GreenR (φ α) (φ β) → Semigroup.GreenRStar α β) ∧
      (∀ α β γ δ : S,
        Semigroup.GreenR (φ γ) (φ (γ * α)) →
        (Semigroup.GreenLLE (φ (γ * α)) (φ α) ∧ Semigroup.GreenLLE (φ α) (φ (γ * α))) →
        Semigroup.GreenR (φ δ) (φ (δ * β)) →
        (Semigroup.GreenLLE (φ (δ * β)) (φ β) ∧ Semigroup.GreenLLE (φ β) (φ (δ * β))) →
        ((Semigroup.GreenLLE (φ γ) (φ δ) ∧ Semigroup.GreenLLE (φ δ) (φ γ)) ↔
          Semigroup.GreenR (φ α) (φ β))) ∧
      (∀ α β γ : S,
        (Semigroup.GreenLLE (φ α) (φ β) ∧ Semigroup.GreenLLE (φ β) (φ α)) →
        (Semigroup.GreenLLE (φ β) (φ (γ * α)) ∧ Semigroup.GreenLLE (φ (γ * α)) (φ β)) →
        γ * α = γ * β → α = β)) := by
  refine ⟨⟨⟨fun a ↦ Semigroup.GreenR.refl (φ a), fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩,
    fun a b c hab ↦ ?_⟩, ?_⟩
  · rw [map_mul, map_mul]
    exact hab.mul_left (φ c)
  · refine ⟨fun a ↦ Semigroup.GreenLLE.refl (φ a), fun _ _ _ h1 h2 ↦ h1.trans h2,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y
      obtain ⟨a, rfl⟩ := preorderQuotMk_surjective _ _ _ x
      obtain ⟨b, rfl⟩ := preorderQuotMk_surjective _ _ _ y
      obtain ⟨z, hLz⟩ := (intersectLClass_hom (isLeftIOrderHom_of_isStraight hφ)).mp hφ
        ((star (φ a) * φ a) * (star (φ b) * φ b))
      refine ⟨preorderQuotMk _ _ _ z,
        (isGLB_preorderQuotMk_greenLLE_iff hφ).mpr ?_⟩
      have hab : IsIdempotentElem ((star (φ a) * φ a) * (star (φ b) * φ b)) :=
        InverseSemigroup.mul_mem_idempotents
          (InverseSemigroup.star_mul_self_mem_idempotents (φ a))
          (InverseSemigroup.star_mul_self_mem_idempotents (φ b))
      rw [InverseSemigroup.greenL_iff_star_mul_eq.mp hLz,
        InverseSemigroup.star_eq_self_of_mem_idempotents hab,
        InverseSemigroup.mem_idempotents_iff.mp hab]
    · intro α β
      obtain ⟨γ, δ, hR, heq⟩ := hφ (φ α * star (φ β))
      obtain ⟨hprod, hRδ, hmeet⟩ := (ore_iff hR).mp heq
      refine ⟨γ, δ, hR, ?_, hinj (by rw [map_mul, map_mul, hprod]), ?_⟩
      · rwa [map_mul]
      · rw [isGLB_preorderQuotMk_greenLLE_iff hφ, map_mul]
        exact greenLMk_inf_eq_iff.mp hmeet
    · intro α β γ δ hglb
      rw [isGLB_preorderQuotMk_greenLLE_iff hφ] at hglb ⊢
      let eA := star (φ α) * φ α
      let eB := star (φ β) * φ β
      change star (φ γ) * φ γ = eA * eB at hglb
      simp only [map_mul]
      calc star (φ γ * φ δ) * (φ γ * φ δ)
          = star (φ δ) * (star (φ γ) * φ γ) * φ δ := by simp only [star_mul, mul_assoc]
        _ = star (φ δ) * (eA * eB) * φ δ := by rw [hglb]
        _ = (star (φ δ) * eA) * (eB * φ δ) := by
            rw [← mul_assoc (star (φ δ)), mul_assoc (star (φ δ) * eA)]
        _ = (star (φ δ) * eA) * (eB * (φ δ * star (φ δ) * φ δ)) := by
            nth_rw 2 [← InverseSemigroup.mul_star_mul_self (φ δ)]
        _ = (star (φ δ) * eA) * ((eB * (φ δ * star (φ δ))) * φ δ) := by
            rw [mul_assoc eB (φ δ * star (φ δ)) (φ δ)]
        _ = (star (φ δ) * eA) * (((φ δ * star (φ δ)) * eB) * φ δ) := by
            rw [InverseSemigroup.comm_of_idempotent
              (InverseSemigroup.star_mul_self_mem_idempotents (φ β))
              (InverseSemigroup.mul_star_self_mem_idempotents (φ δ))]
        _ = (star (φ α * φ δ) * (φ α * φ δ)) * (star (φ β * φ δ) * (φ β * φ δ)) := by
            simp only [eA, eB, star_mul, mul_assoc]
    · intro α β
      rw [map_mul]
      exact Semigroup.greenLLE_mul_left (φ α) (φ β)
    · intro α β hab
      exact greenRStar_of_injective_greenR hinj hab
    · intro α β γ δ h1 h2 h3 h4
      rw [map_mul] at h1 h2 h3 h4
      have hRγ : Semigroup.GreenR (star (φ γ)) (φ α) :=
        (greenR_star_iff_greenR_mul_and_greenL (φ γ) (φ α)).mpr ⟨h1, Semigroup.greenL_iff.mpr h2⟩
      have hRδ : Semigroup.GreenR (star (φ δ)) (φ β) :=
        (greenR_star_iff_greenR_mul_and_greenL (φ δ) (φ β)).mpr ⟨h3, Semigroup.greenL_iff.mpr h4⟩
      rw [← Semigroup.greenL_iff, InverseSemigroup.greenL_iff_star_mul_eq]
      have hstar_eq : Semigroup.GreenR (star (φ γ)) (star (φ δ)) ↔
          star (φ γ) * φ γ = star (φ δ) * φ δ := by
        rw [InverseSemigroup.greenR_iff_mul_star_eq, star_star, star_star]
      rw [← hstar_eq]
      exact ⟨fun h ↦ hRγ.symm.trans (h.trans hRδ), fun h ↦ hRγ.trans (h.trans hRδ.symm)⟩
    · intro α β γ h1 h2 h3
      have hLα : Semigroup.GreenL (φ α) (φ γ * φ α) := by
        rw [← map_mul]
        exact (Semigroup.greenL_iff.mpr h1).trans (Semigroup.greenL_iff.mpr h2)
      have hLβ : Semigroup.GreenL (φ β) (φ γ * φ β) := by
        rw [← map_mul, ← h3]
        exact Semigroup.greenL_iff.mpr h2
      have hα_eq : φ α = (star (φ γ) * φ γ) * φ α := (eq_star_mul_self_mul_of_greenL hLα).symm
      have hβ_eq : φ β = (star (φ γ) * φ γ) * φ β := (eq_star_mul_self_mul_of_greenL hLβ).symm
      have hφ_eq : φ α = φ β := by
        calc φ α = (star (φ γ) * φ γ) * φ α := hα_eq
          _ = star (φ γ) * (φ γ * φ α) := mul_assoc _ _ _
          _ = star (φ γ) * (φ γ * φ β) := by rw [← map_mul, h3, map_mul]
          _ = (star (φ γ) * φ γ) * φ β := (mul_assoc _ _ _).symm
          _ = φ β := hβ_eq.symm
      exact hinj hφ_eq

private theorem straightLeftIOrderHom_conditions_of_iff {S : Type u} {Q : Type v}
    [Semigroup S] [InverseSemigroup Q] {φ : S →ₙ* Q}
    (hinj : Function.Injective φ) (hφ : IsStraightLeftIOrderHom φ)
    (R' leL : S → S → Prop)
    (hR : ∀ a b : S, Semigroup.GreenR (φ a) (φ b) ↔ R' a b)
    (hL : ∀ a b : S, Semigroup.GreenLLE (φ a) (φ b) ↔ leL a b) :
    (Equivalence R' ∧ (∀ ⦃a b c : S⦄, R' a b → R' (c * a) (c * b))) ∧
    (∃ (hRefl : ∀ a : S, leL a a) (hTrans : ∀ ⦃a b c : S⦄, leL a b → leL b c → leL a c),
      (∀ x y : PreorderQuot leL hRefl hTrans,
        ∃ z, IsGLB ({x, y} : Set (PreorderQuot leL hRefl hTrans)) z) ∧
      (∀ α β : S, ∃ γ δ : S,
        R' γ δ ∧ R' δ (δ * β) ∧ δ * β = γ * α ∧
          IsGLB ({preorderQuotMk leL hRefl hTrans α,
            preorderQuotMk leL hRefl hTrans β} :
            Set (PreorderQuot leL hRefl hTrans))
            (preorderQuotMk leL hRefl hTrans (γ * α))) ∧
      (∀ α β γ δ : S,
        IsGLB ({preorderQuotMk leL hRefl hTrans α,
          preorderQuotMk leL hRefl hTrans β} :
          Set (PreorderQuot leL hRefl hTrans))
          (preorderQuotMk leL hRefl hTrans γ) →
        IsGLB ({preorderQuotMk leL hRefl hTrans (α * δ),
          preorderQuotMk leL hRefl hTrans (β * δ)} :
          Set (PreorderQuot leL hRefl hTrans))
          (preorderQuotMk leL hRefl hTrans (γ * δ))) ∧
      (∀ α β : S, leL (α * β) β) ∧
      (∀ ⦃α β : S⦄, R' α β → Semigroup.GreenRStar α β) ∧
      (∀ α β γ δ : S,
        R' γ (γ * α) → (leL (γ * α) α ∧ leL α (γ * α)) →
        R' δ (δ * β) → (leL (δ * β) β ∧ leL β (δ * β)) →
        ((leL γ δ ∧ leL δ γ) ↔ R' α β)) ∧
      (∀ α β γ : S,
        (leL α β ∧ leL β α) → (leL β (γ * α) ∧ leL (γ * α) β) →
        γ * α = γ * β → α = β)) := by
  obtain rfl : R' = fun a b : S ↦ Semigroup.GreenR (φ a) (φ b) :=
    funext fun a ↦ funext fun b ↦ propext (hR a b).symm
  obtain rfl : leL = fun a b : S ↦ Semigroup.GreenLLE (φ a) (φ b) :=
    funext fun a ↦ funext fun b ↦ propext (hL a b).symm
  exact straightLeftIOrderHom_conditions hinj hφ

/-- **Theorem `\label{main}`**: Necessary and sufficient conditions for a semigroup `S` with
relations `R'` and `leL` to admit a semigroup of straight left I-quotients `Q` realizing `R'` and
`leL` as the restrictions of $\mathcal{R}^Q$ and $\le_{\mathcal{L}^Q}$. -/
theorem exists_straightLeftIQuotients_iff {S : Type u} [Semigroup S]
    (R' leL : S → S → Prop) :
    (∃ (Q : Type u) (_ : InverseSemigroup Q) (φ : S →ₙ* Q),
      Function.Injective φ ∧ IsStraightLeftIOrderHom φ ∧
      (∀ a b : S, Semigroup.GreenR (φ a) (φ b) ↔ R' a b) ∧
      (∀ a b : S, Semigroup.GreenLLE (φ a) (φ b) ↔ leL a b)) ↔
    (Equivalence R' ∧ (∀ ⦃a b c : S⦄, R' a b → R' (c * a) (c * b))) ∧
    (∃ (hRefl : ∀ a : S, leL a a) (hTrans : ∀ ⦃a b c : S⦄, leL a b → leL b c → leL a c),
      (∀ x y : PreorderQuot leL hRefl hTrans,
        ∃ z, IsGLB ({x, y} : Set (PreorderQuot leL hRefl hTrans)) z) ∧
      (∀ α β : S, ∃ γ δ : S,
        R' γ δ ∧ R' δ (δ * β) ∧ δ * β = γ * α ∧
          IsGLB ({preorderQuotMk leL hRefl hTrans α,
            preorderQuotMk leL hRefl hTrans β} :
            Set (PreorderQuot leL hRefl hTrans))
            (preorderQuotMk leL hRefl hTrans (γ * α))) ∧
      (∀ α β γ δ : S,
        IsGLB ({preorderQuotMk leL hRefl hTrans α,
          preorderQuotMk leL hRefl hTrans β} :
          Set (PreorderQuot leL hRefl hTrans))
          (preorderQuotMk leL hRefl hTrans γ) →
        IsGLB ({preorderQuotMk leL hRefl hTrans (α * δ),
          preorderQuotMk leL hRefl hTrans (β * δ)} :
          Set (PreorderQuot leL hRefl hTrans))
          (preorderQuotMk leL hRefl hTrans (γ * δ))) ∧
      (∀ α β : S, leL (α * β) β) ∧
      (∀ ⦃α β : S⦄, R' α β → Semigroup.GreenRStar α β) ∧
      (∀ α β γ δ : S,
        R' γ (γ * α) → (leL (γ * α) α ∧ leL α (γ * α)) →
        R' δ (δ * β) → (leL (δ * β) β ∧ leL β (δ * β)) →
        ((leL γ δ ∧ leL δ γ) ↔ R' α β)) ∧
      (∀ α β γ : S,
        (leL α β ∧ leL β α) → (leL β (γ * α) ∧ leL (γ * α) β) →
        γ * α = γ * β → α = β)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨Q, _, φ, hinj, hφ, hR, hL⟩
    exact straightLeftIOrderHom_conditions_of_iff hinj hφ R' leL hR hL
  · rintro ⟨⟨hR_equiv, hR_compat⟩,
      ⟨hRefl, hTrans, hMeet, hm1, hm2, hm3, hm4, hm5, hm6⟩⟩
    let ctx : StraightLeftIOrderContext S :=
      { R' := R'
        leL := leL
        R'_equiv := hR_equiv
        R'_left_compat := hR_compat
        leL_refl := hRefl
        leL_trans := hTrans
        meet_exists := hMeet
        m1 := hm1
        m2 := hm2
        m3 := hm3
        m4 := hm4
        m5 := hm5
        m6 := hm6 }
    exact ⟨ctx.QuotP, ctx.instInverseSemigroupQuotP, ctx.phiHom,
      ctx.phiHom_injective, ctx.phiHom_isStraightLeftIOrderHom,
      fun _ _ ↦ ctx.phiHom_greenR_iff, fun _ _ ↦ ctx.phiHom_greenLLE_iff⟩

end MainTheorem

/-! ### 3. Non-Degenerate Intended-Domain Witness on the Upper Bicyclic Subsemigroup -/

section NonDegenerateWitness

/-- The upper-triangular subsemigroup $\{(m, n) \in \mathcal{B} \mid m \le n\}$ of the bicyclic
monoid $\mathcal{B}$. -/
def bicyclicUpperSubsemigroup : Subsemigroup Semigroup.BicyclicMonoid where
  carrier := {x : Semigroup.BicyclicMonoid | x.left ≤ x.right}
  mul_mem' {a b} ha hb := by
    have ha' : a.left ≤ a.right := ha
    have hb' : b.left ≤ b.right := hb
    have h1 : min a.right b.left ≤ a.right := min_le_left _ _
    change a.left + b.left - min a.right b.left ≤ a.right + b.right - min a.right b.left
    omega

lemma bicyclicUpperSubsemigroup_def :
    (bicyclicUpperSubsemigroup : Set Semigroup.BicyclicMonoid) =
      {x : Semigroup.BicyclicMonoid | x.left ≤ x.right} := rfl

@[simp, grind =]
theorem mem_bicyclicUpperSubsemigroup_iff {x : Semigroup.BicyclicMonoid} :
    x ∈ bicyclicUpperSubsemigroup ↔ x.left ≤ x.right := Iff.rfl

/-- `bicyclicUpperSubsemigroup` is nontrivial. -/
instance instNontrivialBicyclicUpperSubsemigroup : Nontrivial bicyclicUpperSubsemigroup :=
  ⟨⟨⟨1, by simp⟩, ⟨Semigroup.BicyclicMonoid.p, by simp⟩, fun h ↦ by
    have hr := congrArg (fun x : bicyclicUpperSubsemigroup ↦ x.1.right) h
    simp at hr⟩⟩

/-- `bicyclicUpperSubsemigroup` is non-commutative: $(0, 1)(1, 1) \ne (1, 1)(0, 1)$. -/
theorem bicyclicUpperSubsemigroup_not_comm :
    ¬ ∀ a b : bicyclicUpperSubsemigroup, a * b = b * a := by
  intro hcomm
  have h := congrArg (fun x : bicyclicUpperSubsemigroup ↦ x.1.left)
    (hcomm ⟨Semigroup.BicyclicMonoid.p, by simp⟩ ⟨Semigroup.BicyclicMonoid.idem 1, by simp⟩)
  change (Semigroup.BicyclicMonoid.p * Semigroup.BicyclicMonoid.idem 1).left =
    (Semigroup.BicyclicMonoid.idem 1 * Semigroup.BicyclicMonoid.p).left at h
  simp only [Semigroup.BicyclicMonoid.mul_left, Semigroup.BicyclicMonoid.p_left,
    Semigroup.BicyclicMonoid.p_right, Semigroup.BicyclicMonoid.idem_left,
    Semigroup.BicyclicMonoid.idem_right] at h
  omega

/-- `bicyclicUpperSubsemigroup` is not von Neumann regular: $(0, 1)$ has no inverse in the
subsemigroup. -/
theorem bicyclicUpperSubsemigroup_not_isRegular :
    ¬ Semigroup.IsRegular bicyclicUpperSubsemigroup := by
  intro hReg
  obtain ⟨x, hx⟩ := hReg ⟨Semigroup.BicyclicMonoid.p, by simp⟩
  have hx_le : x.1.left ≤ x.1.right := x.2
  have hr := congrArg (fun y : bicyclicUpperSubsemigroup ↦ y.1.right) hx
  change ((Semigroup.BicyclicMonoid.p * x.1) * Semigroup.BicyclicMonoid.p).right =
    Semigroup.BicyclicMonoid.p.right at hr
  simp only [Semigroup.BicyclicMonoid.mul_right, Semigroup.BicyclicMonoid.p_left,
    Semigroup.BicyclicMonoid.p_right] at hr
  omega

/-- `bicyclicUpperSubsemigroup` is a straight left I-order in `Semigroup.BicyclicMonoid`. -/
theorem bicyclicUpperSubsemigroup_isStraightLeftIOrder :
    IsStraightLeftIOrder bicyclicUpperSubsemigroup := by
  intro x
  refine ⟨⟨0, x.left⟩, Nat.zero_le x.left, ⟨0, x.right⟩, Nat.zero_le x.right,
    Semigroup.BicyclicMonoid.greenR_iff.mpr rfl,
    Semigroup.BicyclicMonoid.eq_star_rightUnit_mul_rightUnit x⟩

private lemma bicyclic_greenLLE_iff {x y : Semigroup.BicyclicMonoid} :
    Semigroup.GreenLLE x y ↔ y.right ≤ x.right := by
  rw [Semigroup.greenLLE_monoid_iff]
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun h ↦ ⟨⟨x.left, y.left + (x.right - y.right)⟩, ?_⟩⟩
  · have hr := congrArg Semigroup.BicyclicMonoid.right hu
    simp only [Semigroup.BicyclicMonoid.mul_right] at hr
    omega
  · ext <;> simp only [Semigroup.BicyclicMonoid.mul_left,
      Semigroup.BicyclicMonoid.mul_right] <;> omega

/-- Explicit `StraightLeftIOrderContext` instance on `bicyclicUpperSubsemigroup`. -/
def bicyclicUpperContext : StraightLeftIOrderContext bicyclicUpperSubsemigroup where
  R' a b := a.1.left = b.1.left
  leL a b := b.1.right ≤ a.1.right
  R'_equiv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩
  R'_left_compat {a b c} hab := by
    change (c.1 * a.1).left = (c.1 * b.1).left
    simp only [Semigroup.BicyclicMonoid.mul_left]
    omega
  leL_refl _ := le_rfl
  leL_trans _ _ _ h1 h2 := le_trans h2 h1
  meet_exists x y := by
    obtain ⟨a, rfl⟩ := preorderQuotMk_surjective _ _ _ x
    obtain ⟨b, rfl⟩ := preorderQuotMk_surjective _ _ _ y
    refine ⟨preorderQuotMk _ _ _
      ⟨⟨0, max a.1.right b.1.right⟩, Nat.zero_le _⟩, ?_⟩
    rw [isGLB_preorderQuotMk_iff]
    exact ⟨le_max_left _ _, le_max_right _ _, fun w hwa hwb ↦ max_le hwa hwb⟩
  m1 α β := by
    have hα : α.1.left ≤ α.1.right := α.2
    have hβ : β.1.left ≤ β.1.right := β.2
    let M := max α.1.right β.1.right
    refine ⟨⟨⟨0, M + α.1.left - α.1.right⟩, Nat.zero_le _⟩,
      ⟨⟨0, M + β.1.left - β.1.right⟩, Nat.zero_le _⟩, rfl, ?_, ?_, ?_⟩
    · change 0 = (⟨0, M + β.1.left - β.1.right⟩ * β.1).left
      simp only [Semigroup.BicyclicMonoid.mul_left]
      omega
    · apply Subtype.ext
      ext <;> simp only [MulMemClass.coe_mul, Semigroup.BicyclicMonoid.mul_left,
        Semigroup.BicyclicMonoid.mul_right] <;> omega
    · rw [isGLB_preorderQuotMk_iff]
      simp only [MulMemClass.coe_mul, Semigroup.BicyclicMonoid.mul_right]
      exact ⟨by omega, by omega, fun w hwa hwb ↦ by omega⟩
  m2 α β γ δ hglb := by
    rw [isGLB_preorderQuotMk_iff] at hglb ⊢
    have hγ_le : γ.1.right ≤ max α.1.right β.1.right :=
      hglb.2.2 ⟨⟨0, max α.1.right β.1.right⟩, Nat.zero_le _⟩
        (le_max_left _ _) (le_max_right _ _)
    have hγ_eq : γ.1.right = max α.1.right β.1.right :=
      le_antisymm hγ_le (max_le hglb.1 hglb.2.1)
    simp only [MulMemClass.coe_mul, Semigroup.BicyclicMonoid.mul_right, hγ_eq]
    refine ⟨by omega, by omega, fun w hwa hwb ↦ by omega⟩
  m3 α β := by
    change β.1.right ≤ (α.1 * β.1).right
    simp only [Semigroup.BicyclicMonoid.mul_right]
    omega
  m4 {α β} hab :=
    greenRStar_of_injective_greenR (φ := MulMemClass.subtype bicyclicUpperSubsemigroup)
      Subtype.coe_injective (Semigroup.BicyclicMonoid.greenR_iff.mpr hab)
  m5 α β γ δ h1 h2 h3 h4 := by
    have hα : α.1.left ≤ α.1.right := α.2
    have hβ : β.1.left ≤ β.1.right := β.2
    have hγ : γ.1.left ≤ γ.1.right := γ.2
    have hδ : δ.1.left ≤ δ.1.right := δ.2
    change γ.1.left = (γ.1 * α.1).left at h1
    change α.1.right ≤ (γ.1 * α.1).right ∧ (γ.1 * α.1).right ≤ α.1.right at h2
    change δ.1.left = (δ.1 * β.1).left at h3
    change β.1.right ≤ (δ.1 * β.1).right ∧ (δ.1 * β.1).right ≤ β.1.right at h4
    change (δ.1.right ≤ γ.1.right ∧ γ.1.right ≤ δ.1.right) ↔ α.1.left = β.1.left
    simp only [Semigroup.BicyclicMonoid.mul_left, Semigroup.BicyclicMonoid.mul_right]
      at h1 h2 h3 h4
    omega
  m6 α β γ h1 h2 h3 := by
    have hα : α.1.left ≤ α.1.right := α.2
    have hβ : β.1.left ≤ β.1.right := β.2
    have hγ : γ.1.left ≤ γ.1.right := γ.2
    change β.1.right ≤ α.1.right ∧ α.1.right ≤ β.1.right at h1
    change (γ.1 * α.1).right ≤ β.1.right ∧ β.1.right ≤ (γ.1 * α.1).right at h2
    have hl := congrArg (fun x : bicyclicUpperSubsemigroup ↦ x.1.left) h3
    have hr := congrArg (fun x : bicyclicUpperSubsemigroup ↦ x.1.right) h3
    change (γ.1 * α.1).left = (γ.1 * β.1).left at hl
    change (γ.1 * α.1).right = (γ.1 * β.1).right at hr
    simp only [Semigroup.BicyclicMonoid.mul_left, Semigroup.BicyclicMonoid.mul_right]
      at h2 hl hr
    apply Subtype.ext
    ext <;> omega

/-- `bicyclicUpperSubsemigroup` satisfies both sides of `exists_straightLeftIQuotients_iff`
with `bicyclicUpperContext.R'` and `bicyclicUpperContext.leL`. -/
theorem bicyclicUpperSubsemigroup_satisfies_main :
    (∃ (Q : Type) (_ : InverseSemigroup Q) (φ : bicyclicUpperSubsemigroup →ₙ* Q),
      Function.Injective φ ∧ IsStraightLeftIOrderHom φ ∧
      (∀ a b : bicyclicUpperSubsemigroup,
        Semigroup.GreenR (φ a) (φ b) ↔ bicyclicUpperContext.R' a b) ∧
      (∀ a b : bicyclicUpperSubsemigroup,
        Semigroup.GreenLLE (φ a) (φ b) ↔ bicyclicUpperContext.leL a b)) ∧
    ((Equivalence bicyclicUpperContext.R' ∧
      (∀ ⦃a b c : bicyclicUpperSubsemigroup⦄,
        bicyclicUpperContext.R' a b →
        bicyclicUpperContext.R' (c * a) (c * b))) ∧
    (∃ (hRefl : ∀ a : bicyclicUpperSubsemigroup, bicyclicUpperContext.leL a a)
      (hTrans : ∀ ⦃a b c : bicyclicUpperSubsemigroup⦄,
        bicyclicUpperContext.leL a b → bicyclicUpperContext.leL b c →
        bicyclicUpperContext.leL a c),
      (∀ x y : PreorderQuot bicyclicUpperContext.leL hRefl hTrans,
        ∃ z, IsGLB ({x, y} : Set (PreorderQuot
          bicyclicUpperContext.leL hRefl hTrans)) z) ∧
      (∀ α β : bicyclicUpperSubsemigroup, ∃ γ δ : bicyclicUpperSubsemigroup,
        bicyclicUpperContext.R' γ δ ∧ bicyclicUpperContext.R' δ (δ * β) ∧
          δ * β = γ * α ∧
          IsGLB ({preorderQuotMk bicyclicUpperContext.leL hRefl hTrans α,
            preorderQuotMk bicyclicUpperContext.leL hRefl hTrans β} :
            Set (PreorderQuot bicyclicUpperContext.leL hRefl hTrans))
            (preorderQuotMk bicyclicUpperContext.leL hRefl hTrans (γ * α))) ∧
      (∀ α β γ δ : bicyclicUpperSubsemigroup,
        IsGLB ({preorderQuotMk bicyclicUpperContext.leL hRefl hTrans α,
          preorderQuotMk bicyclicUpperContext.leL hRefl hTrans β} :
          Set (PreorderQuot bicyclicUpperContext.leL hRefl hTrans))
          (preorderQuotMk bicyclicUpperContext.leL hRefl hTrans γ) →
        IsGLB ({preorderQuotMk bicyclicUpperContext.leL hRefl hTrans (α * δ),
          preorderQuotMk bicyclicUpperContext.leL hRefl hTrans (β * δ)} :
          Set (PreorderQuot bicyclicUpperContext.leL hRefl hTrans))
          (preorderQuotMk bicyclicUpperContext.leL hRefl hTrans (γ * δ))) ∧
      (∀ α β : bicyclicUpperSubsemigroup, bicyclicUpperContext.leL (α * β) β) ∧
      (∀ ⦃α β : bicyclicUpperSubsemigroup⦄,
        bicyclicUpperContext.R' α β → Semigroup.GreenRStar α β) ∧
      (∀ α β γ δ : bicyclicUpperSubsemigroup,
        bicyclicUpperContext.R' γ (γ * α) →
        (bicyclicUpperContext.leL (γ * α) α ∧ bicyclicUpperContext.leL α (γ * α)) →
        bicyclicUpperContext.R' δ (δ * β) →
        (bicyclicUpperContext.leL (δ * β) β ∧ bicyclicUpperContext.leL β (δ * β)) →
        ((bicyclicUpperContext.leL γ δ ∧ bicyclicUpperContext.leL δ γ) ↔
          bicyclicUpperContext.R' α β)) ∧
      (∀ α β γ : bicyclicUpperSubsemigroup,
        (bicyclicUpperContext.leL α β ∧ bicyclicUpperContext.leL β α) →
        (bicyclicUpperContext.leL β (γ * α) ∧ bicyclicUpperContext.leL (γ * α) β) →
        γ * α = γ * β → α = β))) := by
  have hLHS : ∃ (Q : Type) (_ : InverseSemigroup Q) (φ : bicyclicUpperSubsemigroup →ₙ* Q),
      Function.Injective φ ∧ IsStraightLeftIOrderHom φ ∧
      (∀ a b : bicyclicUpperSubsemigroup,
        Semigroup.GreenR (φ a) (φ b) ↔ bicyclicUpperContext.R' a b) ∧
      (∀ a b : bicyclicUpperSubsemigroup,
        Semigroup.GreenLLE (φ a) (φ b) ↔ bicyclicUpperContext.leL a b) := by
    refine ⟨Semigroup.BicyclicMonoid, inferInstance,
      MulMemClass.subtype bicyclicUpperSubsemigroup, Subtype.coe_injective,
      (isStraightLeftIOrderHom_iff_srange
        (MulMemClass.subtype bicyclicUpperSubsemigroup)).mpr ?_,
      fun _ _ ↦ Semigroup.BicyclicMonoid.greenR_iff,
      fun _ _ ↦ bicyclic_greenLLE_iff⟩
    intro x
    obtain ⟨a, ha, b, hb, hab, rfl⟩ := bicyclicUpperSubsemigroup_isStraightLeftIOrder x
    exact ⟨a, ⟨⟨a, ha⟩, rfl⟩, b, ⟨⟨b, hb⟩, rfl⟩, hab, rfl⟩
  exact ⟨hLHS,
    ⟨⟨bicyclicUpperContext.R'_equiv, bicyclicUpperContext.R'_left_compat⟩,
      ⟨bicyclicUpperContext.leL_refl, bicyclicUpperContext.leL_trans,
        bicyclicUpperContext.meet_exists, bicyclicUpperContext.m1, bicyclicUpperContext.m2,
        bicyclicUpperContext.m3, bicyclicUpperContext.m4, bicyclicUpperContext.m5,
        bicyclicUpperContext.m6⟩⟩⟩

end NonDegenerateWitness

end Papers.arxiv_2205_01405
