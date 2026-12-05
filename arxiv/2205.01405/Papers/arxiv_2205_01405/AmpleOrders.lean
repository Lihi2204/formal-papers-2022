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

public import Papers.arxiv_2205_01405.MainCharacterization

/-!
# Right Ample and Two-Sided Ample Straight Left I-Orders

Formalization of Section 4 of Victoria Gould and Georgia Schneider,
*"Semigroups of straight left inverse quotients"* (`arXiv:2205.01405`), proved under standard Lean
axioms:

- **Preliminary idempotent and right ample lemmas** (Lemmas `\label{leqsame}`, and
  `\label{ampleL*}`):
  `idempotent_greenLLE_iff_greenLStarLE`, `idempotent_greenL_iff_greenLStar`,
  `idempotentGreenLStarPoset_semilatticeInf_spec`, `rightAmple_starOp_properties`,
  `isStarUnaryHom_iff_greenL_iff_greenLStar`, and
  `subsemigroup_isStarUnary_iff_greenL_iff_greenLStar`.
- **Meet structure in right ample unary embeddings** (Lemma `\label{Right ample meet}`):
  `rightAmple_greenLLE_iff`, `rightAmple_greenLMk_inf_eq_iff`, and
  `rightAmple_greenLMk_inf_mul_eq_iff`.
- **Characterization of right ample straight left I-orders** (Theorem `\label{rightample}`):
  `exists_unary_straightLeftIQuotients_iff`.
- **Two-sided ample left I-orders** (Ghroda–Gould Lemma 2.4, dual of Lemma `\label{ampleL*}`, and
  Corollary `\label{twosidedample}`): `isStraightLeftIOrderHom_of_biunary_isLeftIOrderHom`,
  `isPlusUnaryHom_iff_greenR_iff_greenRStar`, and `exists_biunary_leftIQuotients_iff`.
- **Non-degenerate intended-domain witness**: `bicyclicUpperSubsemigroup_isAmple`, explicit
  evaluations `bicyclicUpperSubsemigroup_plus_eq` and `bicyclicUpperSubsemigroup_starOp_eq`, and
  `bicyclicUpperSubsemigroup_satisfies_ample_theorems`.
-/

@[expose] public section

universe u

namespace Papers.arxiv_2205_01405

/-! ### 1. Preliminary Idempotent and Right Ample Lemmas (`\label{leqsame}`–`\label{ampleL*}`) -/

section PreliminaryLemmas

/-- **Lemma `\label{leqsame}`**: On idempotents $e, f \in E(S)$ of a semigroup $S$,
$e \le_{\mathcal{L}} f$ if and only if $e \le_{\mathcal{L}^*} f$. -/
theorem idempotent_greenLLE_iff_greenLStarLE {S : Type*} [Semigroup S] {e f : S}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f) :
    Semigroup.GreenLLE e f ↔ GreenLStarLE e f := by
  refine ⟨greenLStarLE_of_greenLLE, fun h ↦ ?_⟩
  have h1 := h 1 (f : WithOne S) (by rw [mul_one, ← WithOne.coe_mul, hf.eq])
  rw [mul_one, ← WithOne.coe_mul] at h1
  have hef : e * f = e := (WithOne.coe_inj.mp h1).symm
  exact ⟨(e : WithOne S), by rw [← WithOne.coe_mul, ← he.eq, mul_assoc, hef]⟩

/-- Symmetric form of Lemma `\label{leqsame}`: on idempotents $e, f \in E(S)$,
$e \mathrel{\mathcal{L}} f$ if and only if $e \mathrel{\mathcal{L}^*} f$. -/
theorem idempotent_greenL_iff_greenLStar {S : Type*} [Semigroup S] {e f : S}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f) :
    Semigroup.GreenL e f ↔ GreenLStar e f :=
  greenL_iff_greenLStar_of_isIdempotentElem he hf

/-- **Lemma `\label{wedgestar}`**: In a semigroup $S$ with commuting idempotents, the
$\mathcal{L}^*$-classes of idempotents form a meet semilattice with
$L^*_e \wedge L^*_f = L^*_{e f}$ for all $e, f \in E(S)$. -/
theorem idempotentGreenLStarPoset_semilatticeInf_spec {S : Type*} [Semigroup S]
    (hComm : ∀ ⦃e f : S⦄, IsIdempotentElem e → IsIdempotentElem f → e * f = f * e)
    {e f : S} (he : IsIdempotentElem e) (hf : IsIdempotentElem f) :
    ∃ hef : IsIdempotentElem (e * f),
      @Min.min (IdempotentGreenLStarPoset S)
        (IdempotentGreenLStarPoset.semilatticeInf hComm).toMin
        ⟨greenLStarMk e, ⟨e, he, rfl⟩⟩
        ⟨greenLStarMk f, ⟨f, hf, rfl⟩⟩ =
      ⟨greenLStarMk (e * f), ⟨e * f, hef, rfl⟩⟩ := by
  have hef : IsIdempotentElem (e * f) := by
    change (e * f) * (e * f) = e * f
    calc (e * f) * (e * f) = e * (f * e) * f := by simp only [mul_assoc]
      _ = (e * e) * (f * f) := by rw [hComm hf he]; simp only [mul_assoc]
      _ = e * f := by rw [he.eq, hf.eq]
  exact ⟨hef, IdempotentGreenLStarPoset.inf_mk_eq hComm he hf hef⟩

/-- **Lemma `\label{right ample properties}`**: In a right ample semigroup $S$, for all
$a, b \in S$, we have $a a^* = a$, $(a b)^* = (a^* b)^*$, and $b^* = (a b)^* \iff b = a^* b$. -/
theorem rightAmple_starOp_properties {S : Type*} [Semigroup S]
    (hS : IsRightAmple S) (a b : S) :
    a * hS.starOp a = a ∧
      hS.starOp (a * b) = hS.starOp (hS.starOp a * b) ∧
      (hS.starOp b = hS.starOp (a * b) ↔ b = hS.starOp a * b) :=
  ⟨hS.mul_starOp_self a, hS.starOp_mul_right a b, hS.starOp_eq_starOp_mul_iff a b⟩

/-- **Lemma `\label{ampleL*}` (Homomorphism form)**: An injective semigroup homomorphism
$\varphi : S \to_{\mathrm{n}*} Q$ from a right ample semigroup $S$ into an inverse semigroup $Q$
preserves the unary operation $a \mapsto a^*$ if and only if
$\mathcal{L}^Q \cap (S \varphi \times S \varphi)$ pulls back to $\mathcal{L}^*$. -/
theorem isStarUnaryHom_iff_greenL_iff_greenLStar {S Q : Type*} [Semigroup S] [InverseSemigroup Q]
    (hS : IsRightAmple S) {φ : S →ₙ* Q} (hinj : Function.Injective φ) :
    (∀ a : S, φ (hS.starOp a) = star (φ a) * φ a) ↔
      (∀ a b : S, Semigroup.GreenL (φ a) (φ b) ↔ GreenLStar a b) := by
  refine ⟨fun hstar a b ↦ ?_, fun hL a ↦ ?_⟩
  · rw [InverseSemigroup.greenL_iff_star_mul_eq, ← hstar a, ← hstar b, hinj.eq_iff,
      ← hS.greenLStar_iff_starOp_eq]
  · have hLa : Semigroup.GreenL (φ a) (φ (hS.starOp a)) :=
      (hL a (hS.starOp a)).mpr (hS.starOp_greenLStar a)
    have hidem : IsIdempotentElem (φ (hS.starOp a)) := by
      change φ (hS.starOp a) * φ (hS.starOp a) = φ (hS.starOp a)
      rw [← map_mul, (hS.starOp_isIdempotentElem a).eq]
    have hstar_idem : star (φ (hS.starOp a)) * φ (hS.starOp a) = φ (hS.starOp a) := by
      rw [InverseSemigroup.star_eq_self_of_mem_idempotents hidem, hidem.eq]
    exact ((InverseSemigroup.greenL_iff_star_mul_eq.mp hLa).trans hstar_idem).symm

/-- **Lemma `\label{ampleL*}` (Subsemigroup form)**: A right ample subsemigroup $S$ of an
inverse semigroup $Q$ is embedded as a unary semigroup ($a^* = a^{-1} a$ for all $a \in S$) if and
only if $\mathcal{L}^Q \cap (S \times S) = \mathcal{L}^*$. -/
theorem subsemigroup_isStarUnary_iff_greenL_iff_greenLStar {Q : Type*} [InverseSemigroup Q]
    (S : Subsemigroup Q) (hS : IsRightAmple S) :
    (∀ a : S, ((hS.starOp a : S) : Q) = star (a : Q) * (a : Q)) ↔
      (∀ a b : S, Semigroup.GreenL (a : Q) (b : Q) ↔ GreenLStar a b) :=
  isStarUnaryHom_iff_greenL_iff_greenLStar hS (φ := MulMemClass.subtype S) Subtype.coe_injective

end PreliminaryLemmas

/-! ### 2. Meet Structure in Right Ample Unary Embeddings -/

section RightAmpleMeet

private lemma greenLLE_iff_mul_star_mul_eq_inv {Q : Type*} [InverseSemigroup Q] {p q : Q} :
    Semigroup.GreenLLE p q ↔ p * (star q * q) = p := by
  refine ⟨fun h ↦ ?_, fun h ↦
    ⟨((p * star q : Q) : WithOne Q), by rw [← WithOne.coe_mul, mul_assoc, h]⟩⟩
  exact IsIdempotentElem.mul_eq_left_of_greenLLE
    (InverseSemigroup.star_mul_self_mem_idempotents q)
    (h.trans (InverseSemigroup.greenL_star_mul_self q).1)

private lemma starOp_mul_eq_starOp_mul_starOp {S : Type*} [Semigroup S]
    (hS : IsRightAmple S) (a b : S) :
    hS.starOp (a * hS.starOp b) = hS.starOp a * hS.starOp b := by
  rw [hS.starOp_mul_right a (hS.starOp b)]
  exact hS.starOp_of_isIdempotentElem
    (hS.mul_isIdempotentElem (hS.starOp_isIdempotentElem a) (hS.starOp_isIdempotentElem b))

/-- **Lemma `\label{Right ample meet}` (i)**: For a right ample semigroup $S$ embedded as a
unary semigroup $\varphi : S \to_{\mathrm{n}*} Q$ into an inverse semigroup $Q$,
$\varphi(a) \le_{\mathcal{L}^Q} \varphi(b) \iff a^* = a^* b^* \iff a \le_{\mathcal{L}^*} b$. -/
theorem rightAmple_greenLLE_iff {S Q : Type*} [Semigroup S] [InverseSemigroup Q]
    (hS : IsRightAmple S) {φ : S →ₙ* Q} (hinj : Function.Injective φ)
    (hstar : ∀ s : S, φ (hS.starOp s) = star (φ s) * φ s) (a b : S) :
    (Semigroup.GreenLLE (φ a) (φ b) ↔ hS.starOp a = hS.starOp a * hS.starOp b) ∧
      (Semigroup.GreenLLE (φ a) (φ b) ↔ GreenLStarLE a b) := by
  have h1 : Semigroup.GreenLLE (φ a) (φ b) ↔ hS.starOp a = hS.starOp a * hS.starOp b := by
    rw [greenLLE_iff_mul_star_mul_eq_inv, ← hstar b, ← map_mul, hinj.eq_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · nth_rw 1 [← h]
      exact starOp_mul_eq_starOp_mul_starOp hS a b
    · calc a * hS.starOp b = (a * hS.starOp a) * hS.starOp b := by rw [hS.mul_starOp_self a]
        _ = a * (hS.starOp a * hS.starOp b) := mul_assoc _ _ _
        _ = a * hS.starOp a := by rw [← h]
        _ = a := hS.mul_starOp_self a
  exact ⟨h1, h1.trans hS.greenLStarLE_iff_starOp_mul_eq.symm⟩

/-- **Lemma `\label{Right ample meet}` (ii)**: Under a unary embedding
$\varphi : S \to_{\mathrm{n}*} Q$, $L_{\varphi(a)} \wedge L_{\varphi(b)} = L_{\varphi(c)}$ if and
only if $c^* = a^* b^*$. -/
theorem rightAmple_greenLMk_inf_eq_iff {S Q : Type*} [Semigroup S] [InverseSemigroup Q]
    (hS : IsRightAmple S) {φ : S →ₙ* Q} (hinj : Function.Injective φ)
    (hstar : ∀ s : S, φ (hS.starOp s) = star (φ s) * φ s) (a b c : S) :
    @Min.min (Semigroup.GreenLPoset Q)
        (InverseSemigroup.hasUniqueInverses Q).isRUnipotent.greenLPosetSemilatticeInf.toMin
        (Semigroup.GreenLPoset.mk (φ a)) (Semigroup.GreenLPoset.mk (φ b)) =
      Semigroup.GreenLPoset.mk (φ c) ↔
      hS.starOp c = hS.starOp a * hS.starOp b := by
  rw [greenLMk_inf_eq_iff, ← hstar c, ← hstar a, ← hstar b, ← map_mul, hinj.eq_iff]

/-- **Lemma `\label{Right ample meet}` (iii)**: Under a unary embedding
$\varphi : S \to_{\mathrm{n}*} Q$, $L_{\varphi(a)} \wedge L_{\varphi(b)} = L_{\varphi(x a)}$ if
and only if $a b^* = x^* a$. -/
theorem rightAmple_greenLMk_inf_mul_eq_iff {S Q : Type*} [Semigroup S] [InverseSemigroup Q]
    (hS : IsRightAmple S) {φ : S →ₙ* Q} (hinj : Function.Injective φ)
    (hstar : ∀ s : S, φ (hS.starOp s) = star (φ s) * φ s) (a b x : S) :
    @Min.min (Semigroup.GreenLPoset Q)
        (InverseSemigroup.hasUniqueInverses Q).isRUnipotent.greenLPosetSemilatticeInf.toMin
        (Semigroup.GreenLPoset.mk (φ a)) (Semigroup.GreenLPoset.mk (φ b)) =
      Semigroup.GreenLPoset.mk (φ (x * a)) ↔
      a * hS.starOp b = hS.starOp x * a := by
  rw [rightAmple_greenLMk_inf_eq_iff hS hinj hstar a b (x * a)]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc a * hS.starOp b = (a * hS.starOp a) * hS.starOp b := by rw [hS.mul_starOp_self a]
      _ = a * (hS.starOp a * hS.starOp b) := mul_assoc _ _ _
      _ = a * hS.starOp (x * a) := by rw [h]
      _ = hS.starOp x * a := (hS.ample_right_starOp a x).symm
  · calc hS.starOp (x * a) = hS.starOp (hS.starOp x * a) := hS.starOp_mul_right x a
      _ = hS.starOp (a * hS.starOp b) := by rw [← h]
      _ = hS.starOp a * hS.starOp b := starOp_mul_eq_starOp_mul_starOp hS a b

end RightAmpleMeet

/-! ### 3. Right Ample Straight Left I-Orders (Theorem `\label{rightample}`) -/

section RightAmpleTheorem

private lemma isGLB_greenLStar_iff {S : Type*} [Semigroup S] (hS : IsRightAmple S)
    {hRefl : ∀ a : S, GreenLStarLE a a}
    {hTrans : ∀ ⦃a b c : S⦄,
      GreenLStarLE a b → GreenLStarLE b c → GreenLStarLE a c}
    {a b c : S} :
    IsGLB ({(preorderQuotMk GreenLStarLE hRefl hTrans a),
        (preorderQuotMk GreenLStarLE hRefl hTrans b)} :
        Set (PreorderQuot GreenLStarLE hRefl hTrans))
        (preorderQuotMk GreenLStarLE hRefl hTrans c) ↔
      hS.starOp c = hS.starOp a * hS.starOp b := by
  change IsGLB ({greenLStarMk a, greenLStarMk b} :
      Set (GreenLStarPoset S)) (greenLStarMk c) ↔
    hS.starOp c = hS.starOp a * hS.starOp b
  rw [← @inf_eq_iff_isGLB (GreenLStarPoset S) hS.semilatticeInfGreenLStarPoset,
    hS.greenLStarMk_inf_eq_iff]

/-- **Theorem `\label{rightample}`**: Let $S$ be a right ample semigroup and let $\mathcal{R}'$
be a binary relation on $S$. Then $S$ has a semigroup of straight left I-quotients $Q$ such that
$S$ embeds into $Q$ as a unary semigroup ($a^* = a^{-1} a$) and
$\mathcal{R}^Q \cap (S \times S) = \mathcal{R}'$ if and only if $\mathcal{R}'$ is a left
congruence on $S$ satisfying Conditions (A1)–(A3). -/
theorem exists_unary_straightLeftIQuotients_iff {S : Type u} [Semigroup S]
    (hS : IsRightAmple S) (R' : S → S → Prop) :
    (∃ (Q : Type u) (_ : InverseSemigroup Q) (φ : S →ₙ* Q),
      Function.Injective φ ∧ IsStraightLeftIOrderHom φ ∧
      (∀ a : S, φ (hS.starOp a) = star (φ a) * φ a) ∧
      (∀ a b : S, Semigroup.GreenR (φ a) (φ b) ↔ R' a b)) ↔
    (Equivalence R' ∧ (∀ ⦃a b c : S⦄, R' a b → R' (c * a) (c * b))) ∧
    (∀ α β : S, ∃ γ δ : S,
      R' γ δ ∧ R' δ (δ * β) ∧ δ * β = γ * α ∧ α * hS.starOp β = hS.starOp γ * α) ∧
    (∀ α β γ : S, R' (γ * α) (γ * β) → R' (hS.starOp γ * α) (hS.starOp γ * β)) ∧
    (∀ ⦃α β : S⦄, R' α β → Semigroup.GreenRStar α β) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨Q, instInv, φ, hinj, hφ, hstar, hR⟩
    obtain ⟨hRequiv, _, _, _, hm1, _, _, hm4, _, _⟩ :=
      (exists_straightLeftIQuotients_iff R' (GreenLStarLE (S := S))).mp
        ⟨Q, instInv, φ, hinj, hφ, hR, fun a b ↦ (rightAmple_greenLLE_iff hS hinj hstar a b).2⟩
    refine ⟨hRequiv, fun α β ↦ ?_, fun α β γ h ↦ ?_, hm4⟩
    · obtain ⟨γ, δ, h1, h2, h3, hglb⟩ := hm1 α β
      have hmeet : hS.starOp (γ * α) = hS.starOp α * hS.starOp β :=
        (isGLB_greenLStar_iff hS).mp hglb
      refine ⟨γ, δ, h1, h2, h3, ?_⟩
      calc α * hS.starOp β = (α * hS.starOp α) * hS.starOp β := by rw [hS.mul_starOp_self α]
        _ = α * (hS.starOp α * hS.starOp β) := mul_assoc _ _ _
        _ = α * hS.starOp (γ * α) := by rw [hmeet]
        _ = hS.starOp γ * α := (hS.ample_right_starOp α γ).symm
    · have hR1 : Semigroup.GreenR (φ (γ * α)) (φ (γ * β)) := (hR (γ * α) (γ * β)).mpr h
      rw [map_mul, map_mul] at hR1
      have hR2 := hR1.mul_left (star (φ γ))
      rw [← mul_assoc, ← mul_assoc, ← hstar γ, ← map_mul, ← map_mul] at hR2
      exact (hR _ _).mp hR2
  · rintro ⟨⟨hRequiv, hRcompat⟩, hA1, hA2, hA3⟩
    have hMain : ∃ (Q : Type u) (_ : InverseSemigroup Q) (φ : S →ₙ* Q),
        Function.Injective φ ∧ IsStraightLeftIOrderHom φ ∧
        (∀ a b : S, Semigroup.GreenR (φ a) (φ b) ↔ R' a b) ∧
        (∀ a b : S, Semigroup.GreenLLE (φ a) (φ b) ↔ GreenLStarLE a b) := by
      refine (exists_straightLeftIQuotients_iff R' (GreenLStarLE (S := S))).mpr
        ⟨⟨hRequiv, hRcompat⟩, GreenLStarLE.refl,
          fun _ _ _ h1 h2 ↦ GreenLStarLE.trans h1 h2,
          ?_, ?_, ?_, greenLStarLE_mul_left, hA3, ?_, ?_⟩
      · intro x y
        obtain ⟨a, rfl⟩ := preorderQuotMk_surjective _ _ _ x
        obtain ⟨b, rfl⟩ := preorderQuotMk_surjective _ _ _ y
        refine ⟨preorderQuotMk _ _ _ (hS.starOp a * hS.starOp b),
          (isGLB_greenLStar_iff hS).mpr (hS.starOp_of_isIdempotentElem
            (hS.mul_isIdempotentElem (hS.starOp_isIdempotentElem a)
              (hS.starOp_isIdempotentElem b)))⟩
      · intro α β
        obtain ⟨γ, δ, h1, h2, h3, h4⟩ := hA1 α β
        refine ⟨γ, δ, h1, h2, h3, (isGLB_greenLStar_iff hS).mpr ?_⟩
        calc hS.starOp (γ * α) = hS.starOp (hS.starOp γ * α) := hS.starOp_mul_right γ α
          _ = hS.starOp (α * hS.starOp β) := by rw [← h4]
          _ = hS.starOp α * hS.starOp β := starOp_mul_eq_starOp_mul_starOp hS α β
      · intro α β γ δ hglb
        have hγ : hS.starOp γ = hS.starOp α * hS.starOp β := (isGLB_greenLStar_iff hS).mp hglb
        refine (isGLB_greenLStar_iff hS).mpr ?_
        have hprod : δ * (hS.starOp (α * δ) * hS.starOp (β * δ)) =
            (hS.starOp α * hS.starOp β) * δ := by
          calc δ * (hS.starOp (α * δ) * hS.starOp (β * δ))
              = (δ * hS.starOp (α * δ)) * hS.starOp (β * δ) := (mul_assoc _ _ _).symm
            _ = (hS.starOp α * δ) * hS.starOp (β * δ) := by rw [hS.ample_right_starOp δ α]
            _ = hS.starOp α * (δ * hS.starOp (β * δ)) := mul_assoc _ _ _
            _ = hS.starOp α * (hS.starOp β * δ) := by rw [hS.ample_right_starOp δ β]
            _ = (hS.starOp α * hS.starOp β) * δ := (mul_assoc _ _ _).symm
        have hidem : IsIdempotentElem (hS.starOp δ * (hS.starOp (α * δ) * hS.starOp (β * δ))) :=
          hS.mul_isIdempotentElem (hS.starOp_isIdempotentElem δ)
            (hS.mul_isIdempotentElem (hS.starOp_isIdempotentElem (α * δ))
              (hS.starOp_isIdempotentElem (β * δ)))
        have hle : hS.starOp δ * hS.starOp (α * δ) = hS.starOp (α * δ) := by
          rw [hS.starOp_mul_starOp_comm δ (α * δ)]
          exact (hS.greenLStarLE_iff_starOp_mul_eq.mp (greenLStarLE_mul_left α δ)).symm
        calc hS.starOp (γ * δ) = hS.starOp (hS.starOp γ * δ) := hS.starOp_mul_right γ δ
          _ = hS.starOp ((hS.starOp α * hS.starOp β) * δ) := by rw [hγ]
          _ = hS.starOp (δ * (hS.starOp (α * δ) * hS.starOp (β * δ))) := by rw [← hprod]
          _ = hS.starOp (hS.starOp δ * (hS.starOp (α * δ) * hS.starOp (β * δ))) :=
              hS.starOp_mul_right δ _
          _ = hS.starOp δ * (hS.starOp (α * δ) * hS.starOp (β * δ)) :=
              hS.starOp_of_isIdempotentElem hidem
          _ = (hS.starOp δ * hS.starOp (α * δ)) * hS.starOp (β * δ) := (mul_assoc _ _ _).symm
          _ = hS.starOp (α * δ) * hS.starOp (β * δ) := by rw [hle]
      · intro α β γ δ h1 h2 h3 h4
        have hLγα : GreenLStar (γ * α) α :=
          greenLStar_iff_greenLStarLE_and_greenLStarLE.mpr h2
        have hLδβ : GreenLStar (δ * β) β :=
          greenLStar_iff_greenLStarLE_and_greenLStarLE.mpr h4
        have hγα_eq : α = hS.starOp γ * α :=
          (hS.starOp_eq_starOp_mul_iff γ α).mp (hS.greenLStar_iff_starOp_eq.mp hLγα).symm
        have hδβ_eq : β = hS.starOp δ * β :=
          (hS.starOp_eq_starOp_mul_iff δ β).mp (hS.greenLStar_iff_starOp_eq.mp hLδβ).symm
        have hRγ_α : R' (hS.starOp γ) α := by
          have h1' : R' (γ * hS.starOp γ) (γ * α) := by rwa [hS.mul_starOp_self γ]
          have h1'' := hA2 (hS.starOp γ) α γ h1'
          rwa [(hS.starOp_isIdempotentElem γ).eq, ← hγα_eq] at h1''
        have hRδ_β : R' (hS.starOp δ) β := by
          have h3' : R' (δ * hS.starOp δ) (δ * β) := by rwa [hS.mul_starOp_self δ]
          have h3'' := hA2 (hS.starOp δ) β δ h3'
          rwa [(hS.starOp_isIdempotentElem δ).eq, ← hδβ_eq] at h3''
        have hLγδ : (GreenLStarLE γ δ ∧ GreenLStarLE δ γ) ↔
            hS.starOp γ = hS.starOp δ := by
          rw [← greenLStar_iff_greenLStarLE_and_greenLStarLE, hS.greenLStar_iff_starOp_eq]
        rw [hLγδ]
        refine ⟨fun hstar ↦ ?_, fun hRαβ ↦ ?_⟩
        · have hRγδ : R' (hS.starOp γ) (hS.starOp δ) := hstar ▸ hRequiv.refl (hS.starOp γ)
          exact hRequiv.trans (hRequiv.symm hRγ_α) (hRequiv.trans hRγδ hRδ_β)
        · have hRγδ : R' (hS.starOp γ) (hS.starOp δ) :=
            hRequiv.trans hRγ_α (hRequiv.trans hRαβ (hRequiv.symm hRδ_β))
          exact Semigroup.eq_of_greenRStar_of_isIdempotentElem hS.1
            (hS.starOp_isIdempotentElem γ) (hS.starOp_isIdempotentElem δ) (hA3 hRγδ)
      · intro α β γ h1 h2 h3
        have hLαβ : GreenLStar α β :=
          greenLStar_iff_greenLStarLE_and_greenLStarLE.mpr h1
        have hLβγα : GreenLStar β (γ * α) :=
          greenLStar_iff_greenLStarLE_and_greenLStarLE.mpr h2
        have hα : α = hS.starOp γ * α :=
          (hS.starOp_eq_starOp_mul_iff γ α).mp
            (hS.greenLStar_iff_starOp_eq.mp (hLαβ.trans hLβγα))
        have hβ : β = hS.starOp γ * β :=
          (hS.starOp_eq_starOp_mul_iff γ β).mp
            (hS.greenLStar_iff_starOp_eq.mp (h3 ▸ hLβγα))
        have hmul := (hS.starOp_greenLStar γ (α : WithOne S) (β : WithOne S)).mp
          (by rw [← WithOne.coe_mul, ← WithOne.coe_mul, h3])
        rw [← WithOne.coe_mul, ← WithOne.coe_mul] at hmul
        exact hα.trans ((WithOne.coe_inj.mp hmul).trans hβ.symm)
    obtain ⟨Q, instInv, φ, hinj, hφ, hR, hL⟩ := hMain
    have hL' : ∀ a b : S, Semigroup.GreenL (φ a) (φ b) ↔ GreenLStar a b := by
      intro a b
      rw [Semigroup.greenL_iff, hL a b, hL b a,
        ← greenLStar_iff_greenLStarLE_and_greenLStarLE]
    exact ⟨Q, instInv, φ, hinj, hφ, (isStarUnaryHom_iff_greenL_iff_greenLStar hS hinj).mpr hL', hR⟩

end RightAmpleTheorem

/-! ### 4. Two-Sided Ample Left I-Orders -/

section TwoSidedAmple

/-- **Ghroda–Gould Lemma 2.4**: Any bi-unary left I-order homomorphism
$\varphi : S \to_{\mathrm{n}*} Q$ from an ample semigroup $S$ into an inverse semigroup $Q$ is
automatically straight. -/
theorem isStraightLeftIOrderHom_of_biunary_isLeftIOrderHom {S Q : Type*}
    [Semigroup S] [InverseSemigroup Q] (hS : IsAmple S) {φ : S →ₙ* Q}
    (hφ : IsLeftIOrderHom φ)
    (hplus : ∀ a : S, φ (hS.1.plus a) = φ a * star (φ a))
    (hstar : ∀ a : S, φ (hS.2.starOp a) = star (φ a) * φ a) :
    IsStraightLeftIOrderHom φ := by
  refine (intersectLClass_hom hφ).mpr fun q ↦ ?_
  obtain ⟨a, b, rfl⟩ := hφ q
  have hc : hS.1.plus a * b = b * hS.2.starOp (hS.1.plus a * b) :=
    hS.2.ample_right b (hS.1.plus_isIdempotentElem a)
  have hidem : IsIdempotentElem (star (φ (hS.1.plus a * b)) * φ (hS.1.plus a * b)) :=
    InverseSemigroup.mem_idempotents_iff.mp
      (InverseSemigroup.star_mul_self_mem_idempotents (φ (hS.1.plus a * b)))
  refine ⟨hS.1.plus a * b, InverseSemigroup.greenL_iff_star_mul_eq.mpr ?_⟩
  calc star (φ (hS.1.plus a * b)) * φ (hS.1.plus a * b)
      = star (φ (b * hS.2.starOp (hS.1.plus a * b))) *
          φ (b * hS.2.starOp (hS.1.plus a * b)) := by rw [← hc]
    _ = star (φ b * (star (φ (hS.1.plus a * b)) * φ (hS.1.plus a * b))) *
          (φ b * (star (φ (hS.1.plus a * b)) * φ (hS.1.plus a * b))) := by
        rw [map_mul, hstar]
    _ = (star (φ (hS.1.plus a * b)) * φ (hS.1.plus a * b)) *
          (star (φ b) * φ b) *
          (star (φ (hS.1.plus a * b)) * φ (hS.1.plus a * b)) := by
        simp only [star_mul, star_star, mul_assoc]
    _ = (star (φ b) * φ b) *
          ((star (φ (hS.1.plus a * b)) * φ (hS.1.plus a * b)) *
           (star (φ (hS.1.plus a * b)) * φ (hS.1.plus a * b))) := by
        rw [InverseSemigroup.comm_of_idempotent
          (InverseSemigroup.star_mul_self_mem_idempotents _)
          (InverseSemigroup.star_mul_self_mem_idempotents _)]
        simp only [mul_assoc]
    _ = (star (φ b) * φ b) *
          (star (φ (hS.1.plus a * b)) * φ (hS.1.plus a * b)) := by rw [hidem.eq]
    _ = star (φ b) * φ (b * hS.2.starOp (hS.1.plus a * b)) := by
        nth_rw 2 [← hstar]
        rw [mul_assoc, ← map_mul]
    _ = star (φ b) * φ (hS.1.plus a * b) := by rw [← hc]
    _ = star (φ b) * (φ a * star (φ a)) * φ b := by
        rw [map_mul, hplus]; simp only [mul_assoc]
    _ = star (star (φ a) * φ b) * (star (φ a) * φ b) := by
        simp only [star_mul, star_star, mul_assoc]

/-- **Dual of Lemma `\label{ampleL*}`**: An injective semigroup homomorphism
$\varphi : S \to_{\mathrm{n}*} Q$ from a left ample semigroup $S$ into an inverse semigroup $Q$
preserves the unary operation $a \mapsto a^+$ if and only if
$\mathcal{R}^Q \cap (S \varphi \times S \varphi)$ pulls back to $\mathcal{R}^*$. -/
theorem isPlusUnaryHom_iff_greenR_iff_greenRStar {S Q : Type*} [Semigroup S] [InverseSemigroup Q]
    (hS : Semigroup.IsLeftAmple S) {φ : S →ₙ* Q} (hinj : Function.Injective φ) :
    (∀ a : S, φ (hS.plus a) = φ a * star (φ a)) ↔
      (∀ a b : S, Semigroup.GreenR (φ a) (φ b) ↔ Semigroup.GreenRStar a b) := by
  refine ⟨fun hplus a b ↦ ?_, fun hR a ↦ ?_⟩
  · rw [InverseSemigroup.greenR_iff_mul_star_eq, ← hplus a, ← hplus b, hinj.eq_iff,
      ← hS.greenRStar_iff_plus_eq]
  · have hRa : Semigroup.GreenR (φ a) (φ (hS.plus a)) :=
      (hR a (hS.plus a)).mpr (hS.plus_greenRStar a)
    have hidem : IsIdempotentElem (φ (hS.plus a)) := by
      change φ (hS.plus a) * φ (hS.plus a) = φ (hS.plus a)
      rw [← map_mul, (hS.plus_isIdempotentElem a).eq]
    have hstar_idem : φ (hS.plus a) * star (φ (hS.plus a)) = φ (hS.plus a) := by
      rw [InverseSemigroup.star_eq_self_of_mem_idempotents hidem, hidem.eq]
    exact ((InverseSemigroup.greenR_iff_mul_star_eq.mp hRa).trans hstar_idem).symm

/-- **Corollary `\label{twosidedample}`**: An ample semigroup $S$ embeds as a bi-unary
subsemigroup into a semigroup of left I-quotients $Q$ if and only if for all $b, c \in S$, there
exist $u, v \in S$ such that $u b = v c$, $u^+ = v^+ = (v c)^+$, and $b c^* = u^* b$. -/
theorem exists_biunary_leftIQuotients_iff {S : Type u} [Semigroup S]
    (hS : IsAmple S) :
    (∃ (Q : Type u) (_ : InverseSemigroup Q) (φ : S →ₙ* Q),
      Function.Injective φ ∧ IsLeftIOrderHom φ ∧
      (∀ a : S, φ (hS.1.plus a) = φ a * star (φ a)) ∧
      (∀ a : S, φ (hS.2.starOp a) = star (φ a) * φ a)) ↔
    (∀ b c : S, ∃ u v : S,
      u * b = v * c ∧ hS.1.plus u = hS.1.plus v ∧
      hS.1.plus v = hS.1.plus (v * c) ∧ b * hS.2.starOp c = hS.2.starOp u * b) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨Q, instInv, φ, hinj, hφ, hplus, hstar⟩
    have hStraight : IsStraightLeftIOrderHom φ :=
      isStraightLeftIOrderHom_of_biunary_isLeftIOrderHom hS hφ hplus hstar
    have hR : ∀ a b : S, Semigroup.GreenR (φ a) (φ b) ↔ Semigroup.GreenRStar a b :=
      (isPlusUnaryHom_iff_greenR_iff_greenRStar hS.1 hinj).mp hplus
    obtain ⟨_, hA1, _, _⟩ :=
      (exists_unary_straightLeftIQuotients_iff hS.2 (Semigroup.GreenRStar (S := S))).mp
        ⟨Q, instInv, φ, hinj, hStraight, hstar, hR⟩
    intro b c
    obtain ⟨u, v, huv, hvvc, hvcb, hbu⟩ := hA1 b c
    exact ⟨u, v, hvcb.symm, hS.1.greenRStar_iff_plus_eq.mp huv,
      hS.1.greenRStar_iff_plus_eq.mp hvvc, hbu⟩
  · intro hStar
    have hA1 : ∀ α β : S, ∃ γ δ : S,
        Semigroup.GreenRStar γ δ ∧ Semigroup.GreenRStar δ (δ * β) ∧
          δ * β = γ * α ∧ α * hS.2.starOp β = hS.2.starOp γ * α := by
      intro α β
      obtain ⟨u, v, huv, h1, h2, h3⟩ := hStar α β
      exact ⟨u, v, hS.1.greenRStar_iff_plus_eq.mpr h1,
        hS.1.greenRStar_iff_plus_eq.mpr h2, huv.symm, h3⟩
    have hA2 : ∀ α β γ : S,
        Semigroup.GreenRStar (γ * α) (γ * β) →
          Semigroup.GreenRStar (hS.2.starOp γ * α) (hS.2.starOp γ * β) := by
      intro α β γ h
      have h1 : hS.1.plus (γ * hS.1.plus α) = hS.1.plus (γ * hS.1.plus β) := by
        rw [← hS.1.plus_mul_left, ← hS.1.plus_mul_left]
        exact hS.1.greenRStar_iff_plus_eq.mp h
      have h2 : γ * hS.1.plus α = γ * hS.1.plus β := by
        rw [hS.1.ample_left γ (hS.1.plus_isIdempotentElem α),
          hS.1.ample_left γ (hS.1.plus_isIdempotentElem β), h1]
      have h3 := (hS.2.starOp_greenLStar γ
        (hS.1.plus α : WithOne S) (hS.1.plus β : WithOne S)).mp
        (by rw [← WithOne.coe_mul, ← WithOne.coe_mul, h2])
      rw [← WithOne.coe_mul, ← WithOne.coe_mul] at h3
      have h4 : hS.1.plus (hS.2.starOp γ * α) = hS.1.plus (hS.2.starOp γ * β) := by
        calc hS.1.plus (hS.2.starOp γ * α)
            = hS.1.plus (hS.2.starOp γ * hS.1.plus α) := hS.1.plus_mul_left _ _
          _ = hS.1.plus (hS.2.starOp γ * hS.1.plus β) := by rw [WithOne.coe_inj.mp h3]
          _ = hS.1.plus (hS.2.starOp γ * β) := (hS.1.plus_mul_left _ _).symm
      exact hS.1.greenRStar_iff_plus_eq.mpr h4
    obtain ⟨Q, instInv, φ, hinj, hStraight, hstar, hR⟩ :=
      (exists_unary_straightLeftIQuotients_iff hS.2 (Semigroup.GreenRStar (S := S))).mpr
        ⟨⟨Semigroup.greenRStar_equivalence, fun _ _ c hab ↦ hab.mul_left c⟩,
          hA1, hA2, fun _ _ h ↦ h⟩
    exact ⟨Q, instInv, φ, hinj, fun q ↦ let ⟨a, b, _, hq⟩ := hStraight q; ⟨a, b, hq⟩,
      (isPlusUnaryHom_iff_greenR_iff_greenRStar hS.1 hinj).mpr hR, hstar⟩

end TwoSidedAmple

/-! ### 5. Non-Degenerate Intended-Domain Witness on `bicyclicUpperSubsemigroup` -/

section NonDegenerateWitness

/-- The upper-triangular bicyclic subsemigroup `bicyclicUpperSubsemigroup` is two-sided ample. -/
theorem bicyclicUpperSubsemigroup_isAmple :
    IsAmple bicyclicUpperSubsemigroup :=
  isAmple_subsemigroup_of_mul_star_mem_of_star_mul_mem
    bicyclicUpperSubsemigroup
    (fun a _ ↦ by
      rw [mem_bicyclicUpperSubsemigroup_iff, Semigroup.BicyclicMonoid.mul_star_self]
      exact le_rfl)
    (fun a _ ↦ by
      rw [mem_bicyclicUpperSubsemigroup_iff, Semigroup.BicyclicMonoid.star_mul_self]
      exact le_rfl)

/-- Explicit formula for `.plus` on `bicyclicUpperSubsemigroup`: $(m, n)^+ = (m, m)$. -/
@[simp, grind =]
theorem bicyclicUpperSubsemigroup_plus_eq (a : bicyclicUpperSubsemigroup) :
    bicyclicUpperSubsemigroup_isAmple.1.plus a =
      ⟨Semigroup.BicyclicMonoid.idem a.1.left, mem_bicyclicUpperSubsemigroup_iff.mpr le_rfl⟩ := by
  let e : bicyclicUpperSubsemigroup :=
    ⟨Semigroup.BicyclicMonoid.idem a.1.left, mem_bicyclicUpperSubsemigroup_iff.mpr le_rfl⟩
  have he : IsIdempotentElem e :=
    Subtype.ext (Semigroup.BicyclicMonoid.isIdempotentElem_iff.mpr rfl)
  have hRe : Semigroup.GreenR ((MulMemClass.subtype bicyclicUpperSubsemigroup) a)
      ((MulMemClass.subtype bicyclicUpperSubsemigroup) e) := by
    change Semigroup.GreenR a.1 (Semigroup.BicyclicMonoid.idem a.1.left)
    rw [← Semigroup.BicyclicMonoid.mul_star_self a.1]
    exact InverseSemigroup.greenR_mul_star_self a.1
  have hRa : Semigroup.GreenRStar a e :=
    Semigroup.greenRStar_iff_greenRStarOver.mpr
      ⟨Semigroup.BicyclicMonoid, inferInstance, MulMemClass.subtype bicyclicUpperSubsemigroup,
        Subtype.coe_injective, hRe⟩
  exact bicyclicUpperSubsemigroup_isAmple.1.plus_unique he hRa

/-- Explicit formula for `.starOp` on `bicyclicUpperSubsemigroup`: $(m, n)^* = (n, n)$. -/
@[simp, grind =]
theorem bicyclicUpperSubsemigroup_starOp_eq (a : bicyclicUpperSubsemigroup) :
    bicyclicUpperSubsemigroup_isAmple.2.starOp a =
      ⟨Semigroup.BicyclicMonoid.idem a.1.right, mem_bicyclicUpperSubsemigroup_iff.mpr le_rfl⟩ := by
  let e : bicyclicUpperSubsemigroup :=
    ⟨Semigroup.BicyclicMonoid.idem a.1.right, mem_bicyclicUpperSubsemigroup_iff.mpr le_rfl⟩
  have he : IsIdempotentElem e :=
    Subtype.ext (Semigroup.BicyclicMonoid.isIdempotentElem_iff.mpr rfl)
  have hLe : Semigroup.GreenL ((MulMemClass.subtype bicyclicUpperSubsemigroup) a)
      ((MulMemClass.subtype bicyclicUpperSubsemigroup) e) := by
    change Semigroup.GreenL a.1 (Semigroup.BicyclicMonoid.idem a.1.right)
    rw [← Semigroup.BicyclicMonoid.star_mul_self a.1]
    exact InverseSemigroup.greenL_star_mul_self a.1
  have hLa : GreenLStar a e :=
    greenLStar_of_injective_map (f := MulMemClass.subtype bicyclicUpperSubsemigroup)
      Subtype.coe_injective (greenLStar_of_greenL hLe)
  exact bicyclicUpperSubsemigroup_isAmple.2.starOp_unique he hLa

/-- Coercion of `.plus` on `bicyclicUpperSubsemigroup` into `Semigroup.BicyclicMonoid`. -/
theorem bicyclicUpperSubsemigroup_coe_plus (a : bicyclicUpperSubsemigroup) :
    ((bicyclicUpperSubsemigroup_isAmple.1.plus a : bicyclicUpperSubsemigroup) :
      Semigroup.BicyclicMonoid) = a.1 * star a.1 := by
  rw [bicyclicUpperSubsemigroup_plus_eq, Semigroup.BicyclicMonoid.mul_star_self]

/-- Coercion of `.starOp` on `bicyclicUpperSubsemigroup` into `Semigroup.BicyclicMonoid`. -/
theorem bicyclicUpperSubsemigroup_coe_starOp (a : bicyclicUpperSubsemigroup) :
    ((bicyclicUpperSubsemigroup_isAmple.2.starOp a : bicyclicUpperSubsemigroup) :
      Semigroup.BicyclicMonoid) = star a.1 * a.1 := by
  rw [bicyclicUpperSubsemigroup_starOp_eq, Semigroup.BicyclicMonoid.star_mul_self]

/-- `(Semigroup.BicyclicMonoid, MulMemClass.subtype bicyclicUpperSubsemigroup)` simultaneously
witnesses both sides of Theorem `\label{rightample}` (`exists_unary_straightLeftIQuotients_iff`)
and both sides of Corollary `\label{twosidedample}` (`exists_biunary_leftIQuotients_iff`). -/
theorem bicyclicUpperSubsemigroup_satisfies_ample_theorems :
    let hS := bicyclicUpperSubsemigroup_isAmple
    let R' : bicyclicUpperSubsemigroup → bicyclicUpperSubsemigroup → Prop :=
      fun a b ↦ a.1.left = b.1.left
    let φ : bicyclicUpperSubsemigroup →ₙ* Semigroup.BicyclicMonoid :=
      MulMemClass.subtype bicyclicUpperSubsemigroup
    (Function.Injective φ ∧ IsStraightLeftIOrderHom φ ∧
      (∀ a : bicyclicUpperSubsemigroup, φ (hS.2.starOp a) = star (φ a) * φ a) ∧
      (∀ a b : bicyclicUpperSubsemigroup, Semigroup.GreenR (φ a) (φ b) ↔ R' a b)) ∧
    ((Equivalence R' ∧
      (∀ ⦃a b c : bicyclicUpperSubsemigroup⦄, R' a b → R' (c * a) (c * b))) ∧
      (∀ α β : bicyclicUpperSubsemigroup, ∃ γ δ : bicyclicUpperSubsemigroup,
        R' γ δ ∧ R' δ (δ * β) ∧ δ * β = γ * α ∧
          α * hS.2.starOp β = hS.2.starOp γ * α) ∧
      (∀ α β γ : bicyclicUpperSubsemigroup,
        R' (γ * α) (γ * β) → R' (hS.2.starOp γ * α) (hS.2.starOp γ * β)) ∧
      (∀ ⦃α β : bicyclicUpperSubsemigroup⦄, R' α β → Semigroup.GreenRStar α β)) ∧
    (Function.Injective φ ∧ IsLeftIOrderHom φ ∧
      (∀ a : bicyclicUpperSubsemigroup, φ (hS.1.plus a) = φ a * star (φ a)) ∧
      (∀ a : bicyclicUpperSubsemigroup, φ (hS.2.starOp a) = star (φ a) * φ a)) ∧
    (∀ b c : bicyclicUpperSubsemigroup, ∃ u v : bicyclicUpperSubsemigroup,
      u * b = v * c ∧ hS.1.plus u = hS.1.plus v ∧
        hS.1.plus v = hS.1.plus (v * c) ∧ b * hS.2.starOp c = hS.2.starOp u * b) := by
  intro hS R' φ
  have hStraight : IsStraightLeftIOrderHom φ :=
    (isStraightLeftIOrderHom_iff_srange φ).mpr fun x ↦ by
      obtain ⟨a, ha, b, hb, hab, rfl⟩ := bicyclicUpperSubsemigroup_isStraightLeftIOrder x
      exact ⟨a, ⟨⟨a, ha⟩, rfl⟩, b, ⟨⟨b, hb⟩, rfl⟩, hab, rfl⟩
  have hUnaryWit : Function.Injective φ ∧ IsStraightLeftIOrderHom φ ∧
      (∀ a : bicyclicUpperSubsemigroup, φ (hS.2.starOp a) = star (φ a) * φ a) ∧
      (∀ a b : bicyclicUpperSubsemigroup, Semigroup.GreenR (φ a) (φ b) ↔ R' a b) :=
    ⟨Subtype.coe_injective, hStraight, bicyclicUpperSubsemigroup_coe_starOp,
      fun _ _ ↦ Semigroup.BicyclicMonoid.greenR_iff⟩
  have hRightAmpleRHS :=
    (exists_unary_straightLeftIQuotients_iff hS.2 R').mp
      ⟨Semigroup.BicyclicMonoid, inferInstance, φ, hUnaryWit⟩
  have hBiunaryWit : Function.Injective φ ∧ IsLeftIOrderHom φ ∧
      (∀ a : bicyclicUpperSubsemigroup, φ (hS.1.plus a) = φ a * star (φ a)) ∧
      (∀ a : bicyclicUpperSubsemigroup, φ (hS.2.starOp a) = star (φ a) * φ a) :=
    ⟨Subtype.coe_injective, fun q ↦ let ⟨a, b, _, hq⟩ := hStraight q; ⟨a, b, hq⟩,
      bicyclicUpperSubsemigroup_coe_plus, bicyclicUpperSubsemigroup_coe_starOp⟩
  have hTwoSidedRHS :=
    (exists_biunary_leftIQuotients_iff hS).mp
      ⟨Semigroup.BicyclicMonoid, inferInstance, φ, hBiunaryWit⟩
  exact ⟨hUnaryWit, hRightAmpleRHS, hBiunaryWit, hTwoSidedRHS⟩

end NonDegenerateWitness

end Papers.arxiv_2205_01405
