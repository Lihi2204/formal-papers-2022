module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: V. Manuilov,
"Inverse semigroups of metrics on doubles related to certain subsets",
arXiv:2212.01863 (v1), https://arxiv.org/abs/2212.01863. Original paper
copyright (c) 2022 V. Manuilov, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2212_01863.PartialBijection

/-!
# Inverse Subsemigroup Related to a Family of Equivalent Idempotents

This module formalizes the general Section 2 construction of `arXiv:2212.01863v1`: equivalent
idempotents, families $\Phi \subseteq E(S)$ of mutually equivalent non-zero idempotents, the
subsemigroup $S(\Phi)$, the inverse subsemigroup $S_\Phi = S(\Phi) \cap S(\Phi)^*$, and the
canonical star-preserving semigroup homomorphism $\alpha : S_\Phi \to \mathrm{PB}(\Phi)$.

## Main declarations

- `Papers.arxiv_2212_01863.AreEquivalentIdempotents`,
  `Papers.arxiv_2212_01863.mul_eq_mul_of_mul_star_eq`,
  `Papers.arxiv_2212_01863.areEquivalentIdempotents_iff_greenD`,
  `Papers.arxiv_2212_01863.IsIdempotentFamily`: equivalent idempotents and families of mutually
  equivalent non-zero idempotents.
- `Papers.arxiv_2212_01863.rightIdealizer`,
  `Papers.arxiv_2212_01863.eq_of_mul_idempotent_eq`,
  `Papers.arxiv_2212_01863.eq_of_idempotent_mul_eq`,
  `Papers.arxiv_2212_01863.existsUnique_of_mem_rightIdealizer`,
  `Papers.arxiv_2212_01863.idempotentSubsemigroupSet`,
  `Papers.arxiv_2212_01863.mul_mem_rightIdealizer`,
  `Papers.arxiv_2212_01863.isInverseSubsemigroup_idempotentSubsemigroupSet`,
  `Papers.arxiv_2212_01863.idempotentSubsemigroup`: $S(\Phi)$ and the inverse subsemigroup
  $S_\Phi = S(\Phi) \cap S(\Phi)^*$ with induced `0` and `1`.
- `Papers.arxiv_2212_01863.actionDom`, `Papers.arxiv_2212_01863.actionRan`,
  `Papers.arxiv_2212_01863.alphaHom`, `Papers.arxiv_2212_01863.alphaHom_star`:
  the domain $A(s)$, range $B(s)$, and canonical homomorphism $s \mapsto \alpha_s$ from $S_\Phi$
  to $\mathrm{PB}(\Phi)$.

## Source correspondence

- `arXiv:2212.01863v1` (`main.tex`), Section `\label{semigroup}`:
  - Lines 159–161: `AreEquivalentIdempotents`, `mul_eq_mul_of_mul_star_eq`, `IsIdempotentFamily`.
  - Lines 168–181: `rightIdealizer`, `eq_of_mul_idempotent_eq`,
    `existsUnique_of_mem_rightIdealizer`, `idempotentSubsemigroupSet`.
  - Lines 183–197: `mul_mem_rightIdealizer`, `isInverseSubsemigroup_idempotentSubsemigroupSet`,
    `idempotentSubsemigroup`.
  - Lines 199–212: `actionDom`, `actionRan`, `eq_of_idempotent_mul_eq`,
    `alphaHom`, `alphaHom_star`.
-/

@[expose] public section

open Papers.arxiv_2212_01863

/-! ### 1. Equivalent Idempotents and Families $\Phi$ -/

/-- Two elements $e, f \in S$ are *equivalent idempotents* if there exists $s \in S$ such that
$s s^* = e$ and $s^* s = f$. -/
def Papers.arxiv_2212_01863.AreEquivalentIdempotents {S : Type*} [Mul S] [Star S]
    (e f : S) : Prop :=
  ∃ s : S, s * star s = e ∧ star s * s = f

@[simp, grind =] lemma Papers.arxiv_2212_01863.areEquivalentIdempotents_iff
    {S : Type*} [Mul S] [Star S] {e f : S} :
    AreEquivalentIdempotents e f ↔ ∃ s : S, s * star s = e ∧ star s * s = f := Iff.rfl

/-- If $s s^* = e$ and $s^* s = f$ in an inverse semigroup, then $e s = s f$. -/
theorem Papers.arxiv_2212_01863.mul_eq_mul_of_mul_star_eq {S : Type*} [InverseSemigroup S]
    {s e f : S} (he : s * star s = e) (hf : star s * s = f) :
    e * s = s * f := by
  rw [← he, ← hf, ← mul_assoc, InverseSemigroup.mul_star_mul_self]

/-- Every idempotent in an inverse semigroup is equivalent to itself. -/
theorem Papers.arxiv_2212_01863.AreEquivalentIdempotents.refl_of_mem_idempotents
    {S : Type*} [InverseSemigroup S] {e : S} (he : e ∈ InverseSemigroup.idempotents S) :
    AreEquivalentIdempotents e e :=
  ⟨e, by rw [InverseSemigroup.star_eq_self_of_mem_idempotents he,
      InverseSemigroup.mem_idempotents_iff.mp he],
    by rw [InverseSemigroup.star_eq_self_of_mem_idempotents he,
      InverseSemigroup.mem_idempotents_iff.mp he]⟩

/-- Equivalence of idempotents is symmetric. -/
theorem Papers.arxiv_2212_01863.AreEquivalentIdempotents.symm
    {S : Type*} [Mul S] [InvolutiveStar S] {e f : S} (h : AreEquivalentIdempotents e f) :
    AreEquivalentIdempotents f e :=
  let ⟨s, he, hf⟩ := h
  ⟨star s, by simpa only [star_star] using hf, by simpa only [star_star] using he⟩

/-- Equivalence of idempotents is transitive in any inverse semigroup. -/
theorem Papers.arxiv_2212_01863.AreEquivalentIdempotents.trans
    {S : Type*} [InverseSemigroup S] {e f g : S}
    (hef : AreEquivalentIdempotents e f) (hfg : AreEquivalentIdempotents f g) :
    AreEquivalentIdempotents e g := by
  rcases hef with ⟨s, hse, hsf⟩
  rcases hfg with ⟨t, htf, htg⟩
  refine ⟨s * t, ?_, ?_⟩
  · calc (s * t) * star (s * t) = s * (t * star t) * star s := by simp only [star_mul, mul_assoc]
      _ = (s * star s * s) * star s := by rw [htf, ← hsf, ← mul_assoc]
      _ = e := by rw [InverseSemigroup.mul_star_mul_self s, hse]
  · calc star (s * t) * (s * t) = star t * (star s * s) * t := by simp only [star_mul, mul_assoc]
      _ = star t * (t * star t * t) := by rw [hsf, ← htf, mul_assoc]
      _ = g := by rw [InverseSemigroup.mul_star_mul_self t, htg]

/-- On idempotents of an inverse semigroup, `AreEquivalentIdempotents` coincides with Green's
$\mathcal{D}$-relation. -/
theorem Papers.arxiv_2212_01863.areEquivalentIdempotents_iff_greenD
    {S : Type*} [InverseSemigroup S] {e f : S}
    (he : e ∈ InverseSemigroup.idempotents S) (hf : f ∈ InverseSemigroup.idempotents S) :
    AreEquivalentIdempotents e f ↔ Semigroup.GreenD e f :=
  (InverseSemigroup.greenD_idempotents_iff he hf).symm

/-- A subset $\Phi \subseteq S$ is an *idempotent family* if every member of $\Phi$ is a non-zero
idempotent and any two members of $\Phi$ are equivalent idempotents. -/
def Papers.arxiv_2212_01863.IsIdempotentFamily
    {S : Type*} [Semigroup S] [Star S] [Zero S] (Φ : Set S) : Prop :=
  Φ ⊆ InverseSemigroup.idempotents S ∧ (∀ e ∈ Φ, e ≠ 0) ∧
    ∀ e ∈ Φ, ∀ f ∈ Φ, AreEquivalentIdempotents e f

@[simp, grind =] lemma Papers.arxiv_2212_01863.isIdempotentFamily_iff
    {S : Type*} [Semigroup S] [Star S] [Zero S] {Φ : Set S} :
    IsIdempotentFamily Φ ↔
      Φ ⊆ InverseSemigroup.idempotents S ∧ (∀ e ∈ Φ, e ≠ 0) ∧
        ∀ e ∈ Φ, ∀ f ∈ Φ, AreEquivalentIdempotents e f := Iff.rfl

/-! ### 2. $S(\Phi)$, $S_\Phi$, and Closure as an Inverse Subsemigroup -/

/-- The subset $S(\Phi) \subseteq S$ of elements $s \in S$ such that for every $e \in \Phi$,
either $e s^* s = 0$, or $e s^* s = e$ and there exists $f \in \Phi$ satisfying $s e = f s$ and
$f s s^* = f$. -/
def Papers.arxiv_2212_01863.rightIdealizer {S : Type*} [Mul S] [Star S] [Zero S]
    (Φ : Set S) : Set S :=
  {s : S | ∀ e ∈ Φ, e * star s * s = 0 ∨
    (e * star s * s = e ∧ ∃ f ∈ Φ, s * e = f * s ∧ f * s * star s = f)}

@[simp, grind =] lemma Papers.arxiv_2212_01863.mem_rightIdealizer_iff
    {S : Type*} [Mul S] [Star S] [Zero S] {Φ : Set S} {s : S} :
    s ∈ rightIdealizer Φ ↔
      ∀ e ∈ Φ, e * star s * s = 0 ∨
        (e * star s * s = e ∧ ∃ f ∈ Φ, s * e = f * s ∧ f * s * star s = f) := Iff.rfl

/-- Uniqueness of the target idempotent $f$: if two idempotents $f_1, f_2 \in E(S)$ both satisfy
$s e = f_i s$ and $f_i s s^* = f_i$, then $f_1 = f_2$. -/
theorem Papers.arxiv_2212_01863.eq_of_mul_idempotent_eq {S : Type*} [InverseSemigroup S]
    {s e f₁ f₂ : S}
    (hf₁ : f₁ ∈ InverseSemigroup.idempotents S) (hf₂ : f₂ ∈ InverseSemigroup.idempotents S)
    (h₁ : s * e = f₁ * s ∧ f₁ * s * star s = f₁)
    (h₂ : s * e = f₂ * s ∧ f₂ * s * star s = f₂) :
    f₁ = f₂ := by
  have hle : ∀ {u v : S}, u ∈ InverseSemigroup.idempotents S →
      u * s = v * s → u * s * star s = u → v * s * star s = v → u = u * v := by
    intro u v hu huv hus hvs
    have husv : u * s = u * v * s := by
      calc u * s = (u * u) * s := by rw [InverseSemigroup.mem_idempotents_iff.mp hu]
        _ = u * (u * s) := mul_assoc u u s
        _ = u * (v * s) := by rw [huv]
        _ = u * v * s := (mul_assoc u v s).symm
    calc u = u * s * star s := hus.symm
      _ = u * v * s * star s := by rw [husv]
      _ = u * (v * s * star s) := by simp only [mul_assoc]
      _ = u * v := by rw [hvs]
  have h12 : f₁ = f₁ * f₂ := hle hf₁ (h₁.1.symm.trans h₂.1) h₁.2 h₂.2
  have h21 : f₂ = f₂ * f₁ := hle hf₂ (h₂.1.symm.trans h₁.1) h₂.2 h₁.2
  exact h12.trans ((InverseSemigroup.comm_of_idempotent hf₁ hf₂).trans h21.symm)

/-- Dual uniqueness of the source idempotent $e$: if two idempotents $e_1, e_2 \in E(S)$ satisfy
$s e_i = f s$ and $e_i s^* s = e_i$, then $e_1 = e_2$. -/
theorem Papers.arxiv_2212_01863.eq_of_idempotent_mul_eq {S : Type*} [InverseSemigroup S]
    {s e₁ e₂ f : S}
    (he₁ : e₁ ∈ InverseSemigroup.idempotents S) (he₂ : e₂ ∈ InverseSemigroup.idempotents S)
    (h₁ : s * e₁ = f * s ∧ e₁ * star s * s = e₁)
    (h₂ : s * e₂ = f * s ∧ e₂ * star s * s = e₂) :
    e₁ = e₂ := by
  have hle : ∀ {u v : S}, u ∈ InverseSemigroup.idempotents S →
      v ∈ InverseSemigroup.idempotents S →
      s * u = s * v → u * star s * s = u → u = u * v := by
    intro u v hu hv huv hus
    have hss : star s * s ∈ InverseSemigroup.idempotents S :=
      InverseSemigroup.star_mul_self_mem_idempotents s
    have hsu : s * u = s * (v * u) := by
      calc s * u = s * (u * u) := by rw [InverseSemigroup.mem_idempotents_iff.mp hu]
        _ = (s * u) * u := (mul_assoc s u u).symm
        _ = (s * v) * u := by rw [huv]
        _ = s * (v * u) := mul_assoc s v u
    have hcomm : v * (star s * s) = (star s * s) * v :=
      InverseSemigroup.comm_of_idempotent hv hss
    calc u = u * star s * s := hus.symm
      _ = u * (star s * s) := mul_assoc u (star s) s
      _ = (star s * s) * u := InverseSemigroup.comm_of_idempotent hu hss
      _ = star s * (s * u) := mul_assoc (star s) s u
      _ = star s * (s * (v * u)) := by rw [hsu]
      _ = ((star s * s) * v) * u := by simp only [mul_assoc]
      _ = (v * (star s * s)) * u := by rw [← hcomm]
      _ = v * ((star s * s) * u) := mul_assoc v (star s * s) u
      _ = v * (u * (star s * s)) := by
          rw [InverseSemigroup.comm_of_idempotent hu hss]
      _ = v * u := by rw [← mul_assoc u (star s) s, hus]
      _ = u * v := InverseSemigroup.comm_of_idempotent hv hu
  have h12 : e₁ = e₁ * e₂ := hle he₁ he₂ (h₁.1.trans h₂.1.symm) h₁.2
  have h21 : e₂ = e₂ * e₁ := hle he₂ he₁ (h₂.1.trans h₁.1.symm) h₂.2
  exact h12.trans ((InverseSemigroup.comm_of_idempotent he₁ he₂).trans h21.symm)

/-- For an idempotent family $\Phi$, every $s \in S(\Phi)$ and $e \in \Phi$ with $e s^* s = e$
admits a unique $f \in \Phi$ satisfying $s e = f s$ and $f s s^* = f$. -/
theorem Papers.arxiv_2212_01863.existsUnique_of_mem_rightIdealizer
    {S : Type*} [InverseSemigroup S] [Zero S] {Φ : Set S} (hΦ : IsIdempotentFamily Φ)
    {s e : S} (hs : s ∈ rightIdealizer Φ) (he : e ∈ Φ) (hes : e * star s * s = e) :
    ∃! f : S, f ∈ Φ ∧ s * e = f * s ∧ f * s * star s = f := by
  rcases hs e he with h0 | ⟨_, f, hfΦ, hse, hfs⟩
  · exact absurd (hes.symm.trans h0) (hΦ.2.1 e he)
  · refine ⟨f, ⟨hfΦ, hse, hfs⟩, fun f' ⟨hf'Φ, hse', hfs'⟩ ↦ ?_⟩
    exact eq_of_mul_idempotent_eq (hΦ.1 hf'Φ) (hΦ.1 hfΦ) ⟨hse', hfs'⟩ ⟨hse, hfs⟩

/-- The symmetric subset $S_\Phi = S(\Phi) \cap S(\Phi)^*$ of $S$, where
$R^* = \{s^* \mid s \in R\}$. -/
def Papers.arxiv_2212_01863.idempotentSubsemigroupSet {S : Type*} [Mul S] [Star S] [Zero S]
    (Φ : Set S) : Set S :=
  rightIdealizer Φ ∩ (star '' rightIdealizer Φ)

@[simp, grind =] theorem Papers.arxiv_2212_01863.mem_idempotentSubsemigroupSet_iff
    {S : Type*} [Mul S] [InvolutiveStar S] [Zero S] {Φ : Set S} {s : S} :
    s ∈ idempotentSubsemigroupSet Φ ↔ s ∈ rightIdealizer Φ ∧ star s ∈ rightIdealizer Φ := by
  refine ⟨fun ⟨hs, t, ht, hts⟩ ↦ ⟨hs, hts ▸ (star_star t).symm ▸ ht⟩,
    fun ⟨hs, hss⟩ ↦ ⟨hs, star s, hss, star_star s⟩⟩

private lemma mul_star_mul_eq_zero_of_right {S : Type*} [InverseSemigroup S] [Zero S]
    [IsZeroAbsorbing S] {e s t : S} (ht0 : e * star t * t = 0) :
    e * star (s * t) * (s * t) = 0 := by
  let u : S := star t * (star s * s) * t
  have hu : u ∈ InverseSemigroup.idempotents S :=
    InverseSemigroup.conj_mem_idempotents t (InverseSemigroup.star_mul_self_mem_idempotents s)
  have htt : star t * t ∈ InverseSemigroup.idempotents S :=
    InverseSemigroup.star_mul_self_mem_idempotents t
  have httu : (star t * t) * u = u := by
    calc (star t * t) * u = u * (star t * t) := InverseSemigroup.comm_of_idempotent htt hu
      _ = star t * (star s * s) * (t * star t * t) := by simp only [u, mul_assoc]
      _ = u := by rw [InverseSemigroup.mul_star_mul_self t]
  calc e * star (s * t) * (s * t) = e * u := by simp only [u, star_mul, mul_assoc]
    _ = e * ((star t * t) * u) := by rw [httu]
    _ = (e * star t * t) * u := by simp only [mul_assoc]
    _ = 0 * u := by rw [ht0]
    _ = 0 := IsZeroAbsorbing.zero_mul u

private lemma mul_star_mul_conj_of_intertwine {S : Type*} [InverseSemigroup S]
    {e f s t : S} (he : e ∈ InverseSemigroup.idempotents S)
    (hf : f ∈ InverseSemigroup.idempotents S) (htef : t * e = f * t) :
    e * star (s * t) * (s * t) = star t * (f * star s * s) * t := by
  have het_star : e * star t = star t * f := by
    simpa only [star_mul, InverseSemigroup.star_eq_self_of_mem_idempotents he,
      InverseSemigroup.star_eq_self_of_mem_idempotents hf] using congrArg star htef
  calc e * star (s * t) * (s * t) = (e * star t) * star s * s * t := by
        simp only [star_mul, mul_assoc]
    _ = star t * (f * star s * s) * t := by rw [het_star]; simp only [mul_assoc]

private lemma maps_comp {S : Type*} [InverseSemigroup S] {e f g s t : S}
    (he : e ∈ InverseSemigroup.idempotents S) (hf : f ∈ InverseSemigroup.idempotents S)
    (hte : e * star t * t = e) (htef : t * e = f * t) (hft : f * t * star t = f)
    (hsf : f * star s * s = f) (hsfg : s * f = g * s) (hgs : g * s * star s = g) :
    e * star (s * t) * (s * t) = e ∧
      (s * t) * e = g * (s * t) ∧ g * (s * t) * star (s * t) = g := by
  have het_star : e * star t = star t * f := by
    simpa only [star_mul, InverseSemigroup.star_eq_self_of_mem_idempotents he,
      InverseSemigroup.star_eq_self_of_mem_idempotents hf] using congrArg star htef
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_star_mul_conj_of_intertwine he hf htef, hsf, ← het_star, hte]
  · calc (s * t) * e = s * (t * e) := mul_assoc s t e
      _ = (s * f) * t := by rw [htef, ← mul_assoc]
      _ = g * (s * t) := by rw [hsfg, mul_assoc]
  · calc g * (s * t) * star (s * t) = (g * s) * t * star t * star s := by
          simp only [star_mul, mul_assoc]
      _ = s * (f * t * star t) * star s := by rw [← hsfg]; simp only [mul_assoc]
      _ = (s * f) * star s := by rw [hft]
      _ = g * s * star s := by rw [hsfg]
      _ = g := hgs

/-- For any subset $\Phi \subseteq E(S)$ of idempotents in an inverse semigroup with absorbing zero,
$S(\Phi)$ is closed under multiplication. -/
theorem Papers.arxiv_2212_01863.mul_mem_rightIdealizer
    {S : Type*} [InverseSemigroup S] [Zero S] [IsZeroAbsorbing S]
    {Φ : Set S} (hΦ : Φ ⊆ InverseSemigroup.idempotents S)
    {s t : S} (hs : s ∈ rightIdealizer Φ) (ht : t ∈ rightIdealizer Φ) :
    s * t ∈ rightIdealizer Φ := by
  intro e heΦ
  rcases ht e heΦ with ht0 | ⟨hte, f, hfΦ, htef, hft⟩
  · exact Or.inl (mul_star_mul_eq_zero_of_right ht0)
  · rcases hs f hfΦ with hs0 | ⟨hsf, g, hgΦ, hsfg, hgs⟩
    · refine Or.inl ?_
      rw [mul_star_mul_conj_of_intertwine (hΦ heΦ) (hΦ hfΦ) htef, hs0,
        IsZeroAbsorbing.mul_zero, IsZeroAbsorbing.zero_mul]
    · rcases maps_comp (hΦ heΦ) (hΦ hfΦ) hte htef hft hsf hsfg hgs with ⟨h1, h2, h3⟩
      exact Or.inr ⟨h1, g, hgΦ, h2, h3⟩

/-- For any subset $\Phi \subseteq E(S)$ of idempotents in an inverse semigroup with absorbing zero,
$S_\Phi = S(\Phi) \cap S(\Phi)^*$ is an inverse subsemigroup of $S$. -/
theorem Papers.arxiv_2212_01863.isInverseSubsemigroup_idempotentSubsemigroupSet
    {S : Type*} [InverseSemigroup S] [Zero S] [IsZeroAbsorbing S]
    {Φ : Set S} (hΦ : Φ ⊆ InverseSemigroup.idempotents S) :
    InverseSemigroup.IsInverseSubsemigroup (idempotentSubsemigroupSet Φ) := by
  rw [InverseSemigroup.isInverseSubsemigroup_iff]
  refine ⟨fun a b ha hb ↦ ?_, fun a ha ↦ ?_⟩
  · rw [mem_idempotentSubsemigroupSet_iff] at ha hb ⊢
    exact ⟨mul_mem_rightIdealizer hΦ ha.1 hb.1,
      (star_mul a b).symm ▸ mul_mem_rightIdealizer hΦ hb.2 ha.2⟩
  · rw [mem_idempotentSubsemigroupSet_iff] at ha ⊢
    exact ⟨ha.2, (star_star a).symm ▸ ha.1⟩

/-- The bundled inverse subsemigroup $S_\Phi \le S$ associated to an idempotent family
$\Phi \subseteq E(S)$. -/
def Papers.arxiv_2212_01863.idempotentSubsemigroup
    {S : Type*} [InverseSemigroup S] [Zero S] [IsZeroAbsorbing S]
    (Φ : Set S) (hΦ : IsIdempotentFamily Φ) :
    InverseSemigroup.InverseSubsemigroup S :=
  InverseSemigroup.InverseSubsemigroup.ofSet (isInverseSubsemigroup_idempotentSubsemigroupSet hΦ.1)

@[simp, grind =] lemma Papers.arxiv_2212_01863.mem_idempotentSubsemigroup_iff
    {S : Type*} [InverseSemigroup S] [Zero S] [IsZeroAbsorbing S]
    {Φ : Set S} {hΦ : IsIdempotentFamily Φ} {s : S} :
    s ∈ idempotentSubsemigroup Φ hΦ ↔ s ∈ rightIdealizer Φ ∧ star s ∈ rightIdealizer Φ :=
  mem_idempotentSubsemigroupSet_iff

/-- The absorbing zero `0 : S` belongs to `rightIdealizer Φ`. -/
theorem Papers.arxiv_2212_01863.zero_mem_rightIdealizer
    {S : Type*} [InverseSemigroup S] [Zero S] [IsZeroAbsorbing S] (Φ : Set S) :
    (0 : S) ∈ rightIdealizer Φ :=
  fun _ _ ↦ Or.inl (IsZeroAbsorbing.mul_zero _)

/-- The absorbing zero `0 : S` belongs to `idempotentSubsemigroup Φ hΦ`. -/
theorem Papers.arxiv_2212_01863.zero_mem_idempotentSubsemigroup
    {S : Type*} [InverseSemigroup S] [Zero S] [IsZeroAbsorbing S]
    (Φ : Set S) (hΦ : IsIdempotentFamily Φ) :
    (0 : S) ∈ idempotentSubsemigroup Φ hΦ :=
  mem_idempotentSubsemigroup_iff.mpr
    ⟨zero_mem_rightIdealizer Φ, (star_zero_of_isZeroAbsorbing S).symm ▸ zero_mem_rightIdealizer Φ⟩

/-- Induced `Zero` element on `idempotentSubsemigroup Φ hΦ`. -/
instance Papers.arxiv_2212_01863.instZeroIdempotentSubsemigroup
    {S : Type*} [InverseSemigroup S] [Zero S] [IsZeroAbsorbing S]
    (Φ : Set S) (hΦ : IsIdempotentFamily Φ) :
    Zero (idempotentSubsemigroup Φ hΦ) :=
  ⟨⟨0, zero_mem_idempotentSubsemigroup Φ hΦ⟩⟩

@[simp] lemma Papers.arxiv_2212_01863.coe_zero_idempotentSubsemigroup
    {S : Type*} [InverseSemigroup S] [Zero S] [IsZeroAbsorbing S]
    (Φ : Set S) (hΦ : IsIdempotentFamily Φ) :
    ((0 : idempotentSubsemigroup Φ hΦ) : S) = 0 := rfl

/-- `idempotentSubsemigroup Φ hΦ` inherits two-sided zero absorption. -/
instance Papers.arxiv_2212_01863.instIsZeroAbsorbingIdempotentSubsemigroup
    {S : Type*} [InverseSemigroup S] [Zero S] [IsZeroAbsorbing S]
    (Φ : Set S) (hΦ : IsIdempotentFamily Φ) :
    IsZeroAbsorbing (idempotentSubsemigroup Φ hΦ) where
  zero_mul a := Subtype.ext (IsZeroAbsorbing.zero_mul (a : S))
  mul_zero a := Subtype.ext (IsZeroAbsorbing.mul_zero (a : S))

/-- In an inverse semigroup with multiplicative identity `1`, `1` belongs to `rightIdealizer Φ` for
any subset $\Phi \subseteq E(S)$. -/
theorem Papers.arxiv_2212_01863.one_mem_rightIdealizer
    {S : Type*} [InverseSemigroup S] [Zero S] [One S] [IsOneIdentity S] (Φ : Set S) :
    (1 : S) ∈ rightIdealizer Φ := by
  intro e heΦ
  refine Or.inr ⟨?_, e, heΦ, ?_, ?_⟩
  · rw [star_one_of_isOneIdentity, IsOneIdentity.mul_one, IsOneIdentity.mul_one]
  · rw [IsOneIdentity.one_mul, IsOneIdentity.mul_one]
  · rw [star_one_of_isOneIdentity, IsOneIdentity.mul_one, IsOneIdentity.mul_one]

/-- In an inverse semigroup with multiplicative identity `1`, `1` belongs to
`idempotentSubsemigroup Φ hΦ`. -/
theorem Papers.arxiv_2212_01863.one_mem_idempotentSubsemigroup
    {S : Type*} [InverseSemigroup S] [Zero S] [IsZeroAbsorbing S] [One S] [IsOneIdentity S]
    (Φ : Set S) (hΦ : IsIdempotentFamily Φ) :
    (1 : S) ∈ idempotentSubsemigroup Φ hΦ :=
  mem_idempotentSubsemigroup_iff.mpr
    ⟨one_mem_rightIdealizer Φ, (star_one_of_isOneIdentity S).symm ▸ one_mem_rightIdealizer Φ⟩

/-- Induced multiplicative identity `1` on `idempotentSubsemigroup Φ hΦ`. -/
instance Papers.arxiv_2212_01863.instOneIdempotentSubsemigroup
    {S : Type*} [InverseSemigroup S] [Zero S] [IsZeroAbsorbing S] [One S] [IsOneIdentity S]
    (Φ : Set S) (hΦ : IsIdempotentFamily Φ) :
    One (idempotentSubsemigroup Φ hΦ) :=
  ⟨⟨1, one_mem_idempotentSubsemigroup Φ hΦ⟩⟩

@[simp] lemma Papers.arxiv_2212_01863.coe_one_idempotentSubsemigroup
    {S : Type*} [InverseSemigroup S] [Zero S] [IsZeroAbsorbing S] [One S] [IsOneIdentity S]
    (Φ : Set S) (hΦ : IsIdempotentFamily Φ) :
    ((1 : idempotentSubsemigroup Φ hΦ) : S) = 1 := rfl

/-- `idempotentSubsemigroup Φ hΦ` inherits a two-sided multiplicative identity `1`. -/
instance Papers.arxiv_2212_01863.instIsOneIdentityIdempotentSubsemigroup
    {S : Type*} [InverseSemigroup S] [Zero S] [IsZeroAbsorbing S] [One S] [IsOneIdentity S]
    (Φ : Set S) (hΦ : IsIdempotentFamily Φ) :
    IsOneIdentity (idempotentSubsemigroup Φ hΦ) where
  one_mul a := Subtype.ext (IsOneIdentity.one_mul (a : S))
  mul_one a := Subtype.ext (IsOneIdentity.mul_one (a : S))

/-! ### 3. The Action Homomorphism $\alpha : S_\Phi \to \mathrm{PB}(\Phi)$ -/

/-- The domain subset $A(s) = \{e \in \Phi \mid e s^* s = e\} \subseteq \Phi$ of the action of
$s \in S$ on $\Phi$. -/
def Papers.arxiv_2212_01863.actionDom {S : Type*} [Mul S] [Star S]
    (Φ : Set S) (s : S) : Set Φ :=
  {e : Φ | (e : S) * star s * s = (e : S)}

@[simp, grind =] lemma Papers.arxiv_2212_01863.mem_actionDom_iff
    {S : Type*} [Mul S] [Star S] {Φ : Set S} {s : S} {e : Φ} :
    e ∈ actionDom Φ s ↔ (e : S) * star s * s = (e : S) := Iff.rfl

/-- The range subset $B(s) = \{f \in \Phi \mid \exists e \in A(s),\, s e = f s \land f s s^* = f\}$
of the action of $s \in S$ on $\Phi$. -/
def Papers.arxiv_2212_01863.actionRan {S : Type*} [Mul S] [Star S]
    (Φ : Set S) (s : S) : Set Φ :=
  {f : Φ | ∃ e ∈ actionDom Φ s, s * (e : S) = (f : S) * s ∧ (f : S) * s * star s = (f : S)}

@[simp, grind =] lemma Papers.arxiv_2212_01863.mem_actionRan_iff
    {S : Type*} [Mul S] [Star S] {Φ : Set S} {s : S} {f : Φ} :
    f ∈ actionRan Φ s ↔
      ∃ e ∈ actionDom Φ s, s * (e : S) = (f : S) * s ∧ (f : S) * s * star s = (f : S) := Iff.rfl

private lemma exists_subtype_of_mem_rightIdealizer
    {S : Type*} [InverseSemigroup S] [Zero S] {Φ : Set S} (hΦ : IsIdempotentFamily Φ)
    {s : S} (hs : s ∈ rightIdealizer Φ) (e : Φ) (he : (e : S) * star s * s = (e : S)) :
    ∃ f : Φ, s * (e : S) = (f : S) * s ∧ (f : S) * s * star s = (f : S) := by
  obtain ⟨f, ⟨hfΦ, hse, hfs⟩, -⟩ := existsUnique_of_mem_rightIdealizer hΦ hs e.2 he
  exact ⟨⟨f, hfΦ⟩, hse, hfs⟩

/-- Underlying partial bijection $\alpha_s \in \mathrm{PB}(\Phi)$ induced by $s \in S_\Phi$. -/
noncomputable def Papers.arxiv_2212_01863.alphaPEquiv
    {S : Type*} [InverseSemigroup S] [Zero S] [IsZeroAbsorbing S]
    (Φ : Set S) (hΦ : IsIdempotentFamily Φ) (s : idempotentSubsemigroup Φ hΦ) : Φ ≃. Φ where
  toFun e :=
    have := Classical.propDecidable ((e : S) * star (s : S) * (s : S) = (e : S))
    if he : (e : S) * star (s : S) * (s : S) = (e : S) then
      let hex := existsUnique_of_mem_rightIdealizer hΦ
        (mem_idempotentSubsemigroup_iff.mp s.2).1 e.2 he
      some ⟨Classical.choose hex, (Classical.choose_spec hex).1.1⟩
    else
      none
  invFun f :=
    have := Classical.propDecidable ((f : S) * star (star (s : S)) * star (s : S) = (f : S))
    if hf : (f : S) * star (star (s : S)) * star (s : S) = (f : S) then
      let hex := existsUnique_of_mem_rightIdealizer hΦ
        (mem_idempotentSubsemigroup_iff.mp s.2).2 f.2 hf
      some ⟨Classical.choose hex, (Classical.choose_spec hex).1.1⟩
    else
      none
  inv e f := by
    classical
    have he_star : star (e : S) = (e : S) :=
      InverseSemigroup.star_eq_self_of_mem_idempotents (hΦ.1 e.2)
    have hf_star : star (f : S) = (f : S) :=
      InverseSemigroup.star_eq_self_of_mem_idempotents (hΦ.1 f.2)
    have hl : ∀ {t : S} (ht : t ∈ rightIdealizer Φ) {u v : Φ},
        (if hu : (u : S) * star t * t = (u : S) then
            let hex := existsUnique_of_mem_rightIdealizer hΦ ht u.2 hu
            some ⟨Classical.choose hex, (Classical.choose_spec hex).1.1⟩
          else none) = some v ↔
        (u : S) * star t * t = (u : S) ∧
          t * (u : S) = (v : S) * t ∧ (v : S) * t * star t = (v : S) := by
      intro t ht u v
      split_ifs with hu
      · simp only [hu, Option.some.injEq, true_and]
        let hex := existsUnique_of_mem_rightIdealizer hΦ ht u.2 hu
        have hspec := (Classical.choose_spec hex).1
        refine ⟨fun hEq ↦ ?_, fun hv ↦ Subtype.ext ?_⟩
        · have hval : Classical.choose hex = (v : S) := congrArg Subtype.val hEq
          exact hval ▸ hspec.2
        · exact eq_of_mul_idempotent_eq (hΦ.1 hspec.1) (hΦ.1 v.2) hspec.2 hv
      · simp only [hu, false_and]
    rw [hl (mem_idempotentSubsemigroup_iff.mp s.2).2,
      hl (mem_idempotentSubsemigroup_iff.mp s.2).1]
    simp only [star_star]
    refine ⟨fun ⟨hfs, hsf, hes⟩ ↦ ⟨hes, ?_, hfs⟩, fun ⟨hes, hse, hfs⟩ ↦ ⟨hfs, ?_, hes⟩⟩
    · simpa only [star_mul, star_star, he_star, hf_star, eq_comm] using congrArg star hsf
    · simpa only [star_mul, he_star, hf_star, eq_comm] using congrArg star hse

private lemma mem_alphaPEquiv_iff
    {S : Type*} [InverseSemigroup S] [Zero S] [IsZeroAbsorbing S]
    {Φ : Set S} {hΦ : IsIdempotentFamily Φ}
    {s : idempotentSubsemigroup Φ hΦ} {e f : Φ} :
    f ∈ (alphaPEquiv Φ hΦ s) e ↔
      (e : S) * star (s : S) * (s : S) = (e : S) ∧
        (s : S) * (e : S) = (f : S) * (s : S) ∧
        (f : S) * (s : S) * star (s : S) = (f : S) := by
  classical
  change (alphaPEquiv Φ hΦ s).toFun e = some f ↔ _
  dsimp only [alphaPEquiv]
  split_ifs with he
  · simp only [he, Option.some.injEq, true_and]
    let hex := existsUnique_of_mem_rightIdealizer hΦ
      (mem_idempotentSubsemigroup_iff.mp s.2).1 e.2 he
    have hspec := (Classical.choose_spec hex).1
    refine ⟨fun hEq ↦ ?_, fun hf ↦ Subtype.ext ?_⟩
    · have hval : Classical.choose hex = (f : S) := congrArg Subtype.val hEq
      exact hval ▸ hspec.2
    · exact eq_of_mul_idempotent_eq (hΦ.1 hspec.1) (hΦ.1 f.2) hspec.2 hf
  · simp only [he, false_and]

/-- The canonical semigroup homomorphism $s \mapsto \alpha_s : S_\Phi \to \mathrm{PB}(\Phi)$
mapping each $s \in S_\Phi$ to its induced partial bijection $\alpha_s = (A(s), \alpha(s), B(s))$
on $\Phi$. -/
noncomputable def Papers.arxiv_2212_01863.alphaHom
    {S : Type*} [InverseSemigroup S] [Zero S] [IsZeroAbsorbing S]
    (Φ : Set S) (hΦ : IsIdempotentFamily Φ) :
    idempotentSubsemigroup Φ hΦ →ₙ* PartialBijection Φ where
  toFun s := ⟨alphaPEquiv Φ hΦ s⟩
  map_mul' s t := PartialBijection.ext_mem_iff fun e g ↦ by
    change g ∈ alphaPEquiv Φ hΦ (s * t) e ↔
      g ∈ (alphaPEquiv Φ hΦ t).trans (alphaPEquiv Φ hΦ s) e
    rw [PEquiv.mem_trans]
    simp only [mem_alphaPEquiv_iff, InverseSemigroup.InverseSubsemigroup.coe_mul]
    constructor
    · rintro ⟨hest, hst_eg, hgst⟩
      have ht_ne : (e : S) * star (t : S) * (t : S) ≠ 0 := fun ht0 ↦
        hΦ.2.1 e.1 e.2 (hest.symm.trans (mul_star_mul_eq_zero_of_right ht0))
      rcases (mem_idempotentSubsemigroup_iff.mp t.2).1 e.1 e.2 with ht0 | ⟨hte, f, hfΦ, htef, hft⟩
      · exact absurd ht0 ht_ne
      · have hs_ne : f * star (s : S) * (s : S) ≠ 0 := fun hs0 ↦ by
          have h0 : (e : S) * star ((s : S) * (t : S)) * ((s : S) * (t : S)) = 0 := by
            rw [mul_star_mul_conj_of_intertwine (hΦ.1 e.2) (hΦ.1 hfΦ) htef, hs0,
              IsZeroAbsorbing.mul_zero, IsZeroAbsorbing.zero_mul]
          exact hΦ.2.1 e.1 e.2 (hest.symm.trans h0)
        rcases (mem_idempotentSubsemigroup_iff.mp s.2).1 f hfΦ with
          hs0 | ⟨hsf, g', hg'Φ, hsfg', hg's⟩
        · exact absurd hs0 hs_ne
        · rcases maps_comp (hΦ.1 e.2) (hΦ.1 hfΦ) hte htef hft hsf hsfg' hg's with ⟨_, h2, h3⟩
          have hg_eq : g' = (g : S) :=
            eq_of_mul_idempotent_eq (hΦ.1 hg'Φ) (hΦ.1 g.2) ⟨h2, h3⟩ ⟨hst_eg, hgst⟩
          subst hg_eq
          exact ⟨⟨f, hfΦ⟩, ⟨hte, htef, hft⟩, ⟨hsf, hsfg', hg's⟩⟩
    · rintro ⟨f, ⟨hte, htef, hft⟩, ⟨hsf, hsfg, hgs⟩⟩
      exact maps_comp (hΦ.1 e.2) (hΦ.1 f.2) hte htef hft hsf hsfg hgs

/-- Graph-membership characterization of `alphaHom Φ hΦ s`. -/
@[grind =] theorem Papers.arxiv_2212_01863.mem_toPEquiv_alphaHom_iff
    {S : Type*} [InverseSemigroup S] [Zero S] [IsZeroAbsorbing S]
    {Φ : Set S} {hΦ : IsIdempotentFamily Φ}
    {s : idempotentSubsemigroup Φ hΦ} {e f : Φ} :
    f ∈ (alphaHom Φ hΦ s).toPEquiv e ↔
      (e : S) * star (s : S) * (s : S) = (e : S) ∧
        (s : S) * (e : S) = (f : S) * (s : S) ∧
        (f : S) * (s : S) * star (s : S) = (f : S) :=
  mem_alphaPEquiv_iff

@[simp] theorem Papers.arxiv_2212_01863.toPEquiv_alphaHom_eq_some_iff
    {S : Type*} [InverseSemigroup S] [Zero S] [IsZeroAbsorbing S]
    {Φ : Set S} {hΦ : IsIdempotentFamily Φ}
    {s : idempotentSubsemigroup Φ hΦ} {e f : Φ} :
    (alphaHom Φ hΦ s).toPEquiv e = some f ↔
      (e : S) * star (s : S) * (s : S) = (e : S) ∧
        (s : S) * (e : S) = (f : S) * (s : S) ∧
        (f : S) * (s : S) * star (s : S) = (f : S) :=
  Option.mem_def.symm.trans mem_toPEquiv_alphaHom_iff

/-- The canonical homomorphism `alphaHom Φ hΦ` preserves the inverse semigroup involution `star`. -/
@[simp] theorem Papers.arxiv_2212_01863.alphaHom_star
    {S : Type*} [InverseSemigroup S] [Zero S] [IsZeroAbsorbing S]
    (Φ : Set S) (hΦ : IsIdempotentFamily Φ) (s : idempotentSubsemigroup Φ hΦ) :
    alphaHom Φ hΦ (star s) = star (alphaHom Φ hΦ s) :=
  InverseSemigroup.map_star (alphaHom Φ hΦ) s

/-- The domain of `alphaHom Φ hΦ s` is $A(s)$ (`actionDom Φ s`). -/
@[simp] theorem Papers.arxiv_2212_01863.dom_alphaHom
    {S : Type*} [InverseSemigroup S] [Zero S] [IsZeroAbsorbing S]
    (Φ : Set S) (hΦ : IsIdempotentFamily Φ) (s : idempotentSubsemigroup Φ hΦ) :
    (alphaHom Φ hΦ s).dom = actionDom Φ (s : S) := by
  ext e
  simp only [PartialBijection.mem_dom_iff, mem_toPEquiv_alphaHom_iff, mem_actionDom_iff]
  exact ⟨fun ⟨_, he, _, _⟩ ↦ he, fun he ↦
    let ⟨f, hse, hfs⟩ :=
      exists_subtype_of_mem_rightIdealizer hΦ (mem_idempotentSubsemigroup_iff.mp s.2).1 e he
    ⟨f, he, hse, hfs⟩⟩

/-- The range of `alphaHom Φ hΦ s` is $B(s)$ (`actionRan Φ s`). -/
@[simp] theorem Papers.arxiv_2212_01863.ran_alphaHom
    {S : Type*} [InverseSemigroup S] [Zero S] [IsZeroAbsorbing S]
    (Φ : Set S) (hΦ : IsIdempotentFamily Φ) (s : idempotentSubsemigroup Φ hΦ) :
    (alphaHom Φ hΦ s).ran = actionRan Φ (s : S) := by
  ext f
  simp only [PartialBijection.mem_ran_iff, mem_toPEquiv_alphaHom_iff, mem_actionRan_iff,
    mem_actionDom_iff]

/-- `alphaHom Φ hΦ` maps `0` to `0`. -/
@[simp] theorem Papers.arxiv_2212_01863.alphaHom_zero
    {S : Type*} [InverseSemigroup S] [Zero S] [IsZeroAbsorbing S]
    (Φ : Set S) (hΦ : IsIdempotentFamily Φ) :
    alphaHom Φ hΦ 0 = 0 := by
  rw [PartialBijection.eq_zero_iff_dom_eq_empty, dom_alphaHom]
  ext e
  simp only [mem_actionDom_iff, coe_zero_idempotentSubsemigroup, IsZeroAbsorbing.mul_zero,
    Set.mem_empty_iff_false, iff_false]
  exact (hΦ.2.1 e.1 e.2).symm

/-- In an inverse semigroup with multiplicative identity `1`, `alphaHom Φ hΦ` maps `1` to `1`. -/
@[simp] theorem Papers.arxiv_2212_01863.alphaHom_one
    {S : Type*} [InverseSemigroup S] [Zero S] [IsZeroAbsorbing S] [One S] [IsOneIdentity S]
    (Φ : Set S) (hΦ : IsIdempotentFamily Φ) :
    alphaHom Φ hΦ 1 = 1 :=
  PartialBijection.ext_mem_iff fun e f ↦ by
    rw [mem_toPEquiv_alphaHom_iff]
    simp [coe_one_idempotentSubsemigroup, star_one_of_isOneIdentity, IsOneIdentity.mul_one,
      IsOneIdentity.one_mul, Option.mem_def, Subtype.ext_iff]
