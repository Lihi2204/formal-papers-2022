module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Fullwood, Arthur J. Parzygnat, "On
   quantum states over time", arXiv:2202.03607 (v1), https://arxiv.org/abs/2202.03607, DOI:
   https://doi.org/10.1098/rspa.2022.0104. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_03607.FiniteDimCStar
public import Papers.arxiv_2202_03607.Positivity
public import Papers.arxiv_2202_03607.TensorCStar
public import Papers.arxiv_2202_03607.HSAdjoint

/-!
# Blooms, Channel States, Channel Densities, and the Choi–Jamiołkowski Isomorphism

This module formalizes the bloom $\mathrm{bloom}_F$, swapped bloom $\overline{\mathrm{bloom}}_F$,
basis-independent Jamiołkowski cup and cap maps with zig-zag identities, the channel state
$\mathscr{S}[F]$ and channel density $\mathscr{D}[F]$, the Choi–Jamiołkowski linear isomorphisms,
and the bloom density product lemmas from Fullwood and Parzygnat, *On quantum states over time*
(`arXiv:2202.03607v1`).

## Main declarations

* `Papers.arxiv_2202_03607.bloom` and `Papers.arxiv_2202_03607.swappedBloom`: the bloom
  $\mathrm{bloom}_F(a \otimes b) = a F(b)$ and swapped bloom
  $\overline{\mathrm{bloom}}_F(a \otimes b) = F(b) a$.
* `Papers.arxiv_2202_03607.cupMap`, `Papers.arxiv_2202_03607.capMap`,
  `Papers.arxiv_2202_03607.zigzag_left`, and `Papers.arxiv_2202_03607.zigzag_right`:
  basis-independent Jamiołkowski cup/cap maps and zig-zag identities.
* `Papers.arxiv_2202_03607.channelState`, `Papers.arxiv_2202_03607.channelDensity`,
  `Papers.arxiv_2202_03607.channelStateEquiv`, and
  `Papers.arxiv_2202_03607.channelDensityEquiv`: channel state $\mathscr{S}[F]$, channel density
  $\mathscr{D}[F]$, and Choi–Jamiołkowski linear isomorphisms.
* `Papers.arxiv_2202_03607.channelDensity_matrix_of_isSelfAdjointMap`: matrix-algebra formula
  $\mathscr{D}[F] = \sum_{i,j} E_{ij}^{(m)} \otimes F^*(E_{ji}^{(m)})$.
* `Papers.arxiv_2202_03607.isSelfAdjointMap_channelState_iff`,
  `Papers.arxiv_2202_03607.isSelfAdjoint_channelDensity_iff`,
  `Papers.arxiv_2202_03607.functionalDensity_comp_bloom`, and
  `Papers.arxiv_2202_03607.functionalDensity_comp_swappedBloom`: $\dagger$-preservation and
  bloom-density product identities.

## Source correspondence

* Definition 2.2 (, lines 601–618): `bloom`, `channelState`,
  `channelDensity`.
* Remarks 2.3 and 2.4 (, lines 620–795): `swappedBloom`,
  `channelState_eq_algTrace_comp_swappedBloom`, `cupMap`, `capMap`, `zigzag_left`, `zigzag_right`,
  `channelStateEquiv`, `channelDensityEquiv`.
* Example 2.5 (, , lines 798–814):
  `channelDensity_matrix_of_isSelfAdjointMap`, `channelDensity_id_matrix`,
  `channelDensity_id_matrix_eq_sum`.
* Lemma 3.4 (, lines 1269–1403):
  `isSelfAdjointMap_channelState_of_isSelfAdjointMap`,
  `isSelfAdjoint_channelDensity_of_isSelfAdjointMap`.
* Lemma 3.5 (, lines 1405–1424):
  `functionalDensity_comp_bloom`, `functionalDensity_comp_swappedBloom`.
-/

public section

noncomputable section

open scoped Matrix TensorProduct

namespace Papers.arxiv_2202_03607

/-! ### Bloom and swapped bloom -/

section Bloom

variable {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]

/-- The bloom $\mathrm{bloom}_F : \mathcal{A} \otimes \mathcal{B} \to \mathcal{A}$ of a linear
map $F : \mathcal{B} \to \mathcal{A}$, defined by
$\mathrm{bloom}_F := \mu_{\mathcal{A}} \circ (\mathrm{id}_{\mathcal{A}} \otimes F)$. -/
@[expose]
def bloom (F : B →ₗ[ℂ] A) : A ⊗[ℂ] B →ₗ[ℂ] A :=
  mulMap A ∘ₗ TensorProduct.map LinearMap.id F

/-- Unfolding lemma for `bloom`. -/
theorem bloom_def (F : B →ₗ[ℂ] A) : bloom F = mulMap A ∘ₗ TensorProduct.map LinearMap.id F := rfl

/-- Evaluating `bloom F` on a pure tensor $a \otimes b$ produces $a F(b)$. -/
@[simp, grind =]
theorem bloom_tmul (F : B →ₗ[ℂ] A) (a : A) (b : B) : bloom F (a ⊗ₜ[ℂ] b) = a * F b := rfl

/-- Additivity of `bloom` in $F$. -/
@[simp]
theorem bloom_add (F₁ F₂ : B →ₗ[ℂ] A) : bloom (F₁ + F₂) = bloom F₁ + bloom F₂ := by
  ext a b; simp [mul_add]

/-- Subtraction law for `bloom` in $F$. -/
@[simp]
theorem bloom_sub (F₁ F₂ : B →ₗ[ℂ] A) : bloom (F₁ - F₂) = bloom F₁ - bloom F₂ := by
  ext a b; simp [mul_sub]

/-- Scalar multiplication law for `bloom` in $F$. -/
@[simp]
theorem bloom_smul (c : ℂ) (F : B →ₗ[ℂ] A) : bloom (c • F) = c • bloom F := by
  ext a b; simp [Algebra.mul_smul_comm]

/-- The bloom of the zero map is zero. -/
@[simp]
theorem bloom_zero : bloom (0 : B →ₗ[ℂ] A) = 0 := by ext a b; simp

/-- The bloom of a unital map is unital. -/
theorem isUnitalMap_bloom {F : B →ₗ[ℂ] A} (hF : IsUnitalMap F) : IsUnitalMap (bloom F) := by
  rw [isUnitalMap_iff] at hF ⊢
  change bloom F (1 ⊗ₜ[ℂ] 1) = 1
  rw [bloom_tmul, hF, mul_one]

/-- Composing `bloom F` with the left inclusion $i_{\mathcal{A}}$ yields the identity on
$\mathcal{A}$ when $F$ is unital. -/
theorem bloom_comp_includeLeftMap {F : B →ₗ[ℂ] A} (hF : IsUnitalMap F) :
    bloom F ∘ₗ includeLeftMap A B = LinearMap.id := by
  ext a
  have h1 : F 1 = 1 := hF
  simp [includeLeftMap_apply, h1]

/-- Composing `bloom F` with the right inclusion $i_{\mathcal{B}}$ recovers $F$. -/
@[simp]
theorem bloom_comp_includeRightMap (F : B →ₗ[ℂ] A) :
    bloom F ∘ₗ includeRightMap A B = F := by ext b; simp [includeRightMap_apply]

/-- The swapped bloom $\overline{\mathrm{bloom}}_F : \mathcal{A} \otimes \mathcal{B} \to
\mathcal{A}$ of a linear map $F : \mathcal{B} \to \mathcal{A}$, defined by
$\overline{\mathrm{bloom}}_F := \mu_{\mathcal{A}} \circ (F \otimes \mathrm{id}_{\mathcal{A}})
\circ \gamma$. -/
@[expose]
def swappedBloom (F : B →ₗ[ℂ] A) : A ⊗[ℂ] B →ₗ[ℂ] A :=
  mulMap A ∘ₗ TensorProduct.map F LinearMap.id ∘ₗ (swapMap A B).toLinearMap

/-- Evaluating `swappedBloom F` on a pure tensor $a \otimes b$ produces $F(b) a$. -/
@[simp, grind =]
theorem swappedBloom_tmul (F : B →ₗ[ℂ] A) (a : A) (b : B) :
    swappedBloom F (a ⊗ₜ[ℂ] b) = F b * a := rfl

/-- Additivity of `swappedBloom` in $F$. -/
@[simp]
theorem swappedBloom_add (F₁ F₂ : B →ₗ[ℂ] A) :
    swappedBloom (F₁ + F₂) = swappedBloom F₁ + swappedBloom F₂ := by ext a b; simp [add_mul]

/-- Subtraction law for `swappedBloom` in $F$. -/
@[simp]
theorem swappedBloom_sub (F₁ F₂ : B →ₗ[ℂ] A) :
    swappedBloom (F₁ - F₂) = swappedBloom F₁ - swappedBloom F₂ := by ext a b; simp [sub_mul]

/-- Scalar multiplication law for `swappedBloom` in $F$. -/
@[simp]
theorem swappedBloom_smul (c : ℂ) (F : B →ₗ[ℂ] A) :
    swappedBloom (c • F) = c • swappedBloom F := by ext a b; simp [Algebra.smul_mul_assoc]

/-- The swapped bloom of the zero map is zero. -/
@[simp]
theorem swappedBloom_zero : swappedBloom (0 : B →ₗ[ℂ] A) = 0 := by ext a b; simp

/-- The swapped bloom of a unital map is unital. -/
theorem isUnitalMap_swappedBloom {F : B →ₗ[ℂ] A} (hF : IsUnitalMap F) :
    IsUnitalMap (swappedBloom F) := by
  rw [isUnitalMap_iff] at hF ⊢
  change swappedBloom F (1 ⊗ₜ[ℂ] 1) = 1
  rw [swappedBloom_tmul, hF, mul_one]

/-- Composing `swappedBloom F` with the left inclusion $i_{\mathcal{A}}$ yields the identity on
$\mathcal{A}$ when $F$ is unital. -/
theorem swappedBloom_comp_includeLeftMap {F : B →ₗ[ℂ] A} (hF : IsUnitalMap F) :
    swappedBloom F ∘ₗ includeLeftMap A B = LinearMap.id := by
  ext a
  have h1 : F 1 = 1 := hF
  simp [includeLeftMap_apply, h1]

/-- Composing `swappedBloom F` with the right inclusion $i_{\mathcal{B}}$ recovers $F$. -/
@[simp]
theorem swappedBloom_comp_includeRightMap (F : B →ₗ[ℂ] A) :
    swappedBloom F ∘ₗ includeRightMap A B = F := by ext b; simp [includeRightMap_apply]

end Bloom

/-! ### Basis-independent Jamiołkowski cup, cap, and zig-zag identities -/

section CupCap

variable (A : Type*) [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [FiniteDimCStarAlg A]

/-- The basis-independent Jamiołkowski cup $\mathrm{cup}_{\mathcal{A}} := \mathrm{tr} \circ
\mu_{\mathcal{A}} : \mathcal{A} \otimes \mathcal{A} \to \mathbb{C}$ sending
$a_1 \otimes a_2 \mapsto \mathrm{tr}(a_1 a_2)$. -/
def cupMap : A ⊗[ℂ] A →ₗ[ℂ] ℂ := algTrace ∘ₗ mulMap A

/-- Evaluating `cupMap A` on a pure tensor $a_1 \otimes a_2$ yields $\mathrm{tr}(a_1 a_2)$. -/
@[simp, grind =]
theorem cupMap_tmul (a₁ a₂ : A) : cupMap A (a₁ ⊗ₜ[ℂ] a₂) = algTrace (a₁ * a₂) := by rfl

/-- The basis-independent Jamiołkowski cap $\mathrm{cap}_{\mathcal{A}} := \mu_{\mathcal{A}}^*
\circ \mathrm{!}_{\mathcal{A}} : \mathbb{C} \to \mathcal{A} \otimes \mathcal{A}$ sending
$1 \mapsto \sum_\alpha e_\alpha \otimes e_\alpha^\dagger$. -/
def capMap : ℂ →ₗ[ℂ] A ⊗[ℂ] A := hsAdjoint (mulMap A) ∘ₗ shriekMap A

/-- Evaluating `capMap A` at $1$ yields $\mu_{\mathcal{A}}^*(1_{\mathcal{A}})$. -/
@[simp, grind =]
theorem capMap_one : capMap A 1 = hsAdjoint (mulMap A) 1 := by simp [capMap]

/-- Left zig-zag identity for the Jamiołkowski cup and cap:
$(\mathrm{cup}_{\mathcal{A}} \otimes \mathrm{id}_{\mathcal{A}}) \circ
(\mathrm{id}_{\mathcal{A}} \otimes \mathrm{cap}_{\mathcal{A}}) = \mathrm{id}_{\mathcal{A}}$. -/
theorem zigzag_left :
    (TensorProduct.lid ℂ A).toLinearMap ∘ₗ
      TensorProduct.map (cupMap A) (LinearMap.id : A →ₗ[ℂ] A) ∘ₗ
      (TensorProduct.assoc ℂ A A A).symm.toLinearMap ∘ₗ
      TensorProduct.map (LinearMap.id : A →ₗ[ℂ] A) (capMap A) ∘ₗ
      (TensorProduct.rid ℂ A).symm.toLinearMap =
    (LinearMap.id : A →ₗ[ℂ] A) := by
  ext a
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, TensorProduct.rid_symm_apply,
    TensorProduct.map_tmul, LinearMap.id_apply, capMap_one, hsAdjoint_mulMap_one,
    TensorProduct.tmul_sum, map_sum, TensorProduct.assoc_symm_tmul, cupMap_tmul,
    TensorProduct.lid_tmul]
  exact sum_algTrace_mul_basis_smul_star_basis a

/-- Right zig-zag identity for the Jamiołkowski cup and cap:
$(\mathrm{id}_{\mathcal{A}} \otimes \mathrm{cup}_{\mathcal{A}}) \circ
(\mathrm{cap}_{\mathcal{A}} \otimes \mathrm{id}_{\mathcal{A}}) = \mathrm{id}_{\mathcal{A}}$. -/
theorem zigzag_right :
    (TensorProduct.rid ℂ A).toLinearMap ∘ₗ
      TensorProduct.map (LinearMap.id : A →ₗ[ℂ] A) (cupMap A) ∘ₗ
      (TensorProduct.assoc ℂ A A A).toLinearMap ∘ₗ
      TensorProduct.map (capMap A) (LinearMap.id : A →ₗ[ℂ] A) ∘ₗ
      (TensorProduct.lid ℂ A).symm.toLinearMap =
    (LinearMap.id : A →ₗ[ℂ] A) := by
  ext a
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, TensorProduct.lid_symm_apply,
    TensorProduct.map_tmul, LinearMap.id_apply, capMap_one, hsAdjoint_mulMap_one,
    TensorProduct.sum_tmul, map_sum, TensorProduct.assoc_tmul, cupMap_tmul,
    TensorProduct.rid_tmul]
  exact sum_algTrace_star_basis_smul a

end CupCap

/-! ### Channel state and channel density -/

section ChannelStateOnly

variable {A B : Type*}
  [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [FiniteDimCStarAlg A]
  [Ring B] [Algebra ℂ B]

/-- The channel state $\mathscr{S}[F] := \mathrm{tr} \circ \mathrm{bloom}_F : \mathcal{A} \otimes
\mathcal{B} \to \mathbb{C}$ associated with a linear map $F : \mathcal{B} \to \mathcal{A}$. -/
@[expose]
def channelState (F : B →ₗ[ℂ] A) : A ⊗[ℂ] B →ₗ[ℂ] ℂ := algTrace ∘ₗ bloom F

/-- Unfolding lemma for `channelState`. -/
theorem channelState_def (F : B →ₗ[ℂ] A) : channelState F = algTrace ∘ₗ bloom F := rfl

/-- Evaluating `channelState F` on a pure tensor $a \otimes b$ yields $\mathrm{tr}(a F(b))$. -/
@[simp, grind =]
theorem channelState_tmul (F : B →ₗ[ℂ] A) (a : A) (b : B) :
    channelState F (a ⊗ₜ[ℂ] b) = algTrace (a * F b) := rfl

/-- By cyclicity of the trace, the channel state is equivalently expressed via the swapped bloom:
$\mathscr{S}[F] = \mathrm{tr} \circ \overline{\mathrm{bloom}}_F$. -/
theorem channelState_eq_algTrace_comp_swappedBloom (F : B →ₗ[ℂ] A) :
    channelState F = algTrace ∘ₗ swappedBloom F := by ext a b; simp [algTrace_mul_comm]

/-- Additivity of `channelState`. -/
@[simp]
theorem channelState_add (F₁ F₂ : B →ₗ[ℂ] A) :
    channelState (F₁ + F₂) = channelState F₁ + channelState F₂ := by ext a b; simp [mul_add]

/-- Subtraction law for `channelState`. -/
@[simp]
theorem channelState_sub (F₁ F₂ : B →ₗ[ℂ] A) :
    channelState (F₁ - F₂) = channelState F₁ - channelState F₂ := by ext a b; simp [mul_sub]

/-- Scalar multiplication law for `channelState`. -/
@[simp]
theorem channelState_smul (c : ℂ) (F : B →ₗ[ℂ] A) :
    channelState (c • F) = c • channelState F := by ext a b; simp [Algebra.mul_smul_comm]

/-- The channel state of the zero map is zero. -/
@[simp]
theorem channelState_zero : channelState (0 : B →ₗ[ℂ] A) = 0 := by ext a b; simp

/-- The channel state $\mathscr{S}[F]$ is $\dagger$-preserving if and only if $F$ is
$\dagger$-preserving. -/
theorem isSelfAdjointMap_channelState_iff [StarRing B] [StarModule ℂ B] (F : B →ₗ[ℂ] A) :
    IsSelfAdjointMap (channelState F) ↔ IsSelfAdjointMap F := by
  constructor
  · intro hC b
    apply eq_of_forall_algTrace_mul_left_eq
    intro a
    have h1 := hC (star a ⊗ₜ[ℂ] b)
    simp only [TensorProduct.star_tmul, star_star, channelState_tmul, ← algTrace_star,
      star_mul] at h1
    rw [h1, algTrace_mul_comm]
  · intro hF x
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [TensorProduct.star_tmul, channelState_tmul, hF b, ← star_mul, algTrace_star,
        algTrace_mul_comm]
    | add x₁ x₂ hx₁ hx₂ => simp [hx₁, hx₂]

/-- If $F : \mathcal{B} \to \mathcal{A}$ is $\dagger$-preserving, then its channel state
$\mathscr{S}[F]$ is $\dagger$-preserving. -/
theorem isSelfAdjointMap_channelState_of_isSelfAdjointMap [StarRing B] [StarModule ℂ B]
    {F : B →ₗ[ℂ] A} (hF : IsSelfAdjointMap F) : IsSelfAdjointMap (channelState F) :=
  (isSelfAdjointMap_channelState_iff F).mpr hF

end ChannelStateOnly

section ChannelDensity

variable {A B : Type*}
  [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [FiniteDimCStarAlg A]
  [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B] [FiniteDimCStarAlg B]

/-- The channel density $\mathscr{D}[F] := \mathrm{bloom}_F^*(1_{\mathcal{A}})^\dagger \in
\mathcal{A} \otimes \mathcal{B}$ associated with a linear map $F : \mathcal{B} \to \mathcal{A}$.
-/
def channelDensity (F : B →ₗ[ℂ] A) : A ⊗[ℂ] B := star (hsAdjoint (bloom F) 1)

/-- Unfolding lemma for `channelDensity`. -/
theorem channelDensity_def (F : B →ₗ[ℂ] A) :
    channelDensity F = star (hsAdjoint (bloom F) 1) := by rfl

/-- Factorization identity for the channel density:
$\mathscr{D}[F] =
((\mathrm{id}_{\mathcal{A}} \otimes F^*)(\mu_{\mathcal{A}}^*(1_{\mathcal{A}})))^\dagger$. -/
theorem channelDensity_eq_star_map_hsAdjoint_mulMap (F : B →ₗ[ℂ] A) :
    channelDensity F =
      star (TensorProduct.map LinearMap.id (hsAdjoint F) (hsAdjoint (mulMap A) 1)) := by
  rw [channelDensity_def, bloom_def, hsAdjoint_comp, hsAdjoint_tensorMap, hsAdjoint_id,
    LinearMap.comp_apply]

/-- Explicit matrix-unit basis expansion of the channel density:
$\mathscr{D}[F] = \sum_\alpha e_\alpha \otimes F^*(e_\alpha)^\dagger$. -/
theorem channelDensity_eq_sum_basis (F : B →ₗ[ℂ] A) :
    channelDensity F = ∑ α : Idx A, basis α ⊗ₜ[ℂ] star (hsAdjoint F (basis α)) := by
  rw [channelDensity_eq_star_map_hsAdjoint_mulMap, hsAdjoint_mulMap_one, map_sum, star_sum]
  rw [← (swapIdx (A := A)).sum_comp]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hstar : star (basis ((swapIdx (A := A)) α)) = basis α := by rw [← star_basis, star_star]
  simp [hstar]

/-- The channel density $\mathscr{D}[F]$ is the functional density of the channel state
$\mathscr{S}[F]$. -/
theorem channelDensity_eq_functionalDensity_channelState (F : B →ₗ[ℂ] A) :
    channelDensity F = functionalDensity (channelState F) := by
  rw [functionalDensity_def, channelState_def, hsAdjoint_comp, LinearMap.comp_apply,
    hsAdjoint_algTrace, shriekMap_one, channelDensity_def]

/-- Fundamental duality between channel density and channel state:
$\mathrm{tr}(\mathscr{D}[F]\, x) = \mathscr{S}[F](x)$ for all $x \in \mathcal{A} \otimes
\mathcal{B}$. -/
@[simp, grind =]
theorem algTrace_channelDensity_mul (F : B →ₗ[ℂ] A) (x : A ⊗[ℂ] B) :
    algTrace (channelDensity F * x) = channelState F x := by
  rw [channelDensity_eq_functionalDensity_channelState, algTrace_functionalDensity_mul]

/-- Uniqueness characterization of the channel density: $d = \mathscr{D}[F]$ if and only if
$\mathrm{tr}(d x) = \mathscr{S}[F](x)$ for all $x \in \mathcal{A} \otimes \mathcal{B}$. -/
theorem eq_channelDensity_iff (F : B →ₗ[ℂ] A) (d : A ⊗[ℂ] B) :
    d = channelDensity F ↔ ∀ x : A ⊗[ℂ] B, algTrace (d * x) = channelState F x := by
  rw [channelDensity_eq_functionalDensity_channelState, eq_functionalDensity_iff]

/-- Additivity of `channelDensity`. -/
@[simp]
theorem channelDensity_add (F₁ F₂ : B →ₗ[ℂ] A) :
    channelDensity (F₁ + F₂) = channelDensity F₁ + channelDensity F₂ := by
  simp [channelDensity_eq_functionalDensity_channelState]

/-- Subtraction law for `channelDensity`. -/
@[simp]
theorem channelDensity_sub (F₁ F₂ : B →ₗ[ℂ] A) :
    channelDensity (F₁ - F₂) = channelDensity F₁ - channelDensity F₂ := by
  simp [channelDensity_eq_functionalDensity_channelState]

/-- Scalar multiplication law for `channelDensity`. -/
@[simp]
theorem channelDensity_smul (c : ℂ) (F : B →ₗ[ℂ] A) :
    channelDensity (c • F) = c • channelDensity F := by
  simp [channelDensity_eq_functionalDensity_channelState]

/-- The channel density of the zero map is zero. -/
@[simp]
theorem channelDensity_zero : channelDensity (0 : B →ₗ[ℂ] A) = 0 := by
  simp [channelDensity_eq_functionalDensity_channelState]

/-- For a $\dagger$-preserving linear map $F : \mathcal{B} \to \mathcal{A}$, the channel density
simplifies to $\mathscr{D}[F] = \sum_\alpha e_\alpha \otimes F^*(e_\alpha^\dagger)$. -/
theorem channelDensity_of_isSelfAdjointMap {F : B →ₗ[ℂ] A} (hF : IsSelfAdjointMap F) :
    channelDensity F = ∑ α : Idx A, basis α ⊗ₜ[ℂ] hsAdjoint F (star (basis α)) := by
  rw [channelDensity_eq_sum_basis]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [hF.hsAdjoint (basis α)]

/-- The channel density of the identity map on any finite-dimensional $C^*$-algebra equals
$\mu_{\mathcal{A}}^*(1_{\mathcal{A}})$. -/
theorem channelDensity_id :
    channelDensity (LinearMap.id : A →ₗ[ℂ] A) = hsAdjoint (mulMap A) 1 := by
  have hid : IsSelfAdjointMap (LinearMap.id : A →ₗ[ℂ] A) := fun _ ↦ rfl
  rw [channelDensity_of_isSelfAdjointMap hid, hsAdjoint_id, hsAdjoint_mulMap_one]
  rfl

/-- The channel density $\mathscr{D}[F]$ is self-adjoint if and only if $F$ is
$\dagger$-preserving. -/
theorem isSelfAdjoint_channelDensity_iff (F : B →ₗ[ℂ] A) :
    IsSelfAdjoint (channelDensity F) ↔ IsSelfAdjointMap F := by
  rw [channelDensity_eq_functionalDensity_channelState,
    ← isSelfAdjointMap_iff_isSelfAdjoint_functionalDensity,
    isSelfAdjointMap_channelState_iff]

/-- If $F : \mathcal{B} \to \mathcal{A}$ is $\dagger$-preserving, then its channel density
$\mathscr{D}[F]$ is self-adjoint. -/
theorem isSelfAdjoint_channelDensity_of_isSelfAdjointMap {F : B →ₗ[ℂ] A}
    (hF : IsSelfAdjointMap F) : IsSelfAdjoint (channelDensity F) :=
  (isSelfAdjoint_channelDensity_iff F).mpr hF

/-- The functional density of $\omega \circ \mathrm{bloom}_F$ is the product
$\mathscr{D}[F](\mathscr{D}[\omega] \otimes 1_{\mathcal{B}})$. -/
theorem functionalDensity_comp_bloom (F : B →ₗ[ℂ] A) (ω : A →ₗ[ℂ] ℂ) :
    functionalDensity (ω ∘ₗ bloom F) =
      channelDensity F * (functionalDensity ω ⊗ₜ[ℂ] 1) := by
  symm
  rw [eq_functionalDensity_iff]
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    rw [mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul, algTrace_channelDensity_mul,
      channelState_tmul, mul_assoc, algTrace_functionalDensity_mul, LinearMap.comp_apply,
      bloom_tmul]
  | add x₁ x₂ hx₁ hx₂ => simp [mul_add, hx₁, hx₂]

/-- The functional density of $\omega \circ \overline{\mathrm{bloom}}_F$ is the product
$(\mathscr{D}[\omega] \otimes 1_{\mathcal{B}})\mathscr{D}[F]$. -/
theorem functionalDensity_comp_swappedBloom (F : B →ₗ[ℂ] A) (ω : A →ₗ[ℂ] ℂ) :
    functionalDensity (ω ∘ₗ swappedBloom F) =
      (functionalDensity ω ⊗ₜ[ℂ] 1) * channelDensity F := by
  symm
  rw [eq_functionalDensity_iff]
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    rw [mul_assoc, algTrace_mul_comm (functionalDensity ω ⊗ₜ[ℂ] (1 : B)), mul_assoc,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, algTrace_channelDensity_mul,
      channelState_tmul, mul_assoc, algTrace_mul_comm a, mul_assoc,
      algTrace_functionalDensity_mul, LinearMap.comp_apply, swappedBloom_tmul]
  | add x₁ x₂ hx₁ hx₂ => simp [mul_add, hx₁, hx₂]

end ChannelDensity

/-! ### Choi–Jamiołkowski linear isomorphisms and matrix-algebra channel density -/

section ChannelEquiv

/-- The Choi–Jamiołkowski linear isomorphism for channel states
$\mathscr{S}_{\mathcal{A},\mathcal{B}} : \mathrm{Hom}(\mathcal{B}, \mathcal{A}) \simeq_{\mathbb{C}}
\mathrm{Hom}(\mathcal{A} \otimes \mathcal{B}, \mathbb{C})$ sending $F \mapsto \mathscr{S}[F]$. -/
@[expose]
def channelStateEquiv (A B : Type*)
    [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [FiniteDimCStarAlg A]
    [Ring B] [Algebra ℂ B] :
    (B →ₗ[ℂ] A) ≃ₗ[ℂ] (A ⊗[ℂ] B →ₗ[ℂ] ℂ) where
  toFun := channelState
  map_add' := channelState_add
  map_smul' := channelState_smul
  invFun Φ :=
    { toFun := fun b ↦ ∑ α : Idx A, Φ (star (basis α) ⊗ₜ[ℂ] b) • basis α
      map_add' := fun b₁ b₂ ↦ by
        simp only [TensorProduct.tmul_add, map_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c b ↦ by
        simp only [TensorProduct.tmul_smul, map_smul, smul_eq_mul, RingHom.id_apply, mul_smul,
          Finset.smul_sum] }
  left_inv F := by ext b; exact sum_algTrace_star_basis_smul (F b)
  right_inv Φ := by
    apply TensorProduct.ext'
    intro a b
    rw [channelState_tmul]
    change algTrace (a * ∑ α : Idx A, Φ (star (basis α) ⊗ₜ[ℂ] b) • basis α) = Φ (a ⊗ₜ[ℂ] b)
    rw [Finset.mul_sum, map_sum]
    have h1 :
        ∑ α : Idx A, algTrace (a * (Φ (star (basis α) ⊗ₜ[ℂ] b) • basis α)) =
          Φ ((∑ α : Idx A, algTrace (a * basis α) • star (basis α)) ⊗ₜ[ℂ] b) := by
      rw [TensorProduct.sum_tmul, map_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Algebra.mul_smul_comm, ← TensorProduct.smul_tmul', map_smul, map_smul, smul_eq_mul,
        smul_eq_mul, mul_comm]
    rw [h1, sum_algTrace_mul_basis_smul_star_basis]

/-- Applying `channelStateEquiv A B` gives `channelState`. -/
@[simp, grind =]
theorem channelStateEquiv_apply {A B : Type*}
    [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [FiniteDimCStarAlg A]
    [Ring B] [Algebra ℂ B]
    (F : B →ₗ[ℂ] A) : channelStateEquiv A B F = channelState F := rfl

/-- Explicit formula for the inverse Choi–Jamiołkowski isomorphism
$\mathscr{S}_{\mathcal{A},\mathcal{B}}^{-1}(\Phi)(b) =
\sum_\alpha \Phi(e_\alpha^\dagger \otimes b)\, e_\alpha$. -/
theorem channelStateEquiv_symm_apply {A B : Type*}
    [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [FiniteDimCStarAlg A]
    [Ring B] [Algebra ℂ B]
    (Φ : A ⊗[ℂ] B →ₗ[ℂ] ℂ) (b : B) :
    (channelStateEquiv A B).symm Φ b = ∑ α : Idx A, Φ (star (basis α) ⊗ₜ[ℂ] b) • basis α := rfl

/-- Applying `channelState` to `(channelStateEquiv A B).symm Φ` recovers `Φ`. -/
@[simp]
theorem channelState_channelStateEquiv_symm {A B : Type*}
    [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [FiniteDimCStarAlg A]
    [Ring B] [Algebra ℂ B]
    (Φ : A ⊗[ℂ] B →ₗ[ℂ] ℂ) :
    channelState ((channelStateEquiv A B).symm Φ) = Φ :=
  (channelStateEquiv A B).apply_symm_apply Φ

/-- Applying `(channelStateEquiv A B).symm` to `channelState F` recovers `F`. -/
@[simp]
theorem channelStateEquiv_symm_channelState {A B : Type*}
    [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [FiniteDimCStarAlg A]
    [Ring B] [Algebra ℂ B]
    (F : B →ₗ[ℂ] A) :
    (channelStateEquiv A B).symm (channelState F) = F :=
  (channelStateEquiv A B).symm_apply_apply F

/-- The Choi–Jamiołkowski linear isomorphism for channel densities
$\mathscr{D}_{\mathcal{A},\mathcal{B}} : \mathrm{Hom}(\mathcal{B}, \mathcal{A}) \simeq_{\mathbb{C}}
\mathcal{A} \otimes \mathcal{B}$ sending $F \mapsto \mathscr{D}[F]$. -/
@[expose]
def channelDensityEquiv (A B : Type*)
    [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [FiniteDimCStarAlg A]
    [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B] [FiniteDimCStarAlg B] :
    (B →ₗ[ℂ] A) ≃ₗ[ℂ] A ⊗[ℂ] B :=
  channelStateEquiv A B ≪≫ₗ functionalDensityEquiv (A ⊗[ℂ] B)

/-- Applying `channelDensityEquiv A B` gives `channelDensity`. -/
@[simp, grind =]
theorem channelDensityEquiv_apply {A B : Type*}
    [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [FiniteDimCStarAlg A]
    [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B] [FiniteDimCStarAlg B]
    (F : B →ₗ[ℂ] A) :
    channelDensityEquiv A B F = channelDensity F :=
  (channelDensity_eq_functionalDensity_channelState F).symm

/-- Explicit formula for the inverse channel-density Choi–Jamiołkowski isomorphism
$\mathscr{D}_{\mathcal{A},\mathcal{B}}^{-1}(d)(b) =
\sum_\alpha \mathrm{tr}(d (e_\alpha^\dagger \otimes b))\, e_\alpha$. -/
theorem channelDensityEquiv_symm_apply {A B : Type*}
    [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [FiniteDimCStarAlg A]
    [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B] [FiniteDimCStarAlg B]
    (d : A ⊗[ℂ] B) (b : B) :
    (channelDensityEquiv A B).symm d b =
      ∑ α : Idx A, algTrace (d * (star (basis α) ⊗ₜ[ℂ] b)) • basis α := rfl

/-- Applying `channelDensity` to `(channelDensityEquiv A B).symm d` recovers `d`. -/
@[simp]
theorem channelDensity_channelDensityEquiv_symm {A B : Type*}
    [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [FiniteDimCStarAlg A]
    [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B] [FiniteDimCStarAlg B]
    (d : A ⊗[ℂ] B) :
    channelDensity ((channelDensityEquiv A B).symm d) = d := by
  rw [← channelDensityEquiv_apply, LinearEquiv.apply_symm_apply]

/-- Applying `(channelDensityEquiv A B).symm` to `channelDensity F` recovers `F`. -/
@[simp]
theorem channelDensityEquiv_symm_channelDensity {A B : Type*}
    [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [FiniteDimCStarAlg A]
    [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B] [FiniteDimCStarAlg B]
    (F : B →ₗ[ℂ] A) :
    (channelDensityEquiv A B).symm (channelDensity F) = F := by
  rw [← channelDensityEquiv_apply, LinearEquiv.symm_apply_apply]

/-- Matrix-algebra formula for the channel density of a $\dagger$-preserving map
$F : \mathbb{M}_n(\mathbb{C}) \to \mathbb{M}_m(\mathbb{C})$:
$\mathscr{D}[F] = \sum_{i,j} E_{ij}^{(m)} \otimes F^*(E_{ji}^{(m)})$. -/
theorem channelDensity_matrix_of_isSelfAdjointMap {m n : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {F : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ} (hF : IsSelfAdjointMap F) :
    channelDensity F =
      ∑ i : m, ∑ j : m,
        Matrix.single i j (1 : ℂ) ⊗ₜ[ℂ] hsAdjoint F (Matrix.single j i (1 : ℂ)) := by
  symm
  rw [eq_channelDensity_iff]
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul M N =>
    rw [Finset.sum_mul, map_sum, channelState_tmul]
    have hterm : ∀ i : m,
        algTrace ((∑ j : m,
            Matrix.single i j (1 : ℂ) ⊗ₜ[ℂ] hsAdjoint F (Matrix.single j i (1 : ℂ))) *
            (M ⊗ₜ[ℂ] N)) =
          ∑ j : m, M j i * (F N) i j := fun i ↦ by
      rw [Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Algebra.TensorProduct.tmul_mul_tmul, algTrace_tmul]
      have h1 : algTrace (Matrix.single i j (1 : ℂ) * M) = M j i := by
        rw [algTrace_matrix_apply]
        have hct : Matrix.single i j (1 : ℂ) = (Matrix.single j i (1 : ℂ))ᴴ := by
          rw [Matrix.conjTranspose_single, star_one]
        rw [hct, trace_conjTranspose_single_mul]
      have h2 : algTrace (hsAdjoint F (Matrix.single j i (1 : ℂ)) * N) = (F N) i j := by
        have hst : hsAdjoint F (Matrix.single j i (1 : ℂ)) =
            star (hsAdjoint F (Matrix.single i j (1 : ℂ))) := by
          rw [← hF.hsAdjoint]
          congr 1
          change Matrix.single j i (1 : ℂ) = (Matrix.single i j (1 : ℂ))ᴴ
          rw [Matrix.conjTranspose_single, star_one]
        rw [hst, algTrace_star_hsAdjoint_mul, algTrace_matrix_apply]
        exact trace_conjTranspose_single_mul i j (F N)
      rw [h1, h2]
    simp_rw [hterm]
    rw [algTrace_matrix_apply, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply]
    rw [Finset.sum_comm]
  | add x₁ x₂ hx₁ hx₂ => simp [mul_add, hx₁, hx₂]

/-- The channel density of the identity channel on $\mathbb{M}_m(\mathbb{C})$ equals
$\mu_{\mathbb{M}_m(\mathbb{C})}^*(\mathds{1}_m)$. -/
theorem channelDensity_id_matrix {m : Type*} [Fintype m] [DecidableEq m] :
    channelDensity (LinearMap.id : Matrix m m ℂ →ₗ[ℂ] Matrix m m ℂ) =
      hsAdjoint (mulMap (Matrix m m ℂ)) 1 :=
  channelDensity_id

/-- Explicit matrix-unit expansion of the channel density of the identity channel on
$\mathbb{M}_m(\mathbb{C})$:
$\mathscr{D}[\mathrm{id}_{\mathbb{M}_m(\mathbb{C})}] =
\sum_{i,j} E_{ij}^{(m)} \otimes E_{ji}^{(m)}$. -/
theorem channelDensity_id_matrix_eq_sum {m : Type*} [Fintype m] [DecidableEq m] :
    channelDensity (LinearMap.id : Matrix m m ℂ →ₗ[ℂ] Matrix m m ℂ) =
      ∑ i : m, ∑ j : m, Matrix.single i j (1 : ℂ) ⊗ₜ[ℂ] Matrix.single j i (1 : ℂ) := by
  have hid : IsSelfAdjointMap (LinearMap.id : Matrix m m ℂ →ₗ[ℂ] Matrix m m ℂ) := fun _ ↦ rfl
  rw [channelDensity_matrix_of_isSelfAdjointMap hid, hsAdjoint_id]
  rfl

end ChannelEquiv

end Papers.arxiv_2202_03607
