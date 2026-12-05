module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mostafa Hassanlou, Ebrahim Abbasi, Mehdi
   Kanani Arpatapeh, Sepideh Nasresfahani, "Product-type operators between minimal M\"{o}bius
   invariant spaces and Zygmund type spaces", arXiv:2210.04336,
   https://arxiv.org/abs/2210.04336v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_04336.Defs

/-!
# Generalized Stević–Sharma Product-Type Operators $T^m_{u,v,\varphi}$

Formalizes the generalized Stević–Sharma type operators $T^m_{u,v,\varphi}$ and their derivative
expansions from Section 1 and Section 2 of Mostafa Hassanlou, Ebrahim Abbasi, Mehdi Kanani
Arpatapeh, and Sepideh Nasresfahani, *"Product-type operators between minimal Möbius invariant
spaces and Zygmund type spaces"* (`arXiv:2210.04336v1`, `main.tex:118-134, 194-210`):

* `Papers.arxiv_2210_04336.genStevicSharmaFun` and `Papers.arxiv_2210_04336.stevicSharmaFun`:
  $(T^m_{u,v,\varphi} f)(z) = u(z) f(\varphi(z)) + v(z) f^{(m)}(\varphi(z))$ and its special cases
  $m = 1$ ($T_{u,v,\varphi}$), $v = 0$ ($u C_\varphi$), and $u = 0$ ($D^m_{\varphi,v}$).
* `Papers.arxiv_2210_04336.IsBoundedGenStevicSharma` and
  `Papers.arxiv_2210_04336.genStevicSharmaCLM`: boundedness of
  $T^m_{u,v,\varphi} : B_1 \to \mathcal{Z}_\alpha$ and its canonical continuous linear operator
  representation.
* `Papers.arxiv_2210_04336.coeffI`, `Papers.arxiv_2210_04336.coeffM2`,
  `Papers.arxiv_2210_04336.coeffM1`, `Papers.arxiv_2210_04336.deriv_genStevicSharmaFun_zero`,
  `Papers.arxiv_2210_04336.iteratedDeriv_two_genStevicSharmaFun_eq_sum_indexSetQ`:
  first and second derivative expansions of $T^m_{u,v,\varphi} f$ (`main.tex:199-209`).
-/

public section

noncomputable section

namespace Papers.arxiv_2210_04336

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real ComplexConjugate

private lemma deriv_indicator_ball_eq {f : ℂ → ℂ} {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    deriv ((ball (0 : ℂ) 1).indicator f) z = deriv f z := by
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [isOpen_ball.mem_nhds hz] with w hw
  exact indicator_of_mem hw f

private lemma iteratedDeriv_indicator_ball_eq (k : ℕ) {f : ℂ → ℂ} {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    iteratedDeriv k ((ball (0 : ℂ) 1).indicator f) z = iteratedDeriv k f z := by
  refine Filter.EventuallyEq.iteratedDeriv_eq k ?_
  filter_upwards [isOpen_ball.mem_nhds hz] with w hw
  exact indicator_of_mem hw f

private lemma differentiableOn_iteratedDeriv (m : ℕ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) :
    DifferentiableOn ℂ (iteratedDeriv m f) (ball (0 : ℂ) 1) := by
  induction m with
  | zero => simpa using hf
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact DifferentiableOn.deriv ih isOpen_ball

/-! ### Section 1.4: Generalized Stević–Sharma Product-Type Operators $T^m_{u,v,\varphi}$ -/

/-- The generalized Stević–Sharma product-type operator (`main.tex:125-130`):
$(T^m_{u,v,\varphi} f)(z) = u(z) f(\varphi(z)) + v(z) f^{(m)}(\varphi(z))$ for $z \in \mathbb{D}$
(normalized to `0` outside $\mathbb{D}$). -/
def genStevicSharmaFun (m : ℕ) (u v φ : ℂ → ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (ball (0 : ℂ) 1).indicator (fun w ↦ u w * f (φ w) + v w * iteratedDeriv m f (φ w)) z

theorem genStevicSharmaFun_def (m : ℕ) (u v φ : ℂ → ℂ) (f : ℂ → ℂ) (z : ℂ) :
    genStevicSharmaFun m u v φ f z =
      (ball (0 : ℂ) 1).indicator (fun w ↦ u w * f (φ w) + v w * iteratedDeriv m f (φ w)) z := by
  rfl

@[simp]
theorem genStevicSharmaFun_apply_of_mem (m : ℕ) (u v φ : ℂ → ℂ) (f : ℂ → ℂ)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    genStevicSharmaFun m u v φ f z = u z * f (φ z) + v z * iteratedDeriv m f (φ z) :=
  indicator_of_mem hz _

theorem genStevicSharmaFun_apply_of_notMem (m : ℕ) (u v φ : ℂ → ℂ) (f : ℂ → ℂ)
    {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    genStevicSharmaFun m u v φ f z = 0 :=
  indicator_of_notMem hz _

/-- The Stević–Sharma type operator $T_{u,v,\varphi} = T^1_{u,v,\varphi}$ (`main.tex:118-121, 131`):
$(T_{u,v,\varphi} f)(z) = u(z) f(\varphi(z)) + v(z) f'(\varphi(z))$ on $\mathbb{D}$. -/
def stevicSharmaFun (u v φ : ℂ → ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  genStevicSharmaFun 1 u v φ f z

theorem stevicSharmaFun_def (u v φ : ℂ → ℂ) (f : ℂ → ℂ) (z : ℂ) :
    stevicSharmaFun u v φ f z = genStevicSharmaFun 1 u v φ f z := by
  rfl

@[simp]
theorem stevicSharmaFun_apply_of_mem (u v φ : ℂ → ℂ) (f : ℂ → ℂ)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    stevicSharmaFun u v φ f z = u z * f (φ z) + v z * deriv f (φ z) := by
  rw [stevicSharmaFun_def, genStevicSharmaFun_apply_of_mem _ _ _ _ _ hz, iteratedDeriv_one]

/-- When $v = 0$, $T^m_{u,0,\varphi}$ reduces to the weighted composition operator $u C_\varphi$
(`main.tex:130`). -/
theorem genStevicSharmaFun_zero_right (m : ℕ) (u φ : ℂ → ℂ) (f : ℂ → ℂ)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    genStevicSharmaFun m u 0 φ f z = u z * f (φ z) := by
  simp [hz]

/-- When $u = 0$, $T^m_{0,v,\varphi}$ reduces to the generalized weighted composition operator
$D^m_{\varphi,v}$ (`main.tex:131`). -/
theorem genStevicSharmaFun_zero_left (m : ℕ) (v φ : ℂ → ℂ) (f : ℂ → ℂ)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    genStevicSharmaFun m 0 v φ f z = v z * iteratedDeriv m f (φ z) := by
  simp [hz]

/-- Boundedness of the generalized Stević–Sharma operator
$T^m_{u,v,\varphi} : B_1 \to \mathcal{Z}_\alpha$ (`main.tex:215, 285, 302`): existence of a
continuous linear operator $T : B_1 \toL[\mathbb{C}] \mathcal{Z}_\alpha$ agreeing with
$T^m_{u,v,\varphi}$ on $\mathbb{D}$. -/
def IsBoundedGenStevicSharma (α : ℝ) (m : ℕ) (u v φ : ℂ → ℂ) : Prop :=
  ∃ T : MinimalMoebiusSpace →L[ℂ] ZygmundSpace α,
    ∀ (f : MinimalMoebiusSpace) ⦃z : ℂ⦄, z ∈ ball (0 : ℂ) 1 →
      T f z = genStevicSharmaFun m u v φ f z

@[simp]
theorem isBoundedGenStevicSharma_iff {α : ℝ} {m : ℕ} {u v φ : ℂ → ℂ} :
    IsBoundedGenStevicSharma α m u v φ ↔
      ∃ T : MinimalMoebiusSpace →L[ℂ] ZygmundSpace α,
        ∀ (f : MinimalMoebiusSpace) ⦃z : ℂ⦄, z ∈ ball (0 : ℂ) 1 →
          T f z = genStevicSharmaFun m u v φ f z :=
  Iff.rfl

/-- The canonical continuous linear map $T^m_{u,v,\varphi} : B_1 \toL[\mathbb{C}]
\mathcal{Z}_\alpha$ associated to a boundedness proof `h : IsBoundedGenStevicSharma α m u v φ`. -/
def genStevicSharmaCLM {α : ℝ} {m : ℕ} {u v φ : ℂ → ℂ}
    (h : IsBoundedGenStevicSharma α m u v φ) :
    MinimalMoebiusSpace →L[ℂ] ZygmundSpace α :=
  h.choose

theorem genStevicSharmaCLM_eq_genStevicSharmaFun {α : ℝ} {m : ℕ} {u v φ : ℂ → ℂ}
    (h : IsBoundedGenStevicSharma α m u v φ) (f : MinimalMoebiusSpace)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    genStevicSharmaCLM h f z = genStevicSharmaFun m u v φ f z :=
  h.choose_spec f hz

@[simp]
theorem genStevicSharmaCLM_apply_of_mem {α : ℝ} {m : ℕ} {u v φ : ℂ → ℂ}
    (h : IsBoundedGenStevicSharma α m u v φ) (f : MinimalMoebiusSpace)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    genStevicSharmaCLM h f z = u z * f (φ z) + v z * iteratedDeriv m f (φ z) := by
  rw [genStevicSharmaCLM_eq_genStevicSharmaFun h f hz,
    genStevicSharmaFun_apply_of_mem _ _ _ _ _ hz]

/-- Uniqueness of the continuous linear map representing $T^m_{u,v,\varphi}$. -/
theorem genStevicSharmaCLM_unique {α : ℝ} {m : ℕ} {u v φ : ℂ → ℂ}
    (h : IsBoundedGenStevicSharma α m u v φ)
    {T : MinimalMoebiusSpace →L[ℂ] ZygmundSpace α}
    (hT : ∀ (f : MinimalMoebiusSpace) ⦃z : ℂ⦄, z ∈ ball (0 : ℂ) 1 →
      T f z = genStevicSharmaFun m u v φ f z) :
    T = genStevicSharmaCLM h := by
  ext f z hz
  rw [hT f hz, genStevicSharmaCLM_eq_genStevicSharmaFun h f hz]

/-! ### Section 1.5: Coefficient Functions $I_k$ and Derivative Formulas (`main.tex:198-209`) -/

/-- Auxiliary coefficient functions $I_k(z)$ ($k \in \{0, 1, 2, m, m+1, m+2\}$ for $m > 2$) in the
second-derivative expansion of $T^m_{u,v,\varphi} f$ (`main.tex:205-209`):
* $I_0 = u''$, $I_1 = 2 u' \varphi' + u \varphi''$, $I_2 = u (\varphi')^2$,
* $I_m = v''$, $I_{m+1} = 2 v' \varphi' + v \varphi''$, $I_{m+2} = v (\varphi')^2$. -/
def coeffI (m : ℕ) (u v φ : ℂ → ℂ) (k : ℕ) (z : ℂ) : ℂ :=
  if k = 0 then iteratedDeriv 2 u z
  else if k = 1 then 2 * deriv u z * deriv φ z + u z * iteratedDeriv 2 φ z
  else if k = 2 then u z * deriv φ z ^ 2
  else if k = m then iteratedDeriv 2 v z
  else if k = m + 1 then 2 * deriv v z * deriv φ z + v z * iteratedDeriv 2 φ z
  else if k = m + 2 then v z * deriv φ z ^ 2
  else 0

theorem coeffI_def (m : ℕ) (u v φ : ℂ → ℂ) (k : ℕ) (z : ℂ) :
    coeffI m u v φ k z =
      if k = 0 then iteratedDeriv 2 u z
      else if k = 1 then 2 * deriv u z * deriv φ z + u z * iteratedDeriv 2 φ z
      else if k = 2 then u z * deriv φ z ^ 2
      else if k = m then iteratedDeriv 2 v z
      else if k = m + 1 then 2 * deriv v z * deriv φ z + v z * iteratedDeriv 2 φ z
      else if k = m + 2 then v z * deriv φ z ^ 2
      else 0 := by
  rfl

@[simp]
theorem coeffI_zero (m : ℕ) (u v φ : ℂ → ℂ) (z : ℂ) :
    coeffI m u v φ 0 z = iteratedDeriv 2 u z := by
  rfl

@[simp]
theorem coeffI_one (m : ℕ) (u v φ : ℂ → ℂ) (z : ℂ) :
    coeffI m u v φ 1 z = 2 * deriv u z * deriv φ z + u z * iteratedDeriv 2 φ z := by
  rfl

@[simp]
theorem coeffI_two (m : ℕ) (u v φ : ℂ → ℂ) (z : ℂ) :
    coeffI m u v φ 2 z = u z * deriv φ z ^ 2 := by
  rfl

@[simp]
theorem coeffI_m {m : ℕ} (hm : 2 < m) (u v φ : ℂ → ℂ) (z : ℂ) :
    coeffI m u v φ m z = iteratedDeriv 2 v z := by
  rw [coeffI_def, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left rfl]

@[simp]
theorem coeffI_m_add_one {m : ℕ} (hm : 2 < m) (u v φ : ℂ → ℂ) (z : ℂ) :
    coeffI m u v φ (m + 1) z = 2 * deriv v z * deriv φ z + v z * iteratedDeriv 2 φ z := by
  rw [coeffI_def, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]

@[simp]
theorem coeffI_m_add_two {m : ℕ} (hm : 2 < m) (u v φ : ℂ → ℂ) (z : ℂ) :
    coeffI m u v φ (m + 2) z = v z * deriv φ z ^ 2 := by
  rw [coeffI_def, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left rfl]

/-- The six-element derivative index set $\mathfrak{Q} = \{0, 1, 2, m, m+1, m+2\}$ for $m > 2$
(`main.tex:216`). -/
def indexSetQ (m : ℕ) : Finset ℕ :=
  {0, 1, 2, m, m + 1, m + 2}

theorem indexSetQ_def (m : ℕ) : indexSetQ m = {0, 1, 2, m, m + 1, m + 2} := by rfl

@[simp]
theorem mem_indexSetQ {m k : ℕ} :
    k ∈ indexSetQ m ↔ k = 0 ∨ k = 1 ∨ k = 2 ∨ k = m ∨ k = m + 1 ∨ k = m + 2 := by
  simp [indexSetQ]

/-- Combined second-derivative coefficients for $m = 2$ (`main.tex:288-295`, Theorem 2.6):
* $k = 0$: $u''(z)$,
* $k = 1$: $2 u'(z) \varphi'(z) + u(z) \varphi''(z)$,
* $k = 2$: $u(z) \varphi'(z)^2 + v''(z)$,
* $k = 3$: $2 v'(z) \varphi'(z) + v(z) \varphi''(z)$,
* $k = 4$: $v(z) \varphi'(z)^2$. -/
def coeffM2 (u v φ : ℂ → ℂ) (k : ℕ) (z : ℂ) : ℂ :=
  match k with
  | 0 => iteratedDeriv 2 u z
  | 1 => 2 * deriv u z * deriv φ z + u z * iteratedDeriv 2 φ z
  | 2 => u z * deriv φ z ^ 2 + iteratedDeriv 2 v z
  | 3 => 2 * deriv v z * deriv φ z + v z * iteratedDeriv 2 φ z
  | 4 => v z * deriv φ z ^ 2
  | _ + 5 => 0

@[simp]
theorem coeffM2_zero (u v φ : ℂ → ℂ) (z : ℂ) :
    coeffM2 u v φ 0 z = iteratedDeriv 2 u z := by rfl

@[simp]
theorem coeffM2_one (u v φ : ℂ → ℂ) (z : ℂ) :
    coeffM2 u v φ 1 z = 2 * deriv u z * deriv φ z + u z * iteratedDeriv 2 φ z := by rfl

@[simp]
theorem coeffM2_two (u v φ : ℂ → ℂ) (z : ℂ) :
    coeffM2 u v φ 2 z = u z * deriv φ z ^ 2 + iteratedDeriv 2 v z := by rfl

@[simp]
theorem coeffM2_three (u v φ : ℂ → ℂ) (z : ℂ) :
    coeffM2 u v φ 3 z = 2 * deriv v z * deriv φ z + v z * iteratedDeriv 2 φ z := by rfl

@[simp]
theorem coeffM2_four (u v φ : ℂ → ℂ) (z : ℂ) :
    coeffM2 u v φ 4 z = v z * deriv φ z ^ 2 := by rfl

/-- Combined second-derivative coefficients for $m = 1$ (`main.tex:305-312`, Theorem 2.7):
* $k = 0$: $u''(z)$,
* $k = 1$: $2 u'(z) \varphi'(z) + u(z) \varphi''(z) + v''(z)$,
* $k = 2$: $u(z) \varphi'(z)^2 + 2 v'(z) \varphi'(z) + v(z) \varphi''(z)$,
* $k = 3$: $v(z) \varphi'(z)^2$. -/
def coeffM1 (u v φ : ℂ → ℂ) (k : ℕ) (z : ℂ) : ℂ :=
  match k with
  | 0 => iteratedDeriv 2 u z
  | 1 => 2 * deriv u z * deriv φ z + u z * iteratedDeriv 2 φ z + iteratedDeriv 2 v z
  | 2 => u z * deriv φ z ^ 2 + 2 * deriv v z * deriv φ z + v z * iteratedDeriv 2 φ z
  | 3 => v z * deriv φ z ^ 2
  | _ + 4 => 0

@[simp]
theorem coeffM1_zero (u v φ : ℂ → ℂ) (z : ℂ) :
    coeffM1 u v φ 0 z = iteratedDeriv 2 u z := by rfl

@[simp]
theorem coeffM1_one (u v φ : ℂ → ℂ) (z : ℂ) :
    coeffM1 u v φ 1 z =
      2 * deriv u z * deriv φ z + u z * iteratedDeriv 2 φ z + iteratedDeriv 2 v z := by rfl

@[simp]
theorem coeffM1_two (u v φ : ℂ → ℂ) (z : ℂ) :
    coeffM1 u v φ 2 z =
      u z * deriv φ z ^ 2 + 2 * deriv v z * deriv φ z + v z * iteratedDeriv 2 φ z := by rfl

@[simp]
theorem coeffM1_three (u v φ : ℂ → ℂ) (z : ℂ) :
    coeffM1 u v φ 3 z = v z * deriv φ z ^ 2 := by rfl

/-- Holomorphicity of $T^m_{u,v,\varphi} f$ on $\mathbb{D}$ for holomorphic $u, v, \varphi, f$
with $\varphi(\mathbb{D}) \subseteq \mathbb{D}$. -/
theorem differentiableOn_genStevicSharmaFun (m : ℕ) {u v φ f : ℂ → ℂ}
    (hu : DifferentiableOn ℂ u (ball (0 : ℂ) 1))
    (hv : DifferentiableOn ℂ v (ball (0 : ℂ) 1))
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) :
    DifferentiableOn ℂ (genStevicSharmaFun m u v φ f) (ball (0 : ℂ) 1) := by
  have hfm : DifferentiableOn ℂ (iteratedDeriv m f) (ball (0 : ℂ) 1) :=
    differentiableOn_iteratedDeriv m hf
  have hbody : DifferentiableOn ℂ
      (fun z ↦ u z * f (φ z) + v z * iteratedDeriv m f (φ z)) (ball (0 : ℂ) 1) :=
    (hu.mul (hf.comp hφ hφ_maps)).add (hv.mul (hfm.comp hφ hφ_maps))
  exact hbody.congr fun _ hz ↦ indicator_of_mem hz _

/-- First derivative formula for $(T^m_{u,v,\varphi} f)'(z)$ on $\mathbb{D}$:
$(T^m_{u,v,\varphi} f)'(z) = u'(z) f(\varphi(z)) + u(z) \varphi'(z) f'(\varphi(z)) +
v'(z) f^{(m)}(\varphi(z)) + v(z) \varphi'(z) f^{(m+1)}(\varphi(z))$. -/
theorem deriv_genStevicSharmaFun_of_mem (m : ℕ) {u v φ f : ℂ → ℂ}
    (hu : DifferentiableOn ℂ u (ball (0 : ℂ) 1))
    (hv : DifferentiableOn ℂ v (ball (0 : ℂ) 1))
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    deriv (genStevicSharmaFun m u v φ f) z =
      deriv u z * f (φ z) + u z * deriv φ z * deriv f (φ z) +
        deriv v z * iteratedDeriv m f (φ z) +
        v z * deriv φ z * iteratedDeriv (m + 1) f (φ z) := by
  have hfun : genStevicSharmaFun m u v φ f =
      (ball (0 : ℂ) 1).indicator (fun w ↦ u w * f (φ w) + v w * iteratedDeriv m f (φ w)) := by
    funext w; exact genStevicSharmaFun_def m u v φ f w
  rw [hfun, deriv_indicator_ball_eq hz]
  have hφz : φ z ∈ ball (0 : ℂ) 1 := hφ_maps hz
  have hu_at : HasDerivAt u (deriv u z) z :=
    (hu.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hv_at : HasDerivAt v (deriv v z) z :=
    (hv.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hφ_at : HasDerivAt φ (deriv φ z) z :=
    (hφ.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hf_at : HasDerivAt f (deriv f (φ z)) (φ z) :=
    (hf.differentiableAt (isOpen_ball.mem_nhds hφz)).hasDerivAt
  have hfm : DifferentiableOn ℂ (iteratedDeriv m f) (ball (0 : ℂ) 1) :=
    differentiableOn_iteratedDeriv m hf
  have hfm_at : HasDerivAt (iteratedDeriv m f) (iteratedDeriv (m + 1) f (φ z)) (φ z) := by
    rw [iteratedDeriv_succ]
    exact (hfm.differentiableAt (isOpen_ball.mem_nhds hφz)).hasDerivAt
  have h1 : HasDerivAt (fun w ↦ u w * f (φ w))
      (deriv u z * f (φ z) + u z * (deriv f (φ z) * deriv φ z)) z :=
    hu_at.mul (hf_at.comp z hφ_at)
  have h2 : HasDerivAt (fun w ↦ v w * iteratedDeriv m f (φ w))
      (deriv v z * iteratedDeriv m f (φ z) + v z * (iteratedDeriv (m + 1) f (φ z) * deriv φ z)) z :=
    hv_at.mul (hfm_at.comp z hφ_at)
  have hsum : HasDerivAt (fun w ↦ u w * f (φ w) + v w * iteratedDeriv m f (φ w))
      ((deriv u z * f (φ z) + u z * (deriv f (φ z) * deriv φ z)) +
        (deriv v z * iteratedDeriv m f (φ z) +
          v z * (iteratedDeriv (m + 1) f (φ z) * deriv φ z))) z :=
    h1.add h2
  rw [hsum.deriv]
  ring

/-- Equation (3) (`main.tex:199-202`): evaluation of $(T^m_{u,v,\varphi} f)'(0)$. -/
theorem deriv_genStevicSharmaFun_zero (m : ℕ) {u v φ f : ℂ → ℂ}
    (hu : DifferentiableOn ℂ u (ball (0 : ℂ) 1))
    (hv : DifferentiableOn ℂ v (ball (0 : ℂ) 1))
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) :
    deriv (genStevicSharmaFun m u v φ f) 0 =
      deriv u 0 * f (φ 0) + u 0 * deriv φ 0 * deriv f (φ 0) +
        deriv v 0 * iteratedDeriv m f (φ 0) +
        v 0 * deriv φ 0 * iteratedDeriv (m + 1) f (φ 0) :=
  deriv_genStevicSharmaFun_of_mem m hu hv hφ hφ_maps hf (mem_ball_self zero_lt_one)

private lemma iteratedDeriv_two_mul_comp {u φ g : ℂ → ℂ}
    (hu : DifferentiableOn ℂ u (ball (0 : ℂ) 1))
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    iteratedDeriv 2 (fun w ↦ u w * g (φ w)) z =
      iteratedDeriv 2 u z * g (φ z) +
        (2 * deriv u z * deriv φ z + u z * iteratedDeriv 2 φ z) * deriv g (φ z) +
        (u z * deriv φ z ^ 2) * iteratedDeriv 2 g (φ z) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have h1 : deriv (fun w ↦ u w * g (φ w)) =ᶠ[𝓝 z]
      fun w ↦ deriv u w * g (φ w) + u w * (deriv g (φ w) * deriv φ w) := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    have hu_w : HasDerivAt u (deriv u w) w :=
      (hu.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
    have hφ_w : HasDerivAt φ (deriv φ w) w :=
      (hφ.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
    have hg_w : HasDerivAt g (deriv g (φ w)) (φ w) :=
      (hg.differentiableAt (isOpen_ball.mem_nhds (hφ_maps hw))).hasDerivAt
    exact (hu_w.mul (hg_w.comp w hφ_w)).deriv
  rw [h1.deriv_eq]
  have hφz : φ z ∈ ball (0 : ℂ) 1 := hφ_maps hz
  have hu' : DifferentiableOn ℂ (deriv u) (ball (0 : ℂ) 1) :=
    DifferentiableOn.deriv hu isOpen_ball
  have hφ' : DifferentiableOn ℂ (deriv φ) (ball (0 : ℂ) 1) :=
    DifferentiableOn.deriv hφ isOpen_ball
  have hg' : DifferentiableOn ℂ (deriv g) (ball (0 : ℂ) 1) :=
    DifferentiableOn.deriv hg isOpen_ball
  have hu_at : HasDerivAt u (deriv u z) z :=
    (hu.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hu'_at : HasDerivAt (deriv u) (iteratedDeriv 2 u z) z := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (hu'.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hφ_at : HasDerivAt φ (deriv φ z) z :=
    (hφ.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hφ'_at : HasDerivAt (deriv φ) (iteratedDeriv 2 φ z) z := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (hφ'.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hg_at : HasDerivAt g (deriv g (φ z)) (φ z) :=
    (hg.differentiableAt (isOpen_ball.mem_nhds hφz)).hasDerivAt
  have hg'_at : HasDerivAt (deriv g) (iteratedDeriv 2 g (φ z)) (φ z) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (hg'.differentiableAt (isOpen_ball.mem_nhds hφz)).hasDerivAt
  have ht1 : HasDerivAt (fun w ↦ deriv u w * g (φ w))
      (iteratedDeriv 2 u z * g (φ z) + deriv u z * (deriv g (φ z) * deriv φ z)) z :=
    hu'_at.mul (hg_at.comp z hφ_at)
  have ht2 : HasDerivAt (fun w ↦ u w * (deriv g (φ w) * deriv φ w))
      (deriv u z * (deriv g (φ z) * deriv φ z) +
        u z * ((iteratedDeriv 2 g (φ z) * deriv φ z) * deriv φ z +
          deriv g (φ z) * iteratedDeriv 2 φ z)) z :=
    hu_at.mul ((hg'_at.comp z hφ_at).mul hφ'_at)
  have htsum : HasDerivAt
      (fun w ↦ deriv u w * g (φ w) + u w * (deriv g (φ w) * deriv φ w))
      ((iteratedDeriv 2 u z * g (φ z) + deriv u z * (deriv g (φ z) * deriv φ z)) +
        (deriv u z * (deriv g (φ z) * deriv φ z) +
          u z * ((iteratedDeriv 2 g (φ z) * deriv φ z) * deriv φ z +
            deriv g (φ z) * iteratedDeriv 2 φ z))) z :=
    ht1.add ht2
  rw [htsum.deriv]
  ring

/-- General second-derivative expansion of $(T^m_{u,v,\varphi} f)''(z)$ (`main.tex:204-209`):
$(T^m_{u,v,\varphi} f)''(z) = \sum_{i=0}^2 \big(I_i(z) f^{(i)}(\varphi(z)) +
I_{i+m}(z) f^{(i+m)}(\varphi(z))\big)$. -/
theorem iteratedDeriv_two_genStevicSharmaFun_of_mem (m : ℕ) {u v φ f : ℂ → ℂ}
    (hu : DifferentiableOn ℂ u (ball (0 : ℂ) 1))
    (hv : DifferentiableOn ℂ v (ball (0 : ℂ) 1))
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    iteratedDeriv 2 (genStevicSharmaFun m u v φ f) z =
      iteratedDeriv 2 u z * f (φ z) +
        (2 * deriv u z * deriv φ z + u z * iteratedDeriv 2 φ z) * deriv f (φ z) +
        (u z * deriv φ z ^ 2) * iteratedDeriv 2 f (φ z) +
        (iteratedDeriv 2 v z * iteratedDeriv m f (φ z) +
          (2 * deriv v z * deriv φ z + v z * iteratedDeriv 2 φ z) *
            iteratedDeriv (m + 1) f (φ z) +
          (v z * deriv φ z ^ 2) * iteratedDeriv (m + 2) f (φ z)) := by
  have hfun : genStevicSharmaFun m u v φ f =
      (ball (0 : ℂ) 1).indicator (fun w ↦ u w * f (φ w) + v w * iteratedDeriv m f (φ w)) := by
    funext w; exact genStevicSharmaFun_def m u v φ f w
  rw [hfun, iteratedDeriv_indicator_ball_eq 2 hz]
  have hfm : DifferentiableOn ℂ (iteratedDeriv m f) (ball (0 : ℂ) 1) :=
    differentiableOn_iteratedDeriv m hf
  have h1 : DifferentiableOn ℂ (fun w ↦ u w * f (φ w)) (ball (0 : ℂ) 1) :=
    hu.mul (hf.comp hφ hφ_maps)
  have h2 : DifferentiableOn ℂ (fun w ↦ v w * iteratedDeriv m f (φ w)) (ball (0 : ℂ) 1) :=
    hv.mul (hfm.comp hφ hφ_maps)
  change iteratedDeriv 2 ((fun w ↦ u w * f (φ w)) + (fun w ↦ v w * iteratedDeriv m f (φ w))) z = _
  rw [iteratedDeriv_add ((h1.analyticOnNhd isOpen_ball z hz).contDiffAt)
    ((h2.analyticOnNhd isOpen_ball z hz).contDiffAt),
    iteratedDeriv_two_mul_comp hu hφ hφ_maps hf hz,
    iteratedDeriv_two_mul_comp hv hφ hφ_maps hfm hz]
  have hm1 : deriv (iteratedDeriv m f) (φ z) = iteratedDeriv (m + 1) f (φ z) := by
    rw [iteratedDeriv_succ]
  have hm2 : iteratedDeriv 2 (iteratedDeriv m f) (φ z) = iteratedDeriv (m + 2) f (φ z) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, ← iteratedDeriv_succ, ← iteratedDeriv_succ]
  rw [hm1, hm2]

/-- For $m > 2$, $(T^m_{u,v,\varphi} f)''(z) = \sum_{k \in \mathfrak{Q}} I_k(z) f^{(k)}(\varphi(z))$
(`main.tex:205, 227`). -/
theorem iteratedDeriv_two_genStevicSharmaFun_eq_sum_indexSetQ {m : ℕ} (hm : 2 < m)
    {u v φ f : ℂ → ℂ}
    (hu : DifferentiableOn ℂ u (ball (0 : ℂ) 1))
    (hv : DifferentiableOn ℂ v (ball (0 : ℂ) 1))
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    iteratedDeriv 2 (genStevicSharmaFun m u v φ f) z =
      ∑ k ∈ indexSetQ m, coeffI m u v φ k z * iteratedDeriv k f (φ z) := by
  rw [iteratedDeriv_two_genStevicSharmaFun_of_mem m hu hv hφ hφ_maps hf hz]
  have hdisj : (0 : ℕ) ∉ ({1, 2, m, m + 1, m + 2} : Finset ℕ) ∧
      (1 : ℕ) ∉ ({2, m, m + 1, m + 2} : Finset ℕ) ∧
      (2 : ℕ) ∉ ({m, m + 1, m + 2} : Finset ℕ) ∧
      m ∉ ({m + 1, m + 2} : Finset ℕ) ∧
      m + 1 ∉ ({m + 2} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [indexSetQ_def, Finset.sum_insert hdisj.1, Finset.sum_insert hdisj.2.1,
    Finset.sum_insert hdisj.2.2.1, Finset.sum_insert hdisj.2.2.2.1,
    Finset.sum_insert hdisj.2.2.2.2, Finset.sum_singleton]
  simp only [coeffI_zero, coeffI_one, coeffI_two, coeffI_m hm, coeffI_m_add_one hm,
    coeffI_m_add_two hm, iteratedDeriv_zero, iteratedDeriv_one]
  ring

/-- For $m = 2$, $(T^2_{u,v,\varphi} f)''(z) = \sum_{k=0}^4 \mathrm{coeffM2}(u,v,\varphi,k,z)
f^{(k)}(\varphi(z))$ (`main.tex:288-295`). -/
theorem iteratedDeriv_two_genStevicSharmaFun_two_eq_sum {u v φ f : ℂ → ℂ}
    (hu : DifferentiableOn ℂ u (ball (0 : ℂ) 1))
    (hv : DifferentiableOn ℂ v (ball (0 : ℂ) 1))
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    iteratedDeriv 2 (genStevicSharmaFun 2 u v φ f) z =
      ∑ k ∈ Finset.range 5, coeffM2 u v φ k z * iteratedDeriv k f (φ z) := by
  rw [iteratedDeriv_two_genStevicSharmaFun_of_mem 2 hu hv hφ hφ_maps hf hz]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, coeffM2,
    iteratedDeriv_zero, iteratedDeriv_one]
  ring

/-- For $m = 1$, $(T_{u,v,\varphi} f)''(z) = \sum_{k=0}^3 \mathrm{coeffM1}(u,v,\varphi,k,z)
f^{(k)}(\varphi(z))$ (`main.tex:305-312`). -/
theorem iteratedDeriv_two_genStevicSharmaFun_one_eq_sum {u v φ f : ℂ → ℂ}
    (hu : DifferentiableOn ℂ u (ball (0 : ℂ) 1))
    (hv : DifferentiableOn ℂ v (ball (0 : ℂ) 1))
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    iteratedDeriv 2 (genStevicSharmaFun 1 u v φ f) z =
      ∑ k ∈ Finset.range 4, coeffM1 u v φ k z * iteratedDeriv k f (φ z) := by
  rw [iteratedDeriv_two_genStevicSharmaFun_of_mem 1 hu hv hφ hφ_maps hf hz]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, coeffM1,
    iteratedDeriv_zero, iteratedDeriv_one]
  ring

end Papers.arxiv_2210_04336
