/-
Copyright (c) 2025 Moritz Doll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Doll
-/
module
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! The classical convolution lemma below is the exact corresponding stock source
slice at mathlib fc4f59e, relocated to its own namespace so that the separate Schwartz
convolution API in its owner does not inflate this genuinely classical proof's footprint.
Original stock source copyright/license above. The physical coefficient readback below
the relocated slice is new. -/
@[expose] public section
variable {𝕜 R E F F₁ F₂ F₃ : Type*}

namespace C181Broader.ClassicalConvolution
open Real FourierTransform

open MeasureTheory

open scoped Convolution

variable [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedAddCommGroup F₁] [NormedAddCommGroup F₂] [NormedAddCommGroup F₃]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedSpace 𝕜 F₁] [NormedSpace 𝕜 F₂] [NormedSpace 𝕜 F₃]

/-- The norm of the integrand of the convolution is integrable if the functions are integrable. -/
theorem integrable_prod_sub (B : F₁ →L[𝕜] F₂ →L[𝕜] F₃) {f₁ : E → F₁} {f₂ : E → F₂}
    (hf₁ : Integrable f₁) (hf₂ : Integrable f₂) :
    Integrable (fun (p : E × E) ↦ ‖B‖ * (‖f₁ (p.1 - p.2)‖ * ‖f₂ p.2‖)) (volume.prod volume) := by
  simpa [mul_comm] using (hf₂.norm.convolution_integrand (.mul ℝ ℝ) hf₁.norm).const_mul ‖B‖

open FourierTransform

variable [NormedSpace ℂ F₃]

/-- Calculate the Fourier transform of the convolution as a symmetric integral. -/
theorem fourier_bilin_convolution_eq_integral (B : F₁ →L[𝕜] F₂ →L[𝕜] F₃) {f₁ : E → F₁} {f₂ : E → F₂}
    (hf₁ : Integrable f₁) (hf₂ : Integrable f₂) (ξ : E) :
    𝓕 (f₁ ⋆[B] f₂) ξ = ∫ y, ∫ x, 𝐞 (-inner ℝ (y + x) ξ) • B (f₁ x) (f₂ y) := calc
  _ = 𝓕 (f₂ ⋆[B.flip] f₁) ξ := by
    rw [convolution_flip]
  _ = ∫ x, 𝐞 (-inner ℝ x ξ) • ∫ y, B (f₁ (x - y)) (f₂ y) := by rfl
  _ = ∫ x, ∫ y, 𝐞 (-inner ℝ x ξ) • B (f₁ (x - y)) (f₂ y) := by
    congr
    ext x
    simp_rw [Circle.smul_def, integral_smul]
  _ = ∫ y, ∫ x, 𝐞 (-inner ℝ x ξ) • B (f₁ (x - y)) (f₂ y) := by
    refine integral_integral_swap ?_
    have hB := hf₂.convolution_integrand B.flip hf₁
    refine hB.mono ?_ ?_
    · exact continuous_fourierChar.comp (by fun_prop) |>.aestronglyMeasurable.smul
        hB.aestronglyMeasurable
    · filter_upwards with ⟨x, y⟩ using by simp
  _ = ∫ y, ∫ x, 𝐞 (-inner ℝ (y + x) ξ) • B (f₁ x) (f₂ y) := by
    congr
    ext y
    -- Linear change of variables
    convert! integral_sub_right_eq_self _ y (μ := volume)
    congr
    simp

variable [CompleteSpace F₁] [CompleteSpace F₂] [CompleteSpace F₃]
  [NormedSpace ℂ F₁] [NormedSpace ℂ F₂]

open ContinuousLinearMap

/-- The Fourier transform of the convolution is given by the bilinear map applied to the Fourier
transform of the individual functions. -/
theorem fourier_bilin_convolution_eq (B : F₁ →L[ℂ] F₂ →L[ℂ] F₃) {f₁ : E → F₁} {f₂ : E → F₂}
    (hf₁ : Integrable f₁) (hf₂ : Integrable f₂) (ξ : E) :
    𝓕 (f₁ ⋆[B] f₂) ξ = B (𝓕 f₁ ξ) (𝓕 f₂ ξ) := calc
  _ = ∫ y, ∫ x, 𝐞 (-inner ℝ (y + x) ξ) • B (f₁ x) (f₂ y) :=
    fourier_bilin_convolution_eq_integral B hf₁ hf₂ _
  _ = ∫ y, ∫ x, 𝐞 (-inner ℝ y ξ) • 𝐞 (-inner ℝ x ξ) • B (f₁ x) (f₂ y) := by
    simp_rw [inner_add_left, neg_add, AddChar.map_add_eq_mul, smul_smul]
  _ = ∫ y, (∫ x, B (𝐞 (-inner ℝ x ξ) • f₁ x)) (𝐞 (-inner ℝ y ξ) • f₂ y) := by
    congr with y
    have : Integrable (fun x ↦ (𝐞 (-inner ℝ x ξ) : ℂ) • B (f₁ x)) volume := by
      simpa [Circle.smul_def] using
        (Real.fourierIntegral_convergent_iff ξ).2 (B.integrable_comp hf₁)
    simp [Circle.smul_def, MeasureTheory.integral_smul, integral_apply this (f₂ y)]
  _ = B (∫ x, 𝐞 (-inner ℝ x ξ) • f₁ x) (∫ y, 𝐞 (-inner ℝ y ξ) • f₂ y) := by
    rw [← integral_comp_comm _ (by simpa using hf₂), ← integral_comp_comm _ (by simpa using hf₁)]

/-- The Fourier transform of the convolution is given by the multiplication of the Fourier transform
of the individual functions.

Version for scalar multiplication. -/
theorem fourier_smul_convolution_eq {f₁ : E → ℂ} {f₂ : E → F₁}
    (hf₁ : Integrable f₁) (hf₂ : Integrable f₂) (ξ : E) :
    𝓕 (f₁ ⋆[lsmul ℂ ℂ] f₂) ξ = (𝓕 f₁ ξ) • (𝓕 f₂ ξ) :=
  fourier_bilin_convolution_eq (lsmul ℂ ℂ) hf₁ hf₂ ξ

variable [NormedRing R] [NormedSpace ℂ R] [IsScalarTower ℂ R R] [SMulCommClass ℂ R R]
  [CompleteSpace R]

/-- The Fourier transform of the convolution is given by the multiplication of the Fourier transform
of the individual functions.

Version for multiplication. -/
theorem fourier_mul_convolution_eq {f₁ : E → R} {f₂ : E → R}
    (hf₁ : Integrable f₁) (hf₂ : Integrable f₂) (ξ : E) :
    𝓕 (f₁ ⋆[mul ℂ R] f₂) ξ = (𝓕 f₁ ξ) * (𝓕 f₂ ξ) :=
  fourier_bilin_convolution_eq (mul ℂ R) hf₁ hf₂ ξ

end C181Broader.ClassicalConvolution

noncomputable section
namespace C181Broader
open MeasureTheory ContinuousLinearMap Filter
open scoped ENNReal InnerProductSpace FourierTransform Convolution ComplexConjugate

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]
  [BorelSpace V] [FiniteDimensional ℝ V]

/-- The literal autocorrelation on the same global frequency space: reflect the
input in the first factor and conjugate it in the second. The plus-sign inverse
in the manuscript is forced by this choice. -/
def eq10CoeffCorrelation (f : V → ℂ) : V → ℂ :=
  (fun q => f (-q)) ⋆[mul ℂ ℂ] (fun q => conj (f q))

private theorem conj_fourier (f : V → ℂ) (w : V) :
    𝓕 (fun p => conj (f p)) w = conj (𝓕⁻ f w) := by
  rw [Real.fourier_eq', Real.fourierInv_eq', ← integral_conj]
  apply integral_congr_ae
  filter_upwards with p
  simp [smul_eq_mul, ← Complex.exp_conj, map_ofNat]

private theorem coeff_neg_int {f : V → ℂ} (hf : Integrable f) :
    Integrable (fun x => f (-x)) := by
  exact ((Measure.measurePreserving_neg (volume : Measure V)).integrable_comp
    hf.aestronglyMeasurable).mpr hf

private theorem coeff_conj_int {f : V → ℂ} (hf : Integrable f) :
    Integrable (fun x => conj (f x)) :=
  Complex.conjCLE.toContinuousLinearMap.integrable_comp hf

theorem eq10CoeffCorrelation_integrable {f : V → ℂ} (hf : Integrable f) :
    Integrable (eq10CoeffCorrelation f) :=
  (coeff_neg_int hf).integrable_convolution (mul ℂ ℂ) (coeff_conj_int hf)

/-- Exact autocorrelation spectrum is the positive squared amplitude of the
ordinary inverse Fourier integral, not an L²-isometry hypothesis. -/
theorem eq10CoeffCorrelation_fourier {f : V → ℂ} (hf : Integrable f) (w : V) :
    𝓕 (eq10CoeffCorrelation f) w = ((‖𝓕⁻ f w‖ ^ 2 : ℝ) : ℂ) := by
  rw [eq10CoeffCorrelation, ClassicalConvolution.fourier_mul_convolution_eq
    (coeff_neg_int hf) (coeff_conj_int hf), ← Real.fourierInv_eq_fourier_comp_neg,
    conj_fourier, Complex.mul_conj', Complex.ofReal_pow]

def coeffTranslateMap : C(V, C(V,V)) :=
  ContinuousMap.curry ⟨fun p : V × V => p.2 + p.1, continuous_snd.add continuous_fst⟩

theorem coeffTranslate_measure (z : V) : MeasurePreserving (coeffTranslateMap z) volume volume :=
  measurePreserving_add_right (volume : Measure V) z

/-- The global physical autocorrelation is literally a translation matrix coefficient
of the actual square-integrable density, giving continuity for arbitrary rough inputs. -/
theorem eq10CoeffCorrelation_inner (f : Lp ℂ 2 (volume : Measure V)) (z : V) :
    eq10CoeffCorrelation (⇑f) z =
      inner ℂ (Lp.compMeasurePreserving (coeffTranslateMap z) (coeffTranslate_measure z) f) f := by
  rw [L2.inner_def, eq10CoeffCorrelation, convolution_def]
  calc
    _ = ∫ q, f q * conj (f (q+z)) := by
      rw [← integral_neg_eq_self]
      apply integral_congr_ae
      filter_upwards with x
      simp [sub_eq_add_neg, add_comm]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_compMeasurePreserving f (coeffTranslate_measure z)] with x hx
      rw [hx]
      change _ = inner ℂ (f (x+z)) (f x)
      simp [RCLike.inner_apply]

theorem eq10CoeffCorrelation_continuous (f : Lp ℂ 2 (volume : Measure V)) :
    Continuous (eq10CoeffCorrelation (⇑f)) := by
  have tr : Continuous (fun z : V =>
      Lp.compMeasurePreserving (coeffTranslateMap z) (coeffTranslate_measure z) f) :=
    continuous_const.compMeasurePreservingLp coeffTranslateMap.continuous coeffTranslate_measure (by decide)
  exact (tr.inner continuous_const).congr (fun z => (eq10CoeffCorrelation_inner f z).symm)

theorem eq10CoeffCorrelation_zero (f : Lp ℂ 2 (volume : Measure V)) :
    eq10CoeffCorrelation (⇑f) 0 = ((‖f‖^2 : ℝ) : ℂ) := by
  rw [eq10CoeffCorrelation_inner]
  have e : Lp.compMeasurePreserving (coeffTranslateMap (0 : V)) (coeffTranslate_measure 0) f = f := by
    apply Lp.ext
    apply (Lp.coeFn_compMeasurePreserving f (coeffTranslate_measure 0)).trans
    apply Eventually.of_forall
    intro q
    change f (q+0) = _
    rw [add_zero]
  rw [e, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]

end C181Broader
