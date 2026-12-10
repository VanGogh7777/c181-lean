module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Group.MeasurableEquiv
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.Group.Pointwise
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.MetricSpace.Bounded

/-! # C181 Broad v0.7 Pass B2: standalone literal selected statements -/

@[expose] public section
noncomputable section

section
open MeasureTheory
open scoped ComplexConjugate BigOperators
namespace C182Fredholm

variable {X J : Type*} [MeasurableSpace X] [Fintype J]

def corr (K : X → X → ℂ) {n : ℕ} (p : Fin n → X) :=
  (Matrix.of fun i j => K (p i) (p j)).det

variable {X J : Type*} [MeasurableSpace X] [Fintype J] [DecidableEq J]

def coefficient (μ : Measure X) (K : X → X → ℂ) (n : ℕ) : ℝ :=
  (∫ p : Fin n → X, (corr K p).re ∂Measure.pi (fun _ => μ)) / n.factorial

end C182Fredholm
end

section

open MeasureTheory Filter Set
open scoped ENNReal InnerProductSpace ComplexConjugate
namespace C182TriadOp

abbrev H2 {X : Type*} [MeasurableSpace X] (μ : Measure X) := Lp ℂ 2 μ

structure Kernel (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] where
  amp : X → Y → ℂ
  continuous : Continuous (Function.uncurry amp)
  cap : ℝ
  cap_nonneg : 0 ≤ cap
  norm_le : ∀ x y, ‖amp x y‖ ≤ cap

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
  [SecondCountableTopology X] [SecondCountableTopology Y]
  {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]


def Kernel.form (K : Kernel X Y) (f : H2 μ) (y : Y) : ℂ :=
  ∫ x, K.amp x y * f x ∂μ

omit [TopologicalSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem norm_integral_of_L2 (f : H2 μ) :
    (∫ x, ‖f x‖ ∂μ) ≤ ‖f‖ * (μ.real univ) ^ ((1:ℝ)/2) := by
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2)
    (by norm_num) (Lp.aestronglyMeasurable f)
  have t : eLpNorm f 2 μ * μ univ ^ ((1:ℝ)/1 - 1/2) ≠ ⊤ :=
    ENNReal.mul_ne_top (Lp.memLp f).eLpNorm_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _))
  norm_num at h t
  have k := ENNReal.toReal_mono t h
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, toReal_eLpNorm,
    lpNorm_one_eq_integral_norm (Lp.aestronglyMeasurable f)] at k
  exact k

omit [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
  [SecondCountableTopology X] [SecondCountableTopology Y] in
theorem Kernel.row_cont (K : Kernel X Y) (y : Y) : Continuous (fun x => K.amp x y) :=
  K.continuous.comp (continuous_id.prodMk continuous_const)

omit [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
  [SecondCountableTopology X] [SecondCountableTopology Y] in
theorem Kernel.col_cont (K : Kernel X Y) (x : X) : Continuous (K.amp x) :=
  K.continuous.comp (continuous_const.prodMk continuous_id)

omit [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology X] [SecondCountableTopology Y] in
theorem Kernel.integrable_form (K : Kernel X Y) (f : H2 μ) (y : Y) :
    Integrable (fun x => K.amp x y * f x) μ := by
  have hf := (Lp.memLp f).integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
  exact (hf.norm.const_mul K.cap).mono'
    ((K.row_cont y).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
    (Eventually.of_forall fun x => by
      change ‖K.amp x y * f x‖ ≤ K.cap * ‖f x‖
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (K.norm_le x y) (norm_nonneg _))

omit [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology X] in
theorem Kernel.form_continuous (K : Kernel X Y) (f : H2 μ) : Continuous (K.form f) := by
  unfold Kernel.form
  have hf := (Lp.memLp f).integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
  apply continuous_of_dominated (bound := fun x => K.cap * ‖f x‖)
  · intro y
    exact (K.integrable_form f y).aestronglyMeasurable
  · intro y
    exact Eventually.of_forall fun x => by
      change ‖K.amp x y * f x‖ ≤ K.cap * ‖f x‖
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (K.norm_le x y) (norm_nonneg _)
  · exact hf.norm.const_mul K.cap
  · exact Eventually.of_forall fun x => (K.col_cont x).mul continuous_const

omit [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
  [SecondCountableTopology X] [SecondCountableTopology Y] in
theorem Kernel.form_bound (K : Kernel X Y) (f : H2 μ) (y : Y) :
    ‖K.form f y‖ ≤ K.cap * ‖f‖ * (μ.real univ) ^ ((1:ℝ)/2) := by
  unfold Kernel.form
  calc
    _ ≤ ∫ x, ‖K.amp x y * f x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, K.cap * ‖f x‖ ∂μ := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
        (((Lp.memLp f).integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)).norm.const_mul K.cap)
      exact Eventually.of_forall fun x => by
        change ‖K.amp x y * f x‖ ≤ K.cap * ‖f x‖
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (K.norm_le x y) (norm_nonneg _)
    _ = K.cap * ∫ x, ‖f x‖ ∂μ := integral_const_mul ..
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (norm_integral_of_L2 f) K.cap_nonneg

omit [SecondCountableTopology X] in
theorem Kernel.form_memLp (K : Kernel X Y) (f : H2 μ) : MemLp (K.form f) 2 ν :=
  MemLp.of_bound (K.form_continuous f).aestronglyMeasurable _ (Eventually.of_forall (K.form_bound f))

def Kernel.toLinear (K : Kernel X Y) (μ : Measure X) (ν : Measure Y)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] : H2 μ →ₗ[ℂ] H2 ν where
  toFun f := (K.form_memLp (ν := ν) f).toLp (K.form f)
  map_add' f g := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (K.form_memLp (ν := ν) (f+g)),
      MemLp.coeFn_toLp (K.form_memLp (ν := ν) f), MemLp.coeFn_toLp (K.form_memLp (ν := ν) g),
      Lp.coeFn_add ((K.form_memLp (ν := ν) f).toLp (K.form f))
        ((K.form_memLp (ν := ν) g).toLp (K.form g))] with y hab ha hb hadd
    change ((K.form_memLp (ν := ν) (f+g)).toLp (K.form (f+g))) y = _
    rw [hab,hadd,Pi.add_apply,ha,hb]
    calc
      K.form (f+g) y = ∫ x, K.amp x y * (f x + g x) ∂μ :=
        integral_congr_ae ((Lp.coeFn_add f g).mono fun x hx => congrArg (K.amp x y * ·) hx)
      _ = _ := by simp_rw [mul_add]; exact integral_add (K.integrable_form f y) (K.integrable_form g y)
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (K.form_memLp (ν := ν) (c • f)),
      MemLp.coeFn_toLp (K.form_memLp (ν := ν) f),
      Lp.coeFn_smul c ((K.form_memLp (ν := ν) f).toLp (K.form f))] with y hab ha hs
    change ((K.form_memLp (ν := ν) (c • f)).toLp (K.form (c • f))) y =
      (c • ((K.form_memLp (ν := ν) f).toLp (K.form f))) y
    rw [hab,hs,Pi.smul_apply,ha]
    calc
      K.form (c • f) y = ∫ x, c * (K.amp x y * f x) ∂μ := by
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul c f] with x hx
        rw [hx,Pi.smul_apply,smul_eq_mul]
        ring
      _ = _ := integral_const_mul ..

noncomputable def Kernel.operator (K : Kernel X Y) (μ : Measure X) (ν : Measure Y)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    H2 μ →L[ℂ] H2 ν := (K.toLinear μ ν).mkContinuous
      (K.cap * (μ.real univ) ^ ((1:ℝ)/2) * (ν.real univ) ^ ((1:ℝ)/2)) (by
    intro f
    let C := K.cap * ‖f‖ * (μ.real univ) ^ ((1:ℝ)/2)
    change ‖(K.form_memLp (ν := ν) f).toLp (K.form f)‖ ≤ _
    rw [Lp.norm_toLp, toReal_eLpNorm]
    have hb : lpNorm (K.form f) 2 ν ≤ lpNorm (fun _ : Y => C) 2 ν :=
      lpNorm_mono_real (memLp_const C) (fun y => K.form_bound f y)
    rw [lpNorm_const' (by norm_num) (by norm_num)] at hb
    have hC : 0 ≤ C := mul_nonneg (mul_nonneg K.cap_nonneg (norm_nonneg _))
      (Real.rpow_nonneg (by exact ENNReal.toReal_nonneg) _)
    rw [Real.norm_eq_abs, abs_of_nonneg hC] at hb
    norm_num at hb
    convert hb using 1; dsimp [C]; norm_num; ring)

end C182TriadOp
end

section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal InnerProductSpace Pointwise Topology
namespace C181Broader

abbrev PhysicalSpace (d : ℕ) := EuclideanSpace ℝ (Fin d)

def eq10AngularCountKernel {d : ℕ} (F : Set (PhysicalSpace d)) (x y : PhysicalSpace d) : ℂ :=
  ((2*Real.pi)^d)⁻¹ • ∫ k in F, Complex.exp (↑(inner ℝ k (x-y)) * Complex.I)

end C181Broader
end

section
open MeasureTheory C182Fredholm
namespace C181Broader
namespace CampbellWindow

def orderedTest {X : Type*} (S : Finset X) {n : ℕ} (g : (Fin n → X) → ℝ) : ℝ := by
  classical
  exact ∑ e : Fin n ↪ S, g (fun i => (e i).val)

def IsOrderedDeterminantal {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (P : Measure Ω) (S : Ω → Finset X) (ν : Measure X) (K : X → X → ℂ) : Prop :=
  ∀ n : ℕ, ∀ g : (Fin n → X) → ℝ, Measurable g → (∀ x, |g x| ≤ 1) →
    Integrable (fun ω => orderedTest (S ω) g) P ∧
    (∫ ω, orderedTest (S ω) g ∂P) =
      ∫ p : Fin n → X, g p * (corr K p).re ∂Measure.pi (fun _ => ν)

end CampbellWindow
end C181Broader
end

section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal InnerProductSpace Pointwise Topology
open C182Fredholm
namespace C181Broader

def eq10AngularSeries {d : ℕ} (F H : Set (PhysicalSpace d)) (z : ℝ) : ℝ :=
  ∑' n : ℕ, (z-1)^n * coefficient (volume.restrict H) (eq10AngularCountKernel F) n

end C181Broader
end

section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal InnerProductSpace Pointwise Topology
open scoped BigOperators
namespace C181Broader

def physicalHardRate {d : ℕ} (A F : Set (PhysicalSpace d)) :=
  limUnder atTop (fun R : ℝ => -Real.log (eq10AngularSeries F (R • A) 0)/R^(d+1))

def physicalTranslate {d : ℕ} (b : PhysicalSpace d) (H : Set (PhysicalSpace d)) :=
  (b + ·) '' H

def physicalInverseTranspose {d : ℕ} (M : PhysicalSpace d ≃L[ℝ] PhysicalSpace d) :
    PhysicalSpace d ≃L[ℝ] PhysicalSpace d :=
  let f : PhysicalSpace d →ₗ[ℝ] PhysicalSpace d := M
  let g : PhysicalSpace d →ₗ[ℝ] PhysicalSpace d := M.symm
  let fg : f.comp g=LinearMap.id := LinearMap.ext fun x => M.apply_symm_apply x
  let gf : g.comp f=LinearMap.id := LinearMap.ext fun x => M.symm_apply_apply x
  (LinearEquiv.ofLinearMap g.adjoint f.adjoint (by rw [← LinearMap.adjoint_comp,fg,LinearMap.adjoint_id])
    (by rw [← LinearMap.adjoint_comp,gf,LinearMap.adjoint_id])).toContinuousLinearEquiv

end C181Broader
end

section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal InnerProductSpace Pointwise Topology
open scoped BigOperators
namespace C181Broader

def eq10CycleBand {d : ℕ} (F : Set (PhysicalSpace d)) : Set (PhysicalSpace d) :=
  {p | (2 * Real.pi) • p ∈ F}

def eq10PhysicalSynthesis (d : ℕ) :
    C182TriadOp.Kernel (PhysicalSpace d) (PhysicalSpace d) where
  amp p x := Complex.exp (↑(2 * Real.pi * inner ℝ p x) * Complex.I)
  continuous := by
    change Continuous (fun q : PhysicalSpace d × PhysicalSpace d =>
      Complex.exp (↑(2 * Real.pi * inner ℝ q.1 q.2) * Complex.I))
    fun_prop
  cap := 1
  cap_nonneg := zero_le_one
  norm_le p x := (Complex.norm_exp_ofReal_mul_I _).le

theorem eq14_compact_cycle_band_finite {d : ℕ} (F : Set (PhysicalSpace d)) (hF : IsCompact F) :
    IsFiniteMeasure (volume.restrict (eq10CycleBand F)) := by
  have hp : 0 < 2 * Real.pi := by positivity
  have hEq : eq10CycleBand F = ((2*Real.pi)⁻¹ : ℝ) • F := by
    ext p
    change (2*Real.pi) • p ∈ F ↔ p ∈ ((2*Real.pi)⁻¹ : ℝ) • F
    rw [mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hp.ne'), inv_inv]
  rw [hEq]
  exact isFiniteMeasure_restrict.mpr (hF.smul _).measure_lt_top.ne

def eq14NativePairIso (a b : ℕ) :
    PhysicalSpace (a+b) ≃ₗᵢ[ℝ] WithLp 2 (PhysicalSpace a × PhysicalSpace b) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (finSumFinEquiv : Fin a ⊕ Fin b ≃ Fin (a+b)).symm).trans
      (PiLp.sumPiLpEquivProdLpPiLp (𝕜 := ℝ) 2 (fun _ : Fin a ⊕ Fin b => ℝ))

def eq14NativePairCoordinates (a b : ℕ) :
    PhysicalSpace (a+b) ≃ᵐ (PhysicalSpace a × PhysicalSpace b) :=
  (eq14NativePairIso a b).toMeasurableEquiv.trans (MeasurableEquiv.toLp 2 _).symm

def eq14NativePowerDim (d : ℕ) : ℕ → ℕ
  | 0 => d
  | n + 1 => eq14NativePowerDim d n + d

def eq14NativePowerBody {d : ℕ} (A : Set (PhysicalSpace d)) :
    (n : ℕ) → Set (PhysicalSpace (eq14NativePowerDim d n))
  | 0 => A
  | n + 1 => (eq14NativePairCoordinates (eq14NativePowerDim d n) d) ⁻¹'
      (eq14NativePowerBody A n ×ˢ A)

def eq14NativeStrictLevelCount {I : Type*} [Fintype I] (a : I → ℝ) (t : ℝ) : ℕ :=
  (Finset.univ.filter fun i => t < a i).card

def eq14NativeFiniteProfile {I : Type*} (ell : I → ℝ) (H : Finset I)
    (d : ℕ) (R t : ℝ) : ℝ :=
  (eq14NativeStrictLevelCount (fun i : ↥H => -Real.log (1 - ell i.val) / R) t : ℝ) / R^d

def IsEq14NativeFiniteProfileAt {d : ℕ}
    (A F : Set (PhysicalSpace d)) (ha : IsCompact A) (hf : IsCompact F)
    (R : ℝ) (g : ℝ → ℝ) : Prop :=
  let _ : IsFiniteMeasure (volume.restrict (eq10CycleBand F)) := eq14_compact_cycle_band_finite F hf
  let _ : IsFiniteMeasure (volume.restrict (R • A)) :=
    isFiniteMeasure_restrict.mpr (ha.smul R).measure_lt_top.ne
  let G := (eq10PhysicalSynthesis d).operator (volume.restrict (eq10CycleBand F))
    (volume.restrict (R • A))
  ∃ (I : Type) (u : HilbertBasis I ℂ (Lp ℂ 2 (volume.restrict (R • A))))
      (ell : I → ℝ) (H : Finset I),
    (∀ i, G (G.adjoint (u i)) = (ell i : ℂ) • u i) ∧
    (∀ i, i ∈ H ↔ (1:ℝ)/2 ≤ ell i) ∧
    g = eq14NativeFiniteProfile ell H d R

def eq15NativeDepletionRate (h : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in Ioi (0:ℝ), max (h t-x) 0

def eq16NativeNegativePressure (h : ℝ → ℝ) (w : ℝ) : ℝ :=
  ∫ t in Ioc (0:ℝ) w,h t

end C181Broader
end

section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal InnerProductSpace Pointwise Topology
open scoped BigOperators
namespace C181Broader

def cor3ActualPressure {d : ℕ} (A F : Set (PhysicalSpace d)) (u : ℝ) : ℝ :=
  limUnder atTop (fun R : ℝ ↦ -Real.log
    (eq10AngularSeries F (R • A) (Real.exp (-u*R)))/R^(d+1))

def cor3ActualDepletionRate {d : ℕ} (A F : Set (PhysicalSpace d)) (x : ℝ) : ℝ :=
  sSup ((fun u => cor3ActualPressure A F u-u*x) '' Ici 0)

def cor3NativeSymmetral {d : ℕ} (F : Set (PhysicalSpace d)) :
    Set (PhysicalSpace d) := (1/2 : ℝ) • (F+(-F))

def cor3NativeBodySupport {d : ℕ} (A : Set (PhysicalSpace d)) (y : PhysicalSpace d) : ℝ :=
  sSup ((fun x => inner ℝ x y) '' A)

def cor3NativeDirectionalWidth {d : ℕ} (A : Set (PhysicalSpace d))
    (y : PhysicalSpace d) : ℝ :=
  cor3NativeBodySupport A y+cor3NativeBodySupport A (-y)

abbrev Cor3NativeSphere (d : ℕ) := Metric.sphere (0 : PhysicalSpace d) 1

def cor3NativeSphereLaw (d : ℕ) : Measure (Cor3NativeSphere d) :=
  let σ := (volume : Measure (PhysicalSpace d)).toSphere
  (σ univ)⁻¹ • σ

def cor3NativeMeanWidth {d : ℕ} (A : Set (PhysicalSpace d)) : ℝ :=
  ∫ y : Cor3NativeSphere d, cor3NativeDirectionalWidth A y ∂cor3NativeSphereLaw d

def cor3NativeWidthBall {d : ℕ} (A : Set (PhysicalSpace d)) :
    Set (PhysicalSpace d) :=
  Metric.closedBall 0 (cor3NativeMeanWidth A/2)

end C181Broader
end

section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal InnerProductSpace Pointwise Topology
namespace C181Broader

/-! ## Fixed-body hard holes and strict shape comparison -/

theorem fixed_body_hard_hole_and_strict_shape {d : ℕ} (hd : 0<d)
    (A : Set (PhysicalSpace d)) (ac : IsCompact A) (av : Convex ℝ A) (ai : (interior A).Nonempty)
    (F : Fin 3 → Set (PhysicalSpace d)) (fc : ∀ i, IsCompact (F i)) (fv : ∀ i, Convex ℝ (F i))
    (fi : ∀ i, (interior (F i)).Nonempty) (sumF : F 2 = F 0+F 1) :
    let r := ((d:ℝ)+1)⁻¹
    let J := physicalHardRate (d:=d)
    let hom := ∃ (b : ℝ) (v : PhysicalSpace d), 0<b ∧ F 1=physicalTranslate v (b • F 0)
    (∀ i, 0 < J A (F i) ∧ J A (F i)=J (F i) A) ∧
    (∀ (i : Fin 3) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : Ω → Set (PhysicalSpace d)) (finite : ∀ R : ℝ, ∀ ω, ((X ω) ∩ R • A).Finite),
      (∀ R : ℝ, 1 ≤ R → AEMeasurable (fun ω => (finite R ω).toFinset.card) P) →
      (∀ R : ℝ, 1 ≤ R → CampbellWindow.IsOrderedDeterminantal P
        (fun ω => (finite R ω).toFinset) (volume.restrict (R • A)) (eq10AngularCountKernel (F i))) →
      (∀ R : ℝ, 1 ≤ R → 0 < P.real {ω | X ω ∩ R • A = ∅}) ∧
      Tendsto (fun R : ℝ => -Real.log (P.real {ω | X ω ∩ R • A = ∅}) / R^(d+1)) atTop (𝓝 (J A (F i)))) ∧
    (∀ i (u v : PhysicalSpace d) (b : ℝ), 0<b →
      J (physicalTranslate u A) (physicalTranslate v (F i))=J A (F i) ∧
      J A (b • F i)=b^(d+1)*J A (F i) ∧ J (b • A) (F i)=b^(d+1)*J A (F i)) ∧
    (∀ i (B : Set (PhysicalSpace d)), IsCompact B → Convex ℝ B → (interior B).Nonempty → A⊆B →
      J A (F i)≤J B (F i) ∧ J (F i) A≤J (F i) B) ∧
    (∀ i (M : PhysicalSpace d ≃L[ℝ] PhysicalSpace d),
      J (M '' A) ((physicalInverseTranspose M) '' F i)=J A (F i)) ∧
    ((J A (F 0))^r+(J A (F 1))^r≤(J A (F 2))^r ∧
      (J (F 0) A)^r+(J (F 1) A)^r≤(J (F 2) A)^r) ∧
    (((J A (F 0))^r+(J A (F 1))^r=(J A (F 2))^r ↔ hom) ∧
      ((J (F 0) A)^r+(J (F 1) A)^r=(J (F 2) A)^r ↔ hom)) := by
  sorry

end C181Broader
end

section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal InnerProductSpace Pointwise Topology
namespace C181Broader

/-! ## Actual all-real-radius profile, exact counts and lower tails -/

/-- The selected fixed-body Theorem 2 assumes count measurability and the ordered
determinantal law at every real radius R ≥ 1 for the whole conclusion. The same
profile gives the actual Cartesian-power hard-hole limits and identifies the
observed negative-field limit with the pressure in the shape and scaling laws. -/
theorem eq16_actual_original_theorem2_with_limits {d : ℕ} (hd : 0 < d)
    (A F : Set (PhysicalSpace d)) (ha : IsCompact A) (hf : IsCompact F)
    (ca : Convex ℝ A) (cf : Convex ℝ F)
    (ia : (interior A).Nonempty) (ifreq : (interior F).Nonempty)
    (Ω : ℝ → Type*) [∀ R, MeasurableSpace (Ω R)]
    (P : ∀ R, Measure (Ω R)) (S : ∀ R, Ω R → Finset (PhysicalSpace d))
    (hS : ∀ R, 1 ≤ R → AEMeasurable (fun ω => (S R ω).card) (P R))
    (law : ∀ R, 1 ≤ R → CampbellWindow.IsOrderedDeterminantal (P R) (S R)
      (volume.restrict (R • A)) (eq10AngularCountKernel F)) :
    let ν := volume.real A * volume.real F / (2*Real.pi)^d
    let ρ (R : ℝ) := Measure.map (fun ω => (S R ω).card) (P R)
    ∃ (g : ℝ → ℝ → ℝ) (h : ℝ → ℝ) (C : ℝ),
      0 < C ∧ (∀ R : ℝ, 1 ≤ R → IsEq14NativeFiniteProfileAt A F ha hf R (g R)) ∧
      Antitone h ∧ (∀ t, h t ∈ Icc (0:ℝ) (2*ν)) ∧ (∀ t, C ≤ t → h t = 0) ∧
      (∀ t, ContinuousWithinAt h (Ici t) t) ∧ h 0 = ν ∧
      (∀ n : ℕ,
        let hard (R : ℝ) :=
          -Real.log (eq10AngularSeries (eq14NativePowerBody F n) (R • eq14NativePowerBody A n) 0) /
            R ^ (eq14NativePowerDim d n + 1)
        let moment := ∫ t in Ioi (0 : ℝ), (h t) ^ (n + 1)
        moment = limUnder atTop hard ∧ Tendsto hard atTop (𝓝 moment)) ∧
      (∀ t : ℝ, 0 < t → ContinuousAt h t → Tendsto (fun R : ℝ => g R t) atTop (𝓝 (h t))) ∧
      (∀ p : ℝ, 0 < p → Tendsto (fun R : ℝ => ∫ t in Ioi (0:ℝ), |g R t-h t|^p) atTop (𝓝 0)) ∧
      (∀ (k : ℝ → ℕ) {x : ℝ}, 0 ≤ x → x < ν →
        Tendsto (fun R : ℝ => (k R:ℝ)/R^d) atTop (𝓝 x) →
        Tendsto (fun R : ℝ => -Real.log ((ρ R).real {k R})/R^(d+1)) atTop
          (𝓝 (eq15NativeDepletionRate h x)) ∧
        Tendsto (fun R : ℝ => -Real.log ((ρ R).real (Iic (k R)))/R^(d+1)) atTop
          (𝓝 (eq15NativeDepletionRate h x))) ∧
      (∀ u ≥ 0,
        Tendsto (fun R : ℝ => -Real.log (∫ n : ℕ, Real.exp (-u * R * (n : ℝ)) ∂ρ R) /
          R ^ (d + 1)) atTop (𝓝 (eq16NativeNegativePressure h u)) ∧
        cor3ActualPressure A F u = eq16NativeNegativePressure h u) ∧
      (∀ x ≥ 0, IsLUB ((fun u : ℝ => eq16NativeNegativePressure h u-u*x) '' Ici 0)
        (eq15NativeDepletionRate h x)) ∧
      ContinuousOn (eq15NativeDepletionRate h) (Ici 0) ∧
      ConvexOn ℝ (Ici 0) (eq15NativeDepletionRate h) ∧
      AntitoneOn (eq15NativeDepletionRate h) (Ici 0) ∧
      (∀ x ∈ Ico (0:ℝ) ν, 0 < eq15NativeDepletionRate h x) ∧
      eq15NativeDepletionRate h 0 = limUnder atTop (fun R : ℝ =>
        -Real.log (eq10AngularSeries F (R • A) 0)/R^(d+1)) ∧
      eq15NativeDepletionRate h ν = 0 := by
  sorry

theorem eq14_canonical_profile_unique_for_any_caps (B C D : ℝ) (f g : ℝ → ℝ)
    (hf : Antitone f) (hg : Antitone g)
    (hfB : ∀ t, f t ∈ Icc (0:ℝ) B) (hgB : ∀ t, g t ∈ Icc (0:ℝ) B)
    (rf : ∀ t, ContinuousWithinAt f (Ici t) t)
    (rg : ∀ t, ContinuousWithinAt g (Ici t) t)
    (hsf : ∀ t, C ≤ t → f t = 0) (hsg : ∀ t, D ≤ t → g t = 0)
    (hMom : ∀ n : ℕ, (∫ t in Ioi (0:ℝ), (f t)^(n+1)) = ∫ t in Ioi (0:ℝ), (g t)^(n+1)) :
    ∀ t : ℝ, 0 ≤ t → f t = g t := by
  sorry

end C181Broader
end

section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal InnerProductSpace Pointwise Topology
namespace C181Broader

/-! ## The printed negative-pressure shape laws and both common-quota comparisons -/

/-- For compact convex spatial and momentum bodies with interior, the actual
deterministic angular Fredholm pressure converges to the pressure used in the shape
and scaling laws. One profile identifies all nonnegative field magnitudes. This
statement uses only the geometric premises. -/
theorem cor3_actual_pressure_and_depletion_dual {d : ℕ} (hd : 0 < d)
    (A F : Set (PhysicalSpace d)) (hA : IsCompact A) (hF : IsCompact F)
    (cA : Convex ℝ A) (cF : Convex ℝ F)
    (iA : (interior A).Nonempty) (iF : (interior F).Nonempty) :
    let ν := volume.real A * volume.real F / (2*Real.pi)^d
    ∃ (g : ℝ → ℝ → ℝ) (h : ℝ → ℝ) (C : ℝ),
      0 < C ∧
      (∀ R, 1 ≤ R → IsEq14NativeFiniteProfileAt A F hA hF R (g R)) ∧
      Antitone h ∧ (∀ t, 0 ≤ h t ∧ h t ≤ 2*ν) ∧ (∀ t, C ≤ t → h t = 0) ∧
      (∀ t, ContinuousWithinAt h (Ici t) t) ∧ h 0 = ν ∧
      Tendsto (fun R : ℝ ↦ ∫ t in Ioi (0:ℝ), |g R t-h t|) atTop (𝓝 0) ∧
      (∀ u ≥ 0, Tendsto (fun R : ℝ ↦ -Real.log
        (eq10AngularSeries F (R • A) (Real.exp (-u*R)))/R^(d+1))
          atTop (𝓝 (cor3ActualPressure A F u)) ∧
        cor3ActualPressure A F u = eq16NativeNegativePressure h u) ∧
      (∀ u > 0, 0 < cor3ActualPressure A F u) ∧
      (∀ x ≥ 0, IsLUB ((fun u ↦ cor3ActualPressure A F u-u*x) '' Ici 0)
        (eq15NativeDepletionRate h x)) ∧
      (∀ x ≥ 0, ∃ u ∈ Icc 0 C,
        eq15NativeDepletionRate h x = cor3ActualPressure A F u-u*x) := by
  sorry

theorem eq21_actual_native_pressure_bm {d : ℕ} (hd : 0 < d)
    (A F G : Set (PhysicalSpace d)) (hA : IsCompact A) (cA : Convex ℝ A)
    (iA : (interior A).Nonempty) (hF : IsCompact F) (cF : Convex ℝ F)
    (iF : (interior F).Nonempty) (hG : IsCompact G) (cG : Convex ℝ G)
    (iG : (interior G).Nonempty) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    let e := ((d:ℝ)+1)⁻¹
    ((cor3ActualPressure A F u)^e+(cor3ActualPressure A G v)^e ≤ (cor3ActualPressure A (F+G) (u+v))^e) ∧
    ((¬ ∃ (t : PhysicalSpace d) (b : ℝ), 0 < b ∧ G = (fun x => b • x+t) '' F) →
      (cor3ActualPressure A F u)^e+(cor3ActualPressure A G v)^e < (cor3ActualPressure A (F+G) (u+v))^e) := by
  sorry

theorem eq21_actual_native_spatial_pressure_bm {d : ℕ} (hd : 0 < d)
    (A B F : Set (PhysicalSpace d)) (hA : IsCompact A) (cA : Convex ℝ A)
    (iA : (interior A).Nonempty) (hB : IsCompact B) (cB : Convex ℝ B)
    (iB : (interior B).Nonempty) (hF : IsCompact F) (cF : Convex ℝ F)
    (iF : (interior F).Nonempty) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    let e := ((d:ℝ)+1)⁻¹
    ((cor3ActualPressure A F u)^e+(cor3ActualPressure B F v)^e ≤
      (cor3ActualPressure (A+B) F (u+v))^e) ∧
    ((¬ ∃ (t : PhysicalSpace d) (b : ℝ), 0 < b ∧ B = (fun x => b • x+t) '' A) →
      (cor3ActualPressure A F u)^e+(cor3ActualPressure B F v)^e <
        (cor3ActualPressure (A+B) F (u+v))^e) := by
  sorry

theorem eq22_actual_canonical_pressure_scale {d : ℕ} (hd : 0 < d)
    (A F : Set (PhysicalSpace d)) (hA : IsCompact A) (cA : Convex ℝ A)
    (iA : (interior A).Nonempty) (hF : IsCompact F) (cF : Convex ℝ F)
    (iF : (interior F).Nonempty) {b u : ℝ} (hb : 0 < b) (hu : 0 ≤ u) :
    cor3ActualPressure A (b • F) (b*u) = b^(d+1)*cor3ActualPressure A F u ∧
    cor3ActualPressure (b • A) F (b*u) = b^(d+1)*cor3ActualPressure A F u := by
  sorry

theorem cor3_actual_observed_symmetral_strict {d : ℕ} (hd : 0 < d)
    (A F : Set (PhysicalSpace d)) (hA : IsCompact A) (cA : Convex ℝ A)
    (iA : (interior A).Nonempty) (hF : IsCompact F) (cF : Convex ℝ F)
    (iF : (interior F).Nonempty)
    (hn : ¬∃ t : PhysicalSpace d, -F = (fun x => x+t) '' F)
    (Ω₁ Ω₂ : ℝ → Type*) [∀ R, MeasurableSpace (Ω₁ R)] [∀ R, MeasurableSpace (Ω₂ R)]
    (P₁ : ∀ R, Measure (Ω₁ R)) (S₁ : ∀ R, Ω₁ R → Finset (PhysicalSpace d))
    (P₂ : ∀ R, Measure (Ω₂ R)) (S₂ : ∀ R, Ω₂ R → Finset (PhysicalSpace d))
    (m₁ : ∀ R, 1 ≤ R → AEMeasurable (fun ω => (S₁ R ω).card) (P₁ R))
    (m₂ : ∀ R, 1 ≤ R → AEMeasurable (fun ω => (S₂ R ω).card) (P₂ R))
    (D₁ : ∀ R, 1 ≤ R → CampbellWindow.IsOrderedDeterminantal (P₁ R) (S₁ R)
      (volume.restrict (R • A)) (eq10AngularCountKernel F))
    (D₂ : ∀ R, 1 ≤ R → CampbellWindow.IsOrderedDeterminantal (P₂ R) (S₂ R)
      (volume.restrict (R • A)) (eq10AngularCountKernel (cor3NativeSymmetral F)))
    (k₁ k₂ : ℝ → ℕ) {x : ℝ} (hx : 0 ≤ x) (hxν : x < volume.real A*volume.real F/(2*Real.pi)^d)
    (t₁ : Tendsto (fun R : ℝ => (k₁ R:ℝ)/R^d) atTop (𝓝 x))
    (t₂ : Tendsto (fun R : ℝ => (k₂ R:ℝ)/R^d) atTop (𝓝 x)) :
    let ρ₁ (R : ℝ) := Measure.map (fun ω => (S₁ R ω).card) (P₁ R)
    let ρ₂ (R : ℝ) := Measure.map (fun ω => (S₂ R ω).card) (P₂ R)
    let I := cor3ActualDepletionRate A F x
    let J := cor3ActualDepletionRate A (cor3NativeSymmetral F) x
    I < J ∧
      Tendsto (fun R : ℝ => -Real.log ((ρ₁ R).real {k₁ R})/R^(d+1)) atTop (𝓝 I) ∧
      Tendsto (fun R : ℝ => -Real.log ((ρ₁ R).real (Iic (k₁ R)))/R^(d+1)) atTop (𝓝 I) ∧
      Tendsto (fun R : ℝ => -Real.log ((ρ₂ R).real {k₂ R})/R^(d+1)) atTop (𝓝 J) ∧
      Tendsto (fun R : ℝ => -Real.log ((ρ₂ R).real (Iic (k₂ R)))/R^(d+1)) atTop (𝓝 J) := by
  sorry

theorem cor3_actual_spherical_sea_width_ball_observed {d : ℕ} (hd : 0 < d)
    (A : Set (PhysicalSpace d)) (hA : IsCompact A) (cA : Convex ℝ A)
    (iA : (interior A).Nonempty) (b : PhysicalSpace d) {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x)
    (hxν : x < volume.real A*volume.real (Metric.closedBall b r)/(2*Real.pi)^d)
    (Ω Ξ : ℝ → Type*) [∀ R, MeasurableSpace (Ω R)] [∀ R, MeasurableSpace (Ξ R)]
    (P : ∀ R, Measure (Ω R)) (Q : ∀ R, Measure (Ξ R))
    (S : ∀ R, Ω R → Finset (PhysicalSpace d)) (T : ∀ R, Ξ R → Finset (PhysicalSpace d))
    (hS : ∀ R, 1 ≤ R → AEMeasurable (fun ω ↦ (S R ω).card) (P R))
    (hT : ∀ R, 1 ≤ R → AEMeasurable (fun ω ↦ (T R ω).card) (Q R))
    (lawS : ∀ R, 1 ≤ R → CampbellWindow.IsOrderedDeterminantal (P R) (S R)
      (volume.restrict (R • A)) (eq10AngularCountKernel (Metric.closedBall b r)))
    (lawT : ∀ R, 1 ≤ R → CampbellWindow.IsOrderedDeterminantal (Q R) (T R)
      (volume.restrict (R • cor3NativeWidthBall A)) (eq10AngularCountKernel (Metric.closedBall b r)))
    (k : ℝ → ℕ) (hk : Tendsto (fun R : ℝ ↦ (k R:ℝ)/R^d) atTop (𝓝 x)) :
    let F := Metric.closedBall b r
    let B := cor3NativeWidthBall A
    let IA := cor3ActualDepletionRate A F x
    let IB := cor3ActualDepletionRate B F x
    let ρA (R : ℝ) := Measure.map (fun ω ↦ (S R ω).card) (P R)
    let ρB (R : ℝ) := Measure.map (fun ω ↦ (T R ω).card) (Q R)
    x < volume.real B*volume.real F/(2*Real.pi)^d ∧ IA ≤ IB ∧
    ((¬ ∃ (a : PhysicalSpace d) (s : ℝ), 0 < s ∧ A = Metric.closedBall a s) → IA < IB) ∧
    Tendsto (fun R : ℝ ↦ -Real.log ((ρA R).real {k R})/R^(d+1)) atTop (𝓝 IA) ∧
    Tendsto (fun R : ℝ ↦ -Real.log ((ρA R).real (Iic (k R)))/R^(d+1)) atTop (𝓝 IA) ∧
    Tendsto (fun R : ℝ ↦ -Real.log ((ρB R).real {k R})/R^(d+1)) atTop (𝓝 IB) ∧
    Tendsto (fun R : ℝ ↦ -Real.log ((ρB R).real (Iic (k R)))/R^(d+1)) atTop (𝓝 IB) := by
  sorry

end C181Broader
end
