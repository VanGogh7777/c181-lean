module
public import C181Broader.Eq10ForwardEscape
public import C181Broader.Eq10NamedNativeFullFourierEquality
public import C182TriadOp.Operator
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Exponential escape for the actual scalar continuum synthesis window. The printed
band and aperture are used literally. The proof transfers the finite translates
witness directly to the ordinary inverse, not through an assumed unitary binding. -/
public section
noncomputable section
open MeasureTheory Set Filter
open scoped FourierTransform InnerProductSpace ENNReal Pointwise
namespace C181Broader

@[expose] def eq10EscapeRate (M L : ℝ) := (4*L*(64*Real.pi*M)+5)*Real.log 16

private theorem denominator_estimate {M L R τ r : ℝ} {m : ℕ}
    (hR : 1 ≤ R) (ht : τ = 1/(64*Real.pi*M)) (hr : r = 2*(L*R)/τ+1)
    (hm_high : (m:ℝ) < r+1) :
    (2*(1+(16:ℝ)^m))^2 ≤ Real.exp (eq10EscapeRate M L*R) := by
  let D := 2*(1+(16:ℝ)^m)
  have D0 : 0 < D := by dsimp [D]; positivity
  have hD16 : D ≤ 4*(16:ℝ)^m := by
    have hm16 : (1:ℝ) ≤ 16^m := one_le_pow₀ (by norm_num)
    dsimp only [D]
    linarith only [hm16]
  have hr_exp : (2*(m:ℝ)+1)*Real.log 16 ≤ eq10EscapeRate M L * R := by
    have hm_upper : (m:ℝ) ≤ 2*(L*R)*(64*Real.pi*M)+2 := by
      rw [hr,ht] at hm_high
      rw [div_div_eq_mul_div,div_one] at hm_high
      linarith only [hm_high]
    have hl : 2*(m:ℝ)+1 ≤ (4*L*(64*Real.pi*M)+5)*R := by nlinarith only [hm_upper,hR]
    unfold eq10EscapeRate
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right hl (Real.log_pos (by norm_num)).le
  have he : D^2 ≤ Real.exp (eq10EscapeRate M L * R) := by
    calc
      _ ≤ (4*(16:ℝ)^m)^2 := pow_le_pow_left₀ D0.le hD16 _
      _ = (16:ℝ)^(2*m+1) := by rw [pow_add,pow_one,mul_pow,← pow_mul,Nat.mul_comm m 2]; norm_num; ring
      _ = Real.exp ((2*(m:ℝ)+1)*Real.log 16) := by
        rw [show 2*(m:ℝ)+1 = ((2*m+1:ℕ):ℝ) by push_cast; ring,
          Real.exp_nat_mul, Real.exp_log (by norm_num)]
      _ ≤ _ := Real.exp_le_exp.mpr hr_exp
  exact he

/-- All bounded-support integrable L² coefficients retain the stated fraction of mass
outside the continuum aperture, with the exact exponential dependence on R. -/
theorem eq10TrueBoundedShift_floor {d : ℕ} (hd : 0 < d) {M L R : ℝ}
    (hM : 1 ≤ M) (hL : 0 ≤ L) (hR : 1 ≤ R) {P A : Set (PhysicalSpace d)}
    (hP : ∀ p ∈ P, ‖p‖ ≤ M) (hA : ∀ x ∈ A, ‖x‖ ≤ L*R) (ma : MeasurableSet A)
    (f : PhysicalL2 d) (hi : Integrable (⇑f) volume)
    (supp : ∀ᵐ p ∂volume, p ∉ P → f p = 0) :
    Real.exp (-(eq10EscapeRate M L)*R) * ‖f‖^2 ≤
      ∫ x in Aᶜ, ‖(𝓕⁻ (⇑f) : PhysicalSpace d → ℂ) x‖^2 := by
  have M0 : 0 < M := zero_lt_one.trans_le hM
  let τ := 1 / (64 * Real.pi * M)
  have τ0 : 0 < τ := by dsimp [τ]; positivity
  let e : PhysicalSpace d := EuclideanSpace.single (⟨0,hd⟩:Fin d) 1
  have eu : ‖e‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).norm_eq_one _
  let a := τ • e
  have na : ‖a‖ = τ := by
    simp [a,norm_smul,abs_of_pos τ0,eu]
  let r := 2*(L*R)/τ + 1
  have r1 : 1 ≤ r := le_add_of_nonneg_left (by positivity)
  let m := ⌈r⌉₊
  have hm_low : r ≤ (m:ℝ) := Nat.le_ceil _
  have hm_high : (m:ℝ) < r+1 := Nat.ceil_lt_add_one (zero_le_one.trans r1)
  have hm1 : 1 ≤ m := by exact_mod_cast r1.trans hm_low
  have far (q : ℕ) (hq : m ≤ q) : 2*(L*R) < (q:ℝ)*τ := by
    have qcast : (m:ℝ) ≤ (q:ℝ) := by exact_mod_cast hq
    have e : 2*(L*R)/τ < (q:ℝ) := by
      dsimp only [r] at hm_low
      linarith only [hm_low,qcast]
    exact (div_lt_iff₀ τ0).mp e
  have escape (q : ℕ) (hq : m ≤ q) :
      A ⊆ (fun x : PhysicalSpace d => x+(q:ℝ) • a) ⁻¹' Aᶜ := by
    intro x hx
    change x + (q:ℝ) • a ∉ A
    intro hs
    have hxL := hA x hx
    have hsL := hA (x+(q:ℝ) • a) hs
    have b := norm_sub_le (x + (q:ℝ) • a) x
    rw [add_sub_cancel_left, norm_smul, na, Real.norm_of_nonneg (by positivity)] at b
    linarith only [b,hxL,hsL,far q hq]
  have near (p : PhysicalSpace d) (hp : p ∈ P) : ‖1-eq10ShiftPhase a p‖≤1/16 := by
    unfold eq10ShiftPhase
    let w : ℂ := (((2*Real.pi*inner ℝ p a:ℝ):ℂ)*Complex.I)
    have wn : ‖w‖ ≤ 1/32 := by
      have hill : |⟪p,a⟫_ℝ| ≤ M*τ := by
        exact (abs_real_inner_le_norm p a).trans (na.symm ▸
          mul_le_mul_of_nonneg_right (hP p hp) τ0.le)
      dsimp only [w]
      rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul,
        abs_of_nonneg (by positivity : 0≤(2:ℝ)*Real.pi)]
      calc
        _ ≤ 2*Real.pi*(M*τ) := mul_le_mul_of_nonneg_left hill (by positivity)
        _ = 1/32 := by dsimp [τ]; field_simp [Real.pi_ne_zero,M0.ne']; ring
    rw [norm_sub_rev]
    change ‖Complex.exp w-1‖≤1/16
    have b := Complex.norm_exp_sub_one_le (x:=w) (wn.trans (by norm_num))
    linarith only [b,wn]
  have arc : ∀ᵐ p ∂volume, ‖1-eq10ShiftPhase a p‖≤1/16 ∨ f p=0 := by
    filter_upwards [supp] with p h
    by_cases hp : p ∈ P
    · exact Or.inl (near p hp)
    · exact Or.inr (h hp)
  let B := ∫ x in Aᶜ, ‖(𝓕⁻ (⇑f) : PhysicalSpace d → ℂ) x‖^2
  have hb : 0 ≤ B := integral_nonneg fun _ => sq_nonneg _
  have hh := eq10TrueShift_exterior_floor hm1 a ma escape f hi arc
  have he := denominator_estimate hR (show τ = _ from rfl) (show r = _ from rfl) hm_high
  have tot : ‖f‖^2 ≤ Real.exp (eq10EscapeRate M L*R)*B :=
    hh.trans (mul_le_mul_of_nonneg_right he hb)
  rw [neg_mul, Real.exp_neg, inv_mul_eq_div, div_le_iff₀ (Real.exp_pos _)]
  exact tot.trans_eq (mul_comm _ _)


end C181Broader

open MeasureTheory Filter Set
open scoped ComplexConjugate InnerProductSpace FourierTransform ENNReal Pointwise
namespace C182TriadOp
abbrev Site (d : ℕ) := EuclideanSpace ℝ (Fin d)

theorem energy_L2 {X : Type*} [MeasurableSpace X] {μ : Measure X} (v : H2 μ) :
    ‖v‖ ^ 2 = ∫ x, ‖v x‖ ^ 2 ∂μ := by
  rw [@norm_sq_eq_re_inner ℂ, L2.inner_def, ← integral_re (L2.integrable_inner v v)]
  apply integral_congr_ae
  filter_upwards with x
  rw [inner_self_eq_norm_sq_to_K]
  change ((Complex.ofReal ‖v x‖) ^ 2).re = ‖v x‖ ^ 2
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

theorem normSq_of_rep {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (v : H2 μ) {g : X → ℂ} (h : ⇑v =ᵐ[μ] g) :
    ‖v‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 ∂μ := by
  rw [energy_L2]
  exact integral_congr_ae (h.mono (fun x hx => congrArg (fun z : ℂ => ‖z‖ ^ 2) hx))

/-- Actual norm-one restriction on the same measure-restricted representatives. -/
def restrictL2 {X : Type*} [MeasurableSpace X] (μ : Measure X) (B : Set X) :
    H2 μ →L[ℂ] H2 (μ.restrict B) :=
  let F : H2 μ →ₗ[ℂ] H2 (μ.restrict B) := {
    toFun := fun f => ((Lp.memLp f).restrict B).toLp f
    map_add' := fun f g => by
      rw [← MemLp.toLp_add]
      exact MemLp.toLp_congr _ _ (ae_restrict_of_ae (Lp.coeFn_add f g))
    map_smul' := fun a f => by
      rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
      exact MemLp.toLp_congr _ _ (ae_restrict_of_ae (Lp.coeFn_smul a f)) }
  F.mkContinuous 1 fun f => by
    rw [one_mul]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [normSq_of_rep (F f) ((Lp.memLp f).restrict B).coeFn_toLp, energy_L2 f]
    exact setIntegral_le_integral ((Lp.memLp f).integrable_norm_pow (p := 2) (by decide))
      (Eventually.of_forall (fun _ => sq_nonneg _))

theorem restrictL2_rep {X : Type*} [MeasurableSpace X] (μ : Measure X) (B : Set X)
    (f : H2 μ) : ⇑(restrictL2 μ B f) =ᵐ[μ.restrict B] (f : X → ℂ) :=
  ((Lp.memLp f).restrict B).coeFn_toLp

theorem restrict_norm_le {X : Type*} [MeasurableSpace X] (μ : Measure X) (B : Set X)
    (f : H2 μ) : ‖restrictL2 μ B f‖ ≤ ‖f‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [normSq_of_rep _ (restrictL2_rep _ _ _), energy_L2 f]
  exact setIntegral_le_integral ((Lp.memLp f).integrable_norm_pow (p := 2) (by decide))
    (Eventually.of_forall (fun _ => sq_nonneg _))

theorem restrict_sq_add_compl {X : Type*} [MeasurableSpace X] (μ : Measure X) {B : Set X}
    (hB : MeasurableSet B) (v : H2 μ) :
    ‖restrictL2 μ B v‖^2+‖restrictL2 μ Bᶜ v‖^2=‖v‖^2 := by
  rw [normSq_of_rep _ (restrictL2_rep _ B v), normSq_of_rep _ (restrictL2_rep _ Bᶜ v), energy_L2 v]
  exact integral_add_compl hB ((Lp.memLp v).integrable_norm_pow (p := 2) (by decide))

end C182TriadOp
namespace C182Rank
abbrev SpatialL2 (Y : Type*) [MeasureSpace Y] : Type _ := ↥(Lp ℂ 2 (volume : Measure Y))
end C182Rank
namespace C182LargeR
open C182TriadOp C182Rank C181Broader
def shiftRate (M L : ℝ) : ℝ :=
  (4*L*(64*Real.pi*M)+5)*Real.log 16

theorem shiftRate_pos {M L : ℝ} (hM : 1 ≤ M) (hL : 0 ≤ L) : 0 < shiftRate M L := by
  unfold shiftRate
  have h : 0 ≤ 4*L*(64*Real.pi*M) := by positivity
  exact mul_pos (by linarith only [h]) (Real.log_pos (by norm_num))
theorem finite_shift_exponential_floor {d : ℕ} (hd : 0 < d) {M L R : ℝ}
    (hM : 1 ≤ M) (hL : 0 ≤ L) (hR : 1 ≤ R) {P A : Set (Site d)}
    (hP : ∀ p ∈ P, ‖p‖ ≤ M) (hA : ∀ x ∈ A, ‖x‖ ≤ L*R)
    (ma : MeasurableSet A) (v : SpatialL2 (Site d))
    (supp : ∀ᵐ p ∂volume, p ∉ P → (𝓕 v : SpatialL2 (Site d)) p = 0) :
    Real.exp (-(shiftRate M L)*R) * ‖v‖^2 ≤ ‖restrictL2 volume Aᶜ v‖^2 := by
  let f := Lp.fourierTransformₗᵢ (Site d) ℂ v
  let Q := Metric.closedBall (0 : Site d) M
  have mQ : MeasurableSet Q := Metric.isClosed_closedBall.measurableSet
  let : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.mpr (isCompact_closedBall (0 : Site d) M).measure_lt_top.ne
  have hcut : Q.indicator (⇑f) =ᵐ[volume] (f : Site d → ℂ) := by
    filter_upwards [supp] with p hp
    by_cases h : p ∈ Q
    · rw [indicator_of_mem h]
    · have hn : p ∉ P := fun z => h (by simpa only [Q,Metric.mem_closedBall,dist_eq_norm,sub_zero] using hP p z)
      rw [indicator_of_notMem h];exact (hp hn).symm
  have hi : Integrable (⇑f) volume := ((integrable_indicator_iff mQ).2 (((Lp.memLp f).restrict Q).integrable (by norm_num))).congr hcut
  have lower := eq10TrueBoundedShift_floor hd hM hL hR hP hA ma f hi supp
  have raw : (v : Site d → ℂ) =ᵐ[volume] (𝓕⁻ (⇑f) : Site d → ℂ) := by
    have r := (ClassicalSynthesis.unitary_reads_both (Site d) f hi).2
    rw [← ClassicalSynthesis.named_native_eq] at r
    simpa only [f,LinearIsometryEquiv.symm_apply_apply] using r
  have read : ⇑(restrictL2 volume Aᶜ v) =ᵐ[volume.restrict Aᶜ] (𝓕⁻ (⇑f) : Site d → ℂ) :=
    (restrictL2_rep volume Aᶜ v).trans (ae_restrict_of_ae raw)
  have normF : ‖f‖ = ‖v‖ := (Lp.fourierTransformₗᵢ (Site d) ℂ).norm_map v
  rw [normSq_of_rep _ read, ← normF]
  exact lower
end C182LargeR
