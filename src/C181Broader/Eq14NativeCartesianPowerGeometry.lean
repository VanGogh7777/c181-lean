module

public import C181VenueCommonModel
public import C181Broader.Eq14NativeCartesianRadialGeometry

public section
noncomputable section
open Set MeasureTheory
open scoped Pointwise

namespace C181Broader



theorem eq14_native_power_dimension (d n : ℕ) :
    eq14NativePowerDim d n = (n+1)*d := by
  induction n with
  | zero => simp [eq14NativePowerDim]
  | succ n hn =>
    rw [eq14NativePowerDim, hn, Nat.succ_mul]
    simp only [Nat.add_mul, one_mul]

/-- The original R dilation is unchanged in every factor. -/
theorem eq14_native_power_dilate {d : ℕ} (A : Set (PhysicalSpace d)) (R : ℝ) (n : ℕ) :
    eq14NativePowerBody (R • A) n = R • eq14NativePowerBody A n := by
  induction n with
  | zero => rfl
  | succ n hn =>
    change (eq14NativePairCoordinates (eq14NativePowerDim d n) d) ⁻¹'
      (eq14NativePowerBody (R • A) n ×ˢ (R • A)) =
        R • ((eq14NativePairCoordinates (eq14NativePowerDim d n) d) ⁻¹'
          (eq14NativePowerBody A n ×ˢ A))
    rw [hn, ← eq14_native_pair_dilate]

/-- A fixed positive power of the original convex body is again an
admissible convex body, with no cross-coordinate restriction. -/
theorem eq14_native_power_convex_body {d : ℕ} (A : Set (PhysicalSpace d))
    (ha : IsCompact A) (ca : Convex ℝ A) (ia : (interior A).Nonempty) (n : ℕ) :
    IsCompact (eq14NativePowerBody A n) ∧ Convex ℝ (eq14NativePowerBody A n) ∧
      (interior (eq14NativePowerBody A n)).Nonempty := by
  induction n with
  | zero => exact ⟨ha, ca, ia⟩
  | succ n hn =>
    exact eq14_native_pair_convex_body (eq14NativePowerBody A n) A
      hn.1 ha hn.2.1 ca hn.2.2 ia

end C181Broader
