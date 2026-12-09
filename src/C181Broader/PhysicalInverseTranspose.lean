module

public import C181VenueCommonModel
public import C181Broader.Eq10AngularCountKernel
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic.Ring
public section
noncomputable section
open scoped InnerProductSpace
namespace C181Broader


theorem physicalInverseTranspose_pair {d : ℕ} (M : PhysicalSpace d ≃L[ℝ] PhysicalSpace d)
    (p x : PhysicalSpace d) : inner ℝ (physicalInverseTranspose M p) (M x)=inner ℝ p x := by
  change inner ℝ ((M.symm : PhysicalSpace d →ₗ[ℝ] PhysicalSpace d).adjoint p) (M x) = _
  rw [LinearMap.adjoint_inner_left]
  change inner ℝ p (M.symm (M x))=inner ℝ p x
  rw [M.symm_apply_apply]

/-- The inverse transpose's physical Haar Jacobian is exactly the reciprocal
of the spatial Jacobian, even for orientation-reversing transformations. -/
theorem physicalInverseTranspose_abs_det {d : ℕ} (M : PhysicalSpace d ≃L[ℝ] PhysicalSpace d) :
    |LinearMap.det (physicalInverseTranspose M : PhysicalSpace d →ₗ[ℝ] PhysicalSpace d)| =
    |LinearMap.det (M : PhysicalSpace d →ₗ[ℝ] PhysicalSpace d)|⁻¹ := by
  classical
  let g : PhysicalSpace d →ₗ[ℝ] PhysicalSpace d := M.symm
  let e := stdOrthonormalBasis ℝ (PhysicalSpace d)
  have adj : g.adjoint.det=g.det := by
    rw [← LinearMap.det_toMatrix e.toBasis g.adjoint,LinearMap.toMatrix_adjoint,
      Matrix.det_conjTranspose,LinearMap.det_toMatrix]
    rfl
  change |g.adjoint.det|=_
  rw [adj]
  change |LinearMap.det (M.toLinearEquiv.symm : PhysicalSpace d →ₗ[ℝ] PhysicalSpace d)|=_
  rw [LinearEquiv.det_coe_symm,abs_inv]

end C181Broader
