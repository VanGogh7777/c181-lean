module

public import C181VenueCommonModel
public import C181Broader.Cor3NativeWidthSupport
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.Positivity

public section
noncomputable section
open Set Filter MeasureTheory
open scoped Pointwise ENNReal InnerProductSpace Topology

namespace C181Broader



/-- Positive physical dimension gives a genuine probability law on the
unit sphere, with the true ambient Haar normalization. -/
theorem cor3_native_sphere_law_probability {d : ℕ} (hd : 0 < d) :
    IsProbabilityMeasure (cor3NativeSphereLaw d) := by
  let : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  let σ := (volume : Measure (PhysicalSpace d)).toSphere
  have hσ : σ ≠ 0 := Measure.toSphere_ne_zero _
  have hn : σ univ ≠ 0 := fun h => hσ ((Measure.measure_univ_eq_zero (μ:=σ)).mp h)
  exact ⟨by
    change ((σ univ)⁻¹ • σ) univ = 1
    rw [smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel hn (measure_ne_top σ univ)]⟩

/-- The actual spherical restriction of a linear isometry in the
original physical Euclidean coordinates. -/
@[expose] def cor3NativeSphereMap {d : ℕ} (e : PhysicalSpace d ≃ₗᵢ[ℝ] PhysicalSpace d)
    (y : Cor3NativeSphere d) : Cor3NativeSphere d :=
  ⟨e y,by
    rw [Metric.mem_sphere,dist_zero_right,e.norm_map]
    exact (dist_zero_right (y : PhysicalSpace d)).symm.trans y.2⟩

theorem cor3_native_sphere_map_continuous {d : ℕ}
    (e : PhysicalSpace d ≃ₗᵢ[ℝ] PhysicalSpace d) :
    Continuous (cor3NativeSphereMap e) :=
  (e.continuous.comp continuous_subtype_val).subtype_mk _

/-- Radial cones over the spherical preimage are exactly the ambient
linear preimages of radial cones. This is the unmodified true sphere. -/
theorem cor3_native_preimage_sphere_cone {d : ℕ}
    (e : PhysicalSpace d ≃ₗᵢ[ℝ] PhysicalSpace d) (T : Set (Cor3NativeSphere d)) :
    Ioo (0:ℝ) 1 • ((Subtype.val : Cor3NativeSphere d → PhysicalSpace d) ''
      (cor3NativeSphereMap e ⁻¹' T)) =
      e ⁻¹' (Ioo (0:ℝ) 1 • ((Subtype.val : Cor3NativeSphere d → PhysicalSpace d) '' T)) := by
  ext x
  constructor
  · rintro ⟨r,hr,_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨r,hr,_,⟨cor3NativeSphereMap e y,hy,rfl⟩,(e.map_smul r y).symm⟩
  · intro h
    change e x ∈ Ioo (0:ℝ) 1 • ((Subtype.val : Cor3NativeSphere d → PhysicalSpace d) '' T) at h
    obtain ⟨r,hr,_,⟨z,hz,rfl⟩,he⟩ := h
    let y := cor3NativeSphereMap e.symm z
    have hy : cor3NativeSphereMap e y = z := by
      apply Subtype.ext
      exact e.apply_symm_apply (z : PhysicalSpace d)
    have hxe : r • (y : PhysicalSpace d) = x := by
      apply e.injective
      rw [e.map_smul]
      exact (congrArg (fun w : Cor3NativeSphere d => r • (w : PhysicalSpace d)) hy).trans he
    exact ⟨r,hr,_,⟨y,by rw [mem_preimage,hy];exact hz,rfl⟩,hxe⟩

/-- The normalized spherical law is invariant under every physical
linear isometry, by the exact cone formula and true Haar preservation. -/
theorem cor3_native_spherical_law_isometry {d : ℕ}
    (e : PhysicalSpace d ≃ₗᵢ[ℝ] PhysicalSpace d) :
    MeasurePreserving (cor3NativeSphereMap e) (cor3NativeSphereLaw d) (cor3NativeSphereLaw d) := by
  let ν := (volume : Measure (PhysicalSpace d)).toSphere
  have hMe := (cor3_native_sphere_map_continuous e).measurable
  refine ⟨hMe,?_⟩
  ext T hT
  rw [Measure.map_apply hMe hT]
  change ((ν univ)⁻¹ • ν) (cor3NativeSphereMap e ⁻¹' T) = ((ν univ)⁻¹ • ν) T
  rw [smul_apply,smul_apply]
  congr 1
  change (volume : Measure (PhysicalSpace d)).toSphere (cor3NativeSphereMap e ⁻¹' T) =
    (volume : Measure (PhysicalSpace d)).toSphere T
  rw [Measure.toSphere_apply' _ (hMe hT),Measure.toSphere_apply' _ hT,
    cor3_native_preimage_sphere_cone e]
  exact congrArg (fun x : ℝ≥0∞ => (Module.finrank ℝ (PhysicalSpace d):ℝ≥0∞)*x)
    (e.measurePreserving.measure_preimage_emb e.toHomeomorph.measurableEmbedding _)



end C181Broader
