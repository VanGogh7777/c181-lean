module
public import C181ThirdParty.Ho.BrunnMinkowski
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
public section
noncomputable section
open MeasureTheory Set
open scoped Pointwise
namespace C181Broader

/-- Actual product-space roof BM. This is a transport of Jonathan Ho's
weak BM, not an equality-case or a new proof of the classical inequality. -/
theorem physical_roof_weak_BM {d : ℕ} (K : Fin 3 → Set ((Fin d → ℝ) × ℝ))
    (kc : ∀ i, IsCompact (K i)) (kne : ∀ i, (K i).Nonempty)
    (kadd : K 0 + K 1 ⊆ K 2) (J : Fin 3 → ℝ) (hJ : ∀ i, 0 < J i)
    (mass : ∀ i, (volume (K i)).toReal = J i/2) :
    (J 0)^((d:ℝ)+1)⁻¹ + (J 1)^((d:ℝ)+1)⁻¹ ≤ (J 2)^((d:ℝ)+1)⁻¹ := by
  classical
  let e : (Fin (d+1) → ℝ) ≃ᵐ ((Fin d → ℝ) × ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1) => ℝ) 0).trans MeasurableEquiv.prodComm
  have mp : MeasurePreserving e :=
    Measure.measurePreserving_swap.comp (volume_preserving_piFinSuccAbove (fun _ : Fin (d+1) => ℝ) 0)
  let T (i : Fin 3) := e ⁻¹' K i
  have non i : (T i).Nonempty := (kne i).preimage e.surjective
  have meas i : MeasurableSet (T i) := e.measurable (kc i).measurableSet
  have add (p q : Fin (d+1) → ℝ) : e (p+q) = e p + e q := rfl
  have changeSet : T 0 + T 1 = e ⁻¹' (K 0+K 1) := by
    ext z
    constructor
    · rintro ⟨p,hp,q,hq,rfl⟩
      exact ⟨e p,hp,e q,hq,(add _ _).symm⟩
    · intro hz
      obtain ⟨p,hp,q,hq,eq⟩ := hz
      refine ⟨e.symm p,by simpa only [T,mem_preimage,e.apply_symm_apply] using hp,
        e.symm q,by simpa only [T,mem_preimage,e.apply_symm_apply] using hq,?_⟩
      apply e.injective
      rw [add,e.apply_symm_apply,e.apply_symm_apply]
      exact eq
  have sm : MeasurableSet (T 0+T 1) := by
    rw [changeSet]
    exact e.measurable ((kc 0).add (kc 1)).measurableSet
  let r := ((d:ℝ)+1)⁻¹
  have r0 : 0 ≤ r := by dsimp only [r]; positivity
  have weak := C181ThirdParty.Ho.brunn_minkowski (non 0) (meas 0) (non 1) (meas 1) sm
  have sub : T 0 + T 1 ⊆ T 2 := by
    rw [changeSet]
    exact preimage_mono kadd
  have actual : (volume (K 0))^r+(volume (K 1))^r ≤ (volume (K 2))^r := by
    have h := weak.trans (ENNReal.rpow_le_rpow (measure_mono sub) r0)
    simpa only [T,mp.measure_preimage_emb e.measurableEmbedding] using h
  have realform := ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg r0 (kc 2).measure_ne_top) actual
  rw [ENNReal.toReal_add (ENNReal.rpow_ne_top_of_nonneg r0 (kc 0).measure_ne_top)
    (ENNReal.rpow_ne_top_of_nonneg r0 (kc 1).measure_ne_top)] at realform
  simp only [← ENNReal.toReal_rpow,mass] at realform
  have div (i : Fin 3) : (J i/2)^r = (J i)^r/(2:ℝ)^r :=
    Real.div_rpow (hJ i).le (by norm_num) r
  rw [div 0,div 1,div 2,← add_div] at realform
  exact (div_le_div_iff_of_pos_right (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) _)).mp realform

end C181Broader
