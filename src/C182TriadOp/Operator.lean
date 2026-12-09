module

public import C181VenueCommonModel
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal InnerProductSpace ComplexConjugate
namespace C182TriadOp
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
  [SecondCountableTopology X] [SecondCountableTopology Y]
  {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

def Kernel.flip (K : Kernel X Y) : Kernel Y X where
  amp y x := conj (K.amp x y)
  continuous := Complex.continuous_conj.comp (K.continuous.comp continuous_swap)
  cap := K.cap
  cap_nonneg := K.cap_nonneg
  norm_le y x := by simpa using K.norm_le x y


omit [SecondCountableTopology X] in
theorem Kernel.operator_rep (K : Kernel X Y) (f : H2 μ) :
    ⇑(K.operator μ ν f) =ᵐ[ν] K.form f := MemLp.coeFn_toLp (K.form_memLp (ν := ν) f)

end C182TriadOp
