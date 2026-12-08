module

public import CarlitzIndependence.Algebraic.Ambient
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

/-! # Finite subextensions of `Ω` over `K_∞` are complete

With the spectral norm, `Ω` is a normed space over the complete field `K_∞`, and a
finite-dimensional subspace of a normed space over a complete field is complete
(`isComplete_of_finiteDimensional`). Series values `S_α(R)` for algebraic `α` converge in the
finite subextension `K_∞(α, coefficients)`.
-/

namespace Carlitz

noncomputable section

variable {F : Type*} [Field F]

open scoped Carlitz

attribute [local instance] kInfNormedField ΩnormedField

local instance ΩnormedSpace : NormedSpace (KInf F) (Ω F) := spectralNorm.normedSpace (KInf F) (Ω F)

/-- **A2a.** Every intermediate field of `Ω / K_∞` that is finite over `K_∞` is complete. -/
theorem isComplete_of_finiteDimensional (K : IntermediateField (KInf F) (Ω F))
    [FiniteDimensional (KInf F) K] : IsComplete (K : Set (Ω F)) :=
  Submodule.isComplete_of_finiteDimensional (K.toSubalgebra.toSubmodule)

end

end Carlitz
