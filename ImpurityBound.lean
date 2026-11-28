/-
Root of the `ImpurityBound` library: a Lean 4 formalization of

  "Bulk Entanglement Bounds Quantum Impurity Entropy from Below".

See `README.md` for the correspondence between the paper and the Lean theorems, and
`ImpurityBound/Core/Setup.lean` for the physical inputs (hypotheses).
-/
-- pure mathematics used by the paper
import ImpurityBound.Analysis.CenteredDifference
import ImpurityBound.Analysis.DirichletTestFunctions
import ImpurityBound.Analysis.DiscreteLaplace
import ImpurityBound.Analysis.LogConvex
import ImpurityBound.Combinatorics.Mednykh
import ImpurityBound.Combinatorics.SurfaceGroupCount
import ImpurityBound.CompactBoson.Theta
import ImpurityBound.Geometry.Assembly
import ImpurityBound.Geometry.Caps
import ImpurityBound.Geometry.Constants
import ImpurityBound.Geometry.Mobius
import ImpurityBound.Hilbert.Diagonal
import ImpurityBound.Hilbert.HilbertSchmidt
import ImpurityBound.Hilbert.MobiusCovariance
import ImpurityBound.Hilbert.Positivity
import ImpurityBound.Orbifold.Singlet
import ImpurityBound.Thermo.Abstract
import ImpurityBound.Thermo.HeatCapacity
-- the physical hypotheses and the theorems of the paper
import ImpurityBound.Core.Setup
import ImpurityBound.Core.VacuumAmplitude
import ImpurityBound.Core.MainBound
import ImpurityBound.Core.LowTemperature
import ImpurityBound.Core.Complements
import ImpurityBound.Core.Discussion
import ImpurityBound.Orbifold.Main
import ImpurityBound.Orbifold.Link
-- consistency of the hypotheses
import ImpurityBound.Model.Trivial
import ImpurityBound.Model.AddImpurity
import ImpurityBound.Model.FreeBoson.Modular
import ImpurityBound.Model.FreeBoson.Hilbert
import ImpurityBound.Model.FreeBoson
