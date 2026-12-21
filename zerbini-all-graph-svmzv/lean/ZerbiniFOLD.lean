import ZerbiniFOLD.Basic.Graph
import ZerbiniFOLD.Basic.PowerCounting
import ZerbiniFOLD.Basic.Reality
import ZerbiniFOLD.Interfaces.FourierPoisson
import ZerbiniFOLD.Interfaces.HeppMeasure
import ZerbiniFOLD.Interfaces.BrownVZ
import ZerbiniFOLD.Interfaces.Motivic
import ZerbiniFOLD.Propagators.BernoulliSmooth
import ZerbiniFOLD.Propagators.UniversalCusp
import ZerbiniFOLD.Hepp.CollisionL1
import ZerbiniFOLD.Stokes.UnitriangularPrim
import ZerbiniFOLD.Stokes.KZJets
import ZerbiniFOLD.Hereditary.Vandermonde
import ZerbiniFOLD.Hereditary.TightPathForest
import ZerbiniFOLD.Hereditary.PolyMatching
import ZerbiniFOLD.Hereditary.HereditaryTail
import ZerbiniFOLD.Partition.CantorWindow
import ZerbiniFOLD.Partition.BellBijection
import ZerbiniFOLD.Partition.SmallNChecks
import ZerbiniFOLD.Partition.MeasurePartition
import ZerbiniFOLD.Main.SeamLift
import ZerbiniFOLD.Main.StratumApprox
import ZerbiniFOLD.Main.LambdaCancel
import ZerbiniFOLD.Main.MainTheorem
import ZerbiniFOLD.Main.ConnectedMain
import ZerbiniFOLD.Corollaries.WeightBound
import ZerbiniFOLD.Corollaries.MotivicLift
import ZerbiniFOLD.Corollaries.Benchmarks

/-!
# ZerbiniFOLD — Root Library Module

Lean 4 formalization of *Proof of Zerbini's All-Graph Single-Valued Multiple Zeta Value
Conjecture for Genus-One Modular Graph Forms in the Strict Power-Counting Class*
via Finite Orbit-Lattice Decomposition (FOLD).

See `BLUEPRINT.md` and `PROGRESS.md` for architecture, interface boundaries, and phase tracking.
-/
