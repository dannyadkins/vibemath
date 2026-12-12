#!/bin/sh
# Run from the bundle root in a checkout with the pinned mathlib dependency.
set -eu
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
lean --version
lake --version
imports=$(awk '/^import Mathlib[.]/ {print $2}' frey_mazur/*.lean frey_mazur/formal/*.lean | sort -u)
lake build $imports
lake env sh -eu <<'RUN'
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build:$LEAN_PATH"
mkdir -p "$build/frey_mazur/formal"
for mod in formal.Nodes formal.Approx formal.Grid formal.Growth formal.Sampling formal.Rim formal.Fractions formal.Windows formal.Overlap formal.Peak PointInput CommonLattice Hyperbolic LatticeRigidity IntermediateRigidity Collision RankGrowth IntegralTate MarkedRigidity Similitudes Gluing UniformCutoff TraceTest TraceCollision TraceWitness TraceBound formal.Orders formal.Transfer formal.Local formal.Descent formal.Flat formal.Dimension formal.Infinitesimal formal.Invariant formal.Glue formal.Chart formal.Quotient formal.Baire formal.Change formal.Galois formal.Fixed formal.Metric formal.Reduction formal.Blocks formal.Coordinates formal.Level formal.Transport formal.Model formal.Outcome formal.Marked formal.Forms formal.Periods formal.Fiber formal.Covering formal.Logarithm formal.Analytic formal.Pairing formal.Union formal.Tables formal.Presentation formal.Constants formal.Charts formal.Quadratic formal.Inverse formal.Taylor formal.Differential formal.Bump formal.Lie formal.Tangent formal.Smooth formal.Shadow formal.Reindex formal.Compact formal.Points formal.Structure formal.Branch formal.Action formal.Origin formal.Rosati formal.Positive formal.Dual formal.Weil formal.Isotropic formal.Poincare formal.Perp formal.KernelForm formal.Diagonal formal.Eighth formal.Polarization formal.Frame formal.Coherence formal.Generated formal.Values formal.Radical formal.Character formal.Perfect formal.GeoFactor formal.Transpose formal.InvariantMap formal.Construction formal.Cross formal.IntegralForm formal.PeriodForm formal.Riemann formal.Hodge formal.Harmony formal.Expression formal.Hermitian formal.Ordering formal.Siegel formal.Velocity formal.ComplexJet formal.Holomorphic formal.Differentiation formal.Translation formal.Universal formal.GraphMap formal.Detection formal.Radicial formal.Subgraph formal.Birational formal.Realization formal.Components formal.ClosedSet formal.Independent formal.Absolute formal.Inherited formal.Rational formal.Orbit formal.Embedded formal.GroundHull formal.Zariski formal.Criterion formal.Reading formal.Continuation formal.Denominator formal.Periodic formal.Meromorphic formal.Coefficients formal.Special formal.Vanish formal.BoundedDim formal.Chow formal.Cube formal.Phase formal.Weight formal.Theta formal.Exponent formal.KernelMatrix formal.Automorphy formal.Multiplier formal.Gauge formal.Adjust formal.ByPeriod formal.Cubical formal.DiscSeries formal.Dyadic formal.Duplication formal.ThirdOrder formal.LiftCoords formal.SquareLaw formal.Constancy formal.Balance formal.Frames formal.EvenSections formal.Addition formal.Ground formal.Kummer formal.Identities
do
  rel=$(printf "%s" "$mod" | tr . /)
  lean -o "$build/frey_mazur/$rel.olean" "frey_mazur/$rel.lean"
  leanchecker -v "frey_mazur.$mod"
  echo "Kernel replay passed for frey_mazur.$mod"
done
RUN
