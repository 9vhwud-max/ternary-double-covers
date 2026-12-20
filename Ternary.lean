import Ternary.Sharp
import Ternary.Bounds
import Ternary.Explicit
import Ternary.Incidence
import Ternary.Barrier
import Ternary.Squares
import Ternary.OptimalSupport
import Ternary.Attain
import Ternary.Tower
import Ternary.Fourteen
import Ternary.ProjectedBounds
import Ternary.NineLimit
import Ternary.FlagBound
import Ternary.FiniteCeiling
import Ternary.Separation
import Ternary.MatchFive
import Ternary.JointSlack
import Ternary.AxisPrice
import Ternary.Forbidden
import Ternary.NeighbourPrice
import Ternary.GramBound
import Ternary.SupportMixed
import Ternary.Obstructions

/-!
# Exact double covers by proper ternary boxes

* `Ternary.Wall.barrier`, `Ternary.no_threshold`: an obstruction in every dimension.
* `Ternary.sharp`, `Ternary.optimal_masks`: the cyclic family attains this obstruction.
* `Ternary.lift_bound`, `Ternary.quantitative`, `Ternary.asymptotic_upper`: upper bounds.
* `Ternary.appendix_bound`, `Ternary.triangle_sharp`: triangle bounds in every dimension.
* `Ternary.Chart.Certificate.sound`: arbitrary layer weights and compatibility multipliers.
* `Ternary.four_exact`, `Ternary.through_seven`, `Ternary.seven_lb`, `Ternary.eight_lb`:
  unconditional results for small dimensions.
* `Ternary.Chart.method_ceiling`: the sharp 248 limit of the scalar recursion at b = 133.
* `Ternary.five_upper`: exact check of the published 41-box example.
* `Ternary.four_cut`, `Ternary.optimal_four_support`: kernel-checked classification.
* `Ternary.five_exact`, `Ternary.through_eight_verified`: no external premise.
* `Ternary.fourteen_classes`: explicit bijection between Fin 14 and the quotient of optima.
* `Ternary.step_seven` through `Ternary.step_thirteen`: 141, 262, 489, 916, 1723, 3245, 6109.
* `Ternary.projected_eleven` through `Ternary.projected_thirteen`: 1724, 3261, 6185.
* `Ternary.Chart.Step.witness_endpoint` and `ceiling`: integer obstruction at 489.
* `Ternary.flag_bound`: the leading coefficient 147/8 via products of edge flags.
* `Ternary.square_sharp`, `Ternary.appendix_D`: stronger uniform lower bounds.
* `Ternary.Chart.Relax.tower_ceiling`, `gap_from_nine`, `attain`: limits of linear pricing.
* `Ternary.Chart.Relax.exact_nine`, `exact_ten`, `exact_eleven`: ceilings for the full price system.
* `Ternary.Chart.Relax.flag_separation`: strict gap after rounding from dimension 624.
* `Ternary.Joint.matching`, `five_gap`, `seven_axes`, `two_four`: constraints across coordinate cuts.
* `Ternary.Joint.marked_nine`, `at_least_54`, `shared_separation`: a price beyond the old closure.
* `Ternary.Joint.marked_axis`: length plus high-rank incidence on every axis is at least 527.
* `Ternary.Joint.joint_model`: a residual obstruction for explicit one-step marginal tests.
* `Ternary.Joint.forced_twenty`, `not_joint_model`: the one-step solution violates joint support counts.
* `Ternary.Joint.forbidden_triple`: an obstruction using only one triple of section profiles.
* `Ternary.gram_bound`, `Chart.Relax.gram_separation`: constant 297/16, strict gap from d = 424.
* `Ternary.SupportCode.large_strict`: the strict threshold with a condition only on large supports.
* `Ternary.Active.four_axes`: strict bound with at most four active projections.
* `Ternary.Active.stratified_bound`, `small_components`: a local branching bound and SCC criterion.
* `Ternary.Active.independent_blocks`: arbitrary numbers of small independent parity tables.
* `Ternary.Active.Dispatch.bound`: a bound from the mean collision cost of chosen lines.
* `Ternary.Root.root_bound`: signed tests at every root word.
* `Ternary.Projection.many`, `pair_threshold`: exponential binary signature counts.
* `Ternary.obstructions`: simultaneous requirements for any counterexample.
-/
