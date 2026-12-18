import Ternary.Sharp
import Ternary.Bounds
import Ternary.Explicit
import Ternary.Incidence
import Ternary.Barrier
import Ternary.Squares
import Ternary.OptimalSupport
import Ternary.Attain
import Ternary.Tower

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
* `Ternary.seven_verified` through `Ternary.ten_verified`: 141, 262, 488, 914.
* `Ternary.square_sharp`, `Ternary.appendix_D`: stronger uniform lower bounds.
* `Ternary.Chart.Relax.tower_ceiling`, `tower_gap`, `attain`: limits of linear pricing.
-/
