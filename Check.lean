import Ternary

#print axioms Ternary.Wall.barrier
#print axioms Ternary.no_threshold
#print axioms Ternary.sharp
#print axioms Ternary.optimal_masks
#print axioms Ternary.lift_bound
#print axioms Ternary.iterate_size
#print axioms Ternary.quantitative
#print axioms Ternary.asymptotic_upper
#print axioms Ternary.Lower.weighted
#print axioms Ternary.lower_bound
#print axioms Ternary.explicit_lower_bound
#print axioms Ternary.appendix_bound
#print axioms Ternary.triangle_sharp
#print axioms Ternary.Chart.Certificate.sound
#print axioms Ternary.six
#print axioms Ternary.seven
#print axioms Ternary.eight
#print axioms Ternary.through_seven
#print axioms Ternary.four_exact
#print axioms Ternary.Chart.recursive_bound
#print axioms Ternary.five_lb
#print axioms Ternary.six_lb
#print axioms Ternary.seven_lb
#print axioms Ternary.eight_lb
#print axioms Ternary.Chart.trial_layers
#print axioms Ternary.Chart.method_ceiling

#print axioms Ternary.five_upper

-- The first implication uses OptimalShape; the others take FourCut.
#print axioms Ternary.shape_to_cut
#print axioms Ternary.cut_five_exact
#print axioms Ternary.through_eight
#print axioms Ternary.cut_to_five
#print axioms Ternary.cut_to_six
#print axioms Ternary.cut_to_seven
#print axioms Ternary.cut_to_eight

-- No external premise in the following declarations.
#print axioms Ternary.optimal_shape
#print axioms Ternary.four_cut
#print axioms Ternary.optimal_four_support
#print axioms Ternary.five_exact
#print axioms Ternary.six_verified
#print axioms Ternary.integral_price6
#print axioms Ternary.seven_verified
#print axioms Ternary.eight_verified
#print axioms Ternary.through_eight_verified
#print axioms Ternary.nine_verified
#print axioms Ternary.ten_verified
#print axioms Ternary.Chart.Cube.vertices
#print axioms Ternary.square_sharp
#print axioms Ternary.appendix_D
#print axioms Ternary.Chart.Relax.certificate_ceiling
#print axioms Ternary.Chart.Relax.projected
#print axioms Ternary.Chart.Relax.Price.sound
#print axioms Ternary.Chart.Relax.Price.test
#print axioms Ternary.Chart.Relax.tower_ceiling
#print axioms Ternary.Chart.Relax.tower_gap
#print axioms Ternary.Chart.Relax.attain

-- Classification, nonlinear layer tests and translated edge flags.
#print axioms Ternary.Label.iso_equivalence
#print axioms Ternary.Label.split_optimal
#print axioms Ternary.Label.recover
#print axioms Ternary.Label.standard_iff
#print axioms Ternary.Label.exhaustive
#print axioms Ternary.Label.separate
#print axioms Ternary.Label.model_valid
#print axioms Ternary.fourteen_classes
#print axioms Ternary.Chart.Step.triangle
#print axioms Ternary.Chart.Step.layer
#print axioms Ternary.step_seven
#print axioms Ternary.step_eight
#print axioms Ternary.step_nine
#print axioms Ternary.step_ten
#print axioms Ternary.step_eleven
#print axioms Ternary.step_twelve
#print axioms Ternary.step_thirteen
#print axioms Ternary.projected_eleven
#print axioms Ternary.projected_twelve
#print axioms Ternary.projected_thirteen
#print axioms Ternary.Chart.Step.witness_counts
#print axioms Ternary.Chart.Step.witness_layers
#print axioms Ternary.Chart.Step.witness_linear
#print axioms Ternary.Chart.Step.witness_endpoint
#print axioms Ternary.Chart.Step.ceiling
#print axioms Ternary.Chart.route_tight
#print axioms Ternary.Chart.Cube.Flag.vertices
#print axioms Ternary.Chart.Cube.flag_diag
#print axioms Ternary.flag_bound
#print axioms Ternary.Chart.Relax.paid_all
#print axioms Ternary.Chart.Relax.profile9
#print axioms Ternary.Chart.Relax.profile10
#print axioms Ternary.Chart.Relax.profile11
#print axioms Ternary.Chart.Relax.exact_nine
#print axioms Ternary.Chart.Relax.exact_ten
#print axioms Ternary.Chart.Relax.exact_eleven
#print axioms Ternary.Chart.Relax.gap_from_nine
#print axioms Ternary.Chart.Relax.flag_separation

example : (∀ i j : Fin 14, Ternary.Label.represent i = Ternary.Label.represent j → i = j) ∧
    (∀ Q : Ternary.Label.Classes, ∃ i : Fin 14, Ternary.Label.represent i = Q) :=
  Ternary.fourteen_classes
example {L : List (Ternary.Box 9)} (h : Ternary.Double L) : 489 ≤ L.length :=
  Ternary.step_nine h
example {d : Nat} {L : List (Ternary.Box d)} (h : Ternary.Double L) :
    147*2^d ≤ 8*(d+14)*L.length := Ternary.flag_bound h

-- Check theorem types as well as the axiom sets.
example : Ternary.FourCut := Ternary.four_cut
example {d : Nat} (hd : 1 ≤ d) (hu : d ≤ 8)
    {L : List (Ternary.Box d)} (h : Ternary.Double L) : 2^d < L.length :=
  Ternary.through_eight_verified hd hu h
example {L : List (Ternary.Box 8)} (h : Ternary.Double L) : 262 ≤ L.length :=
  Ternary.eight_verified h
example {d : Nat} {L : List (Ternary.Box d)} (h : Ternary.Double L) :
    3240*2^d ≤ (179*d+2582)*L.length := Ternary.appendix_D h
example {d : Nat} {L : List (Ternary.Box d)} (h : Ternary.Double L) :
    291*2^d ≤ 16*(d+14)*L.length := Ternary.square_sharp h

-- Worked examples: the sizes describe actual covers.
open Ternary
example : Realized 3 11 := lift_bound three_pairs (j := 2) (by decide)
example : Realized 6 81 :=
  lift_bound (lift_bound three_pairs (j := 2) (by decide)) (j := 3) (by decide)

-- Joint support constraints, marked axes, eleven flag squares and binary support tests.
#print axioms Ternary.Joint.together
#print axioms Ternary.Joint.cap
#print axioms Ternary.Joint.Xi_no_one
#print axioms Ternary.Joint.star
#print axioms Ternary.Joint.both_cost
#print axioms Ternary.Joint.matching_bound
#print axioms Ternary.Joint.matching
#print axioms Ternary.Joint.five_gap
#print axioms Ternary.Joint.sparse_axes
#print axioms Ternary.Joint.seven_two
#print axioms Ternary.Joint.seven_axes
#print axioms Ternary.Joint.two_four
#print axioms Ternary.Joint.eight_cut
#print axioms Ternary.Joint.eight_tight
#print axioms Ternary.Joint.all_axes
#print axioms Ternary.Joint.joint_nine
#print axioms Ternary.Joint.not_previous_witness
#print axioms Ternary.Joint.outside_tower
#print axioms Ternary.Joint.separation_nine
#print axioms Ternary.Joint.marked_row
#print axioms Ternary.Joint.refined_row
#print axioms Ternary.Joint.marked_gain
#print axioms Ternary.Joint.marked_lift
#print axioms Ternary.Joint.marked_nine
#print axioms Ternary.Joint.at_least_54
#print axioms Ternary.Joint.shared_cost
#print axioms Ternary.Joint.shared_limit
#print axioms Ternary.Joint.shared_separation
#print axioms Ternary.Joint.marked_axis
#print axioms Ternary.Joint.heavy_required
#print axioms Ternary.Joint.sparse_threshold
#print axioms Ternary.Joint.joint_model
#print axioms Ternary.Joint.seven_star
#print axioms Ternary.Joint.model_pairs
#print axioms Ternary.Joint.triple_cap
#print axioms Ternary.Joint.pull_off
#print axioms Ternary.Joint.forced_twenty
#print axioms Ternary.Joint.not_joint_model
#print axioms Ternary.Chart.Cube.Gram.vertices
#print axioms Ternary.Chart.Cube.gram_walk
#print axioms Ternary.Joint.seven_spread
#print axioms Ternary.Joint.small_child
#print axioms Ternary.Joint.other_child
#print axioms Ternary.Joint.companion_cap
#print axioms Ternary.Joint.forbidden_triple
#print axioms Ternary.Joint.small_count
#print axioms Ternary.Joint.large_count
#print axioms Ternary.Joint.neighbour_price
#print axioms Ternary.gram_crossover
#print axioms Ternary.gram_bound
#print axioms Ternary.Chart.Relax.gram_separation
#print axioms Ternary.SupportCode.weighted_windows
#print axioms Ternary.SupportCode.code_bound
#print axioms Ternary.SupportCode.strict
#print axioms Ternary.SupportCode.obstruction
#print axioms Ternary.SupportCode.intersecting_strict
#print axioms Ternary.SupportCode.distance_strict
#print axioms Ternary.SupportCode.mixed_bound
#print axioms Ternary.SupportCode.mixed_strict
#print axioms Ternary.SupportCode.large_strict

open Ternary.Joint
example {L : List (Box 9)} {s : Fin 9} (h : Double L) (hp : pattern L s) :
    deg3 L s + 20 ≤ C L 3 := forced_twenty h hp
example {L : List (Box 9)} (h : Double L)
    (ha : C L 0 = 0) (hb : C L 1 = 11) (hc : C L 2 = 0) : 54 ≤ C L 3 :=
  at_least_54 h ha hb hc
example {L : List (Box 9)} (h : Double L) (i : Fin 9) :
    527 ≤ L.length + heavy L i := marked_axis h i
example {L : List (Box 9)} (h : Double L) (hs : ∃ i, heavy L i ≤ 15) :
    512 ≤ L.length := sparse_threshold h hs
example {d : Nat} {L : List (Box d)} (h : Double L) :
    297*2^d ≤ 4*(4*d+57)*L.length := gram_bound h
open Ternary.SupportCode
example {d : Nat} {L : List (Box d)} (h : Double L)
    (hd : ∀ x ∈ (largeCode L).words, x ≠ empty d → 4 ≤ wt x)
    (hm : ∀ b ∈ L, 4 ≤ Lower.pairs b → Minimal (largeCode L) b) :
    2^d < L.length := large_strict h hd hm
