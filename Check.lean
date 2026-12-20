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

#print axioms Ternary.Active.carry_formula
#print axioms Ternary.Active.carry_bound
#print axioms Ternary.Active.field_line
#print axioms Ternary.Active.line_carry
#print axioms Ternary.Active.grid_bound
#print axioms Ternary.Active.cube_min
#print axioms Ternary.Active.cube_strict
#print axioms Ternary.Active.two_axes
#print axioms Ternary.Active.three_axes_strict
#print axioms Ternary.Active.four_axes
#print axioms Ternary.Active.routed
#print axioms Ternary.Active.ranked_bound
#print axioms Ternary.Active.cycle_required
#print axioms Ternary.Active.stratified_bound
#print axioms Ternary.Active.three_new
#print axioms Ternary.Active.branching_required
#print axioms Ternary.Active.scc_bound
#print axioms Ternary.Active.small_components
#print axioms Ternary.Active.blocks_bound
#print axioms Ternary.Active.independent_blocks
#print axioms Ternary.Active.dispatch_exists
#print axioms Ternary.Active.odd_unique
#print axioms Ternary.Active.Dispatch.traffic
#print axioms Ternary.Active.Dispatch.second_moment
#print axioms Ternary.Active.Dispatch.bound
#print axioms Ternary.Active.Dispatch.threshold
#print axioms Ternary.Active.Dispatch.collision_required
#print axioms Ternary.Root.signed_cut
#print axioms Ternary.Root.root_bound
#print axioms Ternary.Root.root_strict
#print axioms Ternary.Projection.holder
#print axioms Ternary.Projection.lift_holder
#print axioms Ternary.Projection.local_product
#print axioms Ternary.Projection.product_bound
#print axioms Ternary.Projection.Tilt.bound
#print axioms Ternary.Projection.diversity_four
#print axioms Ternary.Projection.diversity_sixteen
#print axioms Ternary.Projection.diversity
#print axioms Ternary.Projection.many
#print axioms Ternary.Projection.strict_four
#print axioms Ternary.Projection.threshold
#print axioms Ternary.Projection.stars_eq
#print axioms Ternary.Projection.pair_threshold
#print axioms Ternary.obstructions

example {d : Nat} {L : List (Box d)} (h : Double L)
    (hc : ∀ i, Chart.sumI (Active.component L i) ≤ 4) : 2^d ≤ L.length :=
  Active.small_components h hc
example {d : Nat} {L : List (Box d)} (h : Double L) (w : Active.Dispatch L 1)
    (he : w.energy ≤ 9*Active.holes L) : 2^d ≤ L.length :=
  w.threshold h (by decide) (by simpa using he)
example {d : Nat} {L R : List (Box d)} (h : Double L) (hd : 1024 ≤ d)
    (hr : ∀ b ∈ L, ∃ r ∈ R, support b = support r)
    (hs : 20^d * R.length ≤ 23^d) : 2^d < L.length :=
  Projection.pair_threshold h hr hd hs
example {d : Nat} {L : List (Box d)} (h : Double L)
    (hs : L.length < 2^d) : Obstructions L := obstructions h hs

#print axioms Ternary.Active.Refine.ordered
#print axioms Ternary.Active.Refine.same_component
#print axioms Ternary.Active.Refine.voice
#print axioms Ternary.Active.Refine.pressure
#print axioms Ternary.Active.Refine.strain_bound
#print axioms Ternary.Active.Refine.strain_required
#print axioms Ternary.Active.Refine.strain_le_holes
#print axioms Ternary.Active.Refine.exists_strained
#print axioms Ternary.Active.Refine.rivalry
#print axioms Ternary.Active.Refine.slack_bound
#print axioms Ternary.Active.Refine.late_occupied
#print axioms Ternary.Active.Refine.late_bound
#print axioms Ternary.Active.Refine.star_bound
#print axioms Ternary.Active.Refine.exists_pure
#print axioms Ternary.Active.Refine.interior_component
#print axioms Ternary.Active.Refine.core_triangle
#print axioms Ternary.Active.Refine.two_full
#print axioms Ternary.Active.Refine.line_price
#print axioms Ternary.Active.Refine.local_contact
#print axioms Ternary.Active.Refine.weighted_threshold
#print axioms Ternary.Active.Refine.axis_threshold
#print axioms Ternary.Active.Refine.excess
#print axioms Ternary.Active.Refine.joint_count
#print axioms Ternary.Active.Refine.feedback_core
#print axioms Ternary.Active.Refine.two_hubs
#print axioms Ternary.Active.Refine.crossing
#print axioms Ternary.Active.Refine.sparse_threshold
#print axioms Ternary.Active.Refine.seven_components
#print axioms Ternary.Active.Refine.clearing
#print axioms Ternary.Active.Refine.pressure_budget
#print axioms Ternary.Active.Refine.due_min
#print axioms Ternary.Active.Refine.five_balance
#print axioms Ternary.Active.Refine.five_bound
#print axioms Ternary.Active.Refine.ten_eleven
#print axioms Ternary.Active.Refine.singleton_density
#print axioms Ternary.Active.Prices.energy_bound
#print axioms Ternary.Active.Prices.cap
#print axioms Ternary.Active.Prices.threshold
#print axioms Ternary.Active.Prices.local_test
#print axioms Ternary.Active.Prices.crowded
#print axioms Ternary.Active.Modular.even_units
#print axioms Ternary.Active.Modular.odd_dir
#print axioms Ternary.Active.Modular.layer_charge
#print axioms Ternary.Active.Modular.layer_compare
#print axioms Ternary.Active.Modular.volume
#print axioms Ternary.Active.Modular.sound
#print axioms Ternary.Active.Modular.layer
#print axioms Ternary.Active.Modular.restrict
#print axioms Ternary.Active.Modular.slice_price
#print axioms Ternary.Active.Modular.step_bound
#print axioms Ternary.Active.Modular.four
#print axioms Ternary.Active.Modular.five
#print axioms Ternary.Active.Modular.six
#print axioms Ternary.Active.Modular.seven
#print axioms Ternary.Active.Modular.eight
#print axioms Ternary.Active.Modular.blank
#print axioms Ternary.Active.Modular.integer_cut
#print axioms Ternary.Active.Modular.eight_integer
#print axioms Ternary.Active.line_swap
#print axioms Ternary.Active.modular_of_mask
#print axioms Ternary.Active.oddSlice_count
#print axioms Ternary.Active.oddSlice_sizes
#print axioms Ternary.Active.mask_lift
#print axioms Ternary.Active.threshold_mask
#print axioms Ternary.Active.active_lift
#print axioms Ternary.Active.four_marked
#print axioms Ternary.Active.five_marked
#print axioms Ternary.Active.six_marked
#print axioms Ternary.Active.seven_marked
#print axioms Ternary.Active.seven_active_strict
#print axioms Ternary.Active.eight_marked_integer
#print axioms Ternary.Active.mixed_mask
#print axioms Ternary.Active.eight_mixed
#print axioms Ternary.Active.nine_eight
#print axioms Ternary.Active.ten_eight
#print axioms Ternary.Active.parts
#print axioms Ternary.Active.repaired
#print axioms Ternary.Active.repair_bound
#print axioms Ternary.Active.nine_repair
#print axioms Ternary.Active.nine_complex
#print axioms Ternary.Active.inactive_iff
#print axioms Ternary.Active.active_floor
#print axioms Ternary.Active.feedback
#print axioms Ternary.Active.nine_feedback

example {d : Nat} {L : List (Box d)} (h : Double L) (hw : Active.Refine.Five L) :
    10*2^d ≤ 11*L.length := Active.Refine.ten_eleven h hw
example {d : Nat} {L : List (Box d)} (h : Double L) (hw : Active.Refine.Five L)
    (hu : ∀ i, Chart.sumI (Active.component L i) = 5 → Active.Refine.hubsAt L i ≤ 2) :
    2^d ≤ L.length := Active.Refine.two_hubs h hw hu
example {d : Nat} {L : List (Box d)} (h : Double L) (hs : L.length < 2^d) :
    Active.Feedback L := Active.feedback h hs
example {L : List (Box 8)} (h : Active.Modular L) : 248 ≤ L.length :=
  Active.Modular.eight_integer h
example {L : List (Box 9)} (h : Double L) (i : Fin 9) (R : List (Box 8))
    (hr : Active.Repairs L i R) : 517 ≤ L.length + R.length := Active.nine_repair h hr
example {L : List (Box 10)} (h : Double L) (hs : Active.activeCount L ≤ 8) :
    1024 ≤ L.length :=
  Active.ten_eight h (Active.activeMask L) hs (fun i => (Active.inactive_iff L i).mp)

#print axioms Ternary.Active.Refine.contested
#print axioms Ternary.Active.Refine.bridge_numeric
#print axioms Ternary.Active.Refine.bridge_line
#print axioms Ternary.Active.Refine.bridge_bound
#print axioms Ternary.Active.Refine.joint_bound
#print axioms Ternary.Active.Refine.pure_cluster
#print axioms Ternary.Active.Refine.funded
#print axioms Ternary.Active.Refine.deep_numeric
#print axioms Ternary.Active.Refine.early_star
#print axioms Ternary.Active.Refine.early_letter
#print axioms Ternary.Active.Refine.deep_bound
#print axioms Ternary.Active.Refine.exists_deep
#print axioms Ternary.Active.Refine.two_reciprocal
#print axioms Ternary.Active.Refine.fixed_outside
#print axioms Ternary.Active.Refine.point_lower
#print axioms Ternary.Active.Refine.isolate
#print axioms Ternary.Active.Refine.along_closed
#print axioms Ternary.Active.Refine.island_bridge
#print axioms Ternary.Active.Refine.six_together
#print axioms Ternary.Active.Refine.few_in_island
#print axioms Ternary.Active.Refine.focus_five
#print axioms Ternary.Active.Refine.collect
#print axioms Ternary.Active.Refine.flow
#print axioms Ternary.Active.Refine.debit
#print axioms Ternary.Active.Refine.moment
#print axioms Ternary.Active.Refine.size_of_block
#print axioms Ternary.Active.Refine.exact_budget
#print axioms Ternary.Active.Refine.integral_bound
#print axioms Ternary.Active.Refine.integral_scc
#print axioms Ternary.Active.Refine.six_components
#print axioms Ternary.Active.Refine.five_defect
#print axioms Ternary.Active.Refine.tuned
#print axioms Ternary.Active.Refine.improvement
#print axioms Ternary.Active.Refine.Corner.twins
#print axioms Ternary.Active.Refine.Corner.mixed
#print axioms Ternary.Active.Refine.Corner.square
#print axioms Ternary.Active.Refine.Corner.blank_column
#print axioms Ternary.Active.Refine.Corner.hidden_axis
#print axioms Ternary.Active.Refine.Corner.light_table
#print axioms Ternary.Active.Wheel.exact_two
#print axioms Ternary.Active.Wheel.size
#print axioms Ternary.Active.Wheel.bit
#print axioms Ternary.Active.Wheel.hits
#print axioms Ternary.Active.Wheel.arrows
#print axioms Ternary.Active.Wheel.paths
#print axioms Ternary.Active.Wheel.block
#print axioms Ternary.Active.Wheel.five
#print axioms Ternary.Active.Wheel.service
#print axioms Ternary.Active.Wheel.pure_line
#print axioms Ternary.Active.Wheel.aligned_line
#print axioms Ternary.Active.Wheel.intense_line
#print axioms Ternary.Active.Wheel.cluster_line
#print axioms Ternary.Active.Wheel.coexist
#print axioms Ternary.Active.Wheel.early
#print axioms Ternary.Active.Wheel.wheel_deep
#print axioms Ternary.Active.Wheel.deep_aligned
#print axioms Ternary.Active.deep_required
#print axioms Ternary.Active.concentration

open Active.Refine

example {d : Nat} {L : List (Box d)} (h : Double L) (hs : L.length < 2^d) :
    Active.Concentration L := Active.concentration h hs
example {d : Nat} {L : List (Box d)} (h : Double L) (w : Five L) (hs : L.length < 2^d) :
    ∃ c i, pure L i c ∧ cluster L c i := pure_cluster h w hs
example {d : Nat} {L : List (Box d)} (h : Double L) (w : Five L) :
    6*(2^d * (2^d-L.length)) ≤ deepCount L := Active.deep_required h w
example {d : Nat} {L : List (Box d)} (h : Double L)
    (w : ∀ i, Chart.sumI (Active.component L i) ≤ 6) :
    14*2^d ≤ 17*L.length := six_components h w
example : Double Active.Wheel.cover ∧ (∀ i : Fin 5,
    deep Active.Wheel.cover i (Active.Wheel.atCut i none) ∧
    aligned Active.Wheel.cover i (Active.Wheel.atCut i none)) := Active.Wheel.deep_aligned

-- One chosen line per hole; actual box intersections in the same core.
#print axioms Ternary.Active.Refine.five_participants
#print axioms Ternary.Active.Refine.island_size
#print axioms Ternary.Active.Refine.island_range
#print axioms Ternary.Active.Refine.SmallGrid.five_not_tight
#print axioms Ternary.Active.Refine.Foot.core_size
#print axioms Ternary.Active.Refine.Foot.closed_size
#print axioms Ternary.Active.Refine.Foot.grid_capacity
#print axioms Ternary.Active.Refine.Foot.Grid.pair_limit
#print axioms Ternary.Active.Refine.Foot.many_directions
#print axioms Ternary.Active.Refine.Foot.prune
#print axioms Ternary.Active.Refine.Foot.deletion
#print axioms Ternary.Active.Refine.Foot.core_law
#print axioms Ternary.Active.Refine.Foot.paired
#print axioms Ternary.Active.Refine.Foot.bulk
#print axioms Ternary.Active.Refine.Foot.mass_drop
#print axioms Ternary.Active.Refine.Foot.tight
#print axioms Ternary.Active.Refine.Foot.degree_bound
#print axioms Ternary.Active.Refine.Foot.all_triangles
#print axioms Ternary.Active.Refine.Foot.merge
#print axioms Ternary.Active.Refine.Foot.chord
#print axioms Ternary.Active.Refine.Foot.edge_bound
#print axioms Ternary.Active.Refine.Foot.weight_eq
#print axioms Ternary.Active.Refine.Foot.fibre
#print axioms Ternary.Active.Refine.Foot.two_ends
#print axioms Ternary.Active.Refine.Foot.dense
#print axioms Ternary.Active.Refine.Foot.six_area
#print axioms Ternary.Active.Refine.Foot.packing
#print axioms Ternary.Active.Refine.Foot.compress
#print axioms Ternary.Active.Refine.Foot.reduce
#print axioms Ternary.Active.Refine.Foot.six_core
#print axioms Ternary.Active.Refine.Foot.distinct
#print axioms Ternary.Active.Refine.Foot.finite_five
#print axioms Ternary.Active.Refine.Foot.pair_volume
#print axioms Ternary.Active.Refine.Foot.pair_cap
#print axioms Ternary.Active.Refine.Foot.sum_cap
#print axioms Ternary.Active.Refine.Foot.separates
#print axioms Ternary.Active.Refine.Foot.paid
#print axioms Ternary.Active.Refine.Foot.pair_budget
#print axioms Ternary.Active.Refine.Foot.alphabet
#print axioms Ternary.Active.Refine.Foot.screen_iff
#print axioms Ternary.Active.Refine.Foot.search_five
#print axioms Ternary.Active.Refine.Foot.by_exclusion
#print axioms Ternary.Active.Refine.PlaneCut.block
#print axioms Ternary.Active.Refine.PlaneCut.aligned_pair
#print axioms Ternary.Active.Refine.PlaneCut.Skew.mass
#print axioms Ternary.Active.Refine.PlaneCut.named
#print axioms Ternary.Active.Refine.PlaneCut.classify
#print axioms Ternary.Active.Refine.PlaneCut.island_witness
#print axioms Ternary.FiberPair.class4
#print axioms Ternary.FiberPair.no444
#print axioms Ternary.FiberPair.noFourFives
#print axioms Ternary.FiberPair.noEleven
#print axioms Ternary.FiberPair.high
#print axioms Ternary.FiberPair.atMostTen
#print axioms Ternary.FiberPair.five
#print axioms Ternary.FiberPair.upToFive
#print axioms Ternary.FiberPair.supportBound
#print axioms Ternary.FiberPair.sharp
#print axioms Ternary.FiberPair.Example.Matching.checkPoint
#print axioms Ternary.FiberPair.Example.Matching.checkLine
#print axioms Ternary.FiberPair.Example.Matching.perfect
example {d : Nat} {L : List (Box d)} (h : Double L) (w : Five L) (s : L.length < 2^d) :
    ∃ B E, B.Nodup ∧ (∀ b ∈ B, b ∈ Foot.types) ∧ 8 ≤ B.length ∧ B.length ≤ 135 ∧
      Foot.screen B E = true := Foot.search_five h w s
example {I : FiberPair.Ax} {L : FiberPair.Fam} (h : FiberPair.Valid I L) (hd : I.Nodup)
    (he : I.length = 5) : L.length ≤ 10 ∧ FiberPair.supportLines I L ≤ FiberPair.supportSize I L :=
  ⟨FiberPair.atMostTen h hd he, FiberPair.supportBound h hd (by omega) (by omega)⟩

#print axioms Ternary.Active.Refine.Foot.Extra.project
#print axioms Ternary.Active.Refine.Foot.Extra.merge_empty
#print axioms Ternary.Active.Refine.Foot.Extra.grid_capacity
#print axioms Ternary.Active.Refine.Foot.Extra.core_size
#print axioms Ternary.Active.Refine.Foot.Extra.closed_size
#print axioms Ternary.Active.Refine.Foot.Partner.cost
#print axioms Ternary.Active.Refine.Foot.Partner.row
#print axioms Ternary.Active.Refine.Foot.score_lower
#print axioms Ternary.Active.Refine.Foot.eight_cap
#print axioms Ternary.Active.Refine.Foot.nine
#print axioms Ternary.Active.Refine.Foot.in_line
#print axioms Ternary.Active.Refine.Foot.carrier_sum
#print axioms Ternary.Active.Refine.Foot.TightLine.three
#print axioms Ternary.Active.Refine.Foot.TightLine.sides
#print axioms Ternary.Active.Refine.Foot.same_axis
#print axioms Ternary.Active.Refine.Foot.same_hole
#print axioms Ternary.Active.Refine.Foot.same_transverse
#print axioms Ternary.Active.Refine.Foot.triple_cap
#print axioms Ternary.Active.Refine.Foot.pressure
#print axioms Ternary.Active.Refine.Foot.many_rich
#print axioms Ternary.Active.Refine.Foot.contact
#print axioms Ternary.Active.Refine.Foot.rigid
#print axioms Ternary.Active.Refine.Foot.six_rigid
#print axioms Ternary.Active.Refine.Foot.retain
#print axioms Ternary.Active.Refine.Foot.pressure_gain
#print axioms Ternary.Active.Refine.Foot.global_gain
#print axioms Ternary.Active.Refine.Foot.load_ok
#print axioms Ternary.Active.Refine.Foot.credit_bound
#print axioms Ternary.Active.Refine.Foot.eligible
#print axioms Ternary.Active.Refine.Foot.catalogue
#print axioms Ternary.Active.Refine.Foot.weighted_count
#print axioms Ternary.Active.Refine.Foot.scarcity_free
#print axioms Ternary.Active.Refine.Foot.scarcity
#print axioms Ternary.Active.Refine.Foot.few_triples
#print axioms Ternary.Active.Refine.Foot.range_iff
#print axioms Ternary.Active.Refine.Foot.reduced_range
#print axioms Ternary.Active.Refine.Foot.screen_not_empty
#print axioms Ternary.Active.Refine.Foot.Mixed.count_eq
#print axioms Ternary.Active.Refine.Foot.Mixed.zero_or_two
#print axioms Ternary.Active.Refine.Foot.Mixed.totals
#print axioms Ternary.Active.Refine.Foot.Mixed.areaE
#print axioms Ternary.Active.Refine.Foot.Mixed.trianglesU
#print axioms Ternary.Active.Refine.Foot.Mixed.deficit
#print axioms Ternary.Active.Refine.Foot.Mixed.trial
#print axioms Ternary.Active.Refine.Foot.Mixed.accepted
#print axioms Ternary.Active.Refine.Foot.Mixed.still_accepted
#print axioms Ternary.Active.Refine.Foot.Mixed.profile
#print axioms Ternary.Active.Refine.Foot.Mixed.exactMask
#print axioms Ternary.Active.Refine.Foot.Mixed.directions
#print axioms Ternary.Active.Refine.Foot.Mixed.ordinary_count
#print axioms Ternary.Active.Refine.Foot.Mixed.noBudget
#print axioms Ternary.Active.Refine.Foot.Mixed.exactField
#print axioms Ternary.Active.Refine.Foot.Mixed.noLift
#print axioms Ternary.Active.Refine.Foot.Mixed.forcedU
#print axioms Ternary.Active.Refine.Foot.Mixed.noSubmask
#print axioms Ternary.Active.Refine.Foot.Mixed.noTrimmed
#print axioms Ternary.Active.Refine.PartnerLate.ordinary
#print axioms Ternary.Active.Refine.PartnerLate.margin_island
#print axioms Ternary.Active.Refine.PartnerLate.locate
#print axioms Ternary.Active.Refine.PartnerLate.Budget.bound
#print axioms Ternary.Active.Refine.PartnerLate.strict_island
example {d : Nat} {L : List (Box d)} (h : Double L) (w : Five L)
    (C : List (List (Box d))) (full : ∀ T, Foot.Eligible L T → T ∈ C) :
    192*2^d ≤ C.length + 192*L.length :=
  Foot.scarcity h (fun i => Nat.le_trans (w i) (by decide)) C full

example : Foot.rangeScreen Foot.Mixed.B Foot.Mixed.E = true := Foot.Mixed.still_accepted

#print axioms Ternary.Active.Refine.Foot.Mixed.completion_double
#print axioms Ternary.Active.Refine.Foot.Mixed.completion_star
#print axioms Ternary.Active.Refine.Foot.Mixed.completion_field
#print axioms Ternary.Active.Refine.Foot.Mixed.realDouble
#print axioms Ternary.Active.Refine.Foot.Mixed.realStar
#print axioms Ternary.Active.Refine.Foot.Mixed.realField
#print axioms Ternary.Active.Refine.Foot.Mixed.realFive
#print axioms Ternary.Active.Refine.Foot.Mixed.realSize
#print axioms Ternary.Active.Refine.Foot.Mixed.rankFive
#print axioms Ternary.Active.Refine.Foot.Mixed.pocketTwo
#print axioms Ternary.Active.Refine.Foot.Mixed.pocketStar
#print axioms Ternary.Active.Refine.Foot.Mixed.mainCounts
#print axioms Ternary.Active.Refine.Foot.Mixed.mainDeficit
#print axioms Ternary.Active.Refine.Foot.Mixed.pocket_closed
#print axioms Ternary.Active.Refine.Foot.Mixed.main_closed
#print axioms Ternary.Active.Refine.Foot.Mixed.noIsland
#print axioms Ternary.Active.Refine.Foot.Mixed.realLine
#print axioms Ternary.Active.Refine.Foot.Mixed.realRank
#print axioms Ternary.Active.Refine.Foot.Mixed.realStrict
#print axioms Ternary.Active.Refine.Foot.Mixed.region_closed
#print axioms Ternary.Active.Refine.Foot.Mixed.region_cost
#print axioms Ternary.Active.Refine.Foot.Mixed.realIsland
#print axioms Ternary.Active.Refine.Foot.Mixed.realCore
example : Double Foot.Mixed.realCover ∧ Five Foot.Mixed.realCover ∧
    Foot.Mixed.realCover.length = 183 :=
  ⟨Foot.Mixed.realDouble, Foot.Mixed.realFive, Foot.Mixed.realSize⟩

#print axioms Ternary.Active.Refine.Foot.breadth_upper
#print axioms Ternary.Active.Refine.Cascade.pay
#print axioms Ternary.Active.Refine.Cascade.h_outside
#print axioms Ternary.Active.Refine.Cascade.h_star
#print axioms Ternary.Active.Refine.Cascade.Y_eq
#print axioms Ternary.Active.Refine.Cascade.outside_odd
#print axioms Ternary.Active.Refine.Cascade.complement
#print axioms Ternary.Active.Refine.Cascade.starred
#print axioms Ternary.Active.Refine.Cascade.Setup.of_sink
#print axioms Ternary.Active.Refine.Cascade.pick
#print axioms Ternary.Active.Refine.Cascade.marked
#print axioms Ternary.Active.Refine.Cascade.bound_box
#print axioms Ternary.Active.Refine.Cascade.transfer
#print axioms Ternary.Active.Refine.Cascade.combine_paid
#print axioms Ternary.Active.Refine.Cascade.combine
#print axioms Ternary.Active.Refine.Cascade.layer_second
#print axioms Ternary.Active.Refine.Cascade.second
#print axioms Ternary.Active.Refine.Cascade.all_words
#print axioms Ternary.Active.Refine.Cascade.on_box
#print axioms Ternary.Active.Refine.Cascade.layers
#print axioms Ternary.Active.Refine.Cascade.tariff
#print axioms Ternary.Active.Refine.Cascade.ceiling
#print axioms Ternary.Active.Refine.Cascade.value
#print axioms Ternary.Active.Refine.Cascade.box_cap
#print axioms Ternary.Active.Refine.Cascade.budget
#print axioms Ternary.Active.Refine.Cascade.pooled
#print axioms Ternary.Active.Refine.Cascade.stability
#print axioms Ternary.Active.Refine.Cascade.ratio
#print axioms Ternary.Active.Refine.Cascade.strict
#print axioms Ternary.Active.Refine.Cascade.sink_five
#print axioms Ternary.Active.Refine.Cascade.costly
#print axioms Ternary.Active.Refine.Cascade.partition
#print axioms Ternary.Active.Refine.Cascade.compensation
#print axioms Ternary.Active.Refine.Cascade.exit_arrow
#print axioms Ternary.Active.Refine.Cascade.repair_bound
#print axioms Ternary.Active.Refine.Cascade.two_sides
#print axioms Ternary.Active.Refine.Cascade.many_exits
#print axioms Ternary.Active.Refine.Foot.Offset.split_pair
#print axioms Ternary.Active.Refine.Foot.Offset.cross_pair
#print axioms Ternary.Active.Refine.Foot.Offset.tight_line
#print axioms Ternary.Active.Refine.Foot.Offset.canonical
#print axioms Ternary.Active.Refine.Foot.Offset.three_list
#print axioms Ternary.Active.Refine.Foot.Offset.width_bound
#print axioms Ternary.Active.Refine.Foot.Offset.rate_bound
#print axioms Ternary.Active.Refine.Foot.Offset.invoice
#print axioms Ternary.Active.Refine.Foot.Offset.billed_line
#print axioms Ternary.Active.Refine.Foot.Offset.idle_charge
#print axioms Ternary.Active.Refine.Foot.Offset.reserve_bill
#print axioms Ternary.Active.Refine.Foot.Offset.split_bill
#print axioms Ternary.Active.Refine.Foot.Offset.compensation
#print axioms Ternary.Active.Refine.Foot.Offset.tagged_cap
#print axioms Ternary.Active.Refine.Foot.Offset.cap
#print axioms Ternary.Active.Refine.Foot.Offset.catalogue
#print axioms Ternary.Active.Refine.Foot.Offset.priced
#print axioms Ternary.Active.Refine.Foot.Offset.scarcity
#print axioms Ternary.Active.Refine.Foot.Offset.compulsory
#print axioms Ternary.Active.Refine.Foot.Offset.strict_priced
#print axioms Ternary.Active.Refine.Foot.Offset.strict_scarcity
#print axioms Ternary.Active.Refine.Foot.Offset.cheap
#print axioms Ternary.Active.Refine.Foot.Offset.few
#print axioms Ternary.Active.Refine.Foot.Offset.marks
#print axioms Ternary.Active.Refine.Foot.Offset.marked_line
#print axioms Ternary.Active.Refine.Foot.Offset.receipt
#print axioms Ternary.Active.Refine.Foot.Offset.sum_extra
#print axioms Ternary.Active.Refine.Foot.Offset.all_marks
#print axioms Ternary.Active.Refine.Foot.Offset.fee_min
#print axioms Ternary.Active.Refine.Foot.Offset.marked_price
#print axioms Ternary.Active.Refine.Foot.Offset.marked_scarcity
#print axioms Ternary.Active.Refine.Foot.Offset.marked_cheap
#print axioms Ternary.Active.Refine.Foot.Offset.marked_few
#print axioms Ternary.Active.Refine.Foot.Offset.thin_total
#print axioms Ternary.Active.Refine.Foot.Offset.needy_bin
#print axioms Ternary.Active.Refine.Foot.Offset.needy_mem
#print axioms Ternary.Active.Refine.Foot.Offset.needy_iff
#print axioms Ternary.Active.Refine.Foot.Offset.needy_closed
#print axioms Ternary.Active.Refine.Foot.Offset.needy_rest
#print axioms Ternary.Active.Refine.Foot.Offset.closed_bill
#print axioms Ternary.Active.Refine.Foot.Offset.cut_cap
#print axioms Ternary.Active.Refine.Foot.Offset.cut_ledger
#print axioms Ternary.Active.Refine.Foot.Offset.local_marks
#print axioms Ternary.Active.Refine.Foot.Offset.local_clearing
#print axioms Ternary.Active.Refine.Foot.Offset.clearing
#print axioms Ternary.Active.Refine.Foot.Offset.clearing_price
#print axioms Ternary.Active.Refine.Foot.Offset.clearing_scarcity
#print axioms Ternary.Active.Refine.Foot.Offset.clearing_few

#print axioms Ternary.Active.Refine.Cascade.pay_local
#print axioms Ternary.Active.Refine.Cascade.local_of_width
#print axioms Ternary.Active.Refine.Cascade.local_of_peers
#print axioms Ternary.Active.Refine.Cascade.Setup.of_quiet
#print axioms Ternary.Active.Refine.Foot.Offset.pure_budget
#print axioms Ternary.Active.Refine.Foot.Offset.strengthened
#print axioms Ternary.Active.Refine.Foot.Offset.five_floor

#print axioms Ternary.Active.Refine.Cascade.terminal

#print axioms Ternary.Active.Refine.Cascade.locate
#print axioms Ternary.Active.Refine.Cascade.preserve
#print axioms Ternary.Active.Refine.Cascade.together
#print axioms Ternary.Active.Refine.Cascade.sink_guard
#print axioms Ternary.Active.Refine.Cascade.pick_guard
#print axioms Ternary.Active.Refine.Cascade.bound_size
#print axioms Ternary.Active.Refine.Cascade.Block.width
#print axioms Ternary.Active.Refine.Cascade.Block.chosen_sum
#print axioms Ternary.Active.Refine.Cascade.Block.chosen_pair
#print axioms Ternary.Active.Refine.Cascade.Block.together_price
#print axioms Ternary.Active.Refine.Cascade.Block.residual_price
#print axioms Ternary.Active.Refine.Cascade.Block.idle_price
#print axioms Ternary.Active.Refine.Cascade.Block.small_price
#print axioms Ternary.Active.Refine.Cascade.Block.main_price
#print axioms Ternary.Active.Refine.Cascade.Block.sig_le
#print axioms Ternary.Active.Refine.Cascade.Block.sig_off
#print axioms Ternary.Active.Refine.Cascade.Block.sig_move
#print axioms Ternary.Active.Refine.Cascade.Block.away_eq
#print axioms Ternary.Active.Refine.Cascade.Block.away_move
#print axioms Ternary.Active.Refine.Cascade.Block.away_off
#print axioms Ternary.Active.Refine.Cascade.Block.states
#print axioms Ternary.Active.Refine.Cascade.Block.pair_rate
#print axioms Ternary.Active.Refine.Cascade.Block.pivotal
#print axioms Ternary.Active.Refine.Cascade.Block.volumes
#print axioms Ternary.Active.Refine.Cascade.Block.five_of
#print axioms Ternary.Active.Refine.Cascade.Block.pivot_bound
#print axioms Ternary.Active.Refine.Cascade.Block.separated
#print axioms Ternary.Active.Refine.Cascade.Block.all_fives
#print axioms Ternary.Active.Refine.Cascade.Block.of_fields
#print axioms Ternary.Active.Refine.Cascade.Block.independent_blocks
#print axioms Ternary.Active.Refine.Cascade.Block.seven_price
#print axioms Ternary.Active.Refine.Cascade.Block.solo_price
#print axioms Ternary.Active.Refine.Cascade.Block.flexible
#print axioms Ternary.Active.Refine.Cascade.Block.seven_parts
#print axioms Ternary.Active.Refine.Cascade.Outer.first_other
#print axioms Ternary.Active.Refine.Cascade.Outer.active_along
#print axioms Ternary.Active.Refine.Cascade.Outer.pair_weight
#print axioms Ternary.Active.Refine.Cascade.Outer.pair_budget
#print axioms Ternary.Active.Refine.Cascade.Outer.crossing
#print axioms Ternary.Active.Refine.Cascade.Outer.joint
#print axioms Ternary.Active.Refine.Cascade.Outer.cross_mod
#print axioms Ternary.Active.Refine.Cascade.Outer.cross_row
#print axioms Ternary.Active.Refine.Cascade.Outer.cross_unique
#print axioms Ternary.Active.Refine.Cascade.Outer.cross_high
#print axioms Ternary.Active.Refine.Foot.Offset.absent_charge
#print axioms Ternary.Active.Refine.Foot.Offset.heavy_charge
#print axioms Ternary.Active.Refine.Foot.Offset.fiber_ratio
#print axioms Ternary.Active.Refine.Foot.Offset.witness
#print axioms Ternary.Active.Refine.Foot.Offset.witness_count
#print axioms Ternary.Active.Refine.Cascade.Four.tariff
#print axioms Ternary.Active.Refine.Cascade.Four.ceiling
#print axioms Ternary.Active.Refine.Cascade.Four.value
#print axioms Ternary.Active.Refine.Cascade.Four.box_cap
#print axioms Ternary.Active.Refine.Cascade.Four.budget
#print axioms Ternary.Active.Refine.Cascade.Four.pooled
#print axioms Ternary.Active.Refine.Cascade.Four.tariff_balance
#print axioms Ternary.Active.Refine.Cascade.Four.covered
#print axioms Ternary.Active.Refine.Cascade.Four.sink_four
#print axioms Ternary.Active.Refine.Foot.Offset.Saturated.shift
#print axioms Ternary.Active.Refine.Foot.Offset.Saturated.impossible
#print axioms Ternary.Active.Refine.Foot.Offset.empty_fiber
#print axioms Ternary.Active.Refine.Foot.Offset.through
#print axioms Ternary.Active.Refine.Foot.Offset.joined
#print axioms Ternary.Active.Refine.Foot.Offset.no_square
#print axioms Ternary.Active.Refine.Foot.Offset.fold_side
#print axioms Ternary.Active.Refine.Foot.Offset.Saturated.twice
#print axioms Ternary.Active.Refine.Foot.Offset.Saturated.grow
#print axioms Ternary.Active.Refine.Foot.Offset.Saturated.other
#print axioms Ternary.Active.Refine.Foot.Offset.Saturated.low
#print axioms Ternary.Active.Refine.Foot.Offset.Saturated.two_off
#print axioms Ternary.Active.Refine.Cascade.Outer.local_four
#print axioms Ternary.Active.Refine.Cascade.whole_cost
#print axioms Ternary.Active.Refine.Cascade.inside_bound
#print axioms Ternary.Active.Refine.Cascade.joint_mask
#print axioms Ternary.Active.Refine.Cascade.joint_sink
#print axioms Ternary.Active.Refine.Cascade.joint_five
#print axioms Ternary.Active.Refine.Cascade.joint_six
#print axioms Ternary.Active.Refine.Cascade.seven_cost
#print axioms Ternary.Active.Refine.Cascade.joint_seven
#print axioms Ternary.Active.Refine.Cascade.key_sub
#print axioms Ternary.Active.Refine.Cascade.key_fixed
#print axioms Ternary.Active.Refine.Cascade.mixed_iff
#print axioms Ternary.Active.Refine.Cascade.joint_mixed
#print axioms Ternary.Active.Refine.Cascade.mixed_majority
#print axioms Ternary.Active.Refine.Cascade.mixed_sink
#print axioms Ternary.Active.Refine.Cascade.taxed_five
#print axioms Ternary.Active.Refine.Cascade.taxed_six
#print axioms Ternary.Active.Refine.Cascade.taxed_seven
#print axioms Ternary.Active.Refine.Cascade.mixed_six
#print axioms Ternary.Active.Refine.Cascade.mixed_seven
#print axioms Ternary.Active.Refine.Cascade.local_mask
#print axioms Ternary.Active.Refine.Cascade.local_five
#print axioms Ternary.Active.Refine.Cascade.Outer.four_line
#print axioms Ternary.Active.Refine.Cascade.Outer.tax_free
#print axioms Ternary.Active.Refine.Cascade.Outer.tied_bonus
#print axioms Ternary.Active.Refine.Cascade.Outer.heavy_bonus
#print axioms Ternary.Active.Refine.Cascade.Outer.idle_bonus
#print axioms Ternary.Active.Refine.Cascade.Outer.four_balance
#print axioms Ternary.Active.Refine.Cascade.Outer.four
#print axioms Ternary.Active.Refine.Cascade.Outer.settle
#print axioms Ternary.Active.Refine.Cascade.Outer.first_bound_of
#print axioms Ternary.Active.Refine.Cascade.Outer.first_bound
#print axioms Ternary.Active.Refine.Cascade.Outer.dirty_heavy
#print axioms Ternary.Active.Refine.Cascade.Outer.dirty_cap
#print axioms Ternary.Active.Refine.Cascade.Outer.dirty
#print axioms Ternary.Active.Refine.Cascade.Outer.five_tied
#print axioms Ternary.Active.Refine.Cascade.Outer.forced
#print axioms Ternary.Active.Refine.Cascade.Outer.tax_bound
#print axioms Ternary.Active.Refine.Cascade.Outer.five
#print axioms Ternary.Active.Refine.Cascade.Outer.moved
#print axioms Ternary.Active.Refine.Cascade.Outer.here
#print axioms Ternary.Active.Refine.Cascade.Outer.at_hole
#print axioms Ternary.Active.Refine.Cascade.Outer.band_of
#print axioms Ternary.Active.Refine.Cascade.Outer.bounds
#print axioms Ternary.Active.Refine.Cascade.Outer.some_live
#print axioms Ternary.Active.Refine.Cascade.Outer.live_hole
#print axioms Ternary.Active.Refine.Cascade.Outer.only_one
#print axioms Ternary.Active.Refine.Cascade.Outer.remit
#print axioms Ternary.Active.Refine.Cascade.Outer.balance
#print axioms Ternary.Active.Refine.Cascade.Outer.off_holes
#print axioms Ternary.Active.Refine.Cascade.Outer.adjusted
#print axioms Ternary.Active.Refine.Cascade.Outer.local_five
#print axioms Ternary.Active.Refine.Cascade.Outer.ratio_holes
#print axioms Ternary.Active.Refine.Cascade.Outer.ratio_five
#print axioms Ternary.Active.Refine.Cascade.Outer.rich_ratio
#print axioms Ternary.Active.Refine.Cascade.Outer.rich
#print axioms Ternary.Active.Refine.Cascade.Outer.pressure
#print axioms Ternary.Active.Refine.Cascade.Outer.row
#print axioms Ternary.Active.Refine.Cascade.Outer.payment
#print axioms Ternary.Active.Refine.Cascade.Outer.owner_charge
#print axioms Ternary.Active.Refine.Cascade.Outer.incurred
#print axioms Ternary.Active.Refine.Cascade.Outer.independent
#print axioms Ternary.Active.Refine.Cascade.Outer.top_solo

#print axioms Ternary.Active.Refine.Cascade.face_fixed
#print axioms Ternary.Active.Refine.Cascade.face_at
#print axioms Ternary.Active.Refine.Cascade.face_unique
#print axioms Ternary.Active.Refine.Cascade.face_partition
#print axioms Ternary.Active.Refine.Cascade.face_cost
#print axioms Ternary.Active.Refine.Cascade.difficult_stable
#print axioms Ternary.Active.Refine.Cascade.hard_share
#print axioms Ternary.Active.Refine.Cascade.easy
#print axioms Ternary.Active.Refine.Cascade.one_control
#print axioms Ternary.Active.Refine.Cascade.slab_cost
#print axioms Ternary.Active.Refine.Cascade.deletion_balance
#print axioms Ternary.Active.Refine.Cascade.deletion
#print axioms Ternary.Active.Refine.Cascade.terminal_carry
#print axioms Ternary.Active.Refine.Cascade.lone_star
#print axioms Ternary.Active.Refine.Cascade.Outer.holes_four
#print axioms Ternary.Active.Refine.Cascade.thin_cost
#print axioms Ternary.Active.Refine.Cascade.mixed_sub
#print axioms Ternary.Active.Refine.Cascade.simple_fixed
#print axioms Ternary.Active.Refine.Cascade.simple_split
#print axioms Ternary.Active.Refine.Cascade.simple_mixed
#print axioms Ternary.Active.Refine.Cascade.invoice_sum
#print axioms Ternary.Active.Refine.Cascade.slab_sum
#print axioms Ternary.Active.Refine.Cascade.thin_sum
#print axioms Ternary.Active.Refine.Cascade.faces
#print axioms Ternary.Active.Refine.Cascade.odd_stable

#print axioms Ternary.Active.Refine.Cascade.GateSix.together
#print axioms Ternary.Active.Refine.Cascade.GateSix.seven
#print axioms Ternary.Active.Refine.Cascade.GateSix.blocks
#print axioms Ternary.Active.Refine.Cascade.GateSix.sample
#print axioms Ternary.Active.Refine.Cascade.GateSix.ratio
#print axioms Ternary.Active.Refine.Cascade.GateSix.joint
#print axioms Ternary.Active.Refine.Cascade.Leak.controlled
#print axioms Ternary.Active.Refine.Cascade.Leak.no_split_loss
#print axioms Ternary.Active.Refine.Cascade.Leak.width_by_size
#print axioms Ternary.Active.Refine.Cascade.Leak.piece_solo
#print axioms Ternary.Active.Refine.Cascade.Leak.piece_residual
#print axioms Ternary.Active.Refine.Cascade.Leak.settle
#print axioms Ternary.Active.Refine.Cascade.Leak.cut_price
#print axioms Ternary.Active.Refine.Cascade.Leak.together
#print axioms Ternary.Active.Refine.Cascade.Leak.cuts
#print axioms Ternary.Active.Refine.Cascade.Leak.seven_parts
#print axioms Ternary.Active.Refine.Cascade.Leak.seven_budget
#print axioms Ternary.Active.Refine.Cascade.Leak.seven_uniform
#print axioms Ternary.Active.Refine.Cascade.Leak.weighted
#print axioms Ternary.Active.Refine.Cascade.Leak.budget
#print axioms Ternary.Active.Refine.Cascade.Leak.quiet_zero
#print axioms Ternary.Active.Refine.Cascade.Leak.crossing
#print axioms Ternary.Active.Refine.Cascade.Leak.joint
#print axioms Ternary.Active.Refine.Cascade.Leak.plan_exists
#print axioms Ternary.Active.Refine.Cascade.Leak.pair_control
#print axioms Ternary.Active.Refine.Cascade.Leak.pair_price
#print axioms Ternary.Active.Refine.Cascade.Leak.paired
#print axioms Ternary.Active.Refine.Cascade.Leak.pair_budget
#print axioms Ternary.Active.Refine.Cascade.Leak.pair_uniform
#print axioms Ternary.Active.Refine.Cascade.Leak.five_parts
#print axioms Ternary.Active.Refine.Cascade.Leak.of_quiet_here
#print axioms Ternary.Active.Refine.Cascade.Leak.of_quiet_cut
#print axioms Ternary.Active.Refine.Cascade.Leak.cross_mod
#print axioms Ternary.Active.Refine.Cascade.Leak.cross_row
#print axioms Ternary.Active.Refine.Cascade.Leak.cross_unique
#print axioms Ternary.Active.Refine.Cascade.Leak.cross_high
#print axioms Ternary.Active.Refine.Cascade.Pack.clean
#print axioms Ternary.Active.Refine.Cascade.Pack.paired
#print axioms Ternary.Active.Refine.Cascade.Pack.combine
#print axioms Ternary.Active.Refine.Cascade.Pack.ledger
#print axioms Ternary.Active.Refine.Cascade.Pack.budget
#print axioms Ternary.Active.Refine.Cascade.Pack.sparse
#print axioms Ternary.Active.Refine.Cascade.Pack.lone_cover
#print axioms Ternary.Active.Refine.Cascade.Pack.narrow_remainder
#print axioms Ternary.Active.Refine.Cascade.row_cost
#print axioms Ternary.Active.Refine.Cascade.shield_sink
#print axioms Ternary.Active.Refine.Cascade.cell_cost
#print axioms Ternary.Active.Refine.Cascade.Pair.estimate
#print axioms Ternary.Active.Refine.Cascade.missing_two
#print axioms Ternary.Active.Refine.Cascade.Pair.frame_price
#print axioms Ternary.Active.Refine.Cascade.Pair.Frame.swap
#print axioms Ternary.Active.Refine.Cascade.Pair.full_self
#print axioms Ternary.Active.Refine.Cascade.Pair.bounded
#print axioms Ternary.Active.Refine.Cascade.Pair.changed
#print axioms Ternary.Active.Refine.Cascade.Pair.orientation
#print axioms Ternary.Active.Refine.Cascade.Pair.axes_of_H
#print axioms Ternary.Active.Refine.Cascade.Pair.frame_H
#print axioms Ternary.Active.Refine.Cascade.Pair.sum_H
#print axioms Ternary.Active.Refine.Cascade.Pair.uncontrolled_stable
#print axioms Ternary.Active.Refine.Cascade.Pair.mixed_price
#print axioms Ternary.Active.Refine.Cascade.Pair.parts
#print axioms Ternary.Active.Refine.Cascade.Pair.balance
#print axioms Ternary.Active.Refine.Cascade.Pair.residual
#print axioms Ternary.Active.Refine.Cascade.Pair.two_control
#print axioms Ternary.Active.Refine.Cascade.Relax.two_of
#print axioms Ternary.Active.Refine.Cascade.Relax.volume
#print axioms Ternary.Active.Refine.Cascade.Relax.mass
#print axioms Ternary.Active.Refine.Cascade.Relax.burden
#print axioms Ternary.Active.Refine.Cascade.Relax.joint
#print axioms Ternary.Active.Refine.Cascade.Relax.joint_rank
#print axioms Ternary.Active.Refine.Cascade.Relax.cut
#print axioms Ternary.Active.Refine.Cascade.Relax.necessary
#print axioms Ternary.Active.Refine.Cascade.Relax.marked_of
#print axioms Ternary.Active.Refine.Cascade.Relax.whole_of
#print axioms Ternary.Active.Refine.Cascade.Relax.stable
#print axioms Ternary.Active.Refine.Cascade.Relax.local_cost
#print axioms Ternary.Active.Refine.Cascade.Relax.together
#print axioms Ternary.Active.Refine.Cascade.Relax.singles
#print axioms Ternary.Active.Refine.Cascade.Relax.narrow
#print axioms Ternary.Active.Refine.Cascade.Relax.whole_price
#print axioms Ternary.Active.Refine.Cascade.Relax.whole_five
#print axioms Ternary.Active.Refine.Cascade.Relax.unchanged
#print axioms Ternary.Active.Refine.Cascade.Relax.front_move
#print axioms Ternary.Active.Refine.Cascade.Relax.above
#print axioms Ternary.Active.Refine.Cascade.Relax.direction
#print axioms Ternary.Active.Refine.Cascade.Relax.census_bound
#print axioms Ternary.Active.Refine.Cascade.Relax.spread
#print axioms Ternary.Active.Refine.Cascade.Relax.pivot
#print axioms Ternary.Active.Refine.Cascade.Relax.choose
#print axioms Ternary.Active.Refine.Cascade.Relax.separated
#print axioms Ternary.Active.Refine.Cascade.Relax.seven
#print axioms Ternary.Active.Refine.Cascade.Relax.five
#print axioms Ternary.Active.Refine.Cascade.Relax.slot_bound
#print axioms Ternary.Active.Refine.Cascade.Relax.enough
#print axioms Ternary.Active.Refine.Cascade.Relax.row
#print axioms Ternary.Active.Refine.Cascade.Relax.weighted
#print axioms Ternary.Active.Refine.Cascade.Wall.exterior
#print axioms Ternary.Active.Refine.Cascade.Wall.pattern
#print axioms Ternary.Active.Refine.Cascade.Wall.sink
#print axioms Ternary.Active.Refine.Cascade.Wall.isolated
#print axioms Ternary.Active.Refine.Cascade.Wall.component_sizes
#print axioms Ternary.Active.Refine.Cascade.Wall.obstruction
#print axioms Ternary.Active.Refine.Cascade.Wall.mixed_all
#print axioms Ternary.Active.Refine.Cascade.Wall.no_face
#print axioms Ternary.Active.Refine.Cascade.Wall.hard_all
#print axioms Ternary.Active.Refine.Cascade.Wall.no_pair
#print axioms Ternary.Active.Refine.Cascade.Wall.rest_all
#print axioms Ternary.Active.Refine.Cascade.Wall.volume
#print axioms Ternary.Active.Refine.Cascade.Wall.core_tally
#print axioms Ternary.Active.Refine.Cascade.Wall.«exact»
#print axioms Ternary.Active.Refine.Cascade.Wall.internal
#print axioms Ternary.Active.Refine.Cascade.Wall.quiet
#print axioms Ternary.Active.Refine.Cascade.Wall.arrows
#print axioms Ternary.Active.Refine.Cascade.Wall.size_cover
#print axioms Ternary.Active.Refine.Cascade.Wall.binary_lift
#print axioms Ternary.Active.Refine.Cascade.Wall.ordinary_of_bin

#print axioms Ternary.Active.Refine.Cascade.Adapt.base
#print axioms Ternary.Active.Refine.Cascade.Adapt.exchange
#print axioms Ternary.Active.Refine.Cascade.Adapt.ledger
#print axioms Ternary.Active.Refine.Cascade.Adapt.settle
#print axioms Ternary.Active.Refine.Cascade.Adapt.blocked
#print axioms Ternary.Active.Refine.Cascade.Adapt.two_targets
#print axioms Ternary.Active.Refine.Cascade.Adapt.clear
#print axioms Ternary.Active.Refine.Cascade.Adapt.deficit
#print axioms Ternary.Active.Refine.Cascade.Adapt.trim
#print axioms Ternary.Active.Refine.Cascade.Adapt.cut_exists
#print axioms Ternary.Active.Refine.Cascade.Adapt.automatic
#print axioms Ternary.Active.Refine.Cascade.Adapt.obstruction
#print axioms Ternary.Active.Refine.Cascade.Adapt.enough
#print axioms Ternary.Active.Refine.Cascade.Adapt.bad_choice
#print axioms Ternary.Active.Refine.Cascade.Adapt.all_five
#print axioms Ternary.Active.Refine.Cascade.Adapt.fork_row
#print axioms Ternary.Active.Refine.Cascade.Adapt.issued
#print axioms Ternary.Active.Refine.Cascade.Adapt.all_le
#print axioms Ternary.Active.Refine.Cascade.Adapt.all_ge
#print axioms Ternary.Active.Refine.Cascade.Adapt.ticket_bound
#print axioms Ternary.Active.Refine.Cascade.Adapt.congestion
#print axioms Ternary.Active.Refine.Cascade.Adapt.meets
#print axioms Ternary.Active.Refine.Cascade.Adapt.ticket_price
#print axioms Ternary.Active.Refine.Cascade.Adapt.line_test
#print axioms Ternary.Active.Refine.Foot.Offset.Toll.account
#print axioms Ternary.Active.Refine.Foot.Offset.Toll.balance
#print axioms Ternary.Active.Refine.Foot.Offset.Toll.total_spare
#print axioms Ternary.Active.Refine.Foot.Offset.Toll.pure_of_small
#print axioms Ternary.Active.Refine.Foot.Offset.Toll.pure_receipts
#print axioms Ternary.Active.Refine.Foot.Offset.Toll.exact_island
#print axioms Ternary.Active.Refine.Foot.Offset.SoloLine.triple344
#print axioms Ternary.Active.Refine.Foot.Offset.SoloLine.twice
#print axioms Ternary.Active.Refine.Foot.Offset.SoloLine.pairfill
#print axioms Ternary.Active.Refine.Cascade.Obstruct.abstract_iff
#print axioms Ternary.Active.Refine.Cascade.Obstruct.thin_clean
#print axioms Ternary.Active.Refine.Cascade.Obstruct.thin_paired
#print axioms Ternary.Active.Refine.Cascade.Obstruct.collapse
#print axioms Ternary.Active.Refine.Cascade.Obstruct.no_packing
#print axioms Ternary.Active.Refine.Cascade.Obstruct.excluded
#print axioms Ternary.Active.Refine.Cascade.Obstruct.untouched
#print axioms Ternary.Active.Refine.Cascade.Obstruct.singleton_exterior
#print axioms Ternary.Active.Refine.Cascade.Obstruct.optimum
#print axioms Ternary.Active.Refine.Cascade.Obstruct.unpriced_iff
#print axioms Ternary.Active.Refine.Cascade.Obstruct.lone_start
#print axioms Ternary.Active.Refine.Cascade.Obstruct.two_lines
#print axioms Ternary.Active.Refine.Cascade.Obstruct.all_cuts
#print axioms Ternary.Active.Refine.Cascade.Obstruct.reach
#print axioms Ternary.Active.Refine.Cascade.Obstruct.sole_source
#print axioms Ternary.Active.Refine.Cascade.Obstruct.no_source
#print axioms Ternary.Active.Refine.Cascade.Obstruct.wall_hole
#print axioms Ternary.Active.Refine.Cascade.Obstruct.wall_dense
#print axioms Ternary.Active.Refine.Cascade.Obstruct.separation
#print axioms Ternary.Active.Refine.Foot.Offset.Toll.local_min
#print axioms Ternary.Active.Refine.Foot.Offset.Toll.transverse
#print axioms Ternary.Active.Refine.Foot.Offset.Toll.cap_two
#print axioms Ternary.Active.Refine.Foot.Offset.Toll.pencil
#print axioms Ternary.Active.Refine.Foot.Offset.SoloLine.veq
#print axioms Ternary.Active.Refine.Foot.Offset.SoloLine.cap
#print axioms Ternary.Active.Refine.Foot.Offset.SoloLine.unmask
#print axioms Ternary.Active.Refine.Foot.Offset.SoloLine.move
#print axioms Ternary.Active.Refine.Foot.Offset.SoloLine.Board.own
#print axioms Ternary.Active.Refine.Foot.Offset.SoloLine.Board.stay
#print axioms Ternary.Active.Refine.Foot.Offset.SoloLine.Board.fan
#print axioms Ternary.Active.Refine.Foot.Offset.SoloLine.Board.cross
#print axioms Ternary.Active.Refine.Foot.Offset.SoloLine.Board.letters
#print axioms Ternary.Active.Refine.Foot.Offset.SoloLine.Board.ordinary
#print axioms Ternary.Active.Refine.Foot.Offset.SoloLine.Board.bounds
#print axioms Ternary.Active.Refine.Foot.Offset.SoloLine.Board.distinct
#print axioms Ternary.Active.Refine.Foot.Offset.SoloLine.Board.lowOff
#print axioms Ternary.Active.Refine.Foot.Offset.SoloLine.Board.transfer
#print axioms Ternary.Active.Refine.Foot.Offset.SoloLine.Board.conflict
#print axioms Ternary.Active.Refine.Foot.Offset.SoloLine.impossible
#print axioms Ternary.Active.Refine.Foot.Offset.SoloLine.delta
#print axioms Ternary.Active.Refine.Foot.Offset.SoloLine.bound
#print axioms Ternary.Active.Refine.Foot.Offset.SoloLine.Board.slots
#print axioms Ternary.Active.Refine.Foot.Offset.SoloLine.Board.pick
#print axioms Ternary.Active.Refine.Foot.Offset.SoloLine.Board.two
#print axioms Ternary.Active.Refine.Foot.Offset.SoloLine.Board.partner
#print axioms Ternary.Active.Refine.Foot.Offset.SoloLine.Board.formula
#print axioms Ternary.Active.Refine.Foot.Offset.SoloLine.Board.sym
#print axioms Ternary.Active.Refine.Foot.Offset.Toll.per_direction
#print axioms Ternary.Active.Refine.Foot.Offset.Toll.sparse_spare
#print axioms Ternary.Active.Refine.Foot.Offset.Toll.island
#print axioms Ternary.Active.Refine.Foot.Offset.Toll.aggregate
#print axioms Ternary.Active.Refine.Foot.Offset.Toll.reserve_ratio
#print axioms Ternary.Active.Refine.Foot.Offset.Toll.uniform
#print axioms Ternary.Active.Refine.Foot.Offset.Toll.Contact.top_edge
#print axioms Ternary.Active.Refine.Foot.Offset.Toll.Contact.clip
#print axioms Ternary.Active.Refine.Foot.Offset.Toll.Contact.total
#print axioms Ternary.Active.Refine.Foot.Offset.Toll.Contact.band
#print axioms Ternary.Active.Refine.Foot.Offset.Toll.Contact.budget
#print axioms Ternary.Active.Refine.Foot.Offset.Toll.Contact.tally
#print axioms Ternary.Active.Refine.Foot.Offset.Toll.Contact.returns
#print axioms Ternary.Active.Refine.Foot.Offset.Toll.Contact.opposite
#print axioms Ternary.Active.Refine.Foot.Offset.Toll.Contact.fill
#print axioms Ternary.Active.Refine.Foot.Offset.Toll.Contact.orth
#print axioms Ternary.Active.Refine.Foot.Offset.Toll.Contact.frontier
#print axioms Ternary.Active.Refine.Foot.Offset.Toll.Contact.same
#print axioms Ternary.Active.Refine.Foot.Offset.Toll.Contact.aggregate
#print axioms Ternary.Active.Refine.Foot.Offset.Toll.Contact.refined
#print axioms Ternary.Active.Refine.Foot.Offset.Toll.Contact.uniform
#print axioms Ternary.Active.Refine.Foot.Offset.Toll.Contact.defect
#print axioms Ternary.Active.Refine.Foot.Offset.Toll.Contact.rank_eq
#print axioms Ternary.Active.Refine.Foot.Offset.Toll.Contact.vol
#print axioms Ternary.Active.Refine.Foot.Offset.Toll.Contact.relation
#print axioms Ternary.Active.Refine.Foot.Offset.Toll.Contact.low
#print axioms Ternary.Active.Refine.Foot.Offset.Toll.Contact.charge
#print axioms Ternary.Active.Refine.Foot.Offset.Toll.Contact.pure_count
#print axioms Ternary.Active.Refine.Foot.Offset.Toll.Contact.clean_holes
#print axioms Ternary.Active.Refine.Foot.Offset.Toll.Contact.thin
#print axioms Ternary.Active.Refine.Foot.Offset.Toll.Contact.even_dir
#print axioms Ternary.Active.Refine.Foot.Offset.Toll.Contact.clean_twenty
#print axioms Ternary.Active.Refine.Foot.Offset.Toll.Contact.twelve
#print axioms Ternary.Active.Refine.Foot.Offset.Toll.Contact.island_gain
#print axioms Ternary.Active.Refine.Foot.Offset.Toll.Contact.rel
#print axioms Ternary.Active.Refine.Foot.Offset.Toll.Contact.qsum
#print axioms Ternary.Active.Refine.Foot.Offset.Toll.Contact.at_base
#print axioms Ternary.Active.Refine.Foot.Offset.Toll.Contact.row_sum
#print axioms Ternary.Active.Refine.Foot.Offset.Toll.Contact.low_row
#print axioms Ternary.Active.Refine.Foot.Offset.Toll.Contact.middle
#print axioms Ternary.Active.Refine.Foot.Offset.Toll.Contact.spread
#print axioms Ternary.Active.Refine.Foot.Offset.Toll.Contact.strain
#print axioms Ternary.Active.Refine.Foot.Offset.Toll.Contact.star
#print axioms Ternary.Active.Refine.Foot.Offset.Toll.Contact.broad
#print axioms Ternary.Active.Refine.Cascade.Crossing.exact_account
#print axioms Ternary.Active.Refine.Cascade.Crossing.quantitative
#print axioms Ternary.Active.Refine.Cascade.Crossing.simultaneous
#print axioms Ternary.Active.Refine.Cascade.Crossing.settle
#print axioms Ternary.Active.Refine.Cascade.Crossing.center_limit
#print axioms Ternary.Active.Refine.Cascade.Crossing.center_account
#print axioms Ternary.Active.Refine.Cascade.Crossing.vertex_cover
#print axioms Ternary.Active.Refine.Cascade.Crossing.ordered_island
#print axioms Ternary.Active.Refine.Cascade.Crossing.feedback_three
#print axioms Ternary.Active.Refine.Cascade.Crossing.central_cap
#print axioms Ternary.Active.Refine.Cascade.Crossing.missing
#print axioms Ternary.Active.Refine.Cascade.Crossing.sent_origin
#print axioms Ternary.Active.Refine.Cascade.Crossing.sent_serves
#print axioms Ternary.Active.Refine.Cascade.Crossing.sent_unit
#print axioms Ternary.Active.Refine.Cascade.Crossing.pair_slots
#print axioms Ternary.Active.Refine.Cascade.Crossing.pair_load
#print axioms Ternary.Active.Refine.Cascade.Crossing.pair_crowd
#print axioms Ternary.Active.Refine.Cascade.Crossing.pair_excess
#print axioms Ternary.Active.Refine.Cascade.Crossing.pair_serves
#print axioms Ternary.Active.Refine.Cascade.Crossing.pair_witness
#print axioms Ternary.Active.Refine.Cascade.Crossing.pair_account
#print axioms Ternary.Active.Refine.Cascade.Crossing.forced_pair
#print axioms Ternary.Active.Refine.Cascade.Crossing.complete
#print axioms Ternary.Active.Refine.Cascade.Crossing.require_five
#print axioms Ternary.Active.Refine.Cascade.Crossing.arc_total
#print axioms Ternary.Active.Refine.Cascade.Crossing.aggregate_bound
#print axioms Ternary.Active.Refine.Cascade.Crossing.point_cap
#print axioms Ternary.Active.Refine.Cascade.Crossing.aggregate_sum
#print axioms Ternary.Active.Refine.Cascade.Crossing.total_pairs
#print axioms Ternary.Active.Refine.Cascade.Crossing.tip_floor
#print axioms Ternary.Active.Refine.Cascade.Crossing.balance
#print axioms Ternary.Active.Refine.Cascade.Crossing.same_rank
#print axioms Ternary.Active.Refine.Cascade.Crossing.width_bound
#print axioms Ternary.Active.Refine.Cascade.Crossing.at_least_five
#print axioms Ternary.Active.Refine.Cascade.Crossing.lone_serves
#print axioms Ternary.Active.Refine.Cascade.Crossing.degree_drop
#print axioms Ternary.Active.Refine.Cascade.Crossing.island_account
#print axioms Ternary.Active.Refine.Cascade.Crossing.breadth
#print axioms Ternary.Active.Refine.Cascade.Crossing.actual_contact
#print axioms Ternary.Active.Refine.Cascade.Crossing.line_bounds
#print axioms Ternary.Active.Refine.Cascade.Crossing.obstruction
#print axioms Ternary.Active.Refine.Cascade.Crossing.per_line
#print axioms Ternary.Active.Refine.Cascade.ForkCount.clipped
#print axioms Ternary.Active.Refine.Cascade.ForkCount.cash_price
#print axioms Ternary.Active.Refine.Cascade.ForkCount.unclaimed_hole
#print axioms Ternary.Active.Refine.Cascade.ForkCount.gap_zero
#print axioms Ternary.Active.Refine.Cascade.ForkCount.pay
#print axioms Ternary.Active.Refine.Cascade.ForkCount.combined
#print axioms Ternary.Active.Refine.Cascade.ForkCount.settle
#print axioms Ternary.Active.Refine.Cascade.ForkCount.first
#print axioms Ternary.Active.Refine.Cascade.ForkCount.unique_first
#print axioms Ternary.Active.Refine.Cascade.ForkCount.crossing
#print axioms Ternary.Active.Refine.Cascade.ForkCount.distinct_rows
#print axioms Ternary.Active.Refine.Cascade.ForkCount.joint_count
#print axioms Ternary.Active.Refine.Cascade.ForkCount.light_crossing
#print axioms Ternary.Active.Refine.Cascade.ForkCount.meet_bound
#print axioms Ternary.Active.Refine.Cascade.ForkCount.moments
#print axioms Ternary.Active.Refine.Cascade.ForkCount.floor_le
#print axioms Ternary.Active.Refine.Cascade.ForkCount.realize
#print axioms Ternary.Active.Refine.Cascade.ForkCount.minimum_score
#print axioms Ternary.Active.Refine.Cascade.ForkCount.simultaneous
#print axioms Ternary.Active.Refine.Cascade.ForkCount.minimum_rows
#print axioms Ternary.Active.Refine.Cascade.ForkCount.simultaneous_rows
#print axioms Ternary.Active.Refine.Cascade.ForkCount.preserve_credit
#print axioms Ternary.Active.Refine.Cascade.ForkCount.per_cut
#print axioms Ternary.Active.Refine.Cascade.ForkCount.cut_score
#print axioms Ternary.Active.Refine.Cascade.ForkCount.cut_rows
#print axioms Ternary.Active.Refine.Cascade.Adapt.Example.seed_free
#print axioms Ternary.Active.Refine.Cascade.Adapt.Example.rich_full
#print axioms Ternary.Active.Refine.Cascade.Adapt.Example.count_free
#print axioms Ternary.Active.Refine.Cascade.Adapt.Example.count_stuck
#print axioms Ternary.Active.Refine.Cascade.Adapt.Example.count_full
#print axioms Ternary.Active.Refine.Cascade.Adapt.Example.every_cut
#print axioms Ternary.Active.Refine.Cascade.Adapt.Example.four_targets
#print axioms Ternary.Active.Refine.Cascade.Adapt.Example.actual_fork
#print axioms Ternary.Active.Refine.Cascade.Adapt.Example.realization
#print axioms Ternary.Active.Refine.Cascade.Adapt.Example.zero_ticket
#print axioms Ternary.Active.Refine.Cascade.Adapt.Example.size_tail
#print axioms Ternary.Active.Refine.Cascade.Adapt.Example.valid
#print axioms Ternary.Active.Refine.Cascade.Adapt.Example.missing
#print axioms Ternary.Active.Refine.Cascade.Adapt.Example.retained
#print axioms Ternary.Active.Refine.Cascade.Adapt.Example.number
#print axioms Ternary.Active.Refine.Cascade.Adapt.Example.number_rich
#print axioms Ternary.Active.Refine.Cascade.Adapt.Example.plentiful
#print axioms Ternary.Active.Refine.Cascade.Adapt.Example.single
#print axioms Ternary.Active.Refine.Cascade.Adapt.Example.seed_iff
#print axioms Ternary.Active.Refine.Cascade.Adapt.Example.free
#print axioms Ternary.Active.Refine.Cascade.Adapt.Example.touch
#print axioms Ternary.Active.Refine.Cascade.ForkCount.deg_cap
#print axioms Ternary.Active.Refine.Cascade.ForkCount.rest_eq
#print axioms Ternary.Active.Refine.Cascade.ForkCount.untouched
#print axioms Ternary.Active.Refine.Cascade.ForkCount.conservation
#print axioms Ternary.Active.Refine.Cascade.ForkCount.spill
#print axioms Ternary.Active.Refine.Cascade.ForkCount.joint_mass
#print axioms Ternary.Active.Refine.Cascade.ForkCount.dense_required
#print axioms Ternary.Active.Refine.Cascade.ForkCount.dense_count
#print axioms Ternary.Active.Refine.Cascade.ForkCount.low_overlap
#print axioms Ternary.Active.Refine.Cascade.ForkCount.no_four
#print axioms Ternary.Active.Refine.Cascade.ForkCount.pure_witness
#print axioms Ternary.Active.Refine.Cascade.ForkCount.pure_mass
#print axioms Ternary.Active.Refine.Cascade.ForkCount.pure_cross
#print axioms Ternary.Active.Refine.Cascade.ForkCount.triple
#print axioms Ternary.Active.Refine.Cascade.ForkCount.integrated
#print axioms Ternary.Active.Refine.Cascade.Crossing.Test.service
#print axioms Ternary.Active.Refine.Cascade.Crossing.Test.alone
#print axioms Ternary.Active.Refine.Cascade.Crossing.Test.connected
#print axioms Ternary.Active.Refine.Cascade.Crossing.Test.member_all
#print axioms Ternary.Active.Refine.Cascade.Crossing.Test.used_iff
#print axioms Ternary.Active.Refine.Cascade.Crossing.Test.ledger
#print axioms Ternary.Active.Refine.Cascade.Crossing.Test.simultaneous
#print axioms Ternary.Active.Refine.Cascade.Crossing.Test.example_island
#print axioms Ternary.Active.Refine.Cascade.Crossing.Test.region_walk
#print axioms Ternary.Active.Refine.Cascade.Crossing.Test.region_island
#print axioms Ternary.Active.Refine.Cascade.Crossing.Test.actual
#print axioms Ternary.Active.Refine.Cascade.Crossing.Test.tail_odd
#print axioms Ternary.Active.Refine.Cascade.Crossing.Test.tail_serves
#print axioms Ternary.Active.Refine.Cascade.Crossing.Test.exact_price
#print axioms Ternary.Active.Refine.Cascade.Crossing.Test.exact_line
#print axioms Ternary.Active.Refine.Cascade.Crossing.Test.seeds
#print axioms Ternary.Active.Refine.Cascade.Crossing.Test.table
