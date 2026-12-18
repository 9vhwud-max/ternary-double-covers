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
