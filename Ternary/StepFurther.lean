import Ternary.StepNine

/-! Two more ranks by the same verified rule. -/
namespace Ternary

set_option maxHeartbeats 4000000 in
theorem step_twelve {L : List (Box 12)} (h : Double L) : 3245 ≤ L.length :=
  step_bound (b := 1723) (fun _ => step_eleven)
    [0,0,0,0,825,442860,0,1324422,84436,2234529,10774587]
    10631706624000 20652786000 212749092864000
    (by decide +kernel) (by decide +kernel) h

set_option maxHeartbeats 4000000 in
theorem step_thirteen {L : List (Box 13)} (h : Double L) : 6109 ≤ L.length :=
  step_bound (b := 3245) (fun _ => step_twelve)
    [0,0,0,0,0,240625,1254950,0,106295,8813910,0,0,25669479]
    33530112000000 32744250000 737662464000000
    (by decide +kernel) (by decide +kernel) h

end Ternary
