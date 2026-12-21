import Ternary.HubBoxScore

namespace Ternary.Active.Refine.Foot.Offset.Front.HubBox
open RG Chart Lower Corner Cascade SupportCode Carrier
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {x : Window d}
  {b c : Box d}

/-- Directed triangles in the tournament on the five gold lines.
Each oriented triangle has three possible starting vertices. -/
def Triangle (L : List (Box d)) (x : Window d) (b : Box d) (i j k : Fin d) :=
  Gold L i x ∧ Gold L j x ∧ Gold L k x ∧ i ≠ j ∧ j ≠ k ∧ k ≠ i ∧
  vote L (flip b x i) j = 1 ∧ vote L (flip b x j) k = 1 ∧ vote L (flip b x k) i = 1

noncomputable def cycles (L : List (Box d)) (x : Window d) (b : Box d) :=
  sumI (fun i => sumI (fun j => sumI (fun k => if Triangle L x b i j k then 1 else 0)))

end Ternary.Active.Refine.Foot.Offset.Front.HubBox
