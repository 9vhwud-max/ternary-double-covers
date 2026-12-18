import Ternary.Flip

namespace Ternary.Chart
open Lower
variable {d : Nat}

def ex (L : List (Box d)) (c : Window d) (i : Fin d) :=
  if (units L c).length = 2 then 0 else if (edges L (put c i none) i).length = 4 then 1 else 0

def excluded (L : List (Box d)) (c : Window d) (b : Box d) :=
  sumI (fun i => isPair (axis b i) * ex L c i)

def rectangle (L : List (Box d)) (b : Box d) (c : Window d) (i j : Fin d) :=
  good L c i * good L c j * good L (flip b c i) j * good L (flip b c j) i

def pairDir (b : Box d) (i : Fin d) := isPair (axis b i)
end Ternary.Chart
