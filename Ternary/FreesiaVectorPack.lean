import Ternary.FreesiaTableCut

/-! Keep the whole list of head labels as one colour. -/
namespace Ternary.FreesiaVector
open Cycle Lift
set_option maxHeartbeats 17210000
set_option maxRecDepth 17216

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k : Nat}
open FreesiaPairs
open FreesiaScale
open FreesiaDraw
open FreesiaPaint
open FreesiaMajority
open FreesiaTable
def bundle (f : InkAt α β) (x : List α) : InkAt α (List β) :=
  fun t b => x.map fun a => f (a::t) b

theorem packed {C : List β} {f : InkAt α β} (v : Coloured C f) (x : List α) :
    Coloured (sample x.length C) (bundle f x) :=
  fun t b => paint C x (fun a => f (a::t) b) (fun _ => v _ _)

theorem palette_size (C : List β) (x : List α) :
    (sample x.length C).length=C.length^x.length :=
  sample_card _ _

end Ternary.FreesiaVector
