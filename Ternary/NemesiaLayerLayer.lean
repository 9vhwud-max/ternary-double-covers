import Ternary.NemesiaChangeBits

/-! Keep the affine equations in each trit fibre. -/
namespace Ternary.NemesiaLayer
open Cycle Lift
set_option maxHeartbeats 20520000
set_option maxRecDepth 20526

open Lower Chart
variable {α : Type} {k m n d : Nat} {X Y Z : List α}
open NemesiaColumn
variable {Q R : List (Col α)} {q r : Col α} {z : α} {p f g : α → Bool}
variable {P : Nat → Prop}
open NemesiaTrace
open NemesiaSupport
open NemesiaExchange
open NemesiaScope
open NemesiaResidue
open NemesiaDelete
open NemesiaProper
open NemesiaChange
variable {D : Move α}

theorem within (h : Bit X D f) (p : α → Bool) :
    Bit (X.filter p) D f :=
  reduce_bit h List.filter_sublist.subset

theorem drop (h : Aff X D (q::Q)) (p : α → Bool) :
    Aff (X.filter p) D Q :=
  fun r hr t => within (h r (List.mem_cons_of_mem _ hr) t) p

end Ternary.NemesiaLayer
