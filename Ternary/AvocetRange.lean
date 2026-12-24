import Ternary.AvocetNine
import Ternary.LyraQuote

/-! Propagating the unconditional gain through dimensions ten to twelve. -/
namespace Ternary.Avocet
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint Larch
set_option maxHeartbeats 45000000

def cert10 : Quote 10 :=
  (Lyra.charge (((Lyra.charge (base.scale 265465737984011).lift.lift.lift
    [0,0,0,0,0,0,0,0,10]).lift.plus
    (Quote.start (b:=504) (fun _ => lower9) 2740116110211969187840)).lift)
    [0,0,0,0,1,3,5,6,13])

theorem lower10 {L : List (Box 10)} (h : Double L) : 942 ≤ L.length :=
  cert10.certify 5476935871775289723 49290052455746932622672
    (by decide +kernel) (by decide +kernel) h

def cert11 : Quote 11 :=
  Lyra.charge (Lyra.charge (Lyra.charge
    ((base.scale 3856337805037054).lift.lift.lift.lift.plus
      (Quote.start (b:=504) (fun _ => lower9) 19902405158284048728064))
    [0,0,0,0,0,0,0,0,110]).lift [0,0,0,0,0,0,0,0,0,2757]).lift
    [0,0,0,0,121,282,493,641]

theorem lower11 {L : List (Box 11)} (h : Double L) : 1769 ≤ L.length :=
  cert11.certify 776927086463465864953 7165911596567803348925664
    (by decide +kernel) (by decide +kernel) h

def cert12 : Quote 12 :=
  Lyra.charge (Lyra.charge
    (Quote.start (b:=504) (fun _ => lower9) 418750508990264377344).lift
    [0,0,0,0,0,0,0,0,0,51,918]).lift.lift
    [0,0,0,0,50,42,97,166,62]

theorem lower12 {L : List (Box 12)} (h : Double L) : 3335 ≤ L.length :=
  cert12.certify 491898520888206284160 2863050006892202358865920
    (by decide +kernel) (by decide +kernel) h

end Ternary.Avocet
