import Ternary.LyraUpper

/-! All-rank certificates in dimensions 26 through 28. -/
namespace Ternary.Lyra
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Larch
set_option maxHeartbeats 50000000

def cert26 : Quote 26 :=
  (charge (charge (charge (Quote.start (b := 78) (fun _ => Umber.lower6) 300170).lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,674990193542]).lift
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1476359]).lift
    [0,0,0,0,0,14332023,12288326,0,17400065,19382144,5308217,0,65242732,0,0,0,215443487])

theorem lower26 {L : List (Box 26)} (h : Double L) : 31791221 ≤ L.length :=
  cert26.certify 3526223799932715692732784877 10935121612343777445580929301630246 (by decide +kernel) (by decide +kernel) h

def cert27 : Quote 27 :=
  (charge (charge (charge (Quote.start (b := 78) (fun _ => Umber.lower6) 338020).lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,39526980182884]).lift
    [0,0,0,0,0,0,0,0,0,0,10934451]).lift
    [0,0,0,0,0,494008064,226450081,0,832229988,0,0,1248499720,0,0,2321232009,0,0,6530091997])

theorem lower27 {L : List (Box 27)} (h : Double L) : 61854801 ≤ L.length :=
  cert27.certify 104492634318158173867074065125 661349736490462941221515698382574000 (by decide +kernel) (by decide +kernel) h

def cert28 : Quote 28 :=
  (charge (charge (Quote.start (b := 78) (fun _ => Umber.lower6) 28947).lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift.lift
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1784326014]).lift
    [0,0,0,0,0,1103844077,470395235,0,1832873746,34064076,232764617,2822482868,0,0,3954237998,2356142303,0,0,0,0,0,0,292896129719])

theorem lower28 {L : List (Box 28)} (h : Double L) : 120484031 ≤ L.length :=
  cert28.certify 248481423200494510207861680000 3024654537631717011692142200881152000 (by decide +kernel) (by decide +kernel) h

end Ternary.Lyra
