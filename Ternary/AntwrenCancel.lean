import Ternary.StonechatGroup

/-! Every ticket, every payment and every tax occurs once on each side. -/
namespace Ternary.Antwren
open Lower Chart
set_option maxHeartbeats 2960000
set_option maxRecDepth 4096

open Poliolimnas Greylag
open Bluebill
open Koel
open Leafbird
open Stonechat
theorem cancellation {z r s t f g : Nat}
    {kAB kAC kAD kBA kBC kBD kCA kCB kCD kDA kDB kDC : Nat}
    {wAB wAC wAD wBA wBC wBD wCA wCB wCD wDA wDB wDC : Band}
    {xAB xAC xAD xBA xBC xBD xCA xCB xCD xDA xDB xDC : Rays}
    (uA : Cost z kBA kCA kDA r s f g
      wBA wCA wDA xAB xAC xAD)
    (uB : Cost z kAB kCB kDB r s f g
      wAB wCB wDB xBA xBC xBD)
    (uC : Cost z kAC kBC kDC r s f g
      wAC wBC wDC xCA xCB xCD)
    (uD : Cost z kAD kBD kCD t t g g
      wAD wBD wCD xDA xDB xDC)
    (vAB : Cap z r r g kAB kBA wAB wBA xCD xDC)
    (vAC : Cap z r r g kAC kCA wAC wCA xBD xDB)
    (vAD : Cap z t s f kAD kDA wAD wDA xBC xCB)
    (vBC : Cap z r r g kBC kCB wBC wCB xAD xDA)
    (vBD : Cap z t s f kBD kDB wBD wDB xAC xCA)
    (vCD : Cap z t s f kCD kDC wCD wDC xAB xBA) : False := by
  unfold Cost at uA uB uC uD
  unfold Cap at vAB vAC vAD vBC vBD vCD
  omega

end Ternary.Antwren
