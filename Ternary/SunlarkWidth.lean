import Ternary.SunlarkCompare

/-! A quantitative price for pressure width at most eight. -/
namespace Ternary.Sunlark
open Lower Chart
set_option maxHeartbeats 5670000
set_option maxRecDepth 5676


open Active hiding Path
open DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Rosella Rufous Cisticola
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
variable {B : List (Box d)} {V : List (Box (d+1))}
open Treecreeper
variable {X : Path (Fin d)} {j : Fin (d+1)} {u : Cut}
open Broadbill Fernbird
open Weka
variable {i : Fin d} {x : Window d}
open Browncreeper
variable {D Q : List (Box d)} {J K : List (Fin d)} {q r : Nat}
variable {W : List (Window d)} {Y : List (Window (d+1))}
open Hornedowl
variable {b c e k : Nat}
open Mistletoebird Meadowlark
open Rosyfinch
variable {m w s : Nat}
open Bristlebird
variable {E H : Fin d → Fin d → Prop}
open Cardinal
open Whitetail

theorem source_eight (p : Double A) (a : 10≤d)
    (c : Assigned A D [] E) (h : Source E J) (l : J.length≤8) :
    let k := d-8
    247*4^k+30*3^k≤2^k*(A.length+2*D.length) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 8≤d)
  dsimp only
  rw [Nat.add_sub_cancel_left]
  by_cases e : J.length=8
  · simpa using (cost_eight p c h e).1
  by_cases y : J.length=1
  · have u := (source_prices p c h y (by decide) (by decide)).1
    change 2*4^(8+k-1)+1*3^(8+k-1)≤
      2^(8+k-1)*(A.length+2*D.length)+2*0 at u
    rw [show 8+k-1=k+7 by omega,Nat.one_mul,Nat.mul_zero,Nat.add_zero] at u
    exact single (by omega) u
  have z := h.used
  exact small (by omega) (seven_rate p c h rfl (by omega) (by omega))

theorem bounded_width (p : Double A) (a : 10≤d)
    (h : Malkoha.Width A (fun _ => True) 8) :
    let k := d-8
    247*4^k+30*3^k≤2^k*A.length := by
  obtain ⟨J,g,_,b⟩ := component (initial (Spoke A) (by omega))
  have l := h _ g.used J.get (Malkoha.indices g.diff) (fun _ => trivial) b
  simpa using source_eight p a (all_spokes p [] []) g l

end Ternary.Sunlark
