import Ternary.PtarmiganIsland

/-! Reduction of the original conjecture to the rooted criterion, retaining actual price data. -/
namespace Ternary.Ptarmigan
open Lower Chart
set_option maxHeartbeats 3160000
set_option maxRecDepth 4096

open Active hiding Path
open DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Rosella Rufous Cisticola
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
variable {B : List (Box d)} {V : List (Box (d+1))}
open Parrotbill Woodswallow
variable {j : Fin (d+1)} {u : Cut} {k n : Nat} {f : Fin n → Fin d}
open Malkoha
open Bullfinch
variable {e : Nat} {D Q : List (Box e)} {g : Fin e → Fin d}
open Tinamous Songlark
def Obstruction (A : List (Box d)) :=
  ∃ e, ∃ D Q : List (Box e), ∃ g : Fin e → Fin d, ∃ n, ∃ b, Island A D Q g (n:=n) b

theorem trace (t : Danger A 3) : Obstruction A := by
  obtain ⟨e,D,Q,g,r⟩ := reduce t
  obtain ⟨n,b,v⟩ := island r
  exact ⟨e,D,Q,g,n,b,v⟩

theorem necessary (h : Double A) (z : A.length≤2^d) : Obstruction A :=
  trace (Tinamous.double h z)

theorem insufficient (p : FlareCut.Balanced A) (h : Fills A M)
    (z : A.length+M.length<2^d+live A) :
    ¬Sized A (Core A 3) Goldeneye.Secure := by
  intro s
  obtain ⟨_,_,_,_,n,_,r⟩ := trace (Tinamous.descent p h z)
  exact s n r.shut.pos _ r.distinct r.original_axes r.original _ r.alarm

theorem filled (p : FlareCut.Balanced A) (h : Fills A M)
    (s : Sized A (Core A 3) Goldeneye.Secure) :
    2^d+live A≤A.length+M.length := by
  apply Nat.le_of_not_gt
  intro z
  exact insufficient p h z s

theorem sufficient (h : Double A) (s : ∀ n, 5≤n → n≤d → Goldeneye.Secure n) :
    2^d<A.length := by
  apply Nat.lt_of_not_ge
  intro z
  obtain ⟨_,_,_,_,n,_,r⟩ := necessary h z
  exact s n r.large r.fits _ r.alarm

end Ternary.Ptarmigan
