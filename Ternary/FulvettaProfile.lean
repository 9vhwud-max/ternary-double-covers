import Ternary.FulvettaCompact

/-! Order, number of moving sides and ordered broad arcs of a partial-double panel. -/
namespace Ternary.Fulvetta
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird
open Curassow Nunbird
open Nighthawk
variable {V : List (List (Box d))} {B : List (Box d)} {a b : Box d}
  {x y : Fin d}
open Bustard
variable {G : List (List (Box (d+1)))} {u v : Fin d}
open Bowerbird FiberPair Tilia

structure Profile (n l e : Nat) : Prop where
  length : l+2≤n
  left : e+l≤l*l
  minimal : n=l+2 → e=0
  right : e+(n-l)≤(n-l)*(n-l)

/-- One unit for each varying side; the rest bounds the square of the cluster sizes. -/
theorem profile (p : Panel A) (t : Twice A) (m : 0<A.length) :
    Profile A.length (moving A) (Raven.arcs A) := by
  have k := two_squares (valid p t) (axes_nodup d) (by simpa only [List.length_map] using m)
  rw [moving_rank p,edge_count p t,List.length_map] at k
  exact ⟨k.1,k.2.1,k.2.2.1,k.2.2.2⟩

theorem upper (p : Panel A) (t : Twice A) (m : 0<A.length) :
    Cap (moving A) A.length := by
  have k := cap (valid p t) (axes_nodup d) (by simpa only [List.length_map] using m)
  rwa [moving_rank p,List.length_map] at k

theorem growing {e s r : Nat} (u : e+s≤s*s) (v : s≤r) : e≤r*(r-1) := by
  have g : e≤s*(s-1) := by
    rw [Nat.mul_sub,Nat.mul_one];omega
  exact Nat.le_trans g (Nat.mul_le_mul v (by omega))

theorem half_limit (p : Panel A) (t : Twice A) :
    Raven.arcs A≤(A.length/2)*(A.length/2-1) := by
  by_cases g : 0<A.length
  · have k := profile p t g
    by_cases v : moving A≤A.length/2
    · exact growing k.left v
    exact growing k.right (by omega)
  rw [Raven.short_zero (by omega)]
  exact Nat.zero_le _

theorem six_limit (p : Panel A) (t : Twice A) (g : A.length=6) (r : 0<Raven.arcs A) :
    moving A=3 ∧ Raven.arcs A≤6 := by
  have k := profile p t (by omega)
  have u := k.length;have v := k.minimal
  have z := half_limit p t;rw [g] at z
  have h := upper p t (by omega)
  unfold Cap at h
  exact ⟨by omega,z⟩

end Ternary.Fulvetta
