import Ternary.CinderjayMatching

/-! A projection may be locked on one pair and matched on another. -/
namespace Ternary.Ospreyjay
open Cycle Lift
set_option maxHeartbeats 7390000
set_option maxRecDepth 7396

open Rustywing (Hue)
open Amberwing (tag)
open Dawnfinch (sign dot total Flag Chart)
open Waterjay (coord)
open Emberjay Treejay
open Nightsun (Family Marked tails forget Under)
variable {d k : Nat}
open Firejay
open Dawnjay
open Woodjay
open Inkbird (Square Margins)
open Pinejay (Connected Compatible)
open Amberjay (mark)
open Stonjay (projection)
open Grayjay (point Fair)
open Rockjay (Flows)
open Copperjay
open Cinderjay

/-- Every projected pair may use either of the two tests. -/
def Mixed (L : List (Box d)) (e : Marshjay.Colors d) :=
  ∀ i j, i<j → Together (projection L i j) (e i) (e j) ∨
    Matching (projection L i j) (e i) (e j)

theorem weighted {L : List (Box d)} {e : Marshjay.Colors d} (t : Mixed L e) :
    Criterion L (fun i => heavy (e i)) := by
  intro i j n
  rcases t i j n with a|b
  · exact locked a
  exact matched b

theorem bound {L : List (Box d)} {e : Marshjay.Colors d} (t : Mixed L e)
    (u : 0<k) (h : ∀ x, tally L x=k) : 2^d+(k-1)≤L.length :=
  Copperjay.weighted h u (weighted t)

theorem strict {L : List (Box d)} {e : Marshjay.Colors d} (t : Mixed L e)
    (h : Double L) : 2^d<L.length := Copperjay.strict h (weighted t)

def Outside (e : Marshjay.Colors d) (b : Box d) :=
  ∀ i, tag (coord b i)≠e i

def SingleClass (L : List (Box d)) (e : Marshjay.Colors d) :=
  ∀ b∈L, (∀ i, tag (coord b i)=e i) ∨ Outside e b

theorem single {L : List (Box d)} {e : Marshjay.Colors d} (s : SingleClass L e) :
    Mixed L e := by
  intro i j _
  apply Or.inl
  rintro _ _ ⟨b,t,rfl,rfl⟩
  rcases s b t with p|p
  · exact ⟨fun _ => p j,fun _ => p i⟩
  exact ⟨fun m => (p i m).elim,fun m => (p j m).elim⟩

end Ternary.Ospreyjay
