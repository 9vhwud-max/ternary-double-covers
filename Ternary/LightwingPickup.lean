import Ternary.GoosefinchPairs

/-! Pay at one source on each line. -/
namespace Ternary.Lightwing
open Lower Chart
set_option maxHeartbeats 5950000
set_option maxRecDepth 5956

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}
open Plover Heron Pine Auk Brant
variable {i j k l : Fin d} {v z : Window d}
open scoped Classical
open Whiteneck
open Violetcap
open Specklewing
open Moorhen Olivewing Bluehood Redcrest Ridgetop Tigerfinch Topaza Grayhood
variable {m : Fin d} {q r : Nat} {a : Ink}
open Capercaillie
open Screamer
open Goosefinch

/-- Send all three offers to just the source with the assigned letter. -/
def pickup (k : Fin d) (a : Ink) (f : Weight d) (v : Window d) :=
  if axis v k=some a then trio k f v else 0

theorem pickup_cost (k : Fin d) (a : Ink) (f : Weight d) :
    Brant.tally (pickup k a f) ≤ Brant.tally f := by
  apply Nat.le_trans (m:=Brant.tally (tailCost k f))
  · apply Yellowwing.together (k:=k)
    · intro x h; simp [pickup,h]
    · intro x h; simp [tailCost,h]
    intro x
    have ha : a=0 ∨ a=1 ∨ a=2 := (by decide : ∀ u : Ink, u=0 ∨ u=1 ∨ u=2) a
    rcases ha with rfl|rfl|rfl <;>
      simp [trio,sum3,pickup,tailCost,child,axis_put_self,put_twice]
  apply census_mono
  intro x
  unfold tailCost; split <;> omega

noncomputable def claimAt (L : List (Box d)) (q r : Nat) (i k : Fin d) (v : Window d) :=
  sum3 (fun a => pickup k a (fun z => offer L q r a z i k) v)

theorem claim_ray (p : Ray L v z i k) (g : rowLoss L i v ≤ q) (r : Nat) :
    linePrice L r k v ≤ claimAt L q r i k v := by
  obtain ⟨a,t,ha,_,rfl⟩ := p.step
  have hv : child (child v k t) k a=v := by
    rw [child,child,put_twice,←ha,put_back]
  have he : Entry L q a (child v k t) i k := by
    constructor <;> rw [hv] <;> assumption
  apply Nat.le_trans _ (one3 (fun a => pickup k a (fun z => offer L q r a z i k) v) a)
  rw [pickup,ite_eq_left ha]
  apply Nat.le_trans _ (one3 (fun t => offer L q r a (child v k t) i k) t)
  rw [offer,ite_eq_left he,child,line_fixed]
  exact Nat.le_refl _

end Ternary.Lightwing
