import Ternary.WhitecapExposed

/-! The two pieces at the first coordinate of a directed difference. -/
namespace Ternary.Redbird
open Lower Chart
set_option maxHeartbeats 4590000
set_option maxRecDepth 4596

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd Scaup
open Active.Refine.Foot.Offset.Carrier
open Weka Cisticola Forktail Stoneturner Saltator Frogmouth
variable {d : Nat} {x y : Window d} {a b c : Box d} {L A B : List (Box d)}
variable {s t : Side} {u : Cut} {k : Nat}
open Chart.Step Mangotree Duskywing Coppersmith Crestedlark Turnstone
open Redhead
open Velvetwing
open Mountainjay
open Pochard
open Redshank
open Heronbill
variable {M : List (Box d)}
open Quailthrush
open Ploverling
variable {C N : List (Box d)}
open Coucal
open Barnowl
open Whitecap
theorem overlap_side (g : Hits s t) : ∃ u : Side, ∀ i, u.hit i=s.hit i*t.hit i := by
  have w : live (d:=1) (s,()) (t,()) := by
    obtain ⟨i,v⟩ := g
    exact ⟨(i,()),by simpa [inter,hit] using v⟩
  obtain ⟨⟨u,_⟩,e⟩ := CometInd.meet w
  refine ⟨u,fun i => ?_⟩
  simpa [inter,hit] using congrFun e.symm (i,())

/-- The discarded strip on one axis is either empty or one singleton. -/
theorem strip (g : Hits s t) : ∃ k : Fin 3,
    (drop s t=0 ∨ drop s t=1) ∧
    ∀ i, drop s t*(Side.one k).hit i+s.hit i*t.hit i=s.hit i := by
  cases s <;> cases t <;> rename_i i j <;> revert i j <;> decide +kernel

theorem lift_tally (s : Side) (A : List (Box d)) (i : Fin 3) (p : Point d) :
    tally (d:=d+1) (A.map (fun a => (s,a))) (i,p)=s.hit i*tally A p := by
  induction A with
  | nil => exact (Nat.mul_zero _).symm
  | cons b A ih =>
    change s.hit i*hit b p+tally (d:=d+1) (A.map (fun a => (s,a))) (i,p)=
      s.hit i*(hit b p+tally A p)
    rw [ih,Nat.mul_add]

theorem first_piece (g : Hits s t) (b : Box d) :
    ∃ A : List (Box (d+1)), A.length=drop s t ∧
      ∀ i p, tally A (i,p)+s.hit i*t.hit i*hit b p=s.hit i*hit b p := by
  obtain ⟨k,e,f⟩ := strip g
  rcases e with r|r
  · refine ⟨[],r.symm,fun i p => ?_⟩
    simpa [tally,r] using congrArg (· * hit b p) (f i)
  refine ⟨[(.one k,b)],r.symm,fun i p => ?_⟩
  change (Side.one k).hit i*hit b p+0+_= _
  simpa [r,Nat.add_mul] using congrArg (· * hit b p) (f i)

end Ternary.Redbird
