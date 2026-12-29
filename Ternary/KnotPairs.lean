import Ternary.SnowfinchDiameter

/-! Count neighbor pairs around each occurrence, with repeated boxes allowed. -/
namespace Ternary.Knot
open Lower Chart
set_option maxHeartbeats 4360000
set_option maxRecDepth 4366

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd Scaup
open Active.Refine.Foot.Offset.Carrier
open Weka Cisticola
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
variable {i : Fin d} {v : Fin 3} {u : Cut}
open Skatebird Forktail Stoneturner Saltator
variable {s t : Side}
open Mangotree Turnstone Chart.Step
variable {r : Layout d}
open Crestedlark
variable {k : Nat}
variable {p q : Nat}
open Coppersmith Duskywing
variable {A B : List (Box d)}
open Silverbill
open Waterthrush
variable {I : List (Fin d)}
open Silverwing
variable {C : List (Box d)}
open Owlfinch
open Seagull
open Beardedreedling
open Smew
open Snowfinch
noncomputable def deg (L : List (Box d)) (b : Box d) :=
  width b (L.erase b)

noncomputable def moment (L : List (Box d)) :=
  total L (fun b => deg L b*deg L b)

noncomputable def adjacent (b c a : Box d) := adj b c*adj b a

theorem hand (L : List (Box d)) : total L (deg L)=2*CometInd.edges L := by
  have f (b : Box d) (m : b∈L) : total L (adj b)=adj b b+deg L b := by
    rw [total_perm (List.perm_cons_erase m),total_cons]
    rfl
  have s := Waterthrush.index L
  rw [Sittella.sum_eq f,total_plus] at s
  exact Nat.add_left_cancel s

theorem pairs (b : Box d) (A : List (Box d)) :
    2*duos A (adjacent b)+width b A=width b A*width b A := by
  have f (c : Box d) : adjacent b c c=adj b c := by unfold adjacent adj;split <;> rfl
  have s (c a : Box d) : adjacent b c a+adjacent b a c=2*adjacent b c a := by
    rw [show adjacent b a c=adjacent b c a by unfold adjacent;ac_rfl];omega
  have g (c : Box d) : total A (adjacent b c)=adj b c*width b A := by
    change total A (fun a => adj b c*adj b a) = _
    rw [total_scale];rfl
  have e := Tuftedduck.aggregate A (adjacent b)
  simp only [g,f,s,Mangotree.scale,Nat.mul_comm _ (width b A),total_scale] at e
  change width b A*width b A=width b A+2*duos A (adjacent b) at e
  omega

theorem all_pairs (k : Nat) (b : Box d) (A : List (Box d)) :
    duos A (badPair k b) ≤ duos A (adjacent b) := by
  apply Pinkfoot.duo_le
  intro c _ a _
  unfold badPair
  split
  · next v => simp [adjacent,adj,v.1,v.2.1]
  · exact Nat.zero_le _

end Ternary.Knot
