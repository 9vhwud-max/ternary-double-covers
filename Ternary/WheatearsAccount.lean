import Ternary.WheatearsCut

/-! The second digit equals the parity of all pressured prescribed stars. -/
namespace Ternary.Wheatears
open Lower Chart
set_option maxHeartbeats 3280000
set_option maxRecDepth 4096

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
variable {i : Fin d} {N : List (Box d)} {Y : Path (Fin d)}
open Songlark Treepie
open Tinkerbird
open Trogon Elepaio
open Redstart
open Stilts
def stars {I : Type} (X : Path I) := X.filterMap (fun e => if e.2=none then some e.1 else none)

theorem starts (X : Path (Fin d)) : Within X (stars X) := by
  intro i h
  obtain ⟨⟨k,u⟩,t,e⟩ := List.mem_filterMap.mp h
  cases u with
  | none =>
    have a : k=i := Option.some.inj e
    subst k;exact t
  | some u => simp at e

theorem rename {I J : Type} (f : I → J) (X : Path I) :
    stars (relabel f X)=(stars X).map f := by
  induction X with
  | nil => rfl
  | cons e X ih =>
    obtain ⟨i,u⟩ := e
    cases u <;> simp [stars,relabel] at ih ⊢ <;> exact ih

theorem empty_digit (z : mass id A []=0) (x : Window d) :
    CometCore.bit A x=hits A (stars []) x%2 := by
  rw [mass_empty] at z
  obtain rfl := List.eq_nil_of_length_eq_zero z
  simp [CometCore.bit,hits,stars]

theorem account (s : Valid X) (p : FlareCut.Balanced A) (z : mass id A X=0)
    {w : Window d} (a : Along X w) :
    CometCore.bit A w=hits A (stars X) w%2 := by
  induction d with
  | zero =>
    cases X with
    | nil => exact empty_digit z _
    | cons b _ => exact Fin.elim0 b.1
  | succ d ih =>
    cases X with
    | nil => exact empty_digit z _
    | cons b Z =>
      obtain ⟨j,u⟩ := b
      obtain ⟨f,c⟩ := List.nodup_cons.mp s
      obtain ⟨Y,rfl⟩ := shrink_path j f
      obtain ⟨x,t,rfl⟩ := unlift a
      have v := zero_marks z a
      rw [mass_cut] at z
      have g := ih (original (old_inj j) c) (take_even p _ _) z t
      cases u with
      | some u =>
        change _=hits A (stars (relabel (old j) Y)) _%2
        rw [rename,project,LimeHue.fixedBit]
        exact g
      | none =>
        change _=hits A (j::stars (relabel (old j) Y)) _%2
        rw [rename,digit p v]
        change CometCore.bit (singles A j) x=hits (singles A j) (stars Y) x%2 at g
        rw [g]
        have y := project x (stars Y) A j none
        change hits A _ _=hits (singles A j) (stars Y) x at y
        unfold hits at y ⊢
        rw [total_cons,y]
        omega

end Ternary.Wheatears
