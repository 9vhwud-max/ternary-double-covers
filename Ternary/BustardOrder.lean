import Ternary.BustardArms

/-! Move an arbitrary triple into test position. -/
namespace Ternary.Bustard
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
open Fruitcrow
variable {C : List (Box (d+3))} {P Q : List (Box d)}
  {a b : Fin 3} {x : Point d}

def identity (d : Nat) : Order d := ⟨id,id,fun _ => rfl,fun _ => rfl⟩

def forceAt (R : Order d) (i y : Fin d) : Order d where
  read x := R.read (Nighthawk.exchange i (R.back y) x)
  back x := Nighthawk.exchange i (R.back y) (R.back x)
  left x := by rw [undo,R.left]
  right x := by rw [R.right,undo]

theorem placed (R : Order d) (i y : Fin d) : (forceAt R i y).read i=y := by
  simp [forceAt,Nighthawk.exchange,R.left]

theorem remains (R : Order d) {i j y : Fin d} (e : i≠j) (h : R.read i≠y) :
    (forceAt R j y).read i=R.read i := by
  have k : i≠R.back y := by intro v;rw [v,R.left] at h;contradiction
  simp [forceAt,Nighthawk.exchange,e,k]

theorem double_order {a b i j : Fin d} (e : a≠b) (h : i≠j) :
    ∃ R : Order d, R.read a=i ∧ R.read b=j := by
  let R := forceAt (identity d) a i
  have t : R.read a=i := placed _ _ _
  exact ⟨forceAt R b j, (remains R e (by rw [t];exact h)).trans t,placed _ _ _⟩

theorem three_order {i j k : Fin (d+3)} (a : i≠j) (b : i≠k) (c : j≠k) :
    ∃ R : Order (d+3), R.read (pivot d)=i ∧ R.read 0=j ∧ R.read (second d)=k := by
  obtain ⟨R,r,s⟩ := double_order (show (0 : Fin (d+3))≠second d by simp [second]) c
  have u : (0 : Fin (d+3))≠pivot d := by intro e;have := congrArg Fin.val e;change 0=2 at this;contradiction
  have v : second d≠pivot d := by intro e;have := congrArg Fin.val e;change 1=2 at this;contradiction
  exact ⟨forceAt R (pivot d) i,placed _ _ _,
    (remains R u (by rw [r];exact Ne.symm a)).trans r,
    (remains R v (by rw [s];exact Ne.symm b)).trans s⟩

theorem order_panel (R : Order d) (p : Panel A) : Panel (A.map (reorder R.read)) :=
  ordered_panels R (V:=[A]) (by simpa using p) _ List.mem_cons_self

theorem order_twice (R : Order d) (t : Twice A) : Twice (A.map (reorder R.read)) := by
  intro y;rw [same_tally];exact t _

theorem order_arc (R : Order d) {i j : Fin d} :
    broad (A.map (reorder R.read)) i j ↔ broad A (R.read i) (R.read j) := by
  have h := ordered_flag R A i j
  unfold Nighthawk.flag at h
  split at h <;> split at h <;> simp_all

end Ternary.Bustard
