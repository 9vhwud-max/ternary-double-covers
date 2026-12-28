import Ternary.FruitcrowTable

/-! The three types of saturated planes in the physical cube. -/
namespace Ternary.Fruitcrow
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird
open Curassow
variable {P : List (Box 3)} {V : List (List (Box 3))}

abbrev Letter := Fin 3
def surface (P : List (Box 3)) (a b c : Letter) := read3 P (some a) (some b) (some c)

theorem plane4 (e : Rich V t4) :
    ∃ P∈V, shape P=t4 ∧ ∃ a, Six (fun b c => surface P a b c) := by
  obtain ⟨P,m,h,z,s⟩ := e
  have q := fitting h
  rw [z] at q
  have g : (∃ v, Single P v) ∧ DoubleSide (Row P) ∧ DoubleSide (Row (Row P)) := by
    simpa [fits,t4] using q
  obtain ⟨⟨a,u⟩,b,c⟩ := g
  refine ⟨P,m,z,a,saturate ?_ (fun i => last_bound c _ _) (fun i => mid_bound b _ _)⟩
  have f (y z) : surface P a y z=read3 P none (some y) (some z) := at_fixed u _
  simp only [rSum,f]
  exact s

theorem plane5 (e : Rich V t5) :
    ∃ P∈V, shape P=t5 ∧ ∃ b, Six (fun a c => surface P a b c) := by
  obtain ⟨P,m,h,z,s⟩ := e
  have q := fitting h
  rw [z] at q
  have g : DoubleSide P ∧ (∃ v, Single (Row P) v) ∧ DoubleSide (Row (Row P)) := by
    simpa [fits,t5] using q
  obtain ⟨a,⟨b,u⟩,c⟩ := g
  refine ⟨P,m,z,b,saturate ?_ (fun i => last_bound c _ _) (fun i => first_bound a _ _)⟩
  have f (x z) : surface P x b z=read3 P (some x) none (some z) :=
    (on_cut P (some x) _).trans ((at_fixed (row_fixed u _) _).trans (on_cut P (some x) _).symm)
  simp only [rSum,f]
  exact s

theorem plane6 (e : Rich V t6) :
    ∃ P∈V, shape P=t6 ∧ ∃ c, Six (fun a b => surface P a b c) := by
  obtain ⟨P,m,h,z,s⟩ := e
  have q := fitting h
  rw [z] at q
  have g : DoubleSide P ∧ DoubleSide (Row P) ∧ (∃ v, Single (Row (Row P)) v) := by
    simpa [fits,t6] using q
  obtain ⟨a,b,⟨c,u⟩⟩ := g
  refine ⟨P,m,z,c,saturate ?_ (fun i => mid_bound b _ _) (fun i => first_bound a _ _)⟩
  have f (x y) : surface P x y c=read3 P (some x) (some y) none := by
    have v : Single (Row (crop (some x) P)) c := fun a m => u a (tail_subset _ m)
    have a (o) : read3 P (some x) (some y) o=
        firstBit (crop (some y) (crop (some x) P)) (o,()) :=
      (on_cut P (some x) _).trans (on_cut _ _ _)
    exact (a (some c)).trans ((at_fixed (row_fixed v _) _).trans (a none).symm)
  simp only [rSum,f]
  exact s

end Ternary.Fruitcrow
