import Ternary.SereinEntryPrice

/-! Separation on a proper subspace of row tests. -/
namespace Ternary.SereinTail
open Cycle Lift
set_option maxHeartbeats 11280000
set_option maxRecDepth 11286

open Lower Chart Lapwing
open scoped Classical
variable {n k d : Nat}
open SereinWord (dot)
open SereinForm (V base plus form)
variable {α β : Type}
open SereinAngle (bit agree yes no)
variable {U : G k → V d} {v : V d}
open SereinEntry (Linear Free Iso Orth Frame)
variable {P : V d → G n}
structure Probe (P : V d → G n) : Prop where
  zero : P (base d)=zeroG n
  add : ∀ x y, P (plus x y)=op (P x) (P y)
  witness : ∀ y, P y≠zeroG n → ∃ z, P z=zeroG n ∧ form z y=true

def Good (P : V d → G n) (U : G k → V d) := ∀ b, P (U b)=zeroG n → b=zeroG k

theorem inj (q : Probe P) (l : Linear U) (g : Good P U) :
    ∀ a b, P (U a)=P (U b) → a=b := by
  intro a b e
  exact SereinWord.cancel.mp (g (op a b) (by rw [l.2,q.add,e,SereinWord.self]))

theorem fibre (q : Probe P) (l : Linear U) (g : Good P U) :
    2^k*total (columns d) (fun v => bit (P v=zeroG n)*bit (Orth U v))=
    total (columns d) (fun v => bit (P v=zeroG n)) := by
  apply SereinEntry.weighted l
  intro b e
  obtain ⟨z,a,h⟩ := q.witness (U b) (fun c => e (g b c))
  exact ⟨z,h,fun x => by rw [q.add,a,Lapwing.nil_right]⟩

end Ternary.SereinTail
