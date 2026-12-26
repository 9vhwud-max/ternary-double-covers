import Ternary.KittiwakeSplit

/-! Two narrow tickets fit even if the cut coordinate has become pure. -/
namespace Ternary.Kittiwake
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}


variable {C : List (Ticket (d+1))} {S : Fin (d+1) → Prop} {i : Fin (d+1)}

def guardRow (S : Fin (d+1) → Prop) (i : Fin (d+1)) (P : Ticket (d+1)) : Ticket d :=
  fun j u => if S (old i j) then P (old i j) u else u≠none

theorem guards (P : Ticket (d+1)) (j : Fin d)
    (h : S (old i j) → width (P (old i j)) ≤ 2) :
    (¬sub i S j → ¬guardRow S i P j none) ∧
    (sub i S j → width (guardRow S i P j) ≤ 2) := by
  constructor
  · intro z
    simp [guardRow,show ¬S (old i j) from z]
  intro m
  rw [show guardRow S i P j = P (old i j) by
    funext u;simp [guardRow,show S (old i j) from m]]
  exact h m

theorem covered (p : FlareCut.Balanced L) (m : ∀ j, Solo L j → S j) {x : Window d}
    (y : Source L U i (KiteFace.star i x)) {P : Ticket (d+1)}
    (g : fitsOn S P (KiteFace.star i x)) : passes (guardRow S i P) x := by
  intro j
  unfold guardRow
  split
  · next h =>
      have z := g _ h
      rw [KiteFace.star,old_window] at z
      exact z
  next h =>
    intro n
    have w : display L U i (old i j) none := ⟨_,y,(old_window x i none j).trans n⟩
    exact h (m _ (star_solo p w (Ne.symm (old_ne i j))))

theorem issue_pair (p : FlareCut.Balanced L) (m : ∀ j, Solo L j → S j)
    (t : LeanStock C S) (e : S i) (z : Two L U S i) :
    ∃ F, Repairs L U i F ∧ Fee L C i F ∧ LeanStock (F ++ route C i none) (sub i S) := by
  have w := lean_price t e
  by_cases r : Tri L i
  · obtain ⟨P,Q,h,g⟩ := z
    refine ⟨[guardRow S i P,guardRow S i Q],?_,?_,?_⟩
    · intro x a b
      have y := issued p i x a b
      rcases g _ y with u|v
      · exact ⟨_,List.mem_cons_self,covered p m y u⟩
      exact ⟨_,by exact List.mem_cons_of_mem _ List.mem_cons_self,covered p m y v⟩
    · have := reach_tri r
      have u : live L≤1 := by unfold live;split <;> decide
      simp only [Fee,List.length_cons,List.length_nil]
      omega
    intro X hx j
    simp only [List.cons_append,List.nil_append,List.mem_cons] at hx
    rcases hx with rfl|rfl|a
    · exact guards _ j (fun g => (h _ g).1)
    · exact guards _ j (fun g => (h _ g).2)
    exact lean_down t _ _ _ a j
  refine ⟨[],?_,?_,lean_down t i none⟩
  · exact fun x a b => (r (loss p i x a b).1).elim
  have := reach_base L i
  unfold Fee
  rw [List.length_nil];omega

end Ternary.Kittiwake
