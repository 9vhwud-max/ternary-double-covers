import Ternary.SilvereyePure

/-! Parking wide ticket sides when ordinary singleton coordinates disappear. -/
namespace Ternary.Silvereye
open Lower Chart
set_option maxHeartbeats 2730000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Kittiwake
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
variable {C : List (Ticket d)} {P Q : Ticket d} {S : Fin d → Prop}
  {D : List (Ticket (d+1))} {i : Fin (d+1)}

def NarrowOn (P : Ticket d) (S : Fin d → Prop) := ∀ j, S j → width (P j)≤2

def SimpleOn (P : Ticket d) (S : Fin d → Prop) :=
  ∀ j, S j → width (P j)≤2 ∨ Letters (P j)

def Inactive (C : List (Ticket d)) (S : Fin d → Prop) := ∀ P∈C, NarrowOn P S

/-- Apart from the first ticket, three-letter sides are confined to
coordinates that no longer have ordinary singleton occurrences. -/
def Waiting (C : List (Ticket d)) (S : Fin d → Prop) :=
  Stack C ∧ Inactive C.tail S

variable {R : Fin (d+1) → Prop} {u : Cut} {T : Fin d → Prop}

theorem inactive_down (h : Inactive D R) (m : ∀ j, T j → R (old i j)) :
    Inactive (route D i u) T := by
  intro P hP j a
  obtain ⟨Q,g,_,rfl⟩ := on_route.mp hP
  exact h _ g _ (m j a)

theorem rest_inactive (h : Inactive C S) : Inactive C.tail S :=
  by
    cases C with
    | nil => exact h
    | cons P C => exact fun _ m => h _ (List.mem_cons_of_mem _ m)

theorem waiting_down (h : Waiting D R) (m : ∀ j, T j → R (old i j)) :
    Waiting (route D i u) T := by
  refine ⟨stack_route h.1 _ _,?_⟩
  cases D with
  | nil => simp [Inactive,Kittiwake.route]
  | cons P D =>
    have hh := inactive_down (u:=u) (D:=D) h.2 m
    rw [exact_route]
    split
    · exact hh
    exact rest_inactive hh

/-- If a mixed coordinate is three-letter on any ticket, use that
coordinate. Its star discards the only potentially active ticket. -/
theorem discharge (h : Waiting D R) (m : R i)
    (t : BinaryAt D i → Inactive D R) : Inactive (route D i none) (sub i R) := by
  by_cases b : BinaryAt D i
  · exact inactive_down (t b) (fun _ h => h)
  cases D with
  | nil => exact False.elim (b (by simp [BinaryAt]))
  | cons P D =>
    have hp : Letters (P i) := by
      apply (h.1.1 i).resolve_left
      intro y
      apply b
      intro Q e
      rcases List.mem_cons.mp e with rfl|a
      · exact y
      exact h.2 Q a _ m
    rw [exact_route,ite_eq_right (fun hn => (hp none).mp hn rfl)]
    exact inactive_down (D:=D) h.2 (fun _ h => h)

theorem push_guard {V : Ticket (d+1)} (h : Stack C) (a : Inactive C (sub i R))
    (hp : SimpleOn V R) : Stack (guardRow R i V::C) := by
  have out (j : Fin d) (e : ¬R (old i j)) : Letters (guardRow R i V j) := by
    intro u; simp [guardRow,e]
  refine ⟨?_,?_ ,h⟩
  · intro j
    by_cases e : R (old i j)
    · have he : guardRow R i V j=V (old i j) := by funext u;simp [guardRow,e]
      rw [he];exact hp _ e
    exact .inr (out j e)
  intro Q hQ j
  by_cases e : R (old i j)
  · exact .inl (a Q hQ _ e)
  exact .inr (out j e)

theorem fixed_guard {V : Ticket (d+1)} (h : Inactive C (sub i R))
    (hp : NarrowOn V R) : Inactive (guardRow R i V::C) (sub i R) := by
  intro Q hQ
  rcases List.mem_cons.mp hQ with rfl|hQ
  · exact fun j e => (guards V (i:=i) (S:=R) j (hp _)).2 e
  exact h _ hQ

end Ternary.Silvereye
