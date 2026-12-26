import Ternary.KittiwakeStock

/-! Ordered display constraints and their interaction with the tickets. -/
namespace Ternary.Kittiwake
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}


def Before (S : Fin d → Prop) (f : Fin d → Nat) (i j : Fin d) :=
  S i ∧ S j ∧ i≠j ∧ f i ≤ f j

/-- When two successive sources can both send a wide ticket to the
same future coordinate, the first ticket must miss the second star. -/
structure OrderOK (A M : List (Box d)) (S : Fin d → Prop) (f : Fin d → Nat) : Prop where
  cap : ∀ i j, Before S f i j → width (display A M i j) ≤ 3
  separate : ∀ i k j, Before S f i k → Before S f k j → i≠j →
    display A M i k none → 2 < width (display A M i j) → width (display A M k j) ≤ 2

def Links (A M : List (Box d)) (S : Fin d → Prop) (f : Fin d → Nat)
    (C : List (Ticket d)) :=
  ∀ P∈C, ∀ k j, Before S f k j → P k none → 2 < width (P j) → width (display A M k j) ≤ 2

structure State (A M : List (Box d)) (S : Fin d → Prop) (f : Fin d → Nat)
    (C : List (Ticket d)) : Prop where
  mixed : ∀ i, Solo A i → S i
  order : OrderOK A M S f
  stock : Stock C S
  links : Links A M S f C

def sub {α : Type} (i : Fin (d+1)) (s : Fin (d+1) → α) (j : Fin d) := s (old i j)

variable {i : Fin (d+1)} {S : Fin (d+1) → Prop} {f : Fin (d+1) → Nat}
  {C : List (Ticket (d+1))} {P : Fin d → Prop} {u : Cut}

theorem before_up {j k : Fin d} (h : Before (sub i S) (sub i f) j k) :
    Before S f (old i j) (old i k) :=
  ⟨h.1,h.2.1,fun e => h.2.2.1 (old_inj i _ _ e),h.2.2.2⟩

theorem order_down (s : OrderOK L U S f) (r : Pull L U i A M)
    (g : ∀ j, P j → S (old i j)) : OrderOK A M P (sub i f) := by
  have b {j k} (t : Before P (sub i f) j k) : Before S f (old i j) (old i k) :=
    before_up ⟨g _ t.1,g _ t.2.1,t.2.2⟩
  constructor
  · exact fun j k t => Nat.le_trans (width_le (shown r j k)) (s.cap _ _ (b t))
  intro j k l a c n x y
  exact Nat.le_trans (width_le (shown r k l)) (s.separate _ _ _ (b a) (b c)
    (fun e => n (old_inj i _ _ e)) (shown r _ _ _ x) (Nat.lt_of_lt_of_le y (width_le (shown r j l))))

theorem continued (s : State L U S f C) (c : Child L i A) (r : Pull L U i A M)
    (u : Cut) : State A M (sub i S) (sub i f) (route C i u) := by
  refine ⟨fun j h => s.mixed _ (solo_old c h),order_down s.order r (fun _ h => h),
    stock_down s.stock _ _,?_⟩
  intro Q m k j a e t
  obtain ⟨P,g,_,rfl⟩ := on_route.mp m
  exact Nat.le_trans (width_le (shown r k j)) (s.links _ g _ _ (before_up a) e t)

end Ternary.Kittiwake
