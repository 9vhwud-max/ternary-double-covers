import Ternary.SilvereyeIssue
import Ternary.KittiwakeModes

/-! A closed group of permissible wide coordinates and its restriction to later cuts. -/
namespace Ternary.Hamerkop
open Lower Chart
set_option maxHeartbeats 2740000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Kittiwake Silvereye
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
variable {C : List (Ticket d)} {P Q : Ticket d} {S : Fin d → Prop}
  {D : List (Ticket (d+1))} {i : Fin (d+1)}

/-- A team can fund every member by a pair of tickets; the first
may have wide sides only within the team. -/
def Team (A M : List (Box d)) (S G : Fin d → Prop) :=
  ∀ j, S j → G j → Aimed A M S G j

def Play (A M : List (Box d)) (R : Fin d → Prop) :=
  ∀ S : Fin d → Prop, (∀ j, S j → R j) → (∃ j, S j) →
    (∃ i, S i ∧ Three A M S i) ∨ (∃ G, (∃ i, S i ∧ G i) ∧ Team A M S G)

variable {R G : Fin (d+1) → Prop} {j : Fin d}

theorem labels_down {y : Window (d+1)} {x : Window d} {P : Ticket (d+1)}
    (s : ∀ k, S k → R (old i k)) (h : ∀ k, axis y (old i k)=axis x k)
    (z : fitsOn R P y) : fitsOn S (dropAt i P) x :=
  fun k e => (h k) ▸ z _ (s _ e)

theorem three_down (p : Pull L U i A M) (s : ∀ k, S k → R (old i k))
    (h : Three L U R (old i j)) : Three A M S j := by
  obtain ⟨P,Q,W,a,b,c,r⟩ := h
  refine ⟨dropAt i P, dropAt i Q, dropAt i W, fun _ h => a _ (s _ h),
    fun _ h => b _ (s _ h), fun _ h => c _ (s _ h),?_⟩
  intro x m
  obtain ⟨y,f,u⟩ := p _ _ m
  exact (r _ f).imp (labels_down s u) (Or.imp (labels_down s u) (labels_down s u))

theorem team_down (p : Pull L U i A M) (s : ∀ k, S k → R (old i k)) (h : Team L U R G) :
    Team A M S (sub i G) := by
  intro j m e
  obtain ⟨P,Q,a,b,c,r⟩ := h _ (s _ m) e
  refine ⟨dropAt i P, dropAt i Q,fun _ h => a _ (s _ h),
    fun _ h => b _ (s _ h),fun _ h => c _ (s _ h),?_⟩
  intro x u
  obtain ⟨y,f,v⟩ := p _ _ u
  exact (r _ f).imp (labels_down s v) (labels_down s v)

theorem play_down (p : Pull L U i A M) (s : ∀ k, S k → R (old i k)) (h : Play L U R) :
    Play A M S := by
  intro T e ht
  let V (k : Fin (d+1)) := ∃ j, T j ∧ old i j=k
  have v (j) (a : T j) : V (old i j) := ⟨j,a,rfl⟩
  obtain ⟨k,t⟩ := ht
  rcases h V (by rintro _ ⟨j,w,rfl⟩;exact s _ (e _ w)) ⟨_,v k t⟩ with
    ⟨_,⟨l,a,rfl⟩,b⟩|⟨G,⟨_,⟨l,a,rfl⟩,b⟩,c⟩
  · exact .inl ⟨l,a,three_down p v b⟩
  exact .inr ⟨_,⟨l,a,b⟩,team_down p v c⟩

end Ternary.Hamerkop
