import Ternary.KittiwakeBuild

/-! Keep the same choice of two rectangles on an entire projection. -/
namespace Ternary.Kittiwake
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}


def fitsOn (S : Fin d → Prop) (P : Ticket d) (x : Window d) :=
  ∀ j, S j → P j (axis x j)

def closePair (S : Fin d → Prop) (P Q : Ticket d) :=
  ∀ j, S j → width (P j) ≤ 2 ∧ width (Q j) ≤ 2

/-- Two *whole* rectangles, not a fresh choice for every coordinate.
Only the coordinates in S are tested. The source itself is always starred. -/
def Two (A M : List (Box d)) (S : Fin d → Prop) (i : Fin d) :=
  ∃ P Q : Ticket d, closePair S P Q ∧
    ∀ x, Source A M i x → fitsOn S P x ∨ fitsOn S Q x

/-- Every nonempty subset admits a first cut. The order need
not be specified or stable when passing to a smaller subset. -/
def Peel (A M : List (Box d)) (R : Fin d → Prop) :=
  ∀ S : Fin d → Prop, (∀ j, S j → R j) → (∃ j, S j) → ∃ i, S i ∧ Two A M S i

theorem peel_down {R : Fin (d+1) → Prop} {T : Fin d → Prop} {i : Fin (d+1)}
    (s : Peel L U R) (r : Pull L U i A M) (h : ∀ j, T j → R (old i j)) :
    Peel A M T := by
  intro S st e
  let V (k : Fin (d+1)) := ∃ j, S j ∧ old i j=k
  have v (j) (a : S j) : V (old i j) := ⟨j,a,rfl⟩
  obtain ⟨k,t⟩ := e
  obtain ⟨_,⟨l,a,rfl⟩,P,Q,b,g⟩ := s V
    (by rintro _ ⟨j,w,rfl⟩;exact h _ (st _ w)) ⟨_,v k t⟩
  refine ⟨l,a,dropAt i P,dropAt i Q,fun j m => b _ (v j m),?_⟩
  intro x z
  obtain ⟨y,f,u⟩ := r _ _ z
  have carry (Z : Ticket (d+1)) (hz : fitsOn V Z y) : fitsOn S (dropAt i Z) x := by
    intro j sj
    exact (u j) ▸ hz _ (v _ sj)
  exact (g y f).imp (carry _) (carry _)

def LeanStock (C : List (Ticket d)) (S : Fin d → Prop) :=
  ∀ P∈C, ∀ j, (¬ S j → ¬P j none) ∧ (S j → width (P j) ≤ 2)

theorem lean_down {C : List (Ticket (d+1))} {S : Fin (d+1) → Prop}
    (s : LeanStock C S) (i : Fin (d+1)) (u : Cut) : LeanStock (route C i u) (sub i S) := by
  intro P m j
  obtain ⟨Q,a,_,rfl⟩ := on_route.mp m
  exact s _ a _

theorem lean_price {C : List (Ticket d)} {S : Fin d → Prop} {i : Fin d}
    (s : LeanStock C S) (e : S i) :
    total C (fun P => width (P i)) ≤ 2*C.length := by
  have h : total C (fun P => width (P i)) ≤ total C (fun _ => 2) :=
    total_le _ _ _ fun _ m => (s _ m i).2 e
  rwa [total_const] at h

end Ternary.Kittiwake
