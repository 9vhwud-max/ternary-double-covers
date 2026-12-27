import Ternary.MotmotGlobal

/-! A sparse weighted subgraph in the original coordinates. -/
namespace Ternary.Motmot
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Hawfinch Icterine Jay Kea Lyrebird
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


noncomputable def due (A : List (Box d)) (R : List (Fin d)) (i : Fin d) :=
  if Separate A (fun x => x∈R) i then 4 else if singlesAt A i≤8 then 3 else 0

noncomputable def rate (A : List (Box d)) (E : Fin d → Fin d → Prop) (i j : Fin d) :=
  if E i j then fee A i j else 0

structure Account (A : List (Box d)) (R : List (Fin d)) (E : Fin d → Fin d → Prop) : Prop where
  once : R.Nodup
  four : 4≤R.length
  rich : ∀ i∈R, Rich A i
  edge : ∀ i j, E i j → i∈R ∧ j∈R ∧ Joint A i j
  incoming : ∀ j∈R, (R.filter (fun i => decide (E i j))).length+2≤singlesAt A j
  outgoing : ∀ i∈R, due A R i ≤ total R (rate A E i)
  balance : total R (due A R)≤total R (capacity A)

variable {n : Nat} {B N : List (Box (n+1))} {f : Fin (n+1) → Fin d}
  {r : Box d → Box (n+1)} {T : List (Fin (n+1))}

def Flow (B N : List (Box (n+1))) (T : List (Fin (n+1))) (f : Fin (n+1) → Fin d)
    (i j : Fin d) :=
  ∃ a∈T, ∃ b∈T, f a=i ∧ f b=j ∧ Exit B N a b

theorem flow_iff (p : Frame A B f r) {a b : Fin (n+1)} (x : a∈T) (y : b∈T) :
    Flow B N T f (f a) (f b) ↔ Exit B N a b := by
  constructor
  · rintro ⟨u,_,v,_,h,g,w⟩
    have := p.inj h
    have := p.inj g
    subst u;subst v;exact w
  exact fun e => ⟨a,x,b,y,rfl,rfl,e⟩

theorem fee_frame (p : Frame A B f r) (i j : Fin (n+1)) :
    fee B i j≤fee A (f i) (f j) := by
  have := ticket_frame p j i 0
  have := ticket_frame p j i 1
  have := ticket_frame p j i 2
  unfold fee;omega

theorem capacity_frame (p : Frame A B f r) (i : Fin (n+1)) :
    capacity B i≤capacity A (f i) := by
  have := singles_frame p i
  unfold capacity
  exact Nat.mul_le_mul (by omega) (by omega)

theorem price_frame (p : Frame A B f r) (g : Minimal B N) (a : Axes B T) (i : Fin (n+1)) :
    due A (T.map f) (f i) ≤ demand B N i := by
  have h := g.ledger i
  have u := singles_frame p i
  unfold due demand premium
  split
  · next q =>
    have b : Separate A (Remain B f) (f i) := by
      rintro c hc x y ⟨j,hj,rfl⟩
      exact q c hc x _ (List.mem_map.mpr ⟨j,(a.2 _).mpr hj,rfl⟩)
    have w := separate_frame p b
    rw [ite_eq_left (.inl w),ite_eq_left w]
    omega
  repeat' first | omega | split

end Ternary.Motmot
