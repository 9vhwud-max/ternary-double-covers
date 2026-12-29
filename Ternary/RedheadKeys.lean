import Ternary.KnotLogarithmic

/-! A key remembers each singleton side exactly but forgets every pair colour. -/
namespace Ternary.Redhead
open Lower Chart
set_option maxHeartbeats 4370000
set_option maxRecDepth 4376

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd Scaup
open Active.Refine.Foot.Offset.Carrier
open Weka Cisticola Forktail Stoneturner Saltator Frogmouth
variable {d : Nat} {x y : Window d} {a b c : Box d} {L A B : List (Box d)}
variable {s t : Side} {u : Cut} {k : Nat}
open Chart.Step Mangotree Duskywing Coppersmith Crestedlark Turnstone
def kind : Side → Cut
  | .one j => some j
  | .omitOne _ => none

def key : {n : Nat} → Box n → Window n
  | 0,_ => ()
  | _+1,(s,b) => (kind s,key b)

theorem side_equal (s t : Side) (e : kind s=kind t) :
    Hits s t ∧ isPair s=isPair t ∧ ∀ u, first s t u=first t s u := by
  refine ⟨?_,?_,?_⟩
  · revert e;cases s <;> cases t <;> rename_i i j <;> revert i j <;> decide +kernel
  · revert e;cases s <;> cases t <;> rename_i i j <;> revert i j <;> decide +kernel
  intro u
  cases u with
  | none => revert e;cases s <;> cases t <;> rename_i i j <;> revert i j <;> decide +kernel
  | some l => revert l e;cases s <;> cases t <;> rename_i i j <;> revert i j <;> decide +kernel

theorem on_edge (s t : Side) (h : Hits s t) (v : isPair s=isPair t) :
    kind s=kind t := by
  revert h v
  cases s <;> cases t <;> rename_i i j <;> revert i j <;> decide +kernel

theorem homogeneous_key (v : live b c) (h : ¬MixedAxis b c) : key b=key c := by
  induction d with
  | zero => rfl
  | succ d ih =>
    obtain ⟨s,b⟩ := b
    obtain ⟨t,c⟩ := c
    obtain ⟨p,q⟩ := meet_head v
    rw [MixedAxis] at h
    have e := on_edge s t p (Classical.byContradiction (fun u => h (.inl u)))
    rw [key,key,e,ih q (fun u => h (.inr u))]

theorem same_end (h : key b=key c) (x : Window d) : endMark x b c=endMark x c b := by
  induction d with
  | zero => rfl
  | succ d ih =>
    obtain ⟨s,b⟩ := b
    obtain ⟨t,c⟩ := c
    obtain ⟨u,x⟩ := x
    rw [key,key] at h
    obtain ⟨z,e⟩ := Prod.mk.inj h
    rw [(Stoneturner.line s t u b c x).1,(Stoneturner.line t s u c b x).1,
      (side_equal s t z).2.2 u,ih e]

theorem clique (e : key b=key c) : live b c := by
  induction d with
  | zero => exact ⟨(),Nat.one_ne_zero⟩
  | succ d ih =>
    obtain ⟨s,b⟩ := b
    obtain ⟨t,c⟩ := c
    rw [key,key] at e
    obtain ⟨q,r⟩ := Prod.mk.inj e
    obtain ⟨i,u⟩ := (side_equal s t q).1
    obtain ⟨x,v⟩ := ih r
    refine ⟨(i,x),?_⟩
    rw [Forktail.product]
    exact Nat.mul_ne_zero u v

end Ternary.Redhead
