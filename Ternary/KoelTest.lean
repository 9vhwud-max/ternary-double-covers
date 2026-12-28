import Ternary.KoelSample

/-! Choose a reduced certificate in any letter layer. -/
namespace Ternary.Koel
open Lower Chart
set_option maxHeartbeats 2930000
set_option maxRecDepth 4096

open Poliolimnas Greylag
open Bluebill
def Certified (c : Nat) (x y z : Note) :=
  ∃ t u v w, t≤c ∧ t%2=c%2 ∧ (2≤c → 2≤t) ∧
    Under u x ∧ Under v y ∧ Under w z ∧ Test t u v w

theorem certified {c : Nat} {x y z : Note}
    (a : ValidNote c x) (b : ValidNote c y) (g : ValidNote c z)
    (u : c=0 → Boost x ∨ Boost y ∨ Boost z) : Certified c x y z := by
  by_cases m : c=0
  · subst c
    obtain ⟨i,hi,_⟩ := normalized a (Nat.le_refl 0) (by decide)
    obtain ⟨j,hj,_⟩ := normalized b (Nat.le_refl 0) (by decide)
    obtain ⟨k,hk,_⟩ := normalized g (Nat.le_refl 0) (by decide)
    rcases u rfl with t|t|t
    · exact ⟨0,_,_,_,by decide,rfl,id,full_under a t,hj,hk,zero_a j k⟩
    · exact ⟨0,_,_,_,by decide,rfl,id,hi,full_under b t,hk,zero_b i k⟩
    exact ⟨0,_,_,_,by decide,rfl,id,hi,hj,full_under g t,zero_c i j⟩
  by_cases n : c=1
  · subst c
    obtain ⟨i,hi⟩ := compact a rfl (Nat.le_refl 1) (by decide)
    obtain ⟨j,hj⟩ := compact b rfl (Nat.le_refl 1) (by decide)
    obtain ⟨k,hk⟩ := compact g rfl (Nat.le_refl 1) (by decide)
    exact ⟨1,_,_,_,by decide,rfl,id,hi,hj,hk,one i j k⟩
  by_cases f : c%2=1
  · obtain ⟨i,hi⟩ := compact a f (by omega : 3≤c) (by decide)
    obtain ⟨j,hj⟩ := compact b f (by omega : 3≤c) (by decide)
    obtain ⟨k,hk⟩ := compact g f (by omega : 3≤c) (by decide)
    exact ⟨3,_,_,_,by omega,by omega,by omega,hi,hj,hk,three i j k⟩
  obtain ⟨i,hi,_⟩ := normalized a (by omega : 2≤c) (by decide)
  obtain ⟨j,hj,_⟩ := normalized b (by omega : 2≤c) (by decide)
  obtain ⟨k,hk,_⟩ := normalized g (by omega : 2≤c) (by decide)
  exact ⟨2,_,_,_,by omega,by omega,by omega,hi,hj,hk,two i j k⟩

end Ternary.Koel
