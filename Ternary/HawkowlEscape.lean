import Ternary.HawkowlStep

/-! Functions pinned in one active star escape through that axis. -/
namespace Ternary.Hawkowl
open Lower Chart
set_option maxHeartbeats 3760000
set_option maxRecDepth 4096

open scoped Classical
open Torrentduck Shortwing Coalcrest
variable {d : Nat} {x : Window d} {s : Cut} {q : Window d}
def Pin : {n : Nat} → Window n → (Window n → Prop) → Prop
  | 0,_,_ => False
  | _+1,(t,q),R =>
    ((∃ i, t=some i) ∧ ∀ x, R x → x.1=none) ∨
    (∃ S, Pin q S ∧ ∀ x, R x → S x.2)

theorem tail_zero {t : Cut} {f : Window (d+1) → Int}
    (e : ∀ u, f (u,x)=0) (r : ∀ u, run (n:=d+1) (t,q) f (u,x)=0) (u : Cut) :
    run q (fun z => f (u,z)) x=0 := by
  cases t with
  | none => exact r u
  | some i =>
    have k := r u
    rw [run,e,Int.zero_add] at k
    exact Classical.byContradiction fun z => Int.mul_ne_zero (sign_ne i u) z k

theorem escape {R : Window d → Prop} (h : Pin q R) (f : Window d → Int)
    (a : Sparse f R) (b : Sparse (run q f) R) : ∀ x, f x=0 := by
  induction d with
  | zero => exact False.elim h
  | succ d ih =>
    obtain ⟨t,p⟩ := q
    rw [Pin] at h
    rintro ⟨u,y⟩
    rcases h with ⟨⟨i,rfl⟩,c⟩|⟨S,h,c⟩
    · have n (j : Fin 3) (z) : ¬R (some j,z) := by
        intro v
        have t : some j=(none : Cut) := c _ v
        contradiction
      cases u with
      | some j => exact a _ (n j y)
      | none =>
        have v := b _ (n i y)
        have r : (fun z => f (some i,z))=fun _ => 0 := funext (fun z => a _ (n i z))
        rw [run,r,on_zero,Int.mul_zero,Int.add_zero] at v
        simpa [perm] using v
    have e (z) (k : ¬S z) (v) : f (v,z)=0 := a _ (fun l => k (c _ l))
    exact ih h (fun z => f (u,z)) (fun z k => e z k u)
      (fun z k => tail_zero (t:=t) (q:=p) (f:=f) (x:=z) (e z k)
        (fun v => b _ (fun l => k (c _ l))) u) y

end Ternary.Hawkowl
