import Ternary.GodwitQuad

/-! The four projections of an even all-pair family cannot all be active below mass six. -/
namespace Ternary.Godwit
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Sora

variable {d : Nat} {L : List (Box d)} {F G : Box d → Nat} {i j k l : Fin d}
variable {v w u : Z} {b : Box d}

structure Pure (L : List (Box d)) (F : Box d → Nat) (l i j k : Fin d) : Prop where
  thick : Thick F l
  sections : ∀ v, Sheet L (tap F l v) i j k

theorem Pure.drop (H : Pure L F l i j k) (v : Z) :
    total L (tap F l v) + on (ink L F i j k) ≤ total L F := by
  have t : total L (tap F l v) ≤ total L F := freq_sub L F l v
  by_cases a : total L (tap F l v)=total L F
  · have m : ∀ b ∈ L, tap F l v b=F b := by
      intro x hx
      refine flawless (fun b _ => ?_) a hx
      rcases hit_bit b l v with s|s <;> simp [tap,s]
    have p (x y z) : cells L F i j k x y z%2 = 0 := by
      have u : cells L F i j k x y z=cells L (tap F l v) i j k x y z := by
        apply same; intro b hb
        change F b * touch b i x * touch b j y * touch b k z =
            tap F l v b * touch b i x * touch b j y * touch b k z
        rw [m b hb]
      rw [u]; exact (H.sections v).even x y z
    rw [a,ink_expr]
    simp [sum3,p,on]
  have := on_bit (ink L F i j k); omega

theorem cost4 {q h r u v w a b c : Nat}
    (t : h≤1) (e : r≤3) (s : u+v+w=2*q)
    (x : u+h≤q) (y : v+h≤q) (z : w+h≤q)
    (a' : a+2≤u ∨ a=0) (b' : b+2≤v ∨ b=0) (c' : c+2≤w ∨ c=0)
    (p : 2*r≤a+b+c) :
    3*(h+r)≤2*q := by
  have d : q≥3*h := by omega
  by_cases f : q≥6
  · omega
  by_cases g : h=0
  · rcases a' with l|l <;> rcases b' with m|m <;> rcases c' with n|n <;> omega
  have n : q=3 ∨ q=4 ∨ q=5 := by omega
  rcases n with n|n|n <;> rcases a' with l|l <;> rcases b' with m|m <;>
    rcases c' with o|o <;> omega

def active4 (L : List (Box d)) (F : Box d → Nat) (l i j k : Fin d) :=
  on (ink L F i j k)+(on (ink L F l i j)+on (ink L F l i k)+on (ink L F l j k))

theorem Pure.bound (H : Pure L F l i j k) :
    3*active4 L F l i j k ≤ 2*total L F := by
  unfold active4
  have s : sum3 (fun x => total L (tap F l x))=2*total L F := mass_at L F l 1 H.thick
  apply cost4 (on_bit _) _ s (H.drop 0) (H.drop 1) (H.drop 2)
    (H.sections 0).capacity (H.sections 1).capacity (H.sections 2).capacity
  · have := two_lit L H.thick i j
    have := two_lit L H.thick i k
    have := two_lit L H.thick j k
    simp only [pulse,sum3] at *; omega
  · have := on_bit (ink L F l i j)
    have := on_bit (ink L F l i k)
    have := on_bit (ink L F l j k)
    omega

end Ternary.Godwit
