import Ternary.RufousFan

/-! Degree balance and exclusion of a loss at all four stars. -/
namespace Ternary.Rufous
open Lower Chart
set_option maxHeartbeats 2760000
set_option maxRecDepth 4096

open Greylag Rosella
open scoped Classical
variable {I : Type} {B : (I → Side) → Prop} {i j k l : I}
  {X : List (I × Cut)} {u v : Cut}
/-- Every two possible targets contain one actual target. -/
structure Dense (B : Pool I) (p : Path I → Nat) : Prop extends Board B p where
  fork : ∀ {i j k}, i≠j → i≠k → j≠k → Arrow B i j ∨ Arrow B i k

structure Quad (i j k l : I) : Prop where
  ab : i≠j
  ac : i≠k
  ad : i≠l
  bc : j≠k
  bd : j≠l
  cd : k≠l

variable {p : Path I → Nat}

theorem Quad.ba (q : Quad i j k l) : Quad j i k l :=
  ⟨q.ab.symm,q.bc,q.bd,q.ac,q.ad,q.cd⟩

theorem Quad.cb (q : Quad i j k l) : Quad i k j l :=
  ⟨q.ac,q.ab,q.ad,q.bc.symm,q.cd,q.bd⟩

theorem Quad.dc (q : Quad i j k l) : Quad i j l k :=
  ⟨q.ab,q.ad,q.ac,q.bd,q.bc,q.cd.symm⟩

theorem degree (h : Dense B p) (q : Quad i j k l) :
    (Arrow B j i ∨ Arrow B k i) ∧ ¬(Arrow B i j ∧ Arrow B i k ∧ Arrow B i l) := by
  have out {x y z w : I} (u : Quad x y z w) :
      (Arrow B x y ∨ Arrow B x z) ∧ (Arrow B x y ∨ Arrow B x w) ∧
        (Arrow B x z ∨ Arrow B x w) :=
    ⟨h.fork u.ab u.ac u.bc,h.fork u.ab u.ad u.bd,h.fork u.ac u.ad u.cd⟩
  have inn {x y z w : I} (u : Quad x y z w) :
      ¬(Arrow B y x ∧ Arrow B z x ∧ Arrow B w x) :=
    fun e => no_three h.toBoard e.1 e.2.1 e.2.2 u.bc u.bd u.cd
  have := out q
  have := out q.ba
  have := out q.cb.ba
  have := out q.dc.cb.ba
  have := inn q
  have := inn q.ba
  have := inn q.cb.ba
  have := inn q.dc.cb.ba
  grind only

theorem inside (h : Dense B p) (q : Quad i j k l) :
    ¬Spark B [(l,none),(k,none),(j,none),(i,none)] := by
  let X : Path I := [(l,none),(k,none),(j,none),(i,none)]
  have z {a b c d : I} (s : Quad a b c d) (v : (b,none)∈X) (w : (c,none)∈X)
      (y : (d,none)∈X) (f : Emits B X a) : False :=
    (degree h s).2 ⟨emits_arrow f v s.ab,emits_arrow f w s.ac,emits_arrow f y s.ad⟩
  rintro ⟨a,m,t⟩
  simp at m
  rcases m with rfl|rfl|rfl|rfl
  · exact z q.dc.cb.ba (by simp [X]) (by simp [X]) (by simp [X]) t
  · exact z q.cb.ba (by simp [X]) (by simp [X]) (by simp [X]) t
  · exact z q.ba (by simp [X]) (by simp [X]) (by simp [X]) t
  exact z q (by simp [X]) (by simp [X]) (by simp [X]) t

end Ternary.Rufous
