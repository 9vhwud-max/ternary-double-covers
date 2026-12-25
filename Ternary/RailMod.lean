import Ternary.RailPlane

/-! The mod-four identity and subadditivity on a three-coordinate grid. -/
namespace Ternary.Rail
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Godwit

variable {d : Nat} {L : List (Box d)} {F G : Box d → Nat} {i j k l : Fin d}
variable {v w u : Z} {b : Box d}

theorem triple_mod (h : Double L) (a : Distinct i j k) (v w u : Z) :
    (cells L (planar i j k) i j k v w u+2*cells L (residual i j k) i j k v w u)%4=2 := by
  rw [←dots_eq]
  cases d with
  | zero => exact Fin.elim0 i
  | succ d =>
    obtain ⟨p,hp⟩ := keep i j a.1
    obtain ⟨q,hq⟩ := keep i k a.2.1
    have t := gone a.2.2 hp hq
    have r := cut_mod (restrict_double h i v) t w u
    rw [sum_row _ t] at r
    have e : dots L i j k v w u=points (restrictList L i v) p q w u := by
      unfold dots points
      rw [restrict_total]
      apply congrArg (total L); funext b
      unfold wide touch
      rw [pairs_shrink b i,hp,hq]; grind
    rw [e]
    have z : cells L (residual i j k) i j k v w u =
        total (restrictList L i v) (fun b => if pairs b=wide b p+wide b q+1 then
          touch b p w*touch b q u else 0) := by
      unfold cells face tap
      rw [restrict_total]
      apply congrArg (total L); funext b
      unfold residual width wide touch
      rw [pairs_shrink b i,hp,hq]; grind
    rw [z]; exact r

theorem ink_cap (L : List (Box d)) (F G : Box d → Nat) (i j k : Fin d) :
    ink L (fun b => F b+G b) i j k ≤ ink L F i j k+ink L G i j k := by
  have h (v w u) : cells L (fun b => F b+G b) i j k v w u%2 ≤
      cells L F i j k v w u%2+cells L G i j k v w u%2 := by
    simp only [cells,face,tap,Nat.add_mul,total_plus]; omega
  have y (v w) : dots2 L (tap (fun b => F b+G b) i v) j k w ≤
      dots2 L (tap F i v) j k w+dots2 L (tap G i v) j k w := by
    refine Nat.le_trans (sum_mono _ _ (h v w)) ?_
    simp only [cells,dots2,sum3]; omega
  have z (v) : area L (tap (fun b => F b+G b) i v) j k ≤
      area L (tap F i v) j k+area L (tap G i v) j k := by
    refine Nat.le_trans (sum_mono _ _ (y v)) ?_
    simp only [area,sum3]; omega
  refine Nat.le_trans (sum_mono _ _ z) ?_
  simp only [ink,sum3]; omega

theorem ink_eq (i j k : Fin d) (e : ∀ b ∈ L, F b=G b) :
    ink L F i j k=ink L G i j k := by
  have h (x y z) : cells L F i j k x y z=cells L G i j k x y z := by
    unfold cells face tap
    apply same; intro b hb; rw [e b hb]
  rw [ink_expr,ink_expr]; simp only [h]

end Ternary.Rail
