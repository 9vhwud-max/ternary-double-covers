import Ternary.TrogonSix

/-! An odd witness supported by the ordinary marks and vanishing at all nonpoints. -/
namespace Ternary.Treecreeper
open Lower Chart
set_option maxHeartbeats 2860000
set_option maxRecDepth 4096

open Active hiding Path
open DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Rosella Rufous Cisticola
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
variable {B : List (Box d)} {V : List (Box (d+1))}
structure Vein (A B : List (Box d)) : Prop where
  clear : ∀ x, HasStar x → Active.count B x%2=0
  enters : ∀ x, Active.count B x%2=1 → 0<Active.count A x
  used : ∃ x, Active.count B x%2=1

theorem peel (w : Window (d+1)) (i : Fin (d+1)) :
    ∃ x : Window d, w=extendAt x i (axis w i) := by
  induction d with
  | zero =>
    rw [show i=0 by omega]
    exact ⟨w.2,rfl⟩
  | succ d ih =>
    cases i using Fin.cases with
    | zero => exact ⟨w.2,rfl⟩
    | succ i =>
      obtain ⟨y,h⟩ := ih w.2 i
      exact ⟨(w.1,y),congrArg (fun z => (w.1,z)) h⟩

theorem count_cut (L : List (Box (d+1))) (i : Fin (d+1)) (u : Cut) (x : Window d) :
    Active.count L (extendAt x i u)=Active.count (takeCut L i u) x := by
  cases u with
  | none => exact NovaCover.freeCount _ _ _
  | some v => exact NovaCover.fixedCount _ _ _ _

theorem fan (L : List (Box (d+1))) (i : Fin (d+1)) (x : Window d) :
    Greylag.four (fun u => Active.count L (extendAt x i u)) =
      2*total L (fun b => oddHit x (shrink b i)) := by
  simp only [count_cut]
  simp only [Active.count,take_price]
  induction L with
  | nil => rfl
  | cons b L ih =>
    have t : Greylag.four (fun u => shows u (axis b i)*oddHit x (shrink b i))=
        2*oddHit x (shrink b i) := by
      simp only [Greylag.four,←Nat.add_mul]
      exact congrArg (fun z => z * oddHit x (shrink b i)) (faces (axis b i))
    simp only [total_cons,four_add,t,ih,Nat.mul_add]

theorem pair_line (r : Vein L V) (i : Fin (d+1)) :
    ∃ x : Window d, sum3 (fun v => Active.count (restrictList V i v) x%2)=2 := by
  obtain ⟨w,t⟩ := r.used
  obtain ⟨x,h⟩ := peel w i
  have n := r.clear (KiteFace.star i x) ⟨i,at_star _ _⟩
  have a := fan V i x
  rw [h] at t
  change Active.count V (extendAt x i none)%2=0 at n
  refine ⟨x,?_⟩
  simp only [sum3,←NovaCover.fixedCount]
  simp only [Greylag.four] at a
  rcases choices (axis w i) with y|y|y|y <;> rw [y] at t <;> omega

theorem follows (r : Vein L V) (i : Fin (d+1)) (v : Fin 3)
    (x : Window d) (m : Active.count (restrictList V i v) x%2=1) :
    Vein (restrictList L i v) (restrictList V i v) := by
  refine ⟨?_,?_,x,m⟩
  · rintro w ⟨j,h⟩
    rw [←NovaCover.fixedCount]
    exact r.clear _ ⟨old i j,(old_window _ _ _ _).trans h⟩
  intro w y
  rw [←NovaCover.fixedCount] at y ⊢
  exact r.enters _ y

theorem positive (r : Vein A B) : 0<A.length := by
  obtain ⟨w,t⟩ := r.used
  obtain ⟨b,m,_⟩ := witness (r.enters w t)
  exact List.length_pos_of_mem m

end Ternary.Treecreeper
