import Ternary.GalahSeventyNine
import Ternary.TanagerLevel16

/-! Count exceptional cuts and axes, not only their total cost. -/
namespace Ternary.Darter
open Lower Chart
set_option maxHeartbeats 2480000
set_option maxRecDepth 4096

open Joint hiding row
open Wigeon Dunlin
open Hazel (sumCuts)
variable {d n m k : Nat} {L : List (Box (d+1))}

/-- Count each occurrence in every section in which it survives. -/
theorem weight (L : List (Box (d+1))) : sumCuts List.length L=W L := by
  have w := Yarrow.sections (fun _ => 1) L
  have q (b : Box (d+1)) : (d+1-pairs b)+2*pairs b=d+1+pairs b := by
    have := pairs_le b; omega
  simpa only [q,total_const,Nat.mul_one,Nat.one_mul,sumCuts,W] using w

def surplus (m : Nat) (L : List (Box (d+1))) :=
  sumCuts (fun B => B.length-m) L

def expensive (m : Nat) (L : List (Box (d+1))) :=
  sumCuts (fun B => if m<B.length then 1 else 0) L

def broken (m : Nat) (L : List (Box (d+1))) :=
  sumI (fun i => if (restrictList L i 0).length=m ∧ (restrictList L i 1).length=m ∧
    (restrictList L i 2).length=m then 0 else 1)

theorem extras (h : Double L) (lo : ∀ B : List (Box d), Double B → m≤B.length) :
    broken m L≤expensive m L ∧ expensive m L≤surplus m L ∧
    surplus m L+3*(d+1)*m=W L := by
  have p (i v) := lo _ (restrict_double h i v)
  have q (i : Fin (d+1)) :
      (if (restrictList L i 0).length=m ∧ (restrictList L i 1).length=m ∧
        (restrictList L i 2).length=m then 0 else 1) ≤
        sum3 (fun v => if m<(restrictList L i v).length then 1 else 0) ∧
      sum3 (fun v => if m<(restrictList L i v).length then 1 else 0) ≤
        sum3 (fun v => (restrictList L i v).length-m) ∧
      sum3 (fun v => (restrictList L i v).length-m)+3*m=
        sum3 (fun v => (restrictList L i v).length) := by
    have := p i 0; have := p i 1; have := p i 2
    simp only [sum3]; split <;> split <;> split <;> split <;> omega
  refine ⟨sumI_mono (fun i => (q i).1),sumI_mono (fun i => (q i).2.1),?_⟩
  have y := congrArg sumI (funext (fun i => (q i).2.2))
  rw [sumI_add,Wagtail.p_one,Nat.mul_right_comm 3 m] at y
  rw [←weight]; exact y

end Ternary.Darter
