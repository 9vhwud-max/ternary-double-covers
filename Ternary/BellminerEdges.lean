import Ternary.BushlarkFifteen

/-! Unused half-units and edges of size two between blanks. -/
namespace Ternary.Bellminer
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Wagtail Ibis Wattlebird Bushlark

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {f : Fin d → Fin d}

theorem save_halves (L : List (Box d)) (s : Fin d) (f : Fin d → Fin d) :
    plane (fun i j => room L s f i j/2)%2=0 ∧
    2*plane (fun i j => room L s f i j/2)≤plane (room L s f) := by
  refine ⟨even_degree _ (by intro i j; rw [room_rev L s f i j]) ?_,?_⟩
  · intro i; simp [room,Xij]
  rw [← plane_mul]
  exact sumI_mono (fun i => sumI_mono (fun j => show 2*(room L s f i j/2)≤room L s f i j by omega))

/-- Under a small room budget every nonvoted edge costs its full
multiplicity unless it is a size-two edge between blanks. -/
theorem sparse_entry (hd : 6≤d) (H : Hub L s o) (F : Routing L s f)
    (i j : Fin d) (n : ¬(i≠s ∧ j≠s ∧ Xij L i j=2)) :
    Xij L i j + 2*(if votes s f i j=1 then 1 else 0) ≤
      2*votes s f i j + 2*(room L s f i j/2) := by
  obtain ⟨m,y,w⟩ := vote_price H F i j
  have g := raw L s f (by omega) i j
  have u := blank_cost L s i j
  by_cases p : Xij L i j=1 ∨ Xij L i j=2
  · have c : i=s ∨ j=s := by
      by_cases ix : i=s
      · exact .inl ix
      by_cases jx : j=s
      · exact .inr jx
      have ij : i≠j := by intro e; simp [e,Xij] at p
      have := no_unit H ij ix jx
      exact (n ⟨ix,jx,by omega⟩).elim
    have v : seen L s i j≤6 := by unfold seen want; grind
    rcases p with p|p
    · rw [p,show 1%2=1 by decide,Nat.mul_one] at g; split <;> omega
    split <;> omega
  by_cases z : Xij L i j=3
  · rw [z,show 3%2=1 by decide,Nat.mul_one] at g; split <;> omega
  split <;> omega

def solo (s : Fin d) (f : Fin d → Fin d) (i j : Fin d) :=
  if votes s f i j=1 then 1 else 0

theorem solo_two (ev : d%2=0) (hd : 6≤d) (F : Routing L s f) :
    2≤plane (solo s f) := by
  obtain ⟨i,j,p,q⟩ := odd_route (by omega) F
  have t := two_rows (solo s f) (F.aim p).ne
  have u := sumI_ge (solo s f i) j
  have w := sumI_ge (solo s f j) i
  rw [solo,votes,p,q] at u
  rw [solo,votes,p,q] at w
  simp only [Nat.zero_add,Nat.add_zero,ite_true] at u w
  omega

end Ternary.Bellminer
