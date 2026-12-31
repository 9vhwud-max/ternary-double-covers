import Ternary.FirewingEquivalence
import Ternary.FinchletGap

/-! Native lists for the additive coefficients. -/
namespace Ternary.Frostbird
open Cycle Lift
set_option maxHeartbeats 6870000
set_option maxRecDepth 6876

open Rustywing Amberwing Sandwing Waterdove Moonlark Icewing Riverlark Firewing
variable {d k : Nat} {x y : Pt} {g : Table}

/-- Accumulate the multiplicity as the binary choice word is read. -/
def batch (a : Hue) : (n : Nat) → (ws : Weights) → List (Box ws.length)
  | n,[] => List.replicate n ()
  | n,(u,v)::ws =>
    front (.one a) (batch a (n+u) ws) ++ front (.omitOne a) (batch a (n+v) ws)

def book (B : Hue → Nat) (ws : Weights) : List (Box ws.length) :=
  batch 0 (B 0) ws ++ batch 1 (B 1) ws ++ batch 2 (B 2) ws

theorem batch_size (a : Hue) (n : Nat) (ws : Weights) :
    2*(batch a n ws).length = 2^ws.length * (2*n+plus ws+minus ws) := by
  induction ws generalizing n with
  | nil =>
    change 2*(List.replicate n ()).length = 1*(2*n+0+0)
    simp
  | cons w ws ih =>
    obtain ⟨u,v⟩ := w
    rw [batch,List.length_append,len_front,len_front,Nat.mul_add,ih,ih,
      List.length_cons,Nat.pow_succ]
    simp only [plus,minus,List.map_cons,List.sum_cons]
    grind

theorem book_size (B : Hue → Nat) (ws : Weights) :
    2*(book B ws).length = 2^ws.length * (2*tri B+3*plus ws+3*minus ws) := by
  rw [book,List.length_append,List.length_append,Nat.mul_add,Nat.mul_add,
    batch_size,batch_size,batch_size]
  unfold tri
  grind

theorem same_tag (a : Hue) (n : Nat) (ws : Weights) :
    ∀ b∈batch a n ws, ∀ t∈unpack b, tag t=a := by
  induction ws generalizing n with
  | nil => simp [unpack]
  | cons w ws ih =>
    obtain ⟨u,v⟩ := w
    intro b k
    rw [batch,List.mem_append] at k
    rcases k with m|m
    · exact Gliderwing.cons_label rfl (ih (n+u)) b m
    · exact Gliderwing.cons_label rfl (ih (n+v)) b m

theorem flat (B : Hue → Nat) (ws : Weights) (b : Tile) (k : b∈rows (book B ws)) :
    Canonical b := by
  obtain ⟨a,m,rfl⟩ := List.mem_map.mp k
  simp only [book,List.mem_append] at m
  rcases m with (v|v)|v
  · exact ⟨0,same_tag _ _ _ _ v⟩
  · exact ⟨1,same_tag _ _ _ _ v⟩
  · exact ⟨2,same_tag _ _ _ _ v⟩

end Ternary.Frostbird
