import Ternary.CitrineQuiet

/-! Every discounted row costs at most half a full row on average. -/
namespace Ternary.Citrine
open Lower Chart
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

open scoped Classical
open Desertlark Fantailshrike Longbill Crowtit Hawkowl Torrentduck Shortwing Coalcrest
variable {d : Nat} {x y z : Window d} {s : Cut} {q : Window d}
variable {α : Type} {t : Window d → α} {a b : α} {P : List α}
variable {f : Window d → Int} {G E B : Window d → Prop}
theorem discount (r : ∀ y, G y → t y∈P) (p : P.Nodup)
    (n : ∀ z, B z → Two G q z)
    (w : ∀ z, ¬E z → ¬B z → Clear G q t z)
    (a : Extra q G E B t) :
    2*size G≤2*size E+size B := by
  suffices v : ∀ k, size G≤k → 2*size G≤2*size E+size B from v _ (Nat.le_refl _)
  intro k
  induction k generalizing G B with
  | zero => intro j;omega
  | succ k ih =>
    intro d
    by_cases h : ∃ y u v, G y ∧ u≠v ∧ B u ∧ B v ∧ Step q u y ∧ Step q v y
    · obtain ⟨y,u,v,m,e,b,c,i,j⟩ := h
      have g : size G=size (less G y)+1 := remove m
      have l : size (keep B q y)+2≤size B := peel e b c i j
      have k' : size (less G y)≤k := by omega
      have x := ih (G:=less G y) (B:=keep B q y)
        (fun z t => r z t.1)
        (fun z b => narrow (fun _ m => m.1) (n z b.1))
        (quiet m n w)
        (shrink (fun _ j => j.1) (fun _ i => i.1) a) k'
      omega
    have s : Scarce q G B := by
      intro y m u v b c i j
      exact Classical.byContradiction fun e => h ⟨y,u,v,m,e,b,c,i,j⟩
    have l : size G≤size E := single_discount r p n w a s
    omega

end Ternary.Citrine
