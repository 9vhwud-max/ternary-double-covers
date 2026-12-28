import Ternary.FulvettaEdges

/-! Remove idle columns and bound the order by twice the remaining dimension, with three exceptions. -/
namespace Ternary.Fulvetta
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open FiberPair Junco Tilia
open scoped Classical
variable {I J K : Ax} {L M A B : Fam} {i j k l : Nat} {a b c : Z} {x y p q : W}

def Cap (r n : Nat) :=
  n≤2*r ∨ (r=0 ∧ n=2) ∨ (r=1 ∧ n=3) ∨ (r=4 ∧ n=9)

theorem coarse_cap {r n t : Nat} (h : Atlas r n t) : Cap r n := by
  induction h with
  | point => exact .inr (.inl ⟨rfl,rfl⟩)
  | triangle => exact .inr (.inr (.inl ⟨rfl,rfl⟩))
  | affine => exact .inr (.inr (.inr ⟨rfl,rfl⟩))
  | normal => exact .inl (Nat.le_refl _)
  | idle _ ih => unfold Cap at *;omega
  | join _ _ _ _ a b => unfold Cap at *;omega

theorem compact (h : Valid I L) (d : I.Nodup) :
    ∃ J : Ax, Valid J L ∧ J.Nodup ∧ Live J L ∧ J.length=rank I L ∧
      score J L=score I L := by
  suffices aux : ∀ n, ∀ {U : Ax}, Valid U L → U.Nodup → U.length=n →
      ∃ J : Ax, Valid J L ∧ J.Nodup ∧ Live J L ∧ J.length=rank U L ∧ score J L=score U L
    from aux _ h d rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro U v nd eq
    by_cases g : Live U L
    · exact ⟨U,v,nd,g,(rank_all g).symm,rfl⟩
    obtain ⟨i,hi,_,r⟩ := dark v nd g
    have len := List.length_erase_of_mem hi
    have := List.length_pos_of_mem hi
    rw [(discard hi r).1,(discard hi r).2]
    exact ih (U.erase i).length (by omega) (r.rest v nd hi) (nd.erase _) rfl

theorem cap (h : Valid I L) (d : I.Nodup) (m : 0<L.length) : Cap (rank I L) L.length := by
  obtain ⟨J,v,w,_,e,_⟩ := compact h d
  rw [←e];exact coarse_cap (spectrum v w m)

end Ternary.Fulvetta
