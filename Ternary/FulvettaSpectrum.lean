import Ternary.FulvettaLeaves

/-! Two quadratic bounds, proved by the actual split of the omission words. -/
namespace Ternary.Fulvetta
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open FiberPair Junco Tilia
open scoped Classical
variable {I J K : Ax} {L M A B : Fam} {i j k l : Nat} {a b c : Z} {x y p q : W}

theorem fits (h : Valid I L) (d : I.Nodup) (m : 0<L.length) :
    Fits L.length (rank I L) (score I L) := by
  suffices aux : ∀ n, ∀ {J : Ax} {M : Fam}, Valid J M → J.Nodup → 0<M.length →
      J.length=n → Fits M.length (rank J M) (score J M) from aux _ h d m rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro U P v nd pos eq
    by_cases g : Live U P
    · by_cases t : U.length<2
      · exact small_fit v nd g pos t
      by_cases ok : Complete U P
      · exact solid_fit v nd g (by omega) ok
      obtain ⟨J,K,A,B,x,y,e⟩ := split_exists (transitive v nd) g ok
      have dim := e.axes.length_eq;rw [List.length_append] at dim
      have len := e.words.length_eq;rw [List.length_append] at len
      have a := e.first;have b := e.second
      have one := ih J.length (by omega) (e.valid nd v) (e.nodup nd).1 (by simp) rfl
      have two := ih K.length (by omega) (e.flip.valid nd v) (e.nodup nd).2.1 (by simp) rfl
      have z := add_fits one two
      rw [show (y::A).length+(x::B).length-2=P.length by simp;omega] at z
      rw [(separate_counts e).1,(separate_counts e).2]
      exact z
    obtain ⟨i,hi,_,r⟩ := dark v nd g
    have len := List.length_erase_of_mem hi
    have := List.length_pos_of_mem hi
    rw [(discard hi r).1,(discard hi r).2]
    exact ih (U.erase i).length (by omega) (r.rest v nd hi) (nd.erase _) pos rfl

theorem two_squares (h : Valid I L) (d : I.Nodup) (m : 0<L.length) :
    rank I L+2≤L.length ∧ score I L+rank I L≤rank I L*rank I L ∧
    (L.length=rank I L+2 → score I L=0) ∧
    score I L+(L.length-rank I L)≤(L.length-rank I L)*(L.length-rank I L) := by
  have v := read_fits (fits h d m)
  exact ⟨v.1,rank_square _ _,v.2⟩

end Ternary.Fulvetta
