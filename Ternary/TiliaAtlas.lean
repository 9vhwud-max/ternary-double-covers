import Ternary.TiliaAccount

/-! A dimension-free additive decomposition of the number of occurrences and full lines. -/
namespace Ternary.Tilia
open Lower Chart FiberPair Junco
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

open scoped Classical
variable {I J K : Ax} {L M A B : Fam} {i j k l : Nat} {a b c : Z} {x y p q : W}

/-- The indices are dimension, number of occurrences and number of full lines.
The join subtracts the two auxiliary occurrences; the actual split used to
obtain each join is proved in split_exists and Split.valid. -/
inductive Atlas : Nat → Nat → Nat → Prop
  | point : Atlas 0 2 0
  | triangle : Atlas 1 3 1
  | affine : Atlas 4 9 72
  | normal {d t} : 3 ≤ d → t + 2*d = d*2^d → Atlas d (2*d) t
  | idle {d m t} : Atlas d m t → Atlas (d+1) m (2*t)
  | join {j k m n t u} : 0 < j → 0 < k → Atlas j m t → Atlas k n u →
      Atlas (j+k) (m+n-2) (2^k*t+2^j*u)

theorem small (h : Valid I L) (d : I.Nodup) (m : 0 < L.length) (n : I.length < 2) :
    Atlas I.length L.length (full I L) := by
  rcases (show I.length = 0 ∨ I.length = 1 by omega) with a|a
  · have g := class0 h d a;unfold Good0 at g
    rw [a,show L.length = 2 by omega,g.2]
    exact .point
  · have g := class1 h d a;unfold Good1 at g
    rcases g with q|q
    · rw [a,show L.length = 2 by omega,q.2];exact .idle .point
    · rw [a,q.1,q.2];exact .triangle

theorem spectrum (h : Valid I L) (d : I.Nodup) (m : 0 < L.length) :
    Atlas I.length L.length (full I L) := by
  suffices aux : ∀ n, ∀ {J : Ax} {M : Fam}, Valid J M → J.Nodup → 0 < M.length →
      J.length = n → Atlas J.length M.length (full J M) from aux _ h d m rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro U P v nd pos eq
    by_cases s : U.length < 2
    · exact small v nd pos s
    by_cases g : Live U P
    · by_cases ok : Complete U P
      · obtain ⟨k,hk,_⟩ := beyond nd [] (by simp;omega)
        have q := (classify v nd).2 k hk (by omega) (ok k hk)
        rcases shape_lines q v nd with ⟨r,u⟩|⟨r,u⟩
        · rw [r.2.1];exact .normal r.1 u
        · rw [r.1,r.2.1,u];exact .affine
      obtain ⟨J,K,A,B,x,y,e⟩ := split_exists (transitive v nd) g ok
      have dim := e.axes.length_eq;rw [List.length_append] at dim
      have len := e.words.length_eq;rw [List.length_append] at len
      have a := e.first;have b := e.second
      have one := ih J.length (by omega) (e.valid nd v) (e.nodup nd).1 (by simp) rfl
      have two := ih K.length (by omega) (e.flip.valid nd v) (e.nodup nd).2.1 (by simp) rfl
      have z := Atlas.join a b one two
      rw [show (y :: A).length+(x :: B).length-2 = P.length by simp;omega] at z
      rw [dim,e.full nd v];exact z
    obtain ⟨i,hi,_,r⟩ := dark v nd g
    have len := List.length_erase_of_mem hi
    have z := ih (U.erase i).length (by omega) (r.rest v nd hi) (nd.erase _) pos rfl
    have a := Atlas.idle z
    rw [show (U.erase i).length + 1 = U.length by omega] at a
    rw [r.lines v nd hi];exact a

end Ternary.Tilia
