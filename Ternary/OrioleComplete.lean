import Ternary.OrioleTree

/-! A necessary and sufficient description on actual occurrence lists. -/
namespace Ternary.Oriole
open Lower Chart FiberPair Junco Tilia
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {I J K : Ax} {L M : Fam} {i j k a : Nat} {x y z : W}

theorem build (h : Valid I L) (d : I.Nodup) (m : 0 < L.length) :
    ∃ q, Tree I L q := by
  suffices r : ∀ n, ∀ {J : Ax} {M : Fam}, Valid J M → J.Nodup → 0 < M.length →
      J.length = n → ∃ q, Tree J M q from r _ h d m rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro U P v nd pos eq
    by_cases g : Live U P
    · by_cases t : U.length < 2
      · match U with
        | [] =>
          have y := v (fun _ => 0);rw [empty_count] at y
          exact ⟨_,.point (by omega)⟩
        | [i] => exact ⟨_,one_live v g⟩
        | _::_::_ => simp at t;omega
      by_cases ok : Complete U P
      · obtain ⟨k,hk,_⟩ := beyond nd [] (by simp;omega)
        rcases (classify v nd).2 k hk (by omega) (ok k hk) with a|a
        · exact ⟨_,.cycle a.1 (normal_cycle v nd a)⟩
        · exact ⟨_,.affine (is_affine v nd a)⟩
      obtain ⟨J,K,A,B,x,y,e⟩ := split_exists (transitive v nd) g ok
      have len := e.axes.length_eq; rw [List.length_append] at len
      have a := e.first;have b := e.second
      obtain ⟨q,p⟩ := ih J.length (by omega) (e.valid nd v) (e.nodup nd).1 (by simp) rfl
      obtain ⟨r,u⟩ := ih K.length (by omega) (e.flip.valid nd v) (e.nodup nd).2.1 (by simp) rfl
      exact ⟨_,.glue e p u⟩
    obtain ⟨i,hi,_,c⟩ := dark v nd g
    have z := List.length_erase_of_mem hi
    have := List.length_pos_of_mem hi
    obtain ⟨q,r⟩ := ih (U.erase i).length (by omega) (c.rest v nd hi) (nd.erase _) pos rfl
    exact ⟨_,.idle hi c r⟩

theorem Tree.bounds {q : Nat} (r : Tree I L q) :
    4*q ≤ I.length ∧ 7*q+2 ≤ L.length := by
  induction r with
  | point m | triangle m _ => omega
  | cycle n e => have := e.size;omega
  | affine e => have := e.size;omega
  | idle hi _ _ ih => have := List.length_erase_of_mem hi;omega
  | glue e _ _ l r =>
    have x := e.axes.length_eq; have y := e.words.length_eq
    simp only [List.length_cons,List.length_append] at l r x y
    omega

theorem classification (d : I.Nodup) :
    (Valid I L ∧ 0 < L.length) ↔ ∃ q, Tree I L q := by
  constructor
  · exact fun p => build p.1 d p.2
  · rintro ⟨q,r⟩
    exact ⟨r.sound.1,by have := r.sound;omega⟩

theorem boxes {d : Nat} {G : List (Box d)} (p : Elm.Pure G) (h : CometCore.Twice G)
    (m : 0 < G.length) : ∃ q, Tree (axes d) (G.map omitted) q :=
  build (valid_list p h) (axes_nodup d) (by simpa using m)

theorem extremal {d : Nat} {G : List (Box d)} (p : Elm.Pure G) (h : CometCore.Twice G)
    (v : 9 ≤ d) (m : 2*d ≤ G.length) : IsCycle (axes d) (G.map omitted) :=
  maximal (valid_list p h) (axes_nodup d) (by simpa [axes_len] using v)
    (by simpa [axes_len] using m)

end Ternary.Oriole
