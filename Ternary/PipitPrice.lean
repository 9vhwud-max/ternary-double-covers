import Ternary.PipitRate

/-! Exact mixed completion cost and its consequence for the odd-window price. -/
namespace Ternary.Pipit
open Lower Chart FiberPair Junco Tilia Oriole
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {I J K E H : Ax} {L A B : Fam} {M N : Cargo} {i : Nat} {x y t : W} {b : Crate}

theorem taxed (h : Valid I L) (d : I.Nodup) (m : 0 < L.length) :
    ∃ q, Tree I L q ∧ Limit I L q := by
  suffices r : ∀ n, ∀ {J : Ax} {M : Fam}, Valid J M → J.Nodup → 0 < M.length →
      J.length = n → ∃ q, Tree J M q ∧ Limit J M q from r _ h d m rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro U P v nd pos eq
    by_cases g : Live U P
    · by_cases t : U.length < 2
      · have a := rate_small t v nd pos
        match U with
        | [] =>
          have y := v (fun _ => 0);rw [empty_count] at y
          exact ⟨_,.point (by omega),a⟩
        | [i] => exact ⟨_,one_live v g,a⟩
        | _::_::_ => simp at t;omega
      by_cases ok : Complete U P
      · obtain ⟨k,hk,_⟩ := beyond nd [] (by simp;omega)
        rcases (classify v nd).2 k hk (by omega) (ok k hk) with a|a
        · exact ⟨_,.cycle a.1 (normal_cycle v nd a),rate_normal a v nd⟩
        · exact ⟨_,.affine (is_affine v nd a),rate_affine a v nd⟩
      obtain ⟨J,K,A,B,x,y,e⟩ := split_exists (transitive v nd) g ok
      have len := e.axes.length_eq; rw [List.length_append] at len
      have a := e.first;have b := e.second
      obtain ⟨q,p⟩ := ih J.length (by omega) (e.valid nd v) (e.nodup nd).1 (by simp) rfl
      obtain ⟨r,u⟩ := ih K.length (by omega) (e.flip.valid nd v) (e.nodup nd).2.1 (by simp) rfl
      exact ⟨_,.glue e p.1 u.1,Limit.join e nd v p.2 u.2⟩
    obtain ⟨i,hi,_,c⟩ := dark v nd g
    have z := List.length_erase_of_mem hi
    have := List.length_pos_of_mem hi
    obtain ⟨q,r⟩ := ih (U.erase i).length (by omega) (c.rest v nd hi) (nd.erase _) pos rfl
    exact ⟨_,.idle hi c r.1,Limit.idle c hi nd v r.2⟩

open DawnMix Elm CometCore
variable {d q : Nat} {G C : List (Box d)}

theorem linked (p : Pure G) (h : Twice G) (s : Tree (axes d) (G.map omitted) q) :
    128*CometCore.bill G + 150*2^d ≤ (139*G.length+51*q)*2^d := by
  have a := valid_list p h
  obtain ⟨r,t,v⟩ := taxed a (axes_nodup d) (by have := s.sound;omega)
  have y := Tilia.count p h
  rw [supportLines_eq a (axes_nodup d)] at y
  unfold Limit at v
  rw [intrinsic t s (axes_nodup d),axes_len,List.length_map] at v
  grind

theorem exact_price (p : Pure G) (h : Twice G) (ne : 0 < G.length) :
    ∃ q, Tree (axes d) (G.map omitted) q ∧
      4*q ≤ d ∧ 7*q+2 ≤ G.length ∧
      (∀ M, Mixed G M → 2^d+1+q ≤ G.length+M.length) ∧
      (∃ M, Mixed G M ∧ G.length+M.length = 2^d+1+q) ∧
      128*CometCore.bill G + 150*2^d ≤ (139*G.length+51*q)*2^d := by
  obtain ⟨q,s⟩ := Oriole.boxes p h ne
  have w := s.bounds;rw [axes_len,List.length_map] at w
  exact ⟨q,s,w.1,w.2,fun _ => necessary p s,sufficient p s,linked p h s⟩

theorem minimal (p : Pure G) (h : Mixed G C) (ne : 0 < G.length)
    (e : G.length + C.length = 2^d + 1) :
    128*CometCore.bill G + 150*2^d ≤ 139*G.length*2^d := by
  have v : Twice G := fun t => by have := h t;omega
  obtain ⟨q,_,_,_,l,_,f⟩ := exact_price p v ne
  have z := l C h
  simpa [show q=0 by omega] using f

end Ternary.Pipit
