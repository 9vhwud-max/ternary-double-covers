import Ternary.ZapataPages

namespace Ternary.Zapata
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open Plover Heron Pine Auk
open Eider Flamingo Gallinule Hornbill Skua Dotterel Hoatzin
open Jacana
variable {d : Nat} {L : List (Box d)} {v : Window d} {J : List (Fin d)}
  {i j k : Fin d} {x y z : Ink}

/-! A three forces two different columns to remain. -/

section
variable {p : Map2} {F : Map3} {a b : Ink}

theorem two_columns (h : Frame p) (e : ∀ b, vert p b%2=0) (hr : Yelkouan.Reduced p)
    (ha : 3≤p a b) : 2≤area (bank p) := by
  obtain ⟨c,d,hc,hd,hcd⟩ := other_two b
  have hh : horiz p a = p a b+p a c+p a d := shuffled (p a) hc hd hcd
  have := h.hor a b
  obtain ⟨u,hu,hb⟩ : ∃ u, 2≤p a u ∧ u≠b := by
    by_cases q : 2≤p a c
    · exact ⟨c,q,hc⟩
    exact ⟨d,by omega,hd⟩
  obtain ⟨s,hs⟩ := pay_column hr hu (e u)
  obtain ⟨t,ht⟩ := pay_column hr (show 2≤p a b by omega) (e b)
  have hx := grid_pair (bank p) (a:=s) (b:=u) (c:=t) (t:=b) (Or.inr hb)
  omega

theorem even_bank (h : Frame p) (g : Corner p x y) (e : ∀ b, vert p b%2=0) :
    4≤area (purse p) ∨ 2≤area (bank p) := by
  have hr := Yelkouan.by_corner g
  by_cases hh : ∃ a b, 3≤p a b
  · obtain ⟨a,b,hb⟩ := hh
    exact Or.inr (two_columns h e hr hb)
  have hv (a b : Ink) (he : 2≤p a b) : vert p b≤5 := by
    apply Nat.le_of_not_gt; intro hl
    obtain ⟨t,ht⟩ := greater _ (hr a b he).1 hl
    exact hh ⟨t,b,ht⟩
  have hw (a b : Ink) (he : 2≤p a b) : horiz p a≤5 := by
    apply Nat.le_of_not_gt; intro hl
    obtain ⟨t,ht⟩ := greater _ (hr a b he).2 hl
    exact hh ⟨a,t,ht⟩
  have hp : purse p=deposit p := by
    funext a b
    by_cases he : 2≤p a b
    · rw [purse,small_cut (hv a b he),small_cut (hw a b he)]; rfl
    simp [purse,deposit,big,he]
  have hb : bank p=Gallinule.reserve p := by
    funext a b
    by_cases he : 2≤p a b
    · rw [bank,small_cut (hv a b he)]; rfl
    simp [bank,Gallinule.reserve,big,he]
  rw [hp,hb]
  exact even_column_pay h g e

def vault (F : Map3) := sum3 (fun t => area (purse (pageZ F t)))

theorem bank_sum (F : Map3) (s t : Ink) (a : 2≤area (bank (pageZ F s)))
    (b : 2≤area (bank (mirror (pageZ F t)))) : 4≤vault F := by
  have r := one3 (fun z => area (bank (pageZ F z))) s
  have h := one3 (fun z => area (bank (mirror (pageZ F z)))) t
  have l := ternary_le (fun z => two_banks (pageZ F z))
  rw [add3] at l
  exact Nat.le_trans (Nat.add_le_add (Nat.le_trans a r) (Nat.le_trans b h)) l
end

/-! The refined payment remains available to every fork. -/

section
variable {F : Map3} {a b : Ink}

theorem fork_once (s : Stack F) (h : Fork F x y) : 4≤vault F := by
  obtain ⟨⟨a,e⟩,⟨b,f⟩⟩ := even_reach s h
  rcases even_bank (s.top b) (h b) f with b1|b2
  · exact Nat.le_trans b1 (one3 (fun t => area (purse (pageZ F t))) b)
  rcases even_bank (mirror_frame (s.top a)) (mirror_corner (h a)) e with a1|a2
  · rw [mirror_purse] at a1
    exact Nat.le_trans a1 (one3 (fun t => area (purse (pageZ F t))) a)
  exact bank_sum F b a b2 a2

theorem fork_many (s : Stack F) (h : Fork F x y) (p : Fork F a b)
    (ne : x≠a ∨ y≠b) : 12≤vault F := by
  obtain ⟨hx,hy⟩ := (h 0).rows (p 0) ne
  obtain ⟨i,ix,ia⟩ := last_ink hx
  obtain ⟨j,jy,jb⟩ := last_ink hy
  apply lower3 (n:=4)
  intro t
  have r := Corner.third (s.top t) (h t) (p t) ia ix jb jy hx hy
  have w := grid_one (purse (pageZ F t)) i j
  rw [purse,r.1,r.2.1,r.2.2] at w
  exact w

theorem fork_payment (s : Stack F) : 4*countForks F≤vault F := by
  by_cases n : 0<countForks F
  · obtain ⟨x,y,h⟩ := fork_present n
    by_cases e : ∃ a b, Fork F a b ∧ (x≠a ∨ y≠b)
    · obtain ⟨a,b,p,t⟩ := e
      have := fork_many s h p t
      have : countForks F ≤ 3*1 := bounded3 _ (fork_row F)
      omega
    have := fork_once s h; have := fork_single h e; omega
  omega

theorem triple_bill (s : Stack F) :
    4*countForks F+sum3 (fun t => Jacana.spent (pageZ F t))≤vault F := by
  by_cases n : 0<countForks F
  · obtain ⟨x,y,h⟩ := fork_present n
    have z (t : Ink) := zero_spent (s.top t) (h t)
    simp only [z,sum3,Nat.add_zero]
    exact fork_payment s
  have b : countForks F=0 := by omega
  rw [b,Nat.mul_zero,Nat.zero_add]
  exact ternary_le (fun a => page_bill (s.top a))
end

end Ternary.Zapata
