import Ternary.JacanaCross

namespace Ternary.Jacana
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
variable {d : Nat} {L : List (Box d)} {v : Window d} {J : List (Fin d)}
open Plover Heron Pine Auk
variable {i j k : Fin d} {x y z : Ink}
open Eider
open Flamingo
open Gallinule
open Hornbill

/-! Even rows and columns on transverse pages. -/

section
variable {p : Map2} {F : Map3}

theorem even_choice (f : Ink → Nat) (e : sum3 f%2=0) :
    ∃ a, f a%2=0 := by
  rw [sum3] at e
  rcases (show f 0%2=0 ∨ f 1%2=0 ∨ f 2%2=0 by omega) with h|h|h
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩
  exact ⟨2,h⟩

theorem even_page (g : Ink → Ink → Nat) (fixed : ∀ t, g x t=2)
    (h : ∀ a, sum3 (g a)%2=0)
    (q : ∀ t, sum3 (fun a => g a t)%2=0) :
    ∃ t, ∀ a, g a t%2=0 := by
  obtain ⟨u,_,ux,_⟩ := other_two x
  obtain ⟨t,ht⟩ := even_choice (g u) (h u)
  refine ⟨t,fun a => ?_⟩
  by_cases ax : a=x
  · subst a; rw [fixed]
  by_cases au : a=u
  · subst a; exact ht
  have e := q t
  rw [shuffled _ ux ax (Ne.symm au),fixed] at e
  omega

theorem mirror_deposit (p : Map2) : area (deposit (mirror p))=area (deposit p) := by
  rw [←mirror_area (deposit p)]
  apply congrArg area
  funext a b
  change big (p b a)*tariff (idle (horiz p b)) (idle (vert p a))=
    big (p b a)*tariff (idle (vert p a)) (idle (horiz p b))
  unfold tariff
  rw [Nat.add_comm (idle (horiz p b)),Nat.mul_comm (idle (horiz p b))]

theorem even_column_pay (h : Frame p) (c : Corner p x y)
    (e : ∀ b, vert p b%2=0) :
    4≤area (deposit p) ∨ 2≤area (reserve p) := by
  have m := Corner.defect h c
  have s : area (reserve p)=loads p := by
    apply congrArg area
    funext a b
    simp [reserve,idle,e]
  by_cases g : 5≤mass2 p
  · exact Or.inr (s.symm ▸ h.extra g c.zero)
  by_cases z : ∃ a b, 2≤p a b
  · obtain ⟨a,b,hb⟩ := z
    have l := h.four (by omega) a b hb
    exact Or.inl (charge_four p hb (by rw [l.2.1]) (e _))
  have low (b : Ink) : vert p b≤2 := by
    have w : vert p b≤3*1 :=
      bounded3 (fun a => p a b) (fun a => Nat.le_of_not_gt (fun u => z ⟨a,b,u⟩))
    have := e b; omega
  have w := bounded3 _ low
  rw [←area_v,h.even] at w
  omega

def fund (F : Map3) := sum3 (fun t => area (deposit (pageZ F t)))

theorem add3 (f g : Ink → Nat) :
    sum3 (fun c => f c+g c)=sum3 f+sum3 g := by
  simp only [sum3]; omega

theorem pay_two (F : Map3) (s t : Ink) (a : 2≤area (reserve (pageZ F s)))
    (b : 2≤area (reserve (mirror (pageZ F t)))) : 4≤fund F := by
  have r := one3 (fun z => area (reserve (pageZ F z))) s
  have h := one3 (fun z => area (reserve (mirror (pageZ F z)))) t
  have l := ternary_le (fun z => split_charge (pageZ F z))
  rw [add3] at l
  exact Nat.le_trans (Nat.add_le_add (Nat.le_trans a r) (Nat.le_trans b h)) l
end

/-! A fork forces a deposit on the same pages where it rules out crossings. -/

section
variable {F : Map3} {a b : Ink}

theorem even_reach (s : Stack F) (h : Fork F x y) :
    (∃ t, ∀ a, horiz (pageZ F t) a%2=0) ∧
    (∃ t, ∀ b, vert (pageZ F t) b%2=0) := by
  constructor
  · apply even_page (fun a t => horiz (pageZ F t) a) (x:=x) (fun t => (h t).sums.1)
    · intro a
      change sum3 (vert (pageX F a))%2=0
      rw [←area_v,(s.side a).even]
      omega
    intro t
    change area (pageZ F t)%2=0
    rw [(s.top t).even]
    omega
  apply even_page (fun b t => vert (pageZ F t) b) (x:=y) (fun t => (h t).sums.2)
  · intro b
    change sum3 (vert (pageY F b))%2=0
    rw [←area_v,(s.middle b).even]
    omega
  intro t
  rw [←area_v,(s.top t).even]
  omega

theorem four_reached (s : Stack F) (h : Fork F x y) : 4≤fund F := by
  obtain ⟨⟨a,e⟩,⟨b,f⟩⟩ := even_reach s h
  rcases even_column_pay (s.top b) (h b) f with b1|b2
  · exact Nat.le_trans b1 (one3 (fun t => area (deposit (pageZ F t))) b)
  rcases even_column_pay (mirror_frame (s.top a)) (mirror_corner (h a)) e with a1|a2
  · rw [mirror_deposit] at a1
    exact Nat.le_trans a1 (one3 (fun t => area (deposit (pageZ F t))) a)
  exact pay_two F b a b2 a2

theorem twelve_reached (s : Stack F) (h : Fork F x y) (p : Fork F a b)
    (ne : x≠a ∨ y≠b) : 12≤fund F := by
  obtain ⟨hx,hy⟩ := (h 0).rows (p 0) ne
  obtain ⟨i,ix,ia⟩ := last_ink hx
  obtain ⟨j,jy,jb⟩ := last_ink hy
  apply lower3 (n:=4)
  intro t
  have r := Corner.third (s.top t) (h t) (p t) ia ix jb jy hx hy
  exact charge_four _ (Nat.le_of_eq r.1.symm) (by rw [r.2.1]) (by rw [r.2.2])

theorem all_forks (s : Stack F) : 4*countForks F≤fund F := by
  by_cases n : 0<countForks F
  · obtain ⟨x,y,h⟩ := fork_present n
    by_cases e : ∃ a b, Fork F a b ∧ (x≠a ∨ y≠b)
    · obtain ⟨a,b,p,t⟩ := e
      have := twelve_reached s h p t
      have : countForks F ≤ 3*1 := bounded3 _ (fork_row F)
      omega
    have := four_reached s h; have := fork_single h e; omega
  omega

def spent (p : Map2) := area (Gallinule.debit p)+area (extraDebit p)

theorem zero_spent {p : Map2} (h : Frame p) (c : Corner p x y) : spent p=0 := by
  have d : area (Gallinule.debit p)=0 := by
    by_cases q : 8<area p
    · have e : Gallinule.debit p=Gallinule.cross p := by funext a b; simp [Gallinule.debit,q]
      rw [e]
      exact no_cross h (by have := h.even; omega) c
    have w : Gallinule.debit p=(fun _ _ => 0) := by funext a b; simp [Gallinule.debit,q]
    rw [w,area_const]
  have e : area (extraDebit p)≤area (Gallinule.debit p) := by
    apply grid_le
    intro a b
    unfold extraDebit
    split <;> omega
  unfold spent; omega

/-- In a common orientation, crossings on all three pages and forks
are paid from the same budget, not separately. -/
theorem combination (s : Stack F) :
    4*countForks F+sum3 (fun t => spent (pageZ F t))≤fund F := by
  by_cases n : 0<countForks F
  · obtain ⟨x,y,h⟩ := fork_present n
    have z (t : Ink) := zero_spent (s.top t) (h t)
    simp only [z,sum3,Nat.add_zero]
    exact all_forks s
  have b : countForks F=0 := by omega
  rw [b,Nat.mul_zero,Nat.zero_add]
  exact ternary_le (fun a => total_charge (s.top a))
end

end Ternary.Jacana
