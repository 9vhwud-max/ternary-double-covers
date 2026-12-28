import Ternary.PratincolePlan

/-! A cover of the missing marks by locally affordable suffix sets suffices. -/
namespace Ternary.Pratincole
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher
open scoped Classical
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}


theorem terminal {A : List (List (Box 0))} {M : List (Box 0)}
    {R : Region 0} {p : Plan 0} (hs : Solid A)
    (ht : ∀ w, R w ∨ route p w ∨ Seen A M w) :
    1+groups A ≤ size A M+bill R := by
  have hh := cost_zero A hs
  unfold size
  rcases ht () with hr|hr|⟨C,hc,ha⟩|hm
  · rw [bill,ite_eq_left hr];omega
  · exact False.elim hr
  · have hn : C≠[] := by rintro rfl; simp at ha
    have := live_mem hc hn
    omega
  cases M with
  | nil => exact False.elim (hm rfl)
  | cons a M => rw [List.length_cons];omega

theorem budget {p : Plan j} {R : Region j} (hs : Solid A) (hp : within A p)
    (ht : ∀ w, R w ∨ route p w ∨ Seen A M w) :
    2^j+groups A ≤ size A M+bill R := by
  induction j with
  | zero => exact terminal hs ht
  | succ d ih =>
    change Region d × (Cut → Plan d) at p
    obtain ⟨Z,q⟩ := p
    rw [within] at hp
    have aux (u : Cut) (w : Window d) :
        invoice R Z u w ∨ route (q u) w ∨ Seen (descend u A) (crop u M) w := by
      rcases ht (u,w) with h|h|h
      · exact .inl (.inl h)
      · rw [route] at h
        exact h.elim (fun hu => .inl (.inr hu)) (fun hw => .inr (.inl hw))
      exact .inr (.inr (seen_child h))
    have hh := four_mono (f:=fun u => 2^d+groups (descend u A))
      (g:=fun u => size (descend u A) (crop u M)+bill (invoice R Z u))
      (fun u => ih (solid_children hs u) (hp.2 u) (aux u))
    have c : Greylag.four (fun _ => 2^d) = 4*2^d := by simp only [Greylag.four];omega
    rw [four_add,four_add,c,step_cost] at hh
    have := receipt R Z
    have := hp.1
    rw [Nat.pow_succ]
    omega

theorem dispatch {p : Plan j} (hs : Solid A) (hp : within A p)
    (ht : ∀ w, ¬Seen A M w → route p w) :
    2^j+groups A ≤ size A M := by
  have g := budget (M:=M) (R:=fun _ => False) hs hp
    (fun w => .inr (by by_cases h : Seen A M w; exact .inr h; exact .inl (ht w h)))
  rwa [no_charge,Nat.add_zero] at g

end Ternary.Pratincole
