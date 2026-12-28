import Ternary.TurnicidSheets

/-! Actual letter gains pay the possibly three fresh sheets. -/
namespace Ternary.Turnicid
open Lower Chart
set_option maxHeartbeats 2700000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest Coot Sungrebe Sparrowhawk Robinchat Pomarine
variable {d : Nat} {L M : List (Box d)} {B P : List (Box (d+1))}
  {A : List (List (Box d))} {V : List (List (Box (d+1)))}
  {R T : List (Sheet d)} {Q S : List (Sheet (d+1))}
variable {x y : Nat} {e f : Sheet d}
variable {b c : Box d}
open scoped Classical

theorem without_sheets (ih : Mid d) (hs : Even B) (hd : Uses B S)
    (ht : Filled [B] P []) (ho : Oppose S) (hp : Occupied B)
    (hl : 3≤lives B) (hk : S.length≤5) : Price [B] P [] 0 := by
  obtain ⟨F,hf⟩ := offer hd hp
  have hb := hf.slots
  have hc := (no_full ho).1
  have hr : Filled [crop none B] (crop none P) F := relay hs ht hf.covers none
  have hm := ih (even_crop hs none) (survive hd none) hr (by omega) (by omega)
  simp [Price,groups,size] at hm ⊢
  rw [Nat.pow_succ]
  have h0 : Greylag.live B≤1 := by unfold Greylag.live; split <;> decide
  by_cases h : 2≤F.length
  · have ha := sum_prices (F:=F) (x:=F.length) hm
      (letter_gain (strength d) hs hd ht ho hk hf h)
    have := hf.full (by omega)
    rw [Nat.pow_succ] at ha
    omega
  have ha := sum_prices (F:=F) (x:=F.length) hm
    (letter_base hs hd ht ho hk hf)
  rw [Nat.pow_succ] at ha
  by_cases hz : F.length=0
  · omega
  have := hf.full (by omega)
  omega

theorem budget (d : Nat) : Mid d := by
  induction d with
  | zero =>
    intro L M T R hs _ ht _ _
    have := endpoint (solo hs) ht
    unfold Price
    rw [Nat.pow_zero]
    omega
  | succ d ih =>
    intro B P S Q hs hd ht hh hl
    by_cases hu : Unique B
    · exact grouped hs hu hd ht hh hl
    obtain ⟨r,hr,ho,hp,hy⟩ := first_slot hd hu
    have hc := turn r (standard hd)
    have hf := rotated r hr ht
    have ke : ((S.map widen).map r.tag).length+(Q.map r.tag).length≤5 := by
      simpa using hh
    have hx : Price [B.map r.box] (P.map r.box) (Q.map r.tag) (Q.map r.tag).length := by
      by_cases h : Q=[]
      · subst Q
        exact without_sheets ih (even_move r hs) hc hf ho hp hy ke
      exact with_sheets ih (even_move r hs) hc hf ho hp ke
        (by rw [List.length_map];exact List.length_pos_iff.mpr h)
    simpa [Price,groups,size,flag_move] using hx

/-- Five templates assigned per ordinary occurrence suffice. -/
theorem five_unassigned (h : DawnMix.Mixed L M) (hd : Uses L T) (ht : T.length≤5) :
    2^d+Greylag.live L≤L.length+M.length := by
  have hs := even (mixed_even h)
  have hm : DawnMix.Mixed [L].flatten M := by simpa using h
  have hh := budget d hs hd (mixed_filled hm (solo hs)) ht (Nat.zero_le _)
  simpa [Price,groups,size] using hh

theorem no_five (h : DawnMix.Mixed L M) (hn : L≠[]) (hk : L.length+M.length≤2^d)
    (hd : Uses L T) : 6≤T.length := by
  by_cases ht : T.length≤5
  · have hh := five_unassigned h hd ht
    simp [Greylag.live,hn] at hh
    omega
  omega

end Ternary.Turnicid
