import Ternary.OwletnightjarDivides

/-! A four-unit bidder leaves at most two clear directions in a sending class. -/
namespace Ternary.Owletnightjar
open Lower Chart
set_option maxHeartbeats 5030000
set_option maxRecDepth 5036

open Joint Gannet Nightjar
open scoped Classical
variable {d : Nat} {r : Point d} {m : Word Bool d} {i j k l : Fin d}
variable {a b : Item d} {L : List (Item d)} {α : Type}
open Blossomhead
variable {D E : Fan d}
open Eagleowl
open Sapphirefly
open Leaftosser
open Myrtlefinch

theorem regular_four (hf : send L r m D ≠ 0) :
    ∃ a ∈ L, money r m a = 4 := by
  have ht := (awake hf).1
  obtain ⟨a,ha,hb⟩ := nick_unit (f:=money r m) ht.2.2.1
  exact ⟨a,ha,hb.trans ht.2.1⟩

theorem few_clear (h : Covers L) (hf : send L r m D ≠ 0) :
    spanD (fun i => D i ∧ Clear L r m i) ≤ 2 := by
  obtain ⟨a,ha,hm⟩ := regular_four hf
  exact width_cap h ha hm (fun _ hi => hi.2)

theorem false_reply (h : Covers L) (hf : send L r m D ≠ 0) (hi : D i)
    (hz : axis m i = false) : receive L r (other m i) D = 1 := by
  apply reply hf hi
  intro hc
  obtain ⟨a,ha,hm⟩ := regular_four hf
  have ht := (forced h hc ha (by omega)).1
  simp [ht] at hz

theorem at_least_one (h : Covers L) (hf : send L r m D ≠ 0) :
    ∃ i, D i ∧ receive L r (other m i) D = 1 := by
  obtain ⟨a,ha,hn,he,_⟩ := real_negative hf
  have ht := (awake hf).1
  apply Classical.byContradiction
  intro hx
  have hs : Shield L r m a := by
    intro i hi
    rw [he] at hi
    exact Classical.byContradiction fun hc => hx ⟨i,hi,reply hf hi hc⟩
  have := shielded h ha hn hs
  unfold Hot at ht
  omega

end Ternary.Owletnightjar
