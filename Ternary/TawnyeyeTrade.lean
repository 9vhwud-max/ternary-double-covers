import Ternary.LackeyCancel

/-! The heavy term is now homogeneous in the mark mass. -/
namespace Ternary.Tawnyeye
open Lower Chart
set_option maxHeartbeats 5860000
set_option maxRecDepth 5866

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}
open Plover Heron Pine Auk Brant
variable {i j k l : Fin d} {v z : Window d}
open scoped Classical
open Whiteneck
open Violetcap
open Specklewing
variable {f : Weight d} {R : Nat}
open Whiskerwing
open Topaza
open Cloudfinch
open Bluecap
open Tigerfinch
open Grayhood
open Tangara
open Topknot
open Yellowwing
open Lackey

/-- A homogeneous bound, with heavy windows priced relative to mark mass. -/
theorem mark_trade (h : Double L) (hd : 1≤d) :
    (4^d)^5 ≤ 2*d^4*(mass L)^5 + 16*d^5*(mass L)^4*haze L := by
  by_cases e : 4^d ≤ 128*mass L
  · exact easy_range hd e (enough h)
  have wp : 0<4^d := Nat.pow_pos (by decide)
  have mp : 0 < mass L := by
    have b := enough h
    apply Nat.pos_of_ne_zero
    intro z; rw [z,Nat.mul_zero] at b; omega
  let t := 6*4^d / mass L
  have hu : t*mass L ≤ 6*4^d := Nat.div_mul_le_self ..
  have hl : 6*4^d ≤ (t+1)*mass L := by
    have hr := Nat.mod_lt (6*4^d) mp
    have he := Nat.div_add_mod (6*4^d) (mass L)
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm t]
    unfold t
    omega
  have hs : 128*mass L ≤ 4^d := by omega
  obtain ⟨gu,hg,dd⟩ := Lackey.scale mp hs hu (twenty_units h)
  apply large_range dd wp hg (four_haze L) hs gu (dual_floor h hs hu hl)
    (exposure_upper h hd (mainCut t))
  apply Nat.le_trans (flow_bound h hd (mainCut t))
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add_right
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 50 (by omega)))

theorem all_covers (h : Double L) (hd : 1≤d) :
    (4^d)^5 ≤ 2*d^4*(2^d*L.length)^5 + 16*d^5*(2^d*L.length)^4*storms L := by
  have := mark_trade h hd
  rw [show mass L = 2^d*L.length from pure_count L] at this
  exact this

end Ternary.Tawnyeye
