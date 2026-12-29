import Ternary.CranehawkJoint

/-! Necessary collisions for every root of a short cover. -/
namespace Ternary.Cranehawk
open Lower Chart
set_option maxHeartbeats 5060000
set_option maxRecDepth 5066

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
open Owletnightjar
open Shiningbird
open Frostwing

variable {A M : List (Box d)}

theorem for_mixed (h : DawnMix.Mixed A M) (r : Point d) :
    2^d + big (tag A M) r ≤ A.length + M.length + cost (tag A M) r := by
  simpa only [tag_len] using joint (tag_covers h) r

theorem shortfall (h : DawnMix.Mixed A M) (r : Point d)
    {g : Nat} (hp : A.length + M.length + g ≤ 2^d) :
    big (tag A M) r + g ≤ cost (tag A M) r ∧
    cost (tag A M) r ≤ 2 * overlap (tag A M) r := by
  have := for_mixed h r
  exact ⟨by omega,double_charge (tag_covers h) r⟩

theorem strict_count (h : DawnMix.Mixed A M) (r : Point d) (ha : 0 < A.length)
    (hp : A.length + M.length ≤ 2^d) : 0 < big (tag A M) r := by
  have ht (b : Box d) (hb : (b,false) ∈ tag A M ∨ (b,true) ∈ tag A M)
      (hh : big (tag A M) r = 0) : Root.agreement r b ≤ 1 := by
    rcases hb with h0|h1
    · have hn := member_le h0 (high r)
      change high r (b,false) ≤ big (tag A M) r at hn
      rw [hh,high] at hn
      simp only at hn
      split at hn <;> omega
    have hn := member_le h1 (high r)
    change high r (b,true) ≤ big (tag A M) r at hn
    rw [hh,high] at hn
    simp only at hn
    split at hn <;> omega
  by_cases he : big (tag A M) r = 0
  · have hn := strict_one h r ha
      (fun b hb => ht b (.inl (by simp [tag,hb])) he)
      (fun b hb => ht b (.inr (by simp [tag,hb])) he)
    omega
  omega

theorem for_ordinary (h : Double A) (r : Point d) :
    2^d + big (tag A []) r ≤ A.length + 2 * overlap (tag A []) r := by
  simpa only [tag_len,List.length_nil,Nat.add_zero] using overlap_test (as_tag h) r

end Ternary.Cranehawk
