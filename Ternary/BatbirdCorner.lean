import Ternary.BatbirdTriple

/-! Line-spread tests: (2,2,4). -/
namespace Ternary.Batbird
open Lower Chart
set_option maxHeartbeats 6290000
set_option maxRecDepth 6296

open Auk Eider Blackcap Cassowary
open Stiltfinch
open Dovelet
open Bricktail
open Tricolour

set_option maxHeartbeats 256000000

theorem main224 : branchFee 0 2 2 4=true := by decide +kernel

theorem rest224 :
    ([1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] : List Nat).all
      (fun s => branchFee s 2 2 4)=true := by decide +kernel

theorem fee_224 : rangeFee 2 2 4=true := by
  unfold rangeFee
  rw [show List.range 16=0::[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] from rfl,
    List.all_cons,main224,rest224]
  rfl

end Ternary.Batbird
