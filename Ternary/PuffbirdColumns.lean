import Ternary.PuffbirdRates

/-! Aggregate the rates over the three minimum planes and both intersections. -/
namespace Ternary.Puffbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}



variable {k o δ ε y : Letter}

theorem columns (h : Double L) (d : Band L s t j α)
    (f : Slot L true t j s v) (e : Six s t j a b c) (y : Letter) :
    onTwo L s α (colS s t j y)=2*7344 ∧ cutFee L t v (colT s t j y)=12096 := by
  have amt (u : Letter) (n : u≠α) : cutFee L s u (colS s t j y)=7344 := by
    have p := bill_line_eq h (d u n).swap (Starling.flip e) (v:=y)
      (F:=spareS) (by decide)
      (fun w => (two_rates h (d u n).swap (Starling.flip e) y w).1)
    rw [flip_back s j t] at p
    change cutFee L s u (colS s t j y)+288*6=3024+3024+3024 at p
    omega
  obtain ⟨i,k,p,q,n⟩ := Sora.other α
  refine ⟨?_,?_⟩
  · unfold onTwo
    rw [rest_total L s p q n,amt i p,amt k q]
  have r := bill_line_eq h f (cycleSix e) (v:=y) (F:=spareT) (by decide)
    (fun w => (two_rates h f (cycleSix e) y w).2)
  rw [← back_rot s t j] at r
  change cutFee L t v (colT s t j y)+576*6=5184+5184+5184 at r
  omega

theorem joints (h : Double L) (m : L.length=78) (d : Band L s t j α)
    (f : Slot L true t j s v) (e : Six s t j a b c) (y : Letter) :
    onTwo L s α (meetCell s t j v y)=2*4320 ∧
      onTwo L s α (meetRow s t j v)=2*4752 := by
  have a₀ (u : Letter) (n : u≠α) : cutFee L s u (meetCell s t j v y)=4320 :=
    (clear_rates h (d u n) e (w:=y) (no_shared h m d f n e)).2
  have b₀ (u : Letter) (n : u≠α) : cutFee L s u (meetRow s t j v)=4752 := by
    have g := bill_line_eq h (d u n) e (v:=v) (F:=meetAll) (by decide)
      (fun w => (clear_rates h (d u n) e (w:=w) (no_shared h m d f n e)).1)
    change cutFee L s u (meetRow s t j v)+288*6=2160+2160+2160 at g
    omega
  obtain ⟨i,k,p,q,n⟩ := Sora.other α
  unfold onTwo
  rw [rest_total L s p q n,rest_total L s p q n,a₀ i p,a₀ k q,b₀ i p,b₀ k q]
  exact ⟨rfl,rfl⟩

end Ternary.Puffbird
