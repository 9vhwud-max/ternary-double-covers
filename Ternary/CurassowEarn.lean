import Ternary.CurassowDetection

/-! Different pair omissions force a nonzero star child. -/
namespace Ternary.Curassow
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird

def moves (L : List (Box (d+1))) := ∃ b∈L, ∃ c∈L, b.1≠c.1

theorem union_pair (s t : Side) (v : Fin 3) (a : zed s=0) (b : zed t=0) (g : s≠t) :
    shows (some v) s=1 ∨ shows (some v) t=1 := by
  cases s <;> cases t <;> simp [zed] at a b
  rename_i u w
  exact (by decide +kernel : ∀ u w v, Side.omitOne u≠.omitOne w →
    shows (some v) (.omitOne u)=1 ∨ shows (some v) (.omitOne w)=1) u w v g

theorem make_star (h : Panel L) (p : Twice L) (k : DoubleSide L) (r : moves L) :
    ∃ w : Window d, bit L (none,w)=1 := by
  obtain ⟨b,m,c,n,z⟩ := r
  have same : Same b.2 c.2 := fun i => Waxwing.aligned h m n i.succ
  obtain ⟨w,x,y⟩ := cross same
  have g (a : Fin 3) : bit L (some a,w)=1 := by
    rcases union_pair _ _ a (k b m) (k c n) z with q|q
    · exact panel_mark h p m (by rw [peel,q,x])
    exact panel_mark h p n (by rw [peel,q,y])
  have q := g 0;have u := g 1;have v := g 2
  have e : Even L := even p
  have t := e (some 0,w);have a := e (some 1,w);have b := e (some 2,w)
  refine ⟨w,?_⟩
  unfold bit at q u v ⊢
  rw [trace_sum]
  omega

theorem earn (h : Panel L) (p : Twice L) (k : DoubleSide L) (r : moves L) :
    save (cut (bit L) none)=1 := by
  obtain ⟨w,x⟩ := make_star h p k r
  have u : cut (bit L) none=firstBit (Row L) := by
    change cut (sheet L high) none=sheet (Row L) low
    rw [free k,high_shift]
  rw [u]
  exact (detected (panel_sub h (fun _ m => m))).mpr ⟨w,by rw [←u];exact x⟩

end Ternary.Curassow
