import Ternary.WheatearPay

/-! A mixed coordinate falls short even after allowing the largest letter prices. -/
namespace Ternary.Wheatear
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore HaloAxis HaloLiftAxis KiteFace KiteCore
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Woodcock

theorem mixed (p : Minimal L) (s : L.length=13)
    (i : Fin (d+1)) (x : total L (HaloAxis.flag i)≠0)
    (l : total L (HaloAxis.flag i)<L.length) :
    16*CometCore.weight L≤415*2^d := by
  obtain ⟨u,v,z,t⟩ := locate p s i x l
  have e := Shearwater.fixed_twice p.1 i u
  have b : (restrictList L i u).length≤13 := by
    rw [←s];unfold restrictList;rw [List.length_map];apply List.length_filter_le
  have f := account p.1 s i u v _ (Nat.le_of_eq (losses e b))
  have y := savings (T:=2^d) (R:=Waxwing.rebate (bucket L i (.omitOne v)))
    (D:=loss (restrictList L i u)) t (fun h a => by
      by_cases m : Panel (restrictList L i u)
      · exact .inl (Waxwing.recover p.1 i z m a)
      exact .inr (outside e (by omega) m))
  omega

theorem sum13 {m : Fin 3 → Nat} (l : sum3 m=13)
    (a : ∀ v, m v≠1) (b : ∀ v, m v≠13) :
    outlay m≤192 := by
  have u : ∀ x y : Fin 13, x.val≠1 → y.val≠1 → x.val+y.val≤13 →
      13-(x.val+y.val)≠1 → 13-(x.val+y.val)≠13 →
      peak x.val+peak y.val+peak (13-(x.val+y.val))≤192 := by decide +kernel
  unfold outlay sum3
  unfold sum3 at l
  have := b 0;have := b 1
  have e : 13-(m 0+m 1)=m 2 := by omega
  have c : peak (m 0)+peak (m 1)+peak (13-(m 0+m 1))≤192 :=
    u ⟨m 0,by omega⟩ ⟨m 1,by omega⟩ (a 0) (a 1) (show m 0+m 1≤13 by omega)
      (show 13-(m 0+m 1)≠1 by rw [e];exact a 2)
      (show 13-(m 0+m 1)≠13 by rw [e];exact b 2)
  rw [e] at c;exact c

end Ternary.Wheatear
